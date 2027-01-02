"""Layer 3: 3-tier warm-start, AST/global-context diffing, and bidirectional CSR incremental engine.

Stateless module; zero pickle.
"""

from dataclasses import dataclass
import hashlib
import json
import math
import os

import cache_contract
import cache_store
import fo4_state
import synth_ir
import utils

_MISSING = object()

_REF_KINDS = frozenset({
    "IdentifierName",
    "IdentifierSelectName",
    "MemberAccessExpression",
    "ElementSelectExpression",
    "ElementSelect",
    "ScopedName",
})

# Keep "selector" so dynamic subscript expressions (e.g. arr[sel_a + sel_b])
# emit reverse-dependency edges for both the array base and selector signals.
_SKIP_DEP_KEYS = frozenset({
    "kind",
    "operator",
    "operatorToken",
    "attributes",
    "type",
    "key",
    "port",
    "port_name",
})


def _leaf_of(name):
    lf = name.rsplit(".", 1)[-1]
    b = lf.find("[")
    if b >= 0:
        lf = lf[:b]
    return lf


def _canon_hash_update(h, obj):
    """Deterministic type-tagged SHA-256 update for Python metadata structures."""
    stack = [obj]
    while stack:
        cur = stack.pop()
        if cur is None:
            h.update(b"N;")
        elif isinstance(cur, bool):
            h.update(b"B1;" if cur else b"B0;")
        elif isinstance(cur, int):
            h.update(f"I{cur};".encode("ascii"))
        elif isinstance(cur, float):
            h.update(f"F{cur!r};".encode("ascii"))
        elif isinstance(cur, str):
            enc = cur.encode("utf-8", errors="surrogateescape")
            h.update(f"S{len(enc)}:".encode("ascii"))
            h.update(enc)
            h.update(b";")
        elif isinstance(cur, synth_ir.AST_NODE_TYPES):
            h.update(f"D{len(cur)}:".encode("ascii"))
            for k in sorted(cur.keys(), key=lambda x: (type(x).__name__, repr(x))):
                stack.append(cur[k])
                stack.append(k)
        elif isinstance(cur, (list, tuple)):
            tag = "L" if isinstance(cur, list) else "T"
            h.update(f"{tag}{len(cur)}:".encode("ascii"))
            for item in reversed(cur):
                stack.append(item)
        elif isinstance(cur, (set, frozenset)):
            items = sorted(cur, key=lambda x: (type(x).__name__, repr(x)))
            h.update(f"Z{len(items)}:".encode("ascii"))
            for item in reversed(items):
                stack.append(item)
        else:
            enc = repr(cur).encode("utf-8", errors="surrogateescape")
            h.update(f"U{type(cur).__name__}:{len(enc)}:".encode("ascii"))
            h.update(enc)
            h.update(b";")


def digest_ast_node(node):
    """Compute a cycle-safe, type-tagged, DAG-memoized 64-hex SHA-256 for an AST node."""
    memo = {}
    in_progress = set()
    # Explicit post-order stack: (obj, phase, child_has_cycle_acc)
    # phase 0 = enter, phase 1 = finalize container using child digests on val_stack.
    val_stack = []
    # Track (obj_id, obj_ref, children_count, is_dict, keys_or_none, cycle_flag_idx)
    frames = [(0, node)]
    cycle_flags = []

    while frames:
        kind, payload = frames.pop()
        if kind == 0:
            cur = payload
            if cur is None:
                val_stack.append("N")
                continue
            if isinstance(cur, bool):
                val_stack.append("B1" if cur else "B0")
                continue
            if isinstance(cur, int):
                val_stack.append(f"I{cur}")
                continue
            if isinstance(cur, float):
                val_stack.append(f"F{cur!r}")
                continue
            if isinstance(cur, str):
                enc = cur.encode("utf-8", errors="surrogateescape")
                val_stack.append(f"S{len(enc)}:{cur}")
                continue
            if isinstance(cur, synth_ir.AST_SEQ_TYPES):
                oid = id(cur)
                cached = memo.get(oid)
                if cached is not None:
                    val_stack.append(cached)
                    continue
                if oid in in_progress:
                    val_stack.append("C")
                    if cycle_flags:
                        cycle_flags[-1] = True
                    continue
                in_progress.add(oid)
                cycle_flags.append(False)
                if isinstance(cur, synth_ir.AST_NODE_TYPES):
                    keys = sorted(cur.keys(), key=lambda x: (type(x).__name__, repr(x)))
                    frames.append((1, (oid, True, keys, len(keys))))
                    for k in reversed(keys):
                        frames.append((0, cur[k]))
                        frames.append((0, k))
                else:
                    tag = "L" if isinstance(cur, list) else "T"
                    frames.append((1, (oid, False, tag, len(cur))))
                    for item in reversed(cur):
                        frames.append((0, item))
                continue
            val_stack.append(f"U{type(cur).__name__}:{repr(cur)}")
        else:
            oid, is_dict, extra, count = payload
            in_progress.discard(oid)
            hit_cycle = cycle_flags.pop()
            if hit_cycle and cycle_flags:
                cycle_flags[-1] = True
            h = hashlib.sha256()
            if is_dict:
                n_vals = count * 2
                parts = val_stack[len(val_stack) - n_vals:]
                del val_stack[len(val_stack) - n_vals:]
                h.update(f"D{count}:".encode("ascii"))
                for p in parts:
                    pe = p.encode("utf-8", errors="surrogateescape")
                    h.update(f"{len(pe)}:".encode("ascii"))
                    h.update(pe)
            else:
                parts = val_stack[len(val_stack) - count:]
                del val_stack[len(val_stack) - count:]
                h.update(f"{extra}{count}:".encode("ascii"))
                for p in parts:
                    pe = p.encode("utf-8", errors="surrogateescape")
                    h.update(f"{len(pe)}:".encode("ascii"))
                    h.update(pe)
            dig = h.hexdigest()
            if not hit_cycle:
                memo[oid] = dig
            val_stack.append(dig)

    top = val_stack[-1] if val_stack else "N"
    if len(top) == 64 and all(c in "0123456789abcdef" for c in top):
        return top
    return hashlib.sha256(top.encode("utf-8", errors="surrogateescape")).hexdigest()


def compute_signal_digests(global_signal_map):
    """Return {signal_key: 64-hex ast digest} for all signals."""
    return {sig: digest_ast_node(rhs) for sig, rhs in global_signal_map.items()}


def _expand_ref_deps(ref, scope_pfx, out):
    if not ref or not isinstance(ref, str):
        return
    cands = [ref]
    if scope_pfx and "." not in ref:
        cands.append(f"{scope_pfx}.{ref}")
    for c in cands:
        out.add(c)
        br = c.find("[")
        if br >= 0:
            out.add(c[:br])
            out.add("\x01arr:" + c[:br + 1])
        anc = c
        while "." in anc:
            anc = anc.rsplit(".", 1)[0]
            if scope_pfx and "." not in anc:
                break
            out.add(anc)
            out.add("\x01st:" + anc)
            if "." not in anc:
                break
        if c.endswith("_dpin") and len(c) > 5:
            out.add(c[:-5])
        else:
            out.add(c + "_dpin")


def extract_rhs_deps(dst_sig, rhs_node):
    """Iteratively extract reverse-dependency source keys from an RHS AST node."""
    deps = set()
    if not isinstance(rhs_node, synth_ir.AST_CONTAINER_TYPES):
        return deps
    dst_head = dst_sig.split("[", 1)[0]
    scope_pfx = dst_head.rsplit(".", 1)[0] if "." in dst_head else ""
    visited = set()
    stack = [rhs_node]
    while stack:
        cur = stack.pop()
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            oid = id(cur)
            if oid in visited:
                continue
            visited.add(oid)
            kind = cur.get("kind", "")
            if kind in _REF_KINDS:
                nm = utils.get_node_name(cur)
                if nm:
                    _expand_ref_deps(nm, scope_pfx, deps)
            for k, v in cur.items():
                if k in _SKIP_DEP_KEYS:
                    continue
                if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(v)
        elif isinstance(cur, list):
            oid = id(cur)
            if oid in visited:
                continue
            visited.add(oid)
            for item in cur:
                if isinstance(item, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(item)
    return deps


def build_reverse_csr(global_signal_map, root_dyn_edges=None, elab_inst_map=None, memo_dyn_edges=None):
    """Build deterministic reverse-dependency CSRGraph (src changed -> dst invalidated)."""
    edges = []
    inst_paths = set(elab_inst_map.keys()) if elab_inst_map else ()
    for dst, rhs in global_signal_map.items():
        for src in extract_rhs_deps(dst, rhs):
            if src != dst:
                edges.append((src, dst))
        if not dst.endswith("_dpin") and "." in dst:
            anc = dst
            while "." in anc:
                anc = anc.rsplit(".", 1)[0]
                if "." not in anc or anc in inst_paths:
                    break
                tok = "\x01st:" + anc
                edges.append((dst, tok))
                edges.append((tok, anc))
    for pfx, keys in fo4_state._ARRAY_BASE_INDEX.items():
        tok = "\x01arr:" + pfx
        base = pfx[:-1]
        for k in keys:
            edges.append((k, tok))
        edges.append((tok, base))
    for pfx, sym_keys in fo4_state._ARRAY_PARAM_SYM_INDEX.items():
        sym_tok = "\x01arrsym:" + pfx
        for sk in sym_keys:
            edges.append((sk, sym_tok))
        for k in fo4_state._ARRAY_BASE_INDEX.get(pfx, ()):
            edges.append((sym_tok, k))
    _rev_param_syms = {}
    for rk in (fo4_state._PARAM_SYM_KEYS | fo4_state._PARAM_SYM_READS):
        if '[' not in rk or rk.endswith("_dpin"):
            continue
        _rev_param_syms.setdefault(rk[:rk.find('[') + 1], []).append(rk)
    for pfx, rks in _rev_param_syms.items():
        rsym_tok = "\x01arrsym_r:" + pfx
        for k in fo4_state._ARRAY_BASE_INDEX.get(pfx, ()):
            edges.append((k, rsym_tok))
        for rk in rks:
            edges.append((rsym_tok, rk))
    _folded_by_pfx = {}
    for fk in fo4_state._FOLDED_SELECT_READS:
        if '[' not in fk or fk.endswith("_dpin"):
            continue
        _folded_by_pfx.setdefault(fk[:fk.find('[') + 1], []).append(fk)
    _csr_buckets = {}

    def _csr_bucket(pfx, keys):
        pb = _csr_buckets.get(pfx)
        if pb is None:
            pb = fo4_state.build_opt_bucket_info(pfx, keys)[0]
            _csr_buckets[pfx] = pb
        return pb

    for pfx, fks in _folded_by_pfx.items():
        _indexed_f = fo4_state._ARRAY_BASE_INDEX.get(pfx, ())
        if _indexed_f:
            _pb_f = _csr_bucket(pfx, _indexed_f)
            for fk in fks:
                _fk_brk = fk + "["
                _fk_dot = fk + "."
                for k in _indexed_f:
                    if k.startswith(_fk_brk) or k.startswith(_fk_dot):
                        edges.append((k, fk))
                for _sib in fo4_state.opt_overlapping_siblings_bucket(fk, _pb_f):
                    edges.append((_sib, fk))
        sym_keys = fo4_state._ARRAY_SYM_INDEX.get(pfx, ())
        if not sym_keys:
            continue
        ftok = "\x01arrsym_f:" + pfx
        for sk in sym_keys:
            edges.append((sk, ftok))
        for fk in fks:
            edges.append((ftok, fk))
        for k in fo4_state._ARRAY_BASE_INDEX.get(pfx, ()):
            if any(k == fk or k.startswith(fk + ".") or k.startswith(fk + "[") for fk in fks):
                edges.append((ftok, k))
    for pfx, keys in fo4_state._ARRAY_BASE_INDEX.items():
        sub_keys = [k for k in keys if k.count('[') >= 2 or '.' in k[len(pfx):]]
        if not sub_keys:
            continue
        sym_keys = fo4_state._ARRAY_SYM_INDEX.get(pfx, ())
        if sym_keys:
            stok = "\x01arrsym_sub:" + pfx
            for sk in sym_keys:
                edges.append((sk, stok))
            for k in sub_keys:
                edges.append((stok, k))
        _pb_s = _csr_bucket(pfx, keys)
        for k in sub_keys:
            for _sib in fo4_state.opt_overlapping_siblings_bucket(k, _pb_s):
                edges.append((_sib, k))
    for ok in fo4_state._OPTIONAL_WRITE_KEYS:
        if ok.endswith("_dpin"):
            continue
        if '.' in ok:
            _parts = ok.split('.')
            for _pi in range(len(_parts) - 1, 0, -1):
                _pfx = '.'.join(_parts[:_pi])
                if _pfx in global_signal_map:
                    edges.append((_pfx, ok))
                    _tn = global_signal_map[_pfx]
                    _bn = ""
                    if isinstance(_tn, synth_ir.AST_NODE_TYPES):
                        if _tn.get("kind") == "PortCrossing":
                            _bn = utils.extract_single_name(_tn.get("expr", {}))
                        elif _tn.get("kind") in (
                            "IdentifierName", "IdentifierSelectName",
                            "MemberAccessExpression", "ElementSelectExpression", "ScopedName",
                        ):
                            _bn = utils.extract_single_name(_tn)
                    if _bn:
                        edges.append((f"{_bn}.{'.'.join(_parts[_pi:])}", ok))
                    break
        if '[' in ok:
            _cand = ok
            while _cand.endswith(']'):
                _depth = 0
                _open_i = -1
                for _ci in range(len(_cand) - 1, -1, -1):
                    if _cand[_ci] == ']':
                        _depth += 1
                    elif _cand[_ci] == '[':
                        _depth -= 1
                        if _depth == 0:
                            _open_i = _ci
                            break
                if _open_i <= 0:
                    break
                _cand = _cand[:_open_i]
                if _cand in global_signal_map:
                    edges.append((_cand, ok))
            _base0 = ok.split('[', 1)[0]
            if _base0 and _base0 in global_signal_map:
                edges.append((_base0, ok))
        _ab_key = ok.split('[', 1)[0] + "["
        if _ab_key in fo4_state._ARRAY_BASE_INDEX:
            edges.append(("\x01arr:" + _ab_key, ok))
        if ok in fo4_state._STRUCT_MEMBER_CHILDREN:
            edges.append(("\x01st:" + ok, ok))
    _opt_by_pfx = {}
    for ok in fo4_state._OPTIONAL_WRITE_KEYS:
        if ok.endswith("_dpin") or '[' not in ok:
            continue
        _opt_by_pfx.setdefault(ok[:ok.find('[') + 1], []).append(ok)
    for _opfx, _oks in _opt_by_pfx.items():
        _indexed = fo4_state._ARRAY_BASE_INDEX.get(_opfx, ())
        if not _indexed:
            continue
        _pb_o = _csr_bucket(_opfx, _indexed)
        for ok in _oks:
            for _sib in fo4_state.opt_overlapping_siblings_bucket(ok, _pb_o):
                edges.append((_sib, ok))
    for xbase, keys in fo4_state._STRUCT_MEMBER_CHILDREN.items():
        tok = "\x01st:" + xbase
        for k in keys:
            edges.append((k, tok))
        edges.append((tok, xbase))
    if memo_dyn_edges:
        for mk, pair in memo_dyn_edges.items():
            if not isinstance(pair, (list, tuple)) or len(pair) != 2:
                continue
            hits, misses = pair
            for k in hits:
                if k != mk:
                    edges.append((k, mk))
            for k in misses:
                edges.append(("\x01miss:" + k, mk))
                lf = _leaf_of(k)
                if lf:
                    edges.append(("\x01miss_leaf:" + lf, mk))
    if root_dyn_edges:
        for root, pair in root_dyn_edges.items():
            if not isinstance(pair, (list, tuple)) or len(pair) != 2:
                continue
            hits, misses = pair
            for k in hits:
                if k != root:
                    edges.append((k, root))
            for k in misses:
                edges.append(("\x01miss:" + k, root))
                lf = _leaf_of(k)
                if lf:
                    edges.append(("\x01miss_leaf:" + lf, root))
    return cache_store.CSRGraph.from_edges(edges)


def _walk_elab_type_sigs(elab_inst_map, comp):
    """Collect deterministic sorted symbol type/parameter signatures across elaborated scopes."""
    sigs = []
    seen = set()
    keepalive = []
    roots = []
    for path, body in sorted(elab_inst_map.items()):
        roots.append((f"inst:{path}", body))
    for path, body in sorted(fo4_state._PSIG_WIDTH_BODIES.items()):
        roots.append((f"psig:{path}", body))
    for idx, pkg in enumerate(fo4_state._PACKAGE_BODIES):
        roots.append((f"pkg:{getattr(pkg, 'name', idx)}", pkg))
    for idx, cu in enumerate(getattr(comp.getRoot(), "compilationUnits", ()) or ()):
        roots.append((f"cu:{idx}", cu))

    def _type_sig(t, depth=0):
        if t is None or depth > 4:
            return ""
        try:
            raw_s = str(t)
        except Exception:
            return "<err>"
        ct = getattr(t, "canonicalType", None)
        if ct is None:
            return raw_s
        try:
            canon_s = str(ct)
            ck = str(getattr(ct, "kind", ""))
            is_sig = getattr(ct, "isSigned", None)
            bw = getattr(ct, "bitWidth", None)
            extra = ""
            if "EnumType" in ck:
                try:
                    extra = "|ev=" + ",".join(
                        f"{getattr(m, 'name', '')}={getattr(m, 'value', '')}"
                        for m in ct
                    )
                except Exception:
                    extra = "|ev=<err>"
            elif (
                "PackedStructType" in ck
                or "PackedUnionType" in ck
                or "UnpackedStructType" in ck
                or "UnpackedUnionType" in ck
            ):
                try:
                    parts = []
                    for m in ct:
                        mt = getattr(m, "type", None)
                        parts.append(
                            f"{getattr(m, 'name', '')}:{_type_sig(mt, depth + 1)}@{getattr(m, 'bitOffset', '')}"
                        )
                    extra = "|fl=" + ",".join(parts)
                except Exception:
                    extra = "|fl=<err>"
            elif hasattr(ct, "elementType"):
                try:
                    et = getattr(ct, "elementType", None)
                    rg = getattr(ct, "fixedRange", "") if hasattr(ct, "fixedRange") else ""
                    extra = f"|el={_type_sig(et, depth + 1)}|rg={rg}"
                except Exception:
                    extra = "|el=<err>"
            return f"{raw_s}|{canon_s}|k={ck}|s={is_sig}|w={bw}{extra}"
        except Exception:
            return f"{raw_s}|<err>"

    def _visit(tag, scope):
        if scope is None:
            return
        sid = id(scope)
        if sid in seen:
            return
        seen.add(sid)
        keepalive.append(scope)
        try:
            members = list(scope)
        except TypeError:
            return
        for sym in members:
            sname = getattr(sym, "name", "") or ""
            skind = str(getattr(sym, "kind", ""))
            stype = ""
            if hasattr(sym, "type"):
                try:
                    stype = _type_sig(sym.type)
                except Exception:
                    stype = "<err>"
            sval = ""
            if "TypeParameter" in skind or "TypeAlias" in skind:
                try:
                    tt = getattr(sym, "targetType", None)
                    tt_type = getattr(tt, "type", None) if tt is not None else None
                    sval = _type_sig(tt_type) if tt_type is not None else "<no-type>"
                except Exception:
                    sval = "<err>"
            elif "Parameter" in skind or "EnumValue" in skind:
                try:
                    sval = str(getattr(sym, "value", ""))
                except Exception:
                    sval = "<err>"
            elif "Subroutine" in skind:
                try:
                    stype = _type_sig(getattr(sym, "returnType", None))
                except Exception:
                    stype = "<err>"
            if sname or stype or sval:
                sigs.append((tag, sname, skind, stype, sval))
            if "GenerateBlockArray" in skind:
                for entry in getattr(sym, "entries", ()) or ():
                    if not getattr(entry, "isUninstantiated", False):
                        _visit(f"{tag}.{sname}[]", entry)
            elif "GenerateBlock" in skind:
                if not getattr(sym, "isUninstantiated", False):
                    _visit(f"{tag}.{sname}", sym)
            elif (
                "StatementBlock" in skind
                or "EnumType" in skind
                or "ClassType" in skind
                or "Modport" in skind
                or "Subroutine" in skind
            ):
                _visit(f"{tag}.{sname}", sym)
            elif "InstanceArray" in skind:
                for idx, el in enumerate(getattr(sym, "elements", ()) or ()):
                    _visit(f"{tag}.{sname}[{idx}]", getattr(el, "body", None))
            elif "Instance" in skind:
                _visit(f"{tag}.{sname}", getattr(sym, "body", None))

    for tag, root in roots:
        _visit(tag, root)
    keepalive.clear()
    sigs.sort()
    return sigs


def compute_global_ctx_digest(
    top_name,
    port_map,
    inst_map,
    elab_inst_map,
    comp,
    w31_book_armed,
    w31_r2_wd,
    w31b_keys,
):
    """Compute a deterministic global-context SHA-256 covering all delay-walk frontend state."""
    h = hashlib.sha256()
    ab = fo4_state._AUTOBIND
    hr = fo4_state._HIER
    payload = [
        ("top_name", top_name),
        ("autobind", (
            bool(ab.get("active")),
            tuple(ab.get("chain") or ()),
            tuple(ab.get("sentinels") or ()),
            tuple(ab.get("sentinels_unbound") or ()),
        )),
        ("hier", (
            bool(hr.get("active")),
            hr.get("hierarchicalPath", ""),
            hr.get("definition", ""),
            hr.get("params") or {},
        )),
        ("port_map", port_map),
        ("inst_map", inst_map),
        ("elab_inst_keys", sorted(elab_inst_map.keys())),
        ("psig_width_keys", sorted(fo4_state._PSIG_WIDTH_BODIES.keys())),
        ("elab_type_sigs", _walk_elab_type_sigs(elab_inst_map, comp)),
        ("_GLOBAL_PARAM_VALUES", fo4_state._GLOBAL_PARAM_VALUES),
        ("_GLOBAL_PARAM_LEAVES", fo4_state._GLOBAL_PARAM_LEAVES),
        ("_OVERRIDABLE_PARAM_NAMES", fo4_state._OVERRIDABLE_PARAM_NAMES),
        ("_PARAM_COLLISION_DEFAULTED", fo4_state._PARAM_COLLISION_DEFAULTED),
        ("_NONPARAM_LEAF_NAMES", fo4_state._NONPARAM_LEAF_NAMES),
        ("_SIGNAL_LEAF_NAMES", fo4_state._SIGNAL_LEAF_NAMES),
        ("_KNOWN_PORTS", fo4_state._KNOWN_PORTS),
        ("_INPUT_PORT_LEAVES", fo4_state._INPUT_PORT_LEAVES),
        ("_TOP_INPUT_LEAVES", fo4_state._TOP_INPUT_LEAVES),
        ("_LEAF_NAME_KINDS", fo4_state._LEAF_NAME_KINDS),
        ("_LOOPVAR_LEAVES", fo4_state._LOOPVAR_LEAVES),
        ("_ENUM_MEMBER_W", fo4_state._ENUM_MEMBER_W),
        ("_W19_DECL_LEAVES", getattr(fo4_state, "_W19_DECL_LEAVES", None)),
        ("_W19_PARAM_LEAVES", fo4_state._W19_PARAM_LEAVES),
        ("_PLAIN_REACHABLE", fo4_state._PLAIN_REACHABLE),
        ("_R3_DECL", fo4_state._R3_DECL),
        ("_R3_EXPRDIM", fo4_state._R3_EXPRDIM),
        ("_R3_GLOBAL", fo4_state._R3_GLOBAL),
        ("_R3_INST", fo4_state._R3_INST),
        ("_R3_MEMBER", fo4_state._R3_MEMBER),
        ("_R3_PARAMS", fo4_state._R3_PARAMS),
        ("_PKG_PARAMS", fo4_state._PKG_PARAMS),
        ("_R3_TYPES", fo4_state._R3_TYPES),
        ("_MAP_ROW_PARENTS", fo4_state._MAP_ROW_PARENTS),
        ("_W30_ACTIVE", bool(fo4_state._W30_ACTIVE[0])),
        ("w31_book_armed", bool(w31_book_armed)),
        ("w31_r2_wd", sorted((k, list(v) if isinstance(v, tuple) else v) for k, v in (w31_r2_wd or {}).items())),
        ("w31b_keys", sorted(w31b_keys or ())),
        ("has_capped_loops", bool(fo4_state._CAPPED_LOOPS)),
        ("_PARAM_SYM_KEYS", sorted(fo4_state._PARAM_SYM_KEYS)),
        ("_PARAM_SYM_READS", sorted(fo4_state._PARAM_SYM_READS)),
        ("_FOLDED_SELECT_READS", sorted(fo4_state._FOLDED_SELECT_READS)),
        ("_OPTIONAL_WRITE_KEYS", sorted(fo4_state._OPTIONAL_WRITE_KEYS)),
    ]
    _canon_hash_update(h, payload)
    array_bases = {k: sorted(v) for k, v in sorted(fo4_state._ARRAY_BASE_INDEX.items())}
    struct_children = {k: sorted(v) for k, v in sorted(fo4_state._STRUCT_MEMBER_CHILDREN.items())}
    dpin_array_bases = sorted(fo4_state._DPIN_ARRAY_BASES)
    return {
        "global_ctx_sha256": h.hexdigest(),
        "array_bases": array_bases,
        "struct_children": struct_children,
        "dpin_array_bases": dpin_array_bases,
    }


def real_file_buffer_path(sm, bid):
    """Return abs path for a pyslang SourceManager buffer backed by a real file, else ''."""
    if sm is None:
        return ""
    try:
        fp = os.fspath(sm.getFullPath(bid))
    except Exception:
        return ""
    if not fp or fp == "." or fp.startswith("<"):
        return ""
    try:
        raw_fn = os.fspath(sm.getRawFileName(bid))
    except Exception:
        return ""
    if not raw_fn or raw_fn.startswith("<"):
        return ""
    return os.path.abspath(fp)


def collect_loaded_files(comp, sm, ordered_inputs, filelist_paths, config_path, mock_file):
    """Collect regular file snapshots, include resolutions, and reverse include map."""
    skip_abs = os.path.abspath(mock_file) if mock_file else ""
    primary_files = set()
    include_files = set()
    include_resolutions = []
    reverse_includes = {}

    for p in list(ordered_inputs or ()) + list(filelist_paths or ()):
        if p:
            ap = os.path.abspath(p)
            if ap == skip_abs:
                continue
            if not os.path.isfile(ap):
                raise FileNotFoundError(f"Source/filelist missing during run: {ap}")
            primary_files.add(ap)
    if config_path:
        ap = os.path.abspath(config_path)
        if ap != skip_abs:
            if not os.path.isfile(ap):
                raise FileNotFoundError(f"Config missing during run: {ap}")
            primary_files.add(ap)

    if sm is not None:
        for bid in sm.getAllBuffers():
            ap = real_file_buffer_path(sm, bid)
            if not ap or ap == skip_abs:
                continue
            if not os.path.isfile(ap):
                raise FileNotFoundError(f"Parsed buffer file missing during run: {ap}")
            if ap not in primary_files:
                include_files.add(ap)

    if comp is not None and sm is not None:
        seen_inc = set()
        for st in comp.getSyntaxTrees():
            try:
                incs = st.getIncludeDirectives()
            except Exception:
                continue
            for inc in incs:
                try:
                    inc_path_str = str(getattr(inc, "path", "") or "")
                    is_sys = bool(getattr(inc, "isSystem", False))
                    buf = getattr(inc, "buffer", None)
                    resolved = real_file_buffer_path(sm, buf.id) if buf is not None else ""
                    syn = getattr(inc, "syntax", None)
                    sr = getattr(syn, "sourceRange", None) if syn is not None else None
                    inc_from = real_file_buffer_path(sm, sr.start.buffer) if sr is not None else ""
                except Exception:
                    continue
                if not inc_path_str or not resolved:
                    continue
                res_abs = os.path.abspath(resolved)
                if res_abs == skip_abs:
                    continue
                if not os.path.isfile(res_abs):
                    raise FileNotFoundError(f"Included file missing during run: {res_abs}")
                from_abs = os.path.abspath(inc_from) if (inc_from and os.path.isfile(inc_from)) else ""
                rec = (inc_path_str, from_abs, res_abs, is_sys)
                if rec not in seen_inc:
                    seen_inc.add(rec)
                    include_resolutions.append(list(rec))
                if res_abs not in primary_files:
                    include_files.add(res_abs)
                if from_abs:
                    reverse_includes.setdefault(res_abs, set()).add(from_abs)

    file_snapshots = [cache_contract.snapshot_file(p) for p in sorted(primary_files)]
    include_snapshots = [cache_contract.snapshot_file(p) for p in sorted(include_files)]
    include_resolutions.sort()
    rev_inc_json = {k: sorted(v) for k, v in sorted(reverse_includes.items())}
    return file_snapshots, include_snapshots, include_resolutions, rev_inc_json


def try_tier1_warm_hit(cache_path, expected_pk, incdirs, logger):
    """Attempt Tier-1 zero-modification fast readout (no pyslang parse/elab/walk)."""
    try:
        with cache_store.CacheReader(cache_path) as reader:
            prov = reader.read_json_frame("provenance")
            if not isinstance(prov, dict) or prov.get("complete") is not True:
                return None
            if not cache_contract.provenance_matches(prov.get("provenance_key"), expected_pk):
                return None
            written_ns = prov.get("cache_written_ns")
            if not isinstance(written_ns, int) or isinstance(written_ns, bool):
                return None
            f_snaps = prov.get("file_snapshots")
            i_snaps = prov.get("include_snapshots")
            inc_res = prov.get("include_resolutions")
            if not isinstance(f_snaps, list) or not isinstance(i_snaps, list) or not isinstance(inc_res, list):
                return None
            for snap in f_snaps:
                if not cache_contract.verify_file_snapshot(snap, written_ns):
                    return None
            for snap in i_snaps:
                if not cache_contract.verify_file_snapshot(snap, written_ns):
                    return None
            if not cache_contract.verify_include_resolutions(inc_res, incdirs):
                return None
            results = reader.read_json_frame("results")
            if not isinstance(results, dict):
                return None
            top_name = results.get("top_name")
            td = results.get("temp_delays")
            if not isinstance(top_name, str) or not isinstance(td, dict):
                return None
            for rk, rv in td.items():
                if (
                    not isinstance(rk, str)
                    or not isinstance(rv, list)
                    or len(rv) != 2
                    or not isinstance(rv[0], (int, float))
                    or isinstance(rv[0], bool)
                    or not math.isfinite(rv[0])
                    or not isinstance(rv[1], list)
                    or not all(isinstance(st, dict) for st in rv[1])
                ):
                    return None
            return results
    except cache_store.CacheCorruptError as exc:
        if logger is not None:
            logger.warning("[CACHE] corrupt cache container (%s) -- falling back to cold run", exc)
        return None


@dataclass(slots=True)
class IncrementalPlan:
    reader: object
    old_td: dict
    old_root_dyn_edges: dict
    old_memo_dyn_edges: dict
    dirty_roots: set
    impacted_nodes: set
    allow_lazy_memo: bool


def _is_valid_dyn_pair(pair):
    return (
        isinstance(pair, list)
        and len(pair) == 2
        and all(isinstance(lst, list) and all(isinstance(x, str) for x in lst) for lst in pair)
    )


def plan_tier3_incremental(
    cache_path,
    expected_pk,
    global_ctx_digest,
    new_sig_digests,
    new_array_bases,
    new_struct_children,
    new_dpin_bases,
    new_csr,
    roots,
    has_capped_loops,
    w31_book_armed,
    logger,
):
    """Build a fail-closed Tier-3 incremental recomputation plan using old U new CSR closure."""
    if has_capped_loops:
        return None
    reader = None
    try:
        reader = cache_store.CacheReader(cache_path)
        prov = reader.read_json_frame("provenance")
        if not isinstance(prov, dict) or prov.get("complete") is not True:
            reader.close()
            return None
        if not cache_contract.provenance_matches(
            prov.get("provenance_key"),
            expected_pk,
            check_ordered_inputs=False,
        ):
            reader.close()
            return None
        old_gctx = reader.read_json_frame("global_ctx")
        if not isinstance(old_gctx, dict):
            reader.close()
            return None
        if old_gctx.get("global_ctx_sha256") != global_ctx_digest:
            if logger is not None:
                logger.info("[CACHE] Tier-3 fallback to cold (interface/type/param context changed)")
            reader.close()
            return None
        old_sig_digests = old_gctx.get("signal_digests")
        old_array_bases = old_gctx.get("array_bases")
        old_struct_children = old_gctx.get("struct_children")
        old_dpin_bases = old_gctx.get("dpin_array_bases")
        old_root_dyn = old_gctx.get("root_dyn_edges") or {}
        old_memo_dyn = old_gctx.get("memo_dyn_edges") or {}
        if not (
            isinstance(old_sig_digests, dict)
            and isinstance(old_array_bases, dict)
            and isinstance(old_struct_children, dict)
            and isinstance(old_dpin_bases, list)
            and isinstance(old_root_dyn, dict)
            and isinstance(old_memo_dyn, dict)
            and all(isinstance(mk, str) and _is_valid_dyn_pair(mv) for mk, mv in old_memo_dyn.items())
        ):
            reader.close()
            return None
        added = set(new_sig_digests) - set(old_sig_digests)
        deleted = set(old_sig_digests) - set(new_sig_digests)
        modified = {
            k for k in new_sig_digests
            if k in old_sig_digests and new_sig_digests[k] != old_sig_digests[k]
        }
        changed = added | deleted | modified
        changed_seeds = set()
        for k in changed:
            changed_seeds.add(k)
            if k.endswith("_dpin") and len(k) > 5:
                changed_seeds.add(k[:-5])
            else:
                changed_seeds.add(k + "_dpin")
            br = k.find("[")
            if br >= 0:
                base = k[:br]
                changed_seeds.add(base)
                changed_seeds.add("\x01arr:" + k[:br + 1])
            changed_seeds.add("\x01arr:" + k + "[")
            anc = k
            while "." in anc:
                anc = anc.rsplit(".", 1)[0]
                if "." not in anc:
                    break
                if (
                    anc in new_sig_digests
                    or anc in old_sig_digests
                    or anc in new_struct_children
                    or anc in old_struct_children
                ):
                    changed_seeds.add(anc)
                    changed_seeds.add("\x01st:" + anc)
            changed_seeds.add("\x01miss:" + k)
            if k in added or k in deleted:
                lf = _leaf_of(k)
                if lf:
                    changed_seeds.add("\x01miss_leaf:" + lf)

        for pfx in set(old_array_bases) | set(new_array_bases):
            old_m = old_array_bases.get(pfx)
            new_m = new_array_bases.get(pfx)
            if old_m != new_m:
                changed_seeds.add("\x01arr:" + pfx)
                changed_seeds.add(pfx[:-1])
                if old_m:
                    changed_seeds.update(old_m)
                if new_m:
                    changed_seeds.update(new_m)

        for xb in set(old_struct_children) | set(new_struct_children):
            old_m = old_struct_children.get(xb)
            new_m = new_struct_children.get(xb)
            if old_m != new_m:
                changed_seeds.add("\x01st:" + xb)
                changed_seeds.add(xb)
                if old_m:
                    changed_seeds.update(old_m)
                if new_m:
                    changed_seeds.update(new_m)

        old_dpin_set = set(old_dpin_bases)
        new_dpin_set = set(new_dpin_bases)
        if old_dpin_set != new_dpin_set:
            for base in old_dpin_set ^ new_dpin_set:
                changed_seeds.add(base)
                changed_seeds.add("\x01arr:" + base + "[")

        old_csr = reader.read_csr_graph()
        impacted = old_csr.reverse_closure(changed_seeds) | new_csr.reverse_closure(changed_seeds)

        old_results = reader.read_json_frame("results")
        if not isinstance(old_results, dict) or not isinstance(old_results.get("temp_delays"), dict):
            reader.close()
            return None
        old_td = old_results["temp_delays"]
        cross_raw = old_results.get("cross_root_tainted")
        if cross_raw is None:
            cross_tainted = set()
        elif isinstance(cross_raw, list) and all(isinstance(x, str) for x in cross_raw):
            cross_tainted = set(cross_raw)
        else:
            reader.close()
            return None

        if cross_tainted:
            reader.close()
            if logger is not None:
                logger.info(
                    "[CACHE] Tier-3 bypassed: %d depth-guard/memo-order-tainted root(s) in cache",
                    len(cross_tainted),
                )
            return None

        dirty_roots = set()
        for r in roots:
            if r in impacted or r not in old_td:
                dirty_roots.add(r)
                continue
            val = old_td.get(r)
            if (
                not isinstance(val, list)
                or len(val) != 2
                or not isinstance(val[0], (int, float))
                or isinstance(val[0], bool)
                or not math.isfinite(val[0])
                or not isinstance(val[1], list)
                or not all(isinstance(st, dict) for st in val[1])
            ):
                dirty_roots.add(r)
                continue
            for st in val[1]:
                sig_txt = st.get("signal", "")
                if isinstance(sig_txt, str) and sig_txt in impacted:
                    dirty_roots.add(r)
                    break

        if len(dirty_roots) >= len(roots):
            reader.close()
            return None

        return IncrementalPlan(
            reader=reader,
            old_td=old_td,
            old_root_dyn_edges=old_root_dyn,
            old_memo_dyn_edges=old_memo_dyn,
            dirty_roots=dirty_roots,
            impacted_nodes=impacted,
            allow_lazy_memo=not bool(w31_book_armed),
        )
    except cache_store.CacheCorruptError as exc:
        if reader is not None:
            reader.close()
        if logger is not None:
            logger.warning("[CACHE] corrupt cache container during Tier-3 (%s) -- falling back to cold run", exc)
        return None


class _TrackingSignalMap(dict):
    """Dict wrapper recording per-root and per-memo dynamic signal hits and misses."""

    __slots__ = ("_hits", "_misses", "_stack", "_memo_deps")

    def __init__(self, base):
        super().__init__(base)
        self._hits = set()
        self._misses = set()
        self._stack = []
        self._memo_deps = {}

    def reset_tracking(self):
        self._hits = set()
        self._misses = set()
        self._stack = []
        self._memo_deps.clear()

    def begin_root(self):
        self._hits = set()
        self._misses = set()
        self._stack = []

    def end_root(self):
        return (self._hits, self._misses)

    def push_frame(self):
        self._stack.append([set(), set()])

    def pop_frame(self):
        if not self._stack:
            return None
        fr = self._stack.pop()
        if self._stack:
            self._stack[-1][0] |= fr[0]
            self._stack[-1][1] |= fr[1]
        return fr

    def _rec_hit(self, key):
        self._hits.add(key)
        if self._stack:
            self._stack[-1][0].add(key)

    def _rec_miss(self, key):
        self._misses.add(key)
        if self._stack:
            self._stack[-1][1].add(key)

    def record_memo_store(self, memo_dict, key, dyn_frame=None):
        if not isinstance(key, str):
            return
        fr = dyn_frame if dyn_frame is not None else (self._stack[-1] if self._stack else None)
        if fr is None:
            return
        mk = (id(memo_dict), key)
        cur = self._memo_deps.get(mk)
        if cur is None:
            self._memo_deps[mk] = [set(fr[0]), set(fr[1])]
        else:
            cur[0] |= fr[0]
            cur[1] |= fr[1]

    def seed_memo_deps(self, memo_dict, key, hits, misses):
        if not isinstance(key, str):
            return
        mk = (id(memo_dict), key)
        cur = self._memo_deps.get(mk)
        if cur is None:
            self._memo_deps[mk] = [set(hits), set(misses)]
        else:
            cur[0].update(hits)
            cur[1].update(misses)

    def record_memo_hit(self, memo_dict, key):
        if not isinstance(key, str):
            return
        dep = self._memo_deps.get((id(memo_dict), key))
        if not dep:
            return
        h, m = dep
        if h:
            self._hits |= h
            if self._stack:
                self._stack[-1][0] |= h
        if m:
            self._misses |= m
            if self._stack:
                self._stack[-1][1] |= m

    def export_memo_dyn_edges(self, memo_dict, keys):
        mid = id(memo_dict)
        out = {}
        for k in keys:
            dep = self._memo_deps.get((mid, k))
            if dep is not None:
                out[k] = [sorted(dep[0]), sorted(dep[1])]
        return out

    def __getitem__(self, key):
        if dict.__contains__(self, key):
            self._rec_hit(key)
            return dict.__getitem__(self, key)
        self._rec_miss(key)
        return dict.__getitem__(self, key)

    def __contains__(self, key):
        if dict.__contains__(self, key):
            self._rec_hit(key)
            return True
        self._rec_miss(key)
        return False

    def get(self, key, default=None):
        if dict.__contains__(self, key):
            self._rec_hit(key)
            return dict.__getitem__(self, key)
        self._rec_miss(key)
        return default


def is_dirty_memo_key(key, dirty_keys):
    """Return True if key or its array-base/struct-ancestor tokens intersect dirty_keys."""
    if key in dirty_keys:
        return True
    br = key.find("[")
    if br >= 0:
        base = key[:br]
        if base in dirty_keys or ("\x01arr:" + key[:br + 1]) in dirty_keys:
            return True
    anc = key
    while "." in anc:
        anc = anc.rsplit(".", 1)[0]
        if "." not in anc:
            break
        if anc in dirty_keys or ("\x01st:" + anc) in dirty_keys:
            return True
    return False


def _dyn_pair_is_dirty(dep_pair, dirty_keys):
    """Return True if any dynamic hit or miss recorded in dep_pair intersects dirty_keys."""
    hits, misses = dep_pair
    for h in hits:
        if h in dirty_keys:
            return True
    for m in misses:
        if ("\x01miss:" + m) in dirty_keys:
            return True
        lf = _leaf_of(m)
        if lf and ("\x01miss_leaf:" + lf) in dirty_keys:
            return True
    return False


def _validate_memo_entries(raw_entries, key="<memo>"):
    """Validate serialized memo payload strictly; raise CacheCorruptError on malformed data."""
    if not isinstance(raw_entries, list):
        raise cache_store.CacheCorruptError(f"Lazy memo entry for {key!r} is not a list")
    for ent in raw_entries:
        if not isinstance(ent, list) or len(ent) != 6:
            raise cache_store.CacheCorruptError(f"Malformed lazy memo tuple for {key!r}")
        d, stages, e_list, n_list, t_list, sp = ent
        if (
            not isinstance(d, (int, float))
            or isinstance(d, bool)
            or not math.isfinite(d)
        ):
            raise cache_store.CacheCorruptError(f"Invalid delay value in lazy memo for {key!r}")
        if not isinstance(stages, list):
            raise cache_store.CacheCorruptError(f"Invalid stages list in lazy memo for {key!r}")
        for st in stages:
            if not isinstance(st, dict) or not all(isinstance(sk, str) for sk in st.keys()):
                raise cache_store.CacheCorruptError(f"Invalid stage dict in lazy memo for {key!r}")
            if "delay" in st:
                sd = st["delay"]
                if not isinstance(sd, (int, float)) or isinstance(sd, bool) or not math.isfinite(sd):
                    raise cache_store.CacheCorruptError(f"Invalid stage delay in lazy memo for {key!r}")
            if "signal" in st and not isinstance(st["signal"], str):
                raise cache_store.CacheCorruptError(f"Invalid stage signal in lazy memo for {key!r}")
        for lst in (e_list, n_list, t_list):
            if not isinstance(lst, list) or not all(isinstance(x, str) for x in lst):
                raise cache_store.CacheCorruptError(f"Invalid dep/taint list in lazy memo for {key!r}")
        if not isinstance(sp, int) or isinstance(sp, bool) or sp < 0:
            raise cache_store.CacheCorruptError(f"Invalid span in lazy memo for {key!r}")


def memo_entries_are_clean(raw_entries, dirty_keys):
    """Return False if any cached memo entry is malformed or references a dirty stage signal."""
    try:
        _validate_memo_entries(raw_entries)
    except cache_store.CacheCorruptError:
        return False
    for ent in raw_entries:
        stages = ent[1]
        for st in stages:
            st_sig = st.get("signal", "")
            if isinstance(st_sig, str) and st_sig in dirty_keys:
                return False
    return True


class LazyMemoOverlay(dict):
    """Dict overlay that lazily seeks clean memo entries from a CacheReader on miss."""

    __slots__ = (
        "_reader",
        "_dirty_keys",
        "_old_memo_dyn_edges",
        "_dyn_tracker",
        "_loaded",
        "lazy_hits",
        "lazy_corrupt",
    )

    def __init__(self, reader, dirty_keys, old_memo_dyn_edges=None, dyn_tracker=None):
        super().__init__()
        self._reader = reader
        self._dirty_keys = dirty_keys
        self._old_memo_dyn_edges = old_memo_dyn_edges
        self._dyn_tracker = dyn_tracker
        self._loaded = set()
        self.lazy_hits = 0
        self.lazy_corrupt = False

    def _is_dirty_key(self, key):
        return is_dirty_memo_key(key, self._dirty_keys)

    def get(self, key, default=None):
        val = dict.get(self, key, _MISSING)
        if val is not _MISSING:
            return val
        if (
            isinstance(key, str)
            and not key.startswith("@")
            and key not in self._loaded
            and not self._is_dirty_key(key)
        ):
            try:
                if not self._reader.has_memo_key(key):
                    return default
                self._loaded.add(key)
                raw_entries = self._reader.read_memo_key(key)
                _validate_memo_entries(raw_entries, key=key)
            except cache_store.CacheCorruptError:
                self.lazy_corrupt = True
                raise
            if not memo_entries_are_clean(raw_entries, self._dirty_keys):
                return default
            dep = (
                self._old_memo_dyn_edges.get(key)
                if self._old_memo_dyn_edges is not None
                else None
            )
            if dep is not None:
                if not _is_valid_dyn_pair(dep):
                    self.lazy_corrupt = True
                    raise cache_store.CacheCorruptError(f"Malformed memo_dyn_edges for {key!r}")
                if _dyn_pair_is_dirty(dep, self._dirty_keys):
                    return default
                if self._dyn_tracker is not None:
                    self._dyn_tracker.seed_memo_deps(self, key, dep[0], dep[1])
            elif self._dyn_tracker is not None:
                # Fail closed: never serve an untracked lazy memo hit while writing a cache.
                return default
            entries = []
            for ent in raw_entries:
                d, stages, e_list, n_list, t_list, sp = ent
                entries.append((
                    float(d),
                    stages,
                    frozenset(e_list),
                    frozenset(n_list),
                    frozenset(t_list),
                    sp,
                ))
            dict.__setitem__(self, key, entries)
            self.lazy_hits += 1
            return entries
        return default


def serialize_clean_memo(memo_dict, materialize_fn, max_keys=20000):
    """Serialize clean string-keyed memo entries to JSON-round-trippable lists."""
    out = {}
    for k in sorted(memo_dict.keys()):
        if len(out) >= max_keys:
            break
        if not isinstance(k, str) or k.startswith("@"):
            continue
        entries = memo_dict.get(k)
        if not entries or not isinstance(entries, list):
            continue
        packed = []
        ok = True
        for ent in entries:
            if not isinstance(ent, tuple) or len(ent) != 6:
                ok = False
                break
            d, stages, e_set, n_set, taint, span = ent
            try:
                materialize_fn(stages)
                item = [
                    float(d),
                    stages,
                    sorted(e_set),
                    sorted(n_set),
                    sorted(taint),
                    int(span),
                ]
            except Exception:
                ok = False
                break
            packed.append(item)
        if not ok or not packed:
            continue
        try:
            enc = json.dumps(packed, allow_nan=False, separators=(",", ":"))
            if json.loads(enc) == packed:
                out[k] = packed
        except (TypeError, ValueError):
            continue
    return out


__all__ = [
    "digest_ast_node",
    "compute_signal_digests",
    "extract_rhs_deps",
    "build_reverse_csr",
    "compute_global_ctx_digest",
    "real_file_buffer_path",
    "collect_loaded_files",
    "try_tier1_warm_hit",
    "IncrementalPlan",
    "plan_tier3_incremental",
    "_TrackingSignalMap",
    "is_dirty_memo_key",
    "memo_entries_are_clean",
    "LazyMemoOverlay",
    "serialize_clean_memo",
]
