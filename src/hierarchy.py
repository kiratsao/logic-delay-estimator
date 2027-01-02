import os
import re
import json
import logging
import itertools
import atexit
import functools
import fo4_state
import synth_ir

_CURLY_BRACKET_SPACE_RE = re.compile(r'[{}\[\]\s]')
_BRACKET_RE = re.compile(r'\[[^\[\]]*\]')
# W23-C: a RANGE group ([hi:lo]-shaped, ':' present) closing the WHOLE
# absolute_path string -- i.e. attached to the LEAF/last segment, not a
# mid-path instance-array index (which is always followed by more path).
# Captured BEFORE the generic bracket-stripping loop below discards the
# text, so a failed slice can retry against the instance parameter overlay.
_TRAIL_RANGE_RE = re.compile(r'\[([^\[\]]*:[^\[\]]*)\]$')
from utils import (_psig_warn_once, extract_signals, get_safe,
                   prefix_identifiers, strip_top_level_brackets)
from const_eval import (
    _eval_const_int,
    eval_safe_unsigned_leaf_int,
    is_safe_zero_leaf,
    is_unsized_fill_one,
)
from knobs import env_flag01 as _env_flag01, env_raw
from ast_extract import (_collect_folded_select_signals,
                         _collect_select_ident_signals, _fold_const_selects,
                         _psig_of_body_memo, _reachable_visit_key,
                         _resolve_module_const_map, _resolve_module_for_bodies,
                         _resolve_module_signals, _strip_shadow,
                         register_assignment, _int_params_of_body, _r3_eval)

__all__ = ['build_hybrid_hierarchy', 'get_elab_child', '_find_elab_inst_deep', '_find_elab_inst_in_array', '_is_parameter_name', '_find_elab_symbol_deep', 'get_bit_width_from_elaborator', '_find_in_elab_recursive', '_param_leaf_lookup_table', '_build_global_param_leaves', '_lazy_splice_for', '_inst_params', '_inst_all_params', 'RecursiveInstantiationError']


class RecursiveInstantiationError(RuntimeError):
    """M3 guard (fail-loud): raised -- never a silent depth-cap, which would
    drop the recursive subtree and under-count -- when module composition
    re-enters a module TYPE already on the current ancestor chain. Covers
    direct self-instantiation, mutual (a<->b) cycles, and parameter-bounded
    recursion: the AST inst_map is parameter-agnostic (it lists both arms of a
    terminating generate-if), so composition of a recursive type can never
    terminate. Parameter-aware recursion support is deliberately DEFERRED."""


def _first_inst_in_array(arr, _depth=0):
    """Recursively flatten 1-D or N-D InstanceArray to find a resolved instance."""
    if arr is None or _depth > 16:
        return None
    try:
        elems = list(arr)
    except TypeError:
        return None
    for e in elems:
        if getattr(e, 'body', None) is not None:
            return e
        if "InstanceArray" in str(getattr(e, "kind", "")):
            sub = _first_inst_in_array(e, _depth + 1)
            if sub is not None:
                return sub
    return None


def _collect_child_bodies_by_name(parent_bodies):
    """Collect deduplicated elaborated child bodies per child instance name across parent bodies."""
    by_name = {}
    dedup_seen = {}

    def _add(cname, body):
        if not cname or body is None:
            return
        lst = by_name.get(cname)
        if lst is None:
            by_name[cname] = [body]
            return
        defn = getattr(body, 'definition', None)
        dname = getattr(defn, 'name', '') if defn is not None else ''
        seen = dedup_seen.get(cname)
        if seen is None:
            seen = set()
            for prev in lst:
                pdef = getattr(prev, 'definition', None)
                pdname = getattr(pdef, 'name', '') if pdef is not None else ''
                pk = _reachable_visit_key(prev, pdname)
                seen.add((pdname, pk if pk is not None else id(prev)))
            dedup_seen[cname] = seen
        key = _reachable_visit_key(body, dname)
        sig = (dname, key if key is not None else id(body))
        if sig not in seen:
            seen.add(sig)
            lst.append(body)

    def _scan(scope, _depth=0):
        if scope is None or _depth > 16:
            return
        try:
            members = list(scope)
        except TypeError:
            return
        for m in members:
            cell = _DEEPFIND_BRANCH.get(type(m))
            if cell is None:
                cell = _deepfind_classify(m)
            branch = cell[0]
            if branch == _DF_INSTANCE_ARRAY:
                e = _first_inst_in_array(m)
                if e is not None:
                    _add(getattr(m, 'name', ''), getattr(e, 'body', None))
            elif branch == _DF_GENERATE_BLOCK_ARRAY:
                if getattr(m, 'isUninstantiated', False):
                    continue
                try:
                    slots = list(m)
                except TypeError:
                    continue
                for s in slots:
                    scell = _DEEPFIND_BRANCH.get(type(s))
                    if scell is None:
                        scell = _deepfind_classify(s)
                    if scell[0] == _DF_GENERATE_BLOCK and not getattr(s, 'isUninstantiated', False):
                        _scan(s, _depth + 1)
            elif branch == _DF_GENERATE_BLOCK:
                if getattr(m, 'isUninstantiated', False):
                    continue
                _scan(m, _depth + 1)
            elif branch == _DF_INSTANCE:
                mbody = getattr(m, 'body', None)
                if mbody is not None:
                    _add(getattr(m, 'name', ''), mbody)

    for pbody in parent_bodies:
        _scan(pbody)
    return by_name


def _bodies_same_sel_arms(bodies):
    """True iff all elaborated bodies share identical selected/unselected generate-scope trees."""
    if not bodies or len(bodies) <= 1:
        return True

    def _fp(scope, _depth=0):
        if _depth > 16:
            return None
        out = []
        try:
            members = list(scope)
        except TypeError:
            return None
        for m in members:
            cell = _DEEPFIND_BRANCH.get(type(m))
            if cell is None:
                cell = _deepfind_classify(m)
            branch = cell[0]
            if branch != _DF_GENERATE_BLOCK and branch != _DF_GENERATE_BLOCK_ARRAY:
                continue
            nm = getattr(m, "name", "") or "?"
            if getattr(m, "isUninstantiated", False):
                out.append((_depth, nm, "UNSEL"))
                continue
            sub = _fp(m, _depth + 1)
            if sub is None:
                return None
            out.append((_depth, nm, "SEL", sub))
        return tuple(out)

    try:
        ref = _fp(bodies[0])
        if ref is None:
            return False
        for b in bodies[1:]:
            if _fp(b) != ref:
                return False
        return True
    except Exception:
        return False


def _find_elab_insts_at_gen_path(scope, gen_path, child_name, child_type=None, _out=None, _cur_segs=(), _segs_out=None):
    """Collect all elaborated Instances matching (gen_path, child_name, child_type) across all loop slots."""
    if _out is None:
        _out = []
    if scope is None:
        return _out
    if not gen_path:
        try:
            members = list(scope)
        except TypeError:
            return _out
        for m in members:
            cell = _DEEPFIND_BRANCH.get(type(m))
            if cell is None:
                cell = _deepfind_classify(m)
            branch = cell[0]
            if branch == _DF_INSTANCE:
                if getattr(m, "name", "") != child_name:
                    continue
                mbody = getattr(m, "body", None)
                if mbody is None:
                    continue
                if child_type:
                    mdn = getattr(getattr(mbody, "definition", None), "name", "")
                    if mdn and mdn != child_type:
                        continue
                _out.append(m)
                if _segs_out is not None and not _segs_out:
                    _segs_out.extend(_cur_segs)
            elif branch == _DF_INSTANCE_ARRAY:
                if getattr(m, "name", "") != child_name:
                    continue
                elem = _first_inst_in_array(m)
                if elem is None:
                    continue
                ebody = getattr(elem, "body", None)
                if ebody is None:
                    continue
                if child_type:
                    edn = getattr(getattr(ebody, "definition", None), "name", "")
                    if edn and edn != child_type:
                        continue
                _out.append(elem)
                if _segs_out is not None and not _segs_out:
                    _segs_out.extend(_cur_segs)
        return _out
    kind_tag, lbl, ord_val, arm_idx = gen_path[0]
    rest = gen_path[1:]
    try:
        members = list(scope)
    except TypeError:
        return _out

    def _descend_block(blk_sym):
        if getattr(blk_sym, "isUninstantiated", False):
            return
        m_name = getattr(blk_sym, "name", "") or lbl or f"genblk{ord_val}"
        _find_elab_insts_at_gen_path(
            blk_sym, rest, child_name, child_type, _out, _cur_segs + (m_name,), _segs_out,
        )

    def _descend_arr(arr_sym):
        if getattr(arr_sym, "isUninstantiated", False):
            return
        m_name = getattr(arr_sym, "name", "") or lbl or f"genblk{ord_val}"
        try:
            slots = list(arr_sym)
        except TypeError:
            return
        for s in slots:
            scell = _DEEPFIND_BRANCH.get(type(s))
            if scell is None:
                scell = _deepfind_classify(s)
            if scell[0] == _DF_GENERATE_BLOCK and not getattr(s, "isUninstantiated", False):
                _find_elab_insts_at_gen_path(
                    s, rest, child_name, child_type, _out, _cur_segs + (m_name,), _segs_out,
                )

    _want_branch = _DF_GENERATE_BLOCK_ARRAY if kind_tag == "arr" else _DF_GENERATE_BLOCK
    ci_matches = []
    for m in members:
        cell = _DEEPFIND_BRANCH.get(type(m))
        if cell is None:
            cell = _deepfind_classify(m)
        if cell[0] == _want_branch and getattr(m, "constructIndex", None) == ord_val:
            ci_matches.append(m)

    if ci_matches:
        if kind_tag == "arr":
            m = ci_matches[0]
            if not lbl or getattr(m, "name", "") == lbl:
                _descend_arr(m)
        else:
            if arm_idx < len(ci_matches):
                m = ci_matches[arm_idx]
                if not lbl or getattr(m, "name", "") == lbl:
                    _descend_block(m)
    elif lbl:
        for m in members:
            cell = _DEEPFIND_BRANCH.get(type(m))
            if cell is None:
                cell = _deepfind_classify(m)
            if cell[0] != _want_branch or getattr(m, "isUninstantiated", False):
                continue
            if getattr(m, "name", "") != lbl:
                continue
            if kind_tag == "arr":
                _descend_arr(m)
            else:
                _descend_block(m)
    return _out


def _body_visit_sig(body):
    """Canonical (definition_name, visit_key_or_id) deduplication signature."""
    defn = getattr(body, "definition", None)
    dname = getattr(defn, "name", "") if defn is not None else ""
    key = _reachable_visit_key(body, dname)
    return (dname, key if key is not None else id(body))


def _merge_sitefold_alt_bodies(path, new_bodies, primary_body=None):
    """Merge unique alternate elaborated bodies into _SITEFOLD_ALT_BODIES[path]."""
    if not path or not new_bodies:
        return False
    existing = fo4_state._SITEFOLD_ALT_BODIES.get(path)
    alts = list(existing) if existing else []
    seen_sigs = {_body_visit_sig(b) for b in alts if b is not None}
    if primary_body is not None:
        seen_sigs.add(_body_visit_sig(primary_body))
    added = False
    for b in new_bodies:
        if b is None:
            continue
        bsig = _body_visit_sig(b)
        if bsig in seen_sigs:
            continue
        seen_sigs.add(bsig)
        alts.append(b)
        added = True
    if added:
        fo4_state._SITEFOLD_ALT_BODIES[path] = alts
        fo4_state._W1_GENERATION[0] += 1
    return added


def _find_all_elab_insts_deep(scope, child_name, _depth=0, _out=None, _owner_path=None):
    """Collect all live elaborated instances named `child_name` under `scope`."""
    if _out is None:
        _out = []
    if scope is None:
        return _out
    if _depth > 16:
        fo4_state._DIAG_DEEPFIND_DEPTHCAP[0] += 1
        if len(fo4_state._DIAG_DEEPFIND_DEPTHCAP_SAMPLES) < 8:
            fo4_state._DIAG_DEEPFIND_DEPTHCAP_SAMPLES.append(
                (_owner_path, child_name))
        _psig_warn_once(
            ("deepfind-depthcap", _owner_path, child_name),
            f"_find_all_elab_insts_deep depth cap (>16) reached searching for "
            f"{child_name!r} under "
            f"{_owner_path if _owner_path else '<no owner path>'}")
        return _out
    try:
        members = list(scope)
    except TypeError:
        return _out
    for m in members:
        cell = _DEEPFIND_BRANCH.get(type(m))
        if cell is None:
            cell = _deepfind_classify(m)
        branch = cell[0]
        if branch == _DF_GENERATE_BLOCK_ARRAY:
            if getattr(m, "isUninstantiated", False):
                continue
            try:
                for s in m:
                    scell = _DEEPFIND_BRANCH.get(type(s))
                    if scell is None:
                        scell = _deepfind_classify(s)
                    if scell[0] == _DF_GENERATE_BLOCK and not getattr(s, "isUninstantiated", False):
                        _find_all_elab_insts_deep(s, child_name, _depth + 1, _out, _owner_path=_owner_path)
            except TypeError:
                continue
        elif branch == _DF_GENERATE_BLOCK:
            if getattr(m, "isUninstantiated", False):
                continue
            _find_all_elab_insts_deep(m, child_name, _depth + 1, _out, _owner_path=_owner_path)
        elif branch == _DF_INSTANCE:
            if getattr(m, "name", "") == child_name and getattr(m, "body", None) is not None:
                _out.append(m)
        elif branch == _DF_INSTANCE_ARRAY:
            if getattr(m, "name", "") == child_name:
                elem = _first_inst_in_array(m)
                if elem is not None and getattr(elem, "body", None) is not None:
                    _out.append(elem)
    return _out


def _recover_all_elab_bodies(inst_path, elaborator_inst_map, ast_mod_type=""):
    """Recover all live elaborated bodies matching `inst_path`, ranked worst-first."""
    ip = inst_path.split(".")
    for a in range(len(ip) - 1, 0, -1):
        anc = ".".join(ip[:a])
        anc_bodies = []
        seen_anc = set()

        def _add_anc(b):
            if b is None:
                return
            sig = _body_visit_sig(b)
            if sig not in seen_anc:
                seen_anc.add(sig)
                anc_bodies.append(b)

        _add_anc(elaborator_inst_map.get(anc))
        _add_anc(fo4_state._PSIG_WIDTH_BODIES.get(anc))
        for _ab in fo4_state._SITEFOLD_ALT_BODIES.get(anc, ()):
            _add_anc(_ab)
        for (_pk_p, _pk_t), _pbs in fo4_state._PATH_PSIG_BODIES.items():
            if _pk_p == anc:
                for _pb in _pbs:
                    _add_anc(_pb)
        if not anc_bodies:
            continue
        cur_bodies = anc_bodies
        final_insts = []
        ok = True
        for s_idx in range(a, len(ip)):
            seg = ip[s_idx]
            next_insts = []
            _seg_owner = ".".join(ip[:s_idx + 1])
            for cb in cur_bodies:
                _find_all_elab_insts_deep(cb, seg, _out=next_insts, _owner_path=_seg_owner)
            if not next_insts:
                ok = False
                break
            if s_idx == len(ip) - 1:
                if ast_mod_type:
                    next_insts = [
                        inst for inst in next_insts
                        if (
                            not getattr(getattr(getattr(inst, "body", None), "definition", None), "name", "")
                            or getattr(getattr(getattr(inst, "body", None), "definition", None), "name", "") == ast_mod_type
                        )
                    ]
                    if not next_insts:
                        ok = False
                        break
                final_insts = next_insts
            else:
                next_bodies = []
                seen_nb = set()
                for inst in next_insts:
                    ib = getattr(inst, "body", None)
                    if ib is None:
                        continue
                    sig = _body_visit_sig(ib)
                    if sig not in seen_nb:
                        seen_nb.add(sig)
                        next_bodies.append(ib)
                if not next_bodies:
                    ok = False
                    break
                cur_bodies = next_bodies
        if ok and final_insts:
            return _rank_and_dedup_inst_bodies(final_insts)
    return []


def _rank_and_dedup_inst_bodies(insts):
    """Deduplicate elaborated instances by body key and rank group bodies worst/widest first."""
    dedup = []
    seen = set()
    for inst in insts:
        body = getattr(inst, "body", None)
        if body is None:
            continue
        sig = _body_visit_sig(body)
        if sig in seen:
            continue
        seen.add(sig)
        dedup.append((inst, body))
    if len(dedup) <= 1:
        return [b for _, b in dedup]
    try:
        psigs = [_psig_of_body_memo(b) for _, b in dedup]
    except Exception:
        return [b for _, b in dedup]
    _groups = {}
    for (_h, _b), _p in zip(dedup, psigs):
        _groups.setdefault(_p, (_h, _b))
    if len(_groups) <= 1:
        return [b for _, b in dedup]
    try:
        _fps = {_p: _sitefold_sel_fingerprint(_hb[0]) for _p, _hb in _groups.items()}
    except Exception:
        _fps = None
    if _fps is not None and len(set(_fps.values())) == 1:
        _ranked_items = sorted(
            _groups.items(), key=lambda kv: _psig_int_sum(kv[0]), reverse=True,
        )
        _ranked_bodies = [hb[1] for _, hb in _ranked_items]
        _ranked_insts = {id(hb[0]) for _, hb in _ranked_items}
    else:
        _scored = []
        for _p, (_h, _b) in _groups.items():
            try:
                _sc = _sitefold_arm_score(_h)
            except Exception:
                _sc = -1.0
            _scored.append((_sc, _psig_int_sum(_p), _p, _h, _b))
        _scored.sort(key=lambda t: (t[0], t[1]), reverse=True)
        _ranked_bodies = [t[4] for t in _scored]
        _ranked_insts = {id(t[3]) for t in _scored}
    ordered = list(_ranked_bodies)
    for _h, _b in dedup:
        if id(_h) not in _ranked_insts:
            ordered.append(_b)
    return ordered


def build_hybrid_hierarchy(current_path, ast_mod_type, module_map, port_map, inst_map, global_map, elab_inst_map, elaborator_body, visited, logger, prune_substrings=None, psig_body=None, _type_chain=frozenset()):
    """Compose one instance (`current_path` of AST type `ast_mod_type`) into
    the flat `global_map`: registers the module's assignments under prefixed
    keys (incl. the M4-P1 whole-struct alias), maps every child port
    connection as a PortCrossing (elab connections first, AST fallback
    second, counted tier-3 guess last), then recurses into children --
    eagerly for plain sites, DEFERRED via fo4_state._LAZY_SITES for
    generate-nested ones (globally-unselected sites are stub-parked).
    `elaborator_body` is the elaborated body when visible (None under
    generate nesting; `psig_body` is the width/psig-only recovery channel).
    `visited` de-dups instance paths; `_type_chain` (ancestor types) powers
    the M3 RecursiveInstantiationError guard. Mutates the maps; returns
    None."""
    if prune_substrings is None: prune_substrings = []
    # M3 guard: _type_chain = the ANCESTOR module types of this composition
    # branch (excluding self). Re-entering a type on the chain = recursion.
    if ast_mod_type in _type_chain:
        raise RecursiveInstantiationError(
            f"recursive instantiation detected at {current_path} "
            f"(module type '{ast_mod_type}' already on the composition path; "
            f"parameter-bounded recursion is not supported)")
    if len(_type_chain) > 400:
        raise RecursiveInstantiationError(
            f"composition depth exceeded 400 at {current_path} -- runaway "
            f"instantiation chain")
    if current_path in visited: return
    visited.add(current_path)

    # [DIAG] S3.3 counter 1: processed with no elaborator body (generate-nested /
    # lazy-deferred site) -> elab_inst_map hole, degraded param/DynSel resolution.
    if elaborator_body is None:
        fo4_state._DIAG_BODYNONE[0] += 1
        if len(fo4_state._DIAG_BODYNONE_PATHS) < 15:
            fo4_state._DIAG_BODYNONE_PATHS.append(current_path)

    # L1: single resolver chokepoint -- per-psig map for hit defs (bare
    # param-conditional if-generate), the per-def map for everything else.
    # `psig_body` is the PARALLEL psig-only channel: when the regular
    # elaborator_body is None (generate-nested / lazy-deferred site), the
    # deep-found body still provides the parameter signature -- and ONLY
    # that. Connection mapping and elab_inst_map below keep using the
    # regular elaborator_body exclusively.
    _eff_sig_body = elaborator_body if elaborator_body is not None else psig_body
    if _eff_sig_body is not None:
        _eff_dn = getattr(getattr(_eff_sig_body, "definition", None), "name", "")
        if _eff_dn and _eff_dn != ast_mod_type:
            _eff_sig_body = None
    _all_parent_bodies = fo4_state._PATH_PSIG_BODIES.get((current_path, ast_mod_type))
    if _all_parent_bodies is None:
        _all_parent_bodies = [_eff_sig_body] if _eff_sig_body is not None else []
    if len(_all_parent_bodies) > 1:
        _sig_map, (_mod_cm, _mod_pt) = _resolve_module_for_bodies(
            ast_mod_type, module_map, _eff_sig_body, _all_parent_bodies,
            same_sel_arms=_bodies_same_sel_arms(_all_parent_bodies),
        )
    else:
        _sig_map = _resolve_module_signals(ast_mod_type, module_map, _eff_sig_body)
        _mod_cm, _mod_pt = _resolve_module_const_map(ast_mod_type, _eff_sig_body)
    _psym = fo4_state._SIGMAP_PARAM_SYM.get(id(_sig_map)) if _sig_map is not None else None
    if _psym is not None:
        _ps_lhs, _ps_reads, _mod_stripped, _inst_stripped = _psym
        for _pk in _ps_lhs:
            fo4_state._PARAM_SYM_KEYS.add(f"{current_path}.{_pk}")
        for _rk in _ps_reads:
            fo4_state._PARAM_SYM_READS.add(f"{current_path}.{_rk}")
    else:
        _mod_stripped = frozenset()
        _inst_stripped = {}
    if _sig_map is not None:
        _freads = fo4_state._SIGMAP_FOLDED_READS.get(id(_sig_map))
        if _freads:
            for _fk in _freads:
                fo4_state._FOLDED_SELECT_READS.add(f"{current_path}.{_fk}")
        _owrites = fo4_state._SIGMAP_OPT_WRITES.get(id(_sig_map))
        if _owrites:
            for _ok in _owrites:
                fo4_state._OPTIONAL_WRITE_KEYS.add(f"{current_path}.{_ok}")
    _field_written = {}   # M4-P1: port base -> [field lhs...] written per-field
    if _sig_map is not None:
        _inst_prefix_memo = {}
        _inst_depth_memo = {}
        for lhs, rhs in _sig_map.items():
            prefixed_lhs = f"{current_path}.{lhs}"
            prefixed_rhs = prefix_identifiers(
                rhs, current_path,
                diag_ident=(ast_mod_type, current_path, lhs),
                # W21 verifier fix (2b): the whole-struct key of a
                # field-return expansion holds the SAME InlinedStructReturn
                # subtree already registered per-field -- counting it again
                # mints phantom reads/sites (p2top probe: a=6/4 vs true
                # 3/3). Fields carry the counts; the whole key never does.
                count_reads=(not (isinstance(rhs, synth_ir.AST_NODE_TYPES)
                                  and rhs.get("kind")
                                  == "InlinedStructReturn")),
                _shared_cloned=_inst_prefix_memo,
                _shared_depth_memo=_inst_depth_memo)
            # module_map already contains both bus and indexed names; don't re-strip.
            register_assignment(prefixed_lhs, prefixed_rhs, global_map, skip_base_strip=True)
            if "." in lhs:
                _field_written.setdefault(lhs.split(".", 1)[0], []).append(lhs)

    # M4-P1 fix (adjudicated 2026-07-06, kappa cycle): dual registration of
    # the WHOLE-STRUCT key. A struct PORT written per-field registers only
    # field keys (pout.d / pout.tag); a crossing hop that lands on the whole
    # name (u_prod.pout) then misses and truncates to Startpoint (m4p1_v2;
    # real-design P1 rows: uop_crack_info / deq_ent / tdat_uop_de1 /
    # ldst_rsp_pkt). When a declared port of this module has field keys
    # written but no whole key, register the whole key as a Concatenation
    # over IdentifierName references to the field keys -- the existing
    # concat handler bills worst(field cones) + 0.0 Wire, i.e. whole-struct
    # read = worst field cone (conservative-correct). Gated to instance
    # boundaries (current_path != ast_mod_type excludes the root walk, so
    # top-level per-field-written outputs like struct_field_return's
    # `result` keep their frozen report shape). Counted for the paste-back.
    if _field_written and current_path != ast_mod_type:
        _mod_ports = port_map.get(ast_mod_type, {})
        for _pbase, _flds in _field_written.items():
            if _pbase not in _mod_ports:
                continue
            _whole = f"{current_path}.{_pbase}"
            if _whole in global_map:
                continue
            global_map[_whole] = {
                "kind": "ConcatenationExpression",
                "expressions": [
                    {"kind": "IdentifierName",
                     "identifier": {"text": f"{current_path}.{_f}"}}
                    for _f in _flds
                ],
            }
            fo4_state._DIAG_STRUCT_ALIAS[0] += 1
            if len(fo4_state._DIAG_STRUCT_ALIAS_SAMPLES) < 8:
                fo4_state._DIAG_STRUCT_ALIAS_SAMPLES.append(_whole)

    if elaborator_body:
        elab_inst_map[current_path] = elaborator_body
        fo4_state._W1_GENERATION[0] += 1
    elif psig_body is not None:
        # beta2 width channel (see fo4_state._PSIG_WIDTH_BODIES): width probes under
        # deferred chains resolve against the deep-found body. elab_inst_map
        # itself stays body-less here -- connection mapping and
        # _is_parameter_name semantics are deliberately unchanged.
        fo4_state._PSIG_WIDTH_BODIES[current_path] = psig_body
        fo4_state._W1_GENERATION[0] += 1

    if ast_mod_type in inst_map:
        _inst_rows = inst_map[ast_mod_type]
        _name_counts = {}
        for _ri in _inst_rows:
            _rn = _ri['name']
            _name_counts[_rn] = _name_counts.get(_rn, 0) + 1
        _evid_parent = elaborator_body if elaborator_body is not None else psig_body
        _probe_bodies = _all_parent_bodies if _all_parent_bodies else ([_evid_parent] if _evid_parent is not None else [])
        if any(_cnt >= 2 for _cnt in _name_counts.values()) and not _probe_bodies:
            _rec_bodies = _recover_all_elab_bodies(current_path, elab_inst_map, ast_mod_type=ast_mod_type)
            if _rec_bodies:
                _probe_bodies = _rec_bodies
                if current_path not in elab_inst_map and current_path not in fo4_state._PSIG_WIDTH_BODIES:
                    fo4_state._PSIG_WIDTH_BODIES[current_path] = _rec_bodies[0]
                    fo4_state._W1_GENERATION[0] += 1
                if len(_rec_bodies) > 1:
                    _merge_sitefold_alt_bodies(current_path, _rec_bodies[1:], primary_body=_rec_bodies[0])
        _sibling_inst_names = set(_name_counts.keys())
        _coll_info = {}
        _global_used_paths = set()
        for _cname, _cnt in _name_counts.items():
            if _cnt < 2:
                continue
            _idxs = [_idx for _idx, _ri in enumerate(_inst_rows) if _ri['name'] == _cname]
            _found_by_idx = {}
            _elab_segs_by_idx = {}
            for _idx in _idxs:
                _ri = _inst_rows[_idx]
                _gp = _ri.get("gen_path") or ()
                _ctype = _ri["type"]
                _inst_hits = []
                _segs = []
                for _pb in _probe_bodies:
                    if _gp:
                        _inst_hits.extend(
                            _find_elab_insts_at_gen_path(
                                _pb, _gp, _cname, child_type=_ctype, _segs_out=_segs,
                            )
                        )
                    else:
                        _fi = get_elab_child(_pb, _cname)
                        if _fi is not None:
                            _fcell = _DEEPFIND_BRANCH.get(type(_fi))
                            if _fcell is None:
                                _fcell = _deepfind_classify(_fi)
                            if _fcell[0] == _DF_INSTANCE_ARRAY:
                                _fi = _first_inst_in_array(_fi)
                            if _fi is not None:
                                _fb = getattr(_fi, "body", None)
                                if _fb is not None:
                                    _fdn = getattr(getattr(_fb, "definition", None), "name", "")
                                    if not _fdn or _fdn == _ctype:
                                        _inst_hits.append(_fi)
                _found_by_idx[_idx] = _rank_and_dedup_inst_bodies(_inst_hits)
                if _segs:
                    _elab_segs_by_idx[_idx] = tuple(_segs)
            if _probe_bodies:
                _live_idxs = [_idx for _idx in _idxs if _found_by_idx[_idx]]
            else:
                _distinct_gps = {
                    tuple((_t[0], _t[1], _t[2]) for _t in (_inst_rows[_idx].get("gen_path") or ()))
                    for _idx in _idxs
                }
                _live_idxs = list(_idxs) if len(_distinct_gps) >= 2 else []
            if len(_live_idxs) >= 2:
                _sib_paths = {f"{current_path}.{_rn}" for _rn in _sibling_inst_names}
                _used_paths_all = _global_used_paths | _sib_paths
                _used_paths = _global_used_paths | (_sib_paths - {f"{current_path}.{_cname}"})

                def _cand_conflicts(_p):
                    if _p in _used_paths:
                        return True
                    _p_dot = _p + "."
                    return any(_u.startswith(_p_dot) for _u in _global_used_paths)

                for _idx in _idxs:
                    if _idx not in _live_idxs:
                        _coll_info[_idx] = (False, False, None, [])
                        continue
                    _gp = _inst_rows[_idx].get("gen_path") or ()
                    _raw_segs = _elab_segs_by_idx.get(_idx) or tuple(
                        (lbl or f"genblk{ov}") for _, lbl, ov, _ in _gp
                    )
                    _gp_segs = [re.sub(r'[^A-Za-z0-9_]', '_', _s) for _s in _raw_segs if _s]
                    for _k in range(len(_gp_segs)):
                        _pfx_base = current_path if _k == 0 else f"{current_path}.{'.'.join(_gp_segs[:_k])}"
                        _seg_k = _gp_segs[_k]
                        if f"{_pfx_base}.{_seg_k}" in _used_paths_all:
                            _sfx_k = _idx
                            _cand_k = f"{_seg_k}__g{_sfx_k}"
                            while f"{_pfx_base}.{_cand_k}" in _used_paths_all:
                                _sfx_k += 1
                                _cand_k = f"{_seg_k}__g{_sfx_k}"
                            _gp_segs[_k] = _cand_k
                    _cand_p = (
                        f"{current_path}.{'.'.join(_gp_segs)}.{_cname}"
                        if _gp_segs else f"{current_path}.{_cname}"
                    )
                    if _cand_conflicts(_cand_p):
                        _base_p = _cand_p
                        _sfx_p = _idx
                        _cand_p = f"{_base_p}__g{_sfx_p}"
                        while _cand_conflicts(_cand_p):
                            _sfx_p += 1
                            _cand_p = f"{_base_p}__g{_sfx_p}"
                    _used_paths.add(_cand_p)
                    _used_paths_all.add(_cand_p)
                    _global_used_paths.add(_cand_p)
                    _coll_info[_idx] = (True, True, _cand_p, _found_by_idx[_idx])
            elif len(_live_idxs) == 1:
                _li = _live_idxs[0]
                for _idx in _idxs:
                    if _idx == _li:
                        _coll_info[_idx] = (True, False, None, _found_by_idx[_idx])
                    else:
                        _coll_info[_idx] = (False, False, None, [])
        _child_bodies_by_name = (
            _collect_child_bodies_by_name(_all_parent_bodies)
            if (fo4_state._PSIG_ACTIVE_DEFS and _all_parent_bodies and _inst_rows)
            else {}
        )
        for _inst_idx, inst in enumerate(_inst_rows):
            child_name = inst['name']
            child_type = inst['type']
            _c_entry = _coll_info.get(_inst_idx)
            _c_is_disambig = False
            _c_gen_bodies = []
            if _c_entry is not None:
                _c_live, _c_is_disambig, _c_path_ov, _c_gen_bodies = _c_entry
                if not _c_live:
                    _dead_path = f"{current_path}.{child_name}"
                    if fo4_state._LAZY_SITES.get(_dead_path) is None:
                        fo4_state._LAZY_SITES[_dead_path] = None
                    fo4_state._DIAG_LAZY_STUB[0] += 1
                    continue
            _raw_cands = _child_bodies_by_name.get(child_name)
            _cands = [
                _cb for _cb in _raw_cands
                if getattr(getattr(_cb, 'definition', None), 'name', '') == child_type
            ] if _raw_cands else []

            child_lower = child_name.lower()
            if any(s in child_lower for s in prune_substrings):
                continue

            child_path = _c_path_ov if (_c_entry is not None and _c_path_ov) else f"{current_path}.{child_name}"
            if _c_gen_bodies:
                fo4_state._PSIG_WIDTH_BODIES[child_path] = _c_gen_bodies[0]
                fo4_state._W1_GENERATION[0] += 1

            # Lazy-splice selection check, BEFORE connection mapping: a
            # generate-nested site whose every elaborated occurrence is an
            # UninstantiatedDef (globally-unselected branch) is a full stub --
            # no internals, and crucially no PortCrossings either. Its
            # instance does not exist in hardware, so its output must not be
            # merged as a mux arm onto the parent wire (that dead arm is how
            # an unselected cone leaks into a real signal). The parked None
            # marker keeps the trace-time splice lookup O(1)-terminating.
            # SCOPE: only types OUTSIDE the pre-descent baseline reachable set
            # (fo4_state._PLAIN_REACHABLE) are deferred/stubbed; plain-reachable types
            # keep the baseline's eager composition and endpoint set.
            _deep_pre = "NOTRUN"   # W25-B: single deep-find, shared by the
                                   # per-instance park below and the psig
                                   # recovery call further down (a second
                                   # find would re-run the GenerateBlockArray
                                   # worst-slot fold and double-count
                                   # [SITEFOLD]).
            _in_gen = (bool(inst.get('in_generate'))
                       and child_type not in fo4_state._PLAIN_REACHABLE)
            if _in_gen and _c_entry is None:
                _c, _u = fo4_state._SITE_OCC.get((ast_mod_type, child_name), (0, 0))
                if _u and not _c:
                    fo4_state._LAZY_SITES[child_path] = None
                    fo4_state._DIAG_LAZY_STUB[0] += 1   # [DIAG] parked as unselected stub
                    # [DIAG] F2 ledger: stub park registers no PortCrossings by
                    # design; record expected inputs so the audit attributes them.
                    fo4_state._PORT_DROP_INSTANCE[child_path] = "GEN_STUB"
                    for _pn, _pd in port_map.get(child_type, {}).items():
                        if _pd == "input":
                            fo4_state._PORT_LEDGER_EXPECTED.add((child_path, _pn))
                    continue
                # W25-B (ledger 47.2 part B): PER-INSTANCE unselected arm.
                # _SITE_OCC just above is keyed (parent DEF, child name) and
                # aggregated across EVERY instance of that def, so an arm
                # selected in ONE parameterization keeps _c > 0 for ALL of
                # them -- an arm unselected in THIS instance falls through
                # the guard above and composes as a phantom (no elaborated
                # body -> resolves through the per-def declaration-default
                # map, the exact 'nobody' fallback that produced the false
                # sequential chain; reproduced on scratch f9/f12). Evidence
                # test: does THIS instance's own body (elaborator_body, or
                # its psig-recovered stand-in) actually contain child_name?
                # No body is recovered here -- only a membership test on a
                # body the composer already holds -- so the standing rule
                # "a recovered body must never reach elab connection
                # mapping" holds trivially.
                elif _c and not fo4_state._W25_PERINST_OFF:
                    _evid = elaborator_body if elaborator_body is not None else psig_body
                    _park = False
                    if (_evid is not None
                            and len(_all_parent_bodies) <= 1
                            and current_path not in fo4_state._SITEFOLD_ALT_BODIES):
                        _ec = get_elab_child(_evid, child_name)
                        _depthcap_before = fo4_state._DIAG_DEEPFIND_DEPTHCAP[0]
                        if _ec is None:
                            _deep_pre = _find_elab_inst_deep(
                                _evid, child_name, _owner_path=child_path)
                            _ec = _deep_pre
                        # S-DEPTH17 interaction (found by combining the two
                        # fixture axes in one gate run): a None from the deep-
                        # find can mean EITHER "the arm genuinely does not
                        # exist under this instance" (safe to park) OR "the
                        # search gave up on the silent depth cap" (nothing
                        # learned -- NOT evidence of absence). Only the first
                        # is grounds for a park; on the second, never guess --
                        # fall through to the pre-W25 body-less composition
                        # (degraded but standing) exactly as the kill switch
                        # would leave it.
                        _depthcap_hit = (fo4_state._DIAG_DEEPFIND_DEPTHCAP[0]
                                         != _depthcap_before)
                        if _ec is None:
                            if not _depthcap_hit:
                                _park = True   # the arm does not exist here
                            else:
                                # W25 fresh-context verification round,
                                # item 6 (V2 minor, observability): an
                                # UNRELATED generate nest >=17 levels deep
                                # ANYWHERE in this instance's body makes
                                # _find_elab_inst_deep give up (nothing
                                # learned about THIS arm), which used to
                                # silently disable the per-instance park
                                # for EVERY arm of this instance -- no
                                # counter, no line. Made observable: a
                                # counter + a one-line WARNING naming the
                                # parent instance and the specific arm
                                # whose evidence probe was inconclusive.
                                fo4_state._W25_PERINST_DEPTHCAP_REFUSED[0] += 1
                                if len(fo4_state._W25_PERINST_DEPTHCAP_REFUSED_SAMPLES) < 8:
                                    fo4_state._W25_PERINST_DEPTHCAP_REFUSED_SAMPLES.append(
                                        (current_path, child_path))
                                logger.warning(
                                    "[W25-PERINST] depth-cap ambiguous for "
                                    "instance %s (arm %s, type %s): "
                                    "_find_elab_inst_deep gave up at the "
                                    ">16 nested generate level depth cap "
                                    "-- cannot confirm arm absence, "
                                    "falling through to the pre-W25 "
                                    "body-less composition for this "
                                    "instance (not just this arm)",
                                    current_path, child_path, child_type)
                        else:
                            # Same site NAME selected in two arms with
                            # DIFFERENT module types (f14): the elaborated
                            # occupant at this path names the LIVE one: a
                            # row whose declared type disagrees with it is
                            # the dead twin. This is the W6b'-C1 class-(a)
                            # unselected-arm-sibling case, just detected
                            # per-INSTANCE instead of per-def -- feed the
                            # same ruled ledger so it does not go silent.
                            _eb = getattr(_ec, 'body', None)
                            _ed = getattr(_eb, 'definition', None) if _eb is not None else None
                            _en = getattr(_ed, 'name', '') if _ed is not None else ''
                            if _en and _en != child_type:
                                _park = True
                                fo4_state._DIAG_PORTPARK["a"] += 1
                                _selt = fo4_state._SITE_SELTYPE.get(
                                    (ast_mod_type, child_name)) or {_en}
                                if len(fo4_state._DIAG_PORTPARK["samples"]) < 5:
                                    fo4_state._DIAG_PORTPARK["samples"].append(
                                        (ast_mod_type, child_name, child_type,
                                         sorted(_selt)))
                    if _park:
                        # Two arms can share child_path (the f14 twin): skip
                        # composition for EVERY dead row unconditionally, but
                        # only plant the None marker if no sibling row has
                        # already armed a LIVE tuple here -- otherwise
                        # whichever row the AST lists LAST would decide.
                        if fo4_state._LAZY_SITES.get(child_path) is None:
                            fo4_state._LAZY_SITES[child_path] = None
                        fo4_state._DIAG_LAZY_STUB[0] += 1
                        fo4_state._W25_PERINST[0] += 1
                        if len(fo4_state._W25_PERINST_SAMPLES) < 8:
                            fo4_state._W25_PERINST_SAMPLES.append(
                                (child_path, child_type))
                        logger.info(f"[W25-PERINST] parked {child_path} "
                                    f"({child_type})")
                        fo4_state._PORT_DROP_INSTANCE[child_path] = "GEN_STUB_PERINST"
                        for _pn, _pd in port_map.get(child_type, {}).items():
                            if _pd == "input":
                                fo4_state._PORT_LEDGER_EXPECTED.add((child_path, _pn))
                        continue

            child_ports = port_map.get(child_type, {})
            # [DIAG] F2 ledger: expected input ports for this instance; an empty
            # port map means the walk can register nothing for it (silent today).
            if child_ports:
                for _pn, _pd in child_ports.items():
                    if _pd == "input":
                        fo4_state._PORT_LEDGER_EXPECTED.add((child_path, _pn))
            else:
                # W6b'-C1 (ruled): an unmapped row inside a generate whose
                # site has SELECTED elaborated type(s) NOT including this
                # row's type is the UNSELECTED-ARM SIBLING (class (a)) --
                # its connections must not register at all: the default-
                # input fallback below would register the arm's OUTPUT-port
                # connection BACKWARDS (child<-parent echo), and under the
                # shared per-arm instance name that echo merges onto the
                # selected twin's key and closes a same-string false loop
                # (false LoopBreak on shared per-arm names). Classes (b) GEN_STUB
                # (parked above) and (c) (counted below) keep today's
                # behavior FROZEN. No _PORT_DROP_INSTANCE tag for (a): the
                # path is SHARED with the selected twin and a tag here
                # would mislabel the live instance in the ledger.
                _selt = fo4_state._SITE_SELTYPE.get((ast_mod_type, child_name))
                if (bool(inst.get('in_generate')) and _selt
                        and child_type not in _selt):
                    fo4_state._DIAG_PORTPARK["a"] += 1
                    if len(fo4_state._DIAG_PORTPARK["samples"]) < 5:
                        fo4_state._DIAG_PORTPARK["samples"].append(
                            (ast_mod_type, child_name, child_type,
                             sorted(_selt)))
                    continue
                if not inst.get('in_generate'):
                    fo4_state._DIAG_PORTPARK["c_nongen"] += 1
                elif not _selt:
                    fo4_state._DIAG_PORTPARK["c_noselinfo"] += 1
                else:
                    fo4_state._DIAG_PORTPARK["c_selmatch"] += 1
                fo4_state._PORT_DROP_INSTANCE[child_path] = "TYPE_UNMAPPED"

            _inst_gsh = inst.get("gen_shadow")
            _conn_cm = _strip_shadow(_mod_cm, _inst_gsh) if _inst_gsh else _mod_cm
            _conn_pt = _strip_shadow(_mod_pt, _inst_gsh) if _inst_gsh else _mod_pt
            _site_st = _inst_stripped.get((child_name, child_type))
            if _site_st is not None:
                _conn_stripped = _site_st
            else:
                _conn_stripped = (
                    (frozenset() if "*" in _inst_gsh else (_mod_stripped - _inst_gsh))
                    if (_mod_stripped and _inst_gsh)
                    else _mod_stripped
                )
            elab_child_inst = (
                None if (_c_entry is not None and bool(inst.get("gen_path")))
                else get_elab_child(elaborator_body, child_name)
            )
            elab_connections_mapped = False

            _elab_seen_ports = set()   # [DIAG] F2 ledger: ports the elab loop touched
            if elab_child_inst:
                try:
                    conns = getattr(elab_child_inst, "getPortConnections", lambda: [])()
                    if conns:
                        for conn in conns:
                            port = getattr(conn, "port", None)
                            expr = getattr(conn, "getExpression", lambda: None)()
                            if not port or not expr:
                                # [DIAG] F2 ledger: silent per-connection drop.
                                _pn = getattr(port, "name", "") if port else ""
                                if _pn:
                                    _elab_seen_ports.add(_pn)
                                    fo4_state._PORT_DROP_TAGS[(child_path, _pn)] = "PORT_OBJ_NONE"
                                continue

                            port_name = getattr(port, "name", "")
                            _elab_seen_ports.add(port_name)
                            direction = str(getattr(port, "direction", "In"))
                            is_input = "In" in direction

                            rhs_signals = []
                            expr_json = None
                            _conn_ast_psym = set()
                            syntax = getattr(expr, "syntax", None)
                            if syntax:
                                try:
                                    expr_json = json.loads(syntax.to_json())
                                    expr_json = _fold_const_selects(expr_json, _conn_cm, _conn_pt)
                                    if _conn_stripped:
                                        _conn_ast_psym = set(_collect_select_ident_signals(expr_json, _conn_stripped))
                                    if is_input:
                                        for _fsn in _collect_folded_select_signals(expr_json):
                                            if '[' in _fsn:
                                                fo4_state._FOLDED_SELECT_READS.add(f"{current_path}.{_fsn}")
                                    rhs_signals = extract_signals(expr_json)
                                except Exception: pass

                            # Fallback: Extract complex concatenation or slices that JSON missed
                            if not rhs_signals and syntax:
                                raw_str = str(syntax)
                                clean_str = _CURLY_BRACKET_SPACE_RE.sub('', raw_str)
                                rhs_signals = [s for s in clean_str.split(',') if s]
                                # [DIAG] ETA T1 (M3 exposure sizing): this regex
                                # DELETES '[' ']' -- a slice in raw_str glues to a
                                # malformed name (sig[3:1] -> sig3:1). Count every
                                # entry; flag + sample the bracket-carrying ones.
                                fo4_state._DIAG_RAWSTR_FALLBACK[0] += 1
                                if '[' in raw_str:
                                    fo4_state._DIAG_RAWSTR_FALLBACK[1] += 1
                                    if len(fo4_state._DIAG_RAWSTR_SAMPLES) < 5:
                                        fo4_state._DIAG_RAWSTR_SAMPLES.append(
                                            (f"{child_path}.{port_name}", raw_str, list(rhs_signals)))

                            if not rhs_signals:
                                # tier-3 LAST-RESORT (B7): symbol-reference name,
                                # else assume a same-named parent signal. A wrong
                                # guess MISWIRES the cone (splices an unrelated
                                # signal's delay in), so every tier-3 event is
                                # counted + sampled like the rawstr tier above.
                                sym_ref = get_safe(expr, "getSymbolReference")
                                if sym_ref: rhs_signals = [get_safe(sym_ref, "name", port_name)]
                                else: rhs_signals = [port_name]
                                fo4_state._DIAG_SYMREF_FALLBACK[0] += 1
                                if len(fo4_state._DIAG_SYMREF_SAMPLES) < 5:
                                    fo4_state._DIAG_SYMREF_SAMPLES.append(
                                        (f"{child_path}.{port_name}",
                                         str(getattr(expr, "syntax", "") or "")[:80],
                                         list(rhs_signals)))

                            for ext_name in rhs_signals:
                                if not ext_name:
                                    # [DIAG] F2 ledger: RHS name extraction of the
                                    # connection expr came back empty (silent today).
                                    fo4_state._PORT_DROP_TAGS.setdefault(
                                        (child_path, port_name), "EXTRACT_EMPTY")
                                    continue
                                internal_path = f"{child_path}.{port_name}"
                                ext_path = f"{current_path}.{ext_name}"
                                if (_conn_stripped and '[' in ext_name
                                        and (ext_name in _conn_ast_psym
                                             or fo4_state.bracket_uses_any_ident(ext_name, _conn_stripped))):
                                    if is_input:
                                        fo4_state._PARAM_SYM_READS.add(ext_path)
                                    else:
                                        fo4_state._PARAM_SYM_KEYS.add(ext_path)

                                if is_input:
                                    global_map[internal_path] = synth_ir.PortCrossing(
                                        provenance=synth_ir.Provenance.PORT_INPUT,
                                        port_name=port_name,
                                        expr={"kind": "IdentifierName", "identifier": {"text": ext_path}},
                                    )
                                    # W21-FSPROBE: inline node -> cold note.
                                    if fo4_state._FANOUT_DUMP is not None:
                                        fo4_state._fanout_note(
                                            ext_path, current_path,
                                            f"<conn {child_path}.{port_name}>")
                                else:
                                    global_map[ext_path] = synth_ir.PortCrossing(
                                        provenance=synth_ir.Provenance.PORT_OUTPUT,
                                        port_name=port_name,
                                        expr={"kind": "IdentifierName", "identifier": {"text": internal_path}},
                                    )
                                    # W21-FSPROBE: inline node -> cold note.
                                    if fo4_state._FANOUT_DUMP is not None:
                                        fo4_state._fanout_note(
                                            internal_path, current_path,
                                            f"<conn {child_path}.{port_name}>")
                        elab_connections_mapped = True
                except Exception:
                    fo4_state._DIAG_ELAB_EXC[0] += 1   # [DIAG] S3.3 counter 4: mapping raised
                    fo4_state._PORT_DROP_INSTANCE.setdefault(child_path, "ELAB_EXC")

            if not elab_connections_mapped:
                # [DIAG] S3.3 counter 4: fell back to AST connection mapping (no elab
                # child, or the elab mapping above raised / produced nothing).
                fo4_state._DIAG_ELAB_FALLBACK[0] += 1
                if len(fo4_state._DIAG_ELAB_FALLBACK_SAMPLES) < 15:
                    fo4_state._DIAG_ELAB_FALLBACK_SAMPLES.append(child_path)
                explicit_ports = set()
                _port_order = list(child_ports.keys())
                for conn in inst['connections']:
                    port_name = conn['port']
                    if not port_name:
                        # M5 (W2-C3, ruled): POSITIONAL connection, captured
                        # at parse time with its index -- align against the
                        # child's declared port order (was: silently dropped;
                        # an ELAB_EXC instance lost every positional input).
                        _pi = conn.get("pos", -1)
                        if 0 <= _pi < len(_port_order):
                            port_name = _port_order[_pi]
                            fo4_state._DIAG_M5_POS[0] += 1
                            if len(fo4_state._DIAG_M5_POS_SAMPLES) < 8:
                                fo4_state._DIAG_M5_POS_SAMPLES.append(
                                    f"{child_path}.{port_name}")
                        else:
                            fo4_state._PORT_DROP_TAGS.setdefault(
                                (child_path, f"<pos#{_pi}>"), "POS_OVERFLOW")
                            continue
                    explicit_ports.add(port_name)
                    expr_ast = _fold_const_selects(conn['expr'], _conn_cm, _conn_pt)
                    _conn_ast_psym = (
                        set(_collect_select_ident_signals(expr_ast, _conn_stripped))
                        if _conn_stripped else set()
                    )
                    child_port_path = f"{child_path}.{port_name}"
                    direction = child_ports.get(port_name, "input")
                    # W21-FSPROBE: an OUTPUT connection's expr names sinks,
                    # not reads, and the prefixed tree is discarded below --
                    # suppress counting there (count_reads gate; the read of
                    # the child port is cold-noted in the output branch).
                    prefixed_expr = prefix_identifiers(
                        expr_ast, current_path,
                        diag_ident=(ast_mod_type, current_path,
                                    f"<conn {child_path}.{port_name}>"),
                        count_reads=(direction == "input"))

                    _pc_prov = (
                        synth_ir.Provenance.PORT_INPUT
                        if direction == "input"
                        else (synth_ir.Provenance.PORT_INOUT if direction == "inout" else synth_ir.Provenance.PORT_OUTPUT)
                    )
                    crossing_node = synth_ir.PortCrossing(
                        provenance=_pc_prov,
                        port_name=port_name,
                        expr=prefixed_expr,
                    )
                    if direction == "input":
                        for _fsn in _collect_folded_select_signals(expr_ast):
                            if '[' in _fsn:
                                fo4_state._FOLDED_SELECT_READS.add(f"{current_path}.{_fsn}")
                        if _conn_stripped:
                            for _sn in extract_signals(expr_ast):
                                if ('[' in _sn
                                        and (_sn in _conn_ast_psym
                                             or fo4_state.bracket_uses_any_ident(_sn, _conn_stripped))):
                                    fo4_state._PARAM_SYM_READS.add(f"{current_path}.{_sn}")
                        global_map[child_port_path] = crossing_node
                    else:
                        for parent_wire in extract_signals(expr_ast):
                            parent_wire_path = f"{current_path}.{parent_wire}"
                            if (_conn_stripped and '[' in parent_wire
                                    and (parent_wire in _conn_ast_psym
                                         or fo4_state.bracket_uses_any_ident(parent_wire, _conn_stripped))):
                                fo4_state._PARAM_SYM_KEYS.add(parent_wire_path)
                            rhs_json = synth_ir.PortCrossing(
                                provenance=_pc_prov,
                                port_name=port_name,
                                expr={"kind": "IdentifierName", "identifier": {"text": child_port_path}},
                            )
                            register_assignment(parent_wire_path, rhs_json, global_map)
                            # W21-FSPROBE: inline node -> cold note.
                            if fo4_state._FANOUT_DUMP is not None:
                                fo4_state._fanout_note(
                                    child_port_path, current_path,
                                    f"<conn {child_path}.{port_name}>")

                if inst.get('has_wildcard'):
                    for child_port_name, direction in child_ports.items():
                        if child_port_name not in explicit_ports:
                            parent_wire_path = f"{current_path}.{child_port_name}"
                            child_port_path = f"{child_path}.{child_port_name}"
                            if direction == "input":
                                rhs_json = synth_ir.PortCrossing(
                                    provenance=synth_ir.Provenance.PORT_INPUT,
                                    port_name=child_port_name,
                                    expr={"kind": "IdentifierName", "identifier": {"text": parent_wire_path}},
                                )
                                global_map[child_port_path] = rhs_json
                                # W21-FSPROBE: inline node -> cold note.
                                if fo4_state._FANOUT_DUMP is not None:
                                    fo4_state._fanout_note(
                                        parent_wire_path, current_path,
                                        f"<conn {child_path}.{child_port_name}>")
                            else:
                                _wc_prov = (
                                    synth_ir.Provenance.PORT_INOUT
                                    if direction == "inout"
                                    else synth_ir.Provenance.PORT_OUTPUT
                                )
                                rhs_json = synth_ir.PortCrossing(
                                    provenance=_wc_prov,
                                    port_name=child_port_name,
                                    expr={"kind": "IdentifierName", "identifier": {"text": child_port_path}},
                                )
                                register_assignment(parent_wire_path, rhs_json, global_map)
                                # W21-FSPROBE: inline node -> cold note.
                                if fo4_state._FANOUT_DUMP is not None:
                                    fo4_state._fanout_note(
                                        child_port_path, current_path,
                                        f"<conn {child_path}.{child_port_name}>")
                else:
                    # [DIAG] F2 ledger: no wildcard -- expected inputs with no
                    # AST connection at all never enter the mapping loop.
                    for _pn, _pd in child_ports.items():
                        if _pd == "input" and _pn not in explicit_ports:
                            fo4_state._PORT_DROP_TAGS.setdefault(
                                (child_path, _pn), "NO_CONN_IN_AST")

            if elab_connections_mapped:
                # [DIAG] F2 ledger: expected inputs the elab connection list
                # never presented (elab path skips the AST fallback entirely).
                for _pn, _pd in child_ports.items():
                    if _pd == "input" and _pn not in _elab_seen_ports:
                        fo4_state._PORT_DROP_TAGS.setdefault(
                            (child_path, _pn), "NO_CONN_IN_ELAB")

            # M4 (c) (2026-07-06, log-only): post-write verification.
            # docs/M4_registration_trace.md sec-2 proves every single-visit
            # path either writes the crossing key or drop-tags the port; this
            # enforces it AT THE VISIT (key-in-map check after registration)
            # so a real-design violation is attributed to its exact instance
            # visit instead of surfacing as end-of-run UNATTRIBUTED.
            try:
                for _pn, _pd in child_ports.items():
                    if _pd != "input":
                        continue
                    if f"{child_path}.{_pn}" in global_map:
                        continue
                    if (child_path, _pn) in fo4_state._PORT_DROP_TAGS:
                        continue
                    if child_path in fo4_state._PORT_DROP_INSTANCE:
                        continue
                    fo4_state._PORT_DROP_TAGS[(child_path, _pn)] = "TICK_NO_WRITE"
                    fo4_state._DIAG_TICK_NO_WRITE[0] += 1
                    if len(fo4_state._DIAG_TICK_NO_WRITE_SAMPLES) < 8:
                        fo4_state._DIAG_TICK_NO_WRITE_SAMPLES.append((child_path, _pn))
            except Exception:
                fo4_state._DIAG_EMIT_ERRORS[0] += 1
                if not fo4_state._DIAG_EMIT_ERR_FIRST:
                    fo4_state._DIAG_EMIT_ERR_FIRST.append("m4c-tick-no-write")

            elab_child_body = None
            if elab_child_inst:
                try: elab_child_body = getattr(elab_child_inst, "body")
                except Exception: pass
            # L1 consumer fix (psig-only parallel channel): get_elab_child
            # cannot see THROUGH generate blocks, so a generate-nested child
            # composes (and every level below it, by contagion) with
            # elaborator_body=None -> the psig resolver silently fell back to
            # the per-def map on exactly the deferred chains (real-design
            # gn_mux -> or_t -> reduction shape). Recover the body by
            # descending through SELECTED non-array generate blocks and pass
            # it ONLY as `psig_body` -- the resolver's signature source.
            # elab_child_body / elab_inst_map / getPortConnections are NOT
            # touched (threading the body wholesale activated elab connection
            # mapping on lazy sites and inflated the lazy-splice family:
            # sitewalk_y1 2.6 -> 20.6, memoshare 9.1 -> 35.8 -- measured,
            # rejected). Gated on fo4_state._PSIG_ACTIVE_DEFS: runs without per-psig
            # state are byte-identical.
            if _c_entry is not None:
                child_psig_body = _c_gen_bodies[0] if _c_gen_bodies else elab_child_body
                if len(_c_gen_bodies) > 1:
                    fo4_state._PATH_PSIG_BODIES[(child_path, child_type)] = _c_gen_bodies
                    fo4_state._W1_GENERATION[0] += 1
                    _merge_sitefold_alt_bodies(child_path, _c_gen_bodies[1:], primary_body=_c_gen_bodies[0])
            else:
                child_psig_body = elab_child_body
                if child_psig_body is None and fo4_state._PSIG_ACTIVE_DEFS:
                    _eff_body = elaborator_body if elaborator_body is not None else psig_body
                    if _eff_body is not None:
                        # W24-A-ii: pass child_path as the owner -- if resolving
                        # child_name itself requires a worst-slot fold (child_name
                        # sits in a slot-divergent GenerateBlockArray), the OTHER
                        # selected slot bodies get stashed under child_path for
                        # the retry below, one level down, when child_name is
                        # itself acting as the current instance.
                        if _deep_pre != "NOTRUN":
                            _deep = _deep_pre   # W25-B: reuse the park probe's find
                        else:
                            _deep = _find_elab_inst_deep(_eff_body, child_name, _owner_path=child_path)
                        if _deep is None:
                            # Fold-contagion retry: `_eff_body` may itself be a
                            # worst-slot-folded body picked FOR THIS instance
                            # (current_path) by an ancestor's array-divergence
                            # fold; if that one slot's arm never selects
                            # child_name, every level below is silently
                            # body-less. Retry against the OTHER SELECTED slot
                            # bodies the fold already collected for current_path
                            # -- never an unselected/dead arm (_SITEFOLD_ALT_
                            # BODIES only ever holds hits, which are themselves
                            # selected slots per _find_elab_inst_in_array).
                            for _alt_body in fo4_state._SITEFOLD_ALT_BODIES.get(current_path, ()):
                                _deep = _find_elab_inst_deep(_alt_body, child_name)
                                if _deep is not None:
                                    break
                        if _deep is not None:
                            try:
                                _db = getattr(_deep, "body")
                                _ddn = getattr(getattr(_db, "definition", None), "name", "")
                                if not _ddn or _ddn == child_type:
                                    child_psig_body = _db
                            except Exception:
                                pass
                if _cands:
                    _cp_dn = getattr(getattr(child_psig_body, "definition", None), "name", "") if child_psig_body is not None else ""
                    if child_psig_body is None or (_cp_dn and _cp_dn != child_type):
                        child_psig_body = _cands[0]
                if len(_cands) > 1:
                    fo4_state._PATH_PSIG_BODIES[(child_path, child_type)] = _cands
                    fo4_state._W1_GENERATION[0] += 1

            if _in_gen:
                # Generate-nested site, selected somewhere: PortCrossings are
                # registered above as usual, but the recursive composition is
                # DEFERRED (lazy splice) -- composed on first trace touch via
                # the SAME call below. See fo4_state._LAZY_SITES. (Globally-unselected
                # sites were already stubbed out before connection mapping.)
                fo4_state._LAZY_SITES[child_path] = (child_path, child_type, module_map, port_map, inst_map, global_map, elab_inst_map, elab_child_body, visited, logger, prune_substrings, child_psig_body, _type_chain | {ast_mod_type})
                fo4_state._DIAG_LAZY_ARMED[0] += 1   # [DIAG] parked as spliceable site
            else:
                build_hybrid_hierarchy(child_path, child_type, module_map, port_map, inst_map, global_map, elab_inst_map, elab_child_body, visited, logger, prune_substrings, child_psig_body, _type_chain | {ast_mod_type})


def get_elab_child(elaborator_body, child_name):
    if not elaborator_body: return None
    try:
        inst = elaborator_body.find(child_name)
        if inst and "Instance" in str(getattr(inst, "kind", "")): return inst
    except Exception: pass
    try:
        members = getattr(elaborator_body, "members", lambda: [])()
        for m in members:
            m_name = getattr(m, "name", "")
            if m_name == child_name or m_name.startswith(f"{child_name}["):
                if "Instance" in str(getattr(m, "kind", "")): return m
    except Exception: pass
    return None


# C1b (ledger 49.8 / 49.16): classify a body member by its PYTHON TYPE, not by
# `str(getattr(m,'kind',''))`. On pyslang 11.0.0 `Symbol.kind` is a BASE-class
# pybind property read through a derived wrapper -- 10.2-10.9 us per read,
# against 9-27 ns for `type(m)` -- and the deep find reads it once per member
# of every body it scans (825,792 of them on the fanout64i fixture, 55.3% of
# that run's wall). The substring cascade below is FROZEN: it is the single
# definition of what a branch means, it BUILDS the table, and it is still what
# runs for any type the table does not know, so table and cascade cannot drift
# apart at construction. What a table cannot reproduce by accident is the
# cascade's branch ORDER ('Instance' is a substring of 'InstanceArray',
# 'GenerateBlock' of 'GenerateBlockArray'), which is why the per-member
# branch-taken trace below exists and why scripts/perf_c1b_deepfind_tests.py
# re-proves the two forms equal against the live pyslang on every run.
_DF_INSTANCE_ARRAY = 0
_DF_GENERATE_BLOCK_ARRAY = 1
_DF_GENERATE_BLOCK = 2
_DF_INSTANCE = 3
_DF_SKIP = 4
_DF_BRANCH_NAMES = ('InstanceArray', 'GenerateBlockArray', 'GenerateBlock',
                    'Instance', 'skip')   # LDE_DEEPFIND_TRACE labels


def _deepfind_branch_from_kind(mkind):
    """The frozen substring cascade of the deep-find member scan, verbatim in
    its original ORDER. The only definition of a branch."""
    if 'InstanceArray' in mkind:
        return _DF_INSTANCE_ARRAY
    if 'GenerateBlockArray' in mkind:
        return _DF_GENERATE_BLOCK_ARRAY
    if 'GenerateBlock' in mkind:
        return _DF_GENERATE_BLOCK
    if 'Instance' in mkind:
        return _DF_INSTANCE
    return _DF_SKIP


# FILL-ON-MISS (ledger 49.27 defect 1; same design as cli.py's `_walk_tag`).
# A prebuilt, NAME-derived table is wrong twice: it can only cover classes
# whose name follows the `<Kind>Symbol` convention, and the 31 `*Type` classes
# that do not (a module-body `typedef` arrives as TypeAliasType) then pay the
# 10.2-10.9 us kind read on EVERY sighting -- 7.7% of members on a typedef-
# dense fan-out. So the table is a MEMO: unseen type -> run the frozen cascade
# ONCE on that object's LIVE kind string, remember the branch for the type,
# and never read `kind` for that type again. Sound because the cascade reads
# nothing but `kind`, and a type's kind is fixed. The eight non-skip classes
# are SEEDED (each verified against a live object in 49.24/49.27) so the hot
# designs never run the cascade at all; a build missing a class just takes the
# one-per-type miss. Every cell also carries the census the [PROFILE] line
# prints, so the classification is never mute on real RTL.
_DEEPFIND_BRANCH = fo4_state.external_state_var(
    "hierarchy", "_DEEPFIND_BRANCH", dict,
    "preserve_across_runs", "worker_private", "frontend",
)    # type -> the census cell below (the memo)
_DEEPFIND_CENSUS = fo4_state.external_state_var(
    "hierarchy", "_DEEPFIND_CENSUS", dict,
    "reset_per_run", "worker_private", "frontend",
    reset_fn=lambda _v: deepfind_census_reset(),
)    # type -> [branch, members classified, live kind reads]
# LDE_DEEPFIND_NODISPATCH=1 never populates the memo, so every member is
# classified by the live cascade -- the A/B side of the standing neutrality
# gate (scripts/perf_c1b_deepfind_tests.py).
_DEEPFIND_NODISPATCH = bool(env_raw("LDE_DEEPFIND_NODISPATCH"))


def _deepfind_classify(m):
    """Memo miss: run the frozen cascade on this member's LIVE kind string and
    return its census cell (branch first). Called once per type per run."""
    if not _DEEPFIND_BRANCH and not _DEEPFIND_NODISPATCH:
        _deepfind_seed()
        _cell = _DEEPFIND_BRANCH.get(type(m))
        if _cell is not None:
            return _cell
    t = type(m)
    branch = _deepfind_branch_from_kind(str(getattr(m, 'kind', '')))
    cell = _DEEPFIND_CENSUS.get(t)
    if cell is None:
        cell = [branch, 0, 0]
        _DEEPFIND_CENSUS[t] = cell
    else:
        cell[0] = branch   # NODISPATCH re-reads: always the live verdict
    cell[2] += 1
    if not _DEEPFIND_NODISPATCH:
        _DEEPFIND_BRANCH[t] = cell
    return cell


def _deepfind_seed():
    """Seed the memo with the eight classes that classify non-skip on pyslang
    11.0.0 -- InstanceArray / GenerateBlockArray / GenerateBlock and the five
    Instance-branch classes. getattr-guarded: a missing class simply takes the
    one-per-type miss. Nothing is ASSUMED by seeding: the branch-taken trace
    compares every member against the live cascade (NODISPATCH=1)."""
    if _DEEPFIND_NODISPATCH or _DEEPFIND_BRANCH:
        return
    try:
        import pyslang.ast as _pa
    except Exception:
        return
    for _cls_name, _branch in (('InstanceArraySymbol', _DF_INSTANCE_ARRAY),
                               ('GenerateBlockArraySymbol', _DF_GENERATE_BLOCK_ARRAY),
                               ('GenerateBlockSymbol', _DF_GENERATE_BLOCK),
                               ('InstanceSymbol', _DF_INSTANCE),
                               ('InstanceBodySymbol', _DF_INSTANCE),
                               ('PrimitiveInstanceSymbol', _DF_INSTANCE),
                               ('CheckerInstanceSymbol', _DF_INSTANCE),
                               ('CheckerInstanceBodySymbol', _DF_INSTANCE)):
        _cls = getattr(_pa, _cls_name, None)
        if _cls is None:
            continue
        _cell = [_branch, 0, 0]
        _DEEPFIND_CENSUS[_cls] = _cell
        _DEEPFIND_BRANCH[_cls] = _cell


def deepfind_census_reset():
    """Zero the PER-RUN census counters (members classified, live kind reads)
    without disturbing the type -> cell MEMO: the branch a type takes is a
    property of the type and stays valid for the life of the process, but the
    counts the [PROFILE] line prints are per run. _DEEPFIND_BRANCH holds the
    same cell objects as _DEEPFIND_CENSUS, so zeroing one zeroes both. Called
    from fo4_state.reset_global_state(); before this (ledger 49.36 defect 2)
    a second run in one interpreter printed run1+run2 members."""
    for cell in _DEEPFIND_CENSUS.values():
        cell[1] = 0
        cell[2] = 0


def deepfind_census_line():
    """The ALWAYS-printed [PROFILE] line (ledger 49.27 defect 1): every member
    type the deep find classified, its branch and how many members took it,
    plus the number of live `kind` reads -- which must be at most one per type.
    A RE-READ suffix names any type that had to be classified twice (only
    LDE_DEEPFIND_NODISPATCH does that today; on a real run it would mean the
    memo is not holding)."""
    seen = [(c[1], t.__name__, c[0], c[2]) for t, c in _DEEPFIND_CENSUS.items()
            if c[1] or c[2]]
    seen.sort(key=lambda r: (-r[0], r[1]))
    members = sum(r[0] for r in seen)
    reads = sum(r[3] for r in seen)
    reread = ["%s x%d" % (r[1], r[3]) for r in seen if r[3] > 1]
    line = ("[PROFILE] Deep-find member types: %d member(s) in %d type(s), "
            "%d live kind read(s)%s"
            % (members, len(seen), reads,
               "" if not reread else " (RE-READ: %s)" % ", ".join(reread[:8])))
    if seen:
        line += "; " + ", ".join("%s=%s:%d" % (r[1], _DF_BRANCH_NAMES[r[2]],
                                               r[0]) for r in seen)
    return line


# C1b (ledger 49.8 / 49.16) NEUTRALITY INSTRUMENTATION -- both knobs are inert
# (one `is not None` per member) when unset, and both suffix their path with
# ".<pid>" so the N workers of a SHARDED run (the primary field benchmark)
# never interleave into or overwrite one file -- ledger 49.27 defect 4.
#   LDE_DEEPFIND_TRACE=<path>     one line per member the scan classifies:
#                                 "<depth>\t<python type>\t<branch>\t<name if
#                                 the branch read it>". This is the branch-
#                                 taken proof that the memo reproduces the
#                                 substring cascade object for object;
#                                 byte-identity against a NODISPATCH=1 run is
#                                 the falsifier.
#   LDE_PSIG_BODIES_DUMP=<path>   fo4_state._PSIG_WIDTH_BODIES keys + each
#                                 body's hierarchicalPath at exit (the deep
#                                 find's one product).
_DEEPFIND_TRACE_PATH = env_raw("LDE_DEEPFIND_TRACE") or None
_DEEPFIND_TRACE_FH = (open("%s.%d" % (_DEEPFIND_TRACE_PATH, os.getpid()), "a")
                      if _DEEPFIND_TRACE_PATH else None)


def _deepfind_dump_at_exit():
    """Write whichever C1b dumps are armed. Registered unconditionally; each
    body is a no-op when its knob is unset."""
    if _DEEPFIND_TRACE_FH is not None:
        _DEEPFIND_TRACE_FH.flush()
        _DEEPFIND_TRACE_FH.close()
    _pb = env_raw("LDE_PSIG_BODIES_DUMP")
    if _pb:
        with open("%s.%d" % (_pb, os.getpid()), "w") as fh:
            for _k in sorted(fo4_state._PSIG_WIDTH_BODIES):
                fh.write("%s\t%s\n" % (_k, get_safe(
                    fo4_state._PSIG_WIDTH_BODIES[_k], "hierarchicalPath", "")))


atexit.register(_deepfind_dump_at_exit)


def _find_elab_inst_deep(elaborator_body, child_name, _depth=0, _owner_path=None):
    """Find the elaborated Instance `child_name` by descending through
    SELECTED generate blocks (get_elab_child only sees direct members, so a
    generate-nested instance is invisible to it). GenerateBlockArray slots
    ARE searched (controlled penetration -- the real deq chain's FIRST hop is
    `for genvar ... : gen_rptr_read_dat` wrapping the mux instance, so the
    body-less skip starved psig for the entire chain below): any slot may
    carry the instance, but the body is adopted ONLY when the first-hit and
    last-hit slots agree on the value-parameter signature
    (_find_elab_inst_in_array). A genvar-dependent parameterization keeps
    the body-less path with a named warn -- never pick a slot, never guess.
    (fo4_state._LAZY_SITES collapses all slots to ONE (parent, inst) site, so
    slot-divergent psigs could not be represented downstream anyway.)
    Used ONLY to recover the body for psig resolution / descent.
    W24-A-ii: an InstanceArray member (`mod u_x [N-1:0] (...)`, no genvar
    loop involved -- a single array-of-instances declaration) has no `.body`
    of its own and was previously invisible here exactly like get_elab_child;
    all its elements share one parameter assignment (an array's elements
    cannot be independently parameterized), so any element with a resolved
    body stands in for the whole array's psig. `_owner_path` (the eventual
    hierarchical path of `child_name`, when known) lets a worst-slot fold
    below remember its OTHER selected candidates for the fold-contagion
    retry at the psig-resolution call site; None for every other caller
    (the width-probe ladder) leaves their behavior untouched."""
    # W22 A1/A3(ii): route counter (this is the faulthandler leaf in
    # the field hang) + the shared cooperative-abort/heartbeat poll, so a
    # long recursive/array-census chain here is interruptible even though
    # control never returns to calculate_tree_delay.
    fo4_state._W22["deep_finds"] += 1
    fo4_state._w22_width_poll(_depth)
    if elaborator_body is None:
        return None
    if _depth > 16:
        # S-DEPTH17 (ledger 47.2 part B): this cap used to be silent -- no
        # counter, no warning -- and was bisected exactly (15/16 resolve,
        # 17/18 return None). Made visible without raising the cap (17-18
        # nested generate levels in hand-written RTL is implausible but
        # unmeasured beyond depth 18; do not raise this without measuring).
        fo4_state._DIAG_DEEPFIND_DEPTHCAP[0] += 1
        if len(fo4_state._DIAG_DEEPFIND_DEPTHCAP_SAMPLES) < 8:
            fo4_state._DIAG_DEEPFIND_DEPTHCAP_SAMPLES.append(
                (_owner_path, child_name))
        _psig_warn_once(
            ("deepfind-depthcap", _owner_path, child_name),
            f"_find_elab_inst_deep depth cap (>16) reached searching for "
            f"{child_name!r} under "
            f"{_owner_path if _owner_path else '<no owner path>'} -- "
            f"returning None")
        return None
    try:
        members = list(elaborator_body)
    except TypeError:
        return None
    for m in members:
        cell = _DEEPFIND_BRANCH.get(type(m))
        if cell is None:
            cell = _deepfind_classify(m)   # once per type, then never again
        cell[1] += 1
        branch = cell[0]
        if branch == _DF_INSTANCE_ARRAY:
            m_name = getattr(m, 'name', '')
            if _DEEPFIND_TRACE_FH is not None:
                _DEEPFIND_TRACE_FH.write(
                    f"{_depth}\t{type(m).__name__}\tInstanceArray\t{m_name}\n")
            if m_name == child_name:
                _e = _first_inst_in_array(m)
                if _e is not None:
                    return _e
            continue
        if branch == _DF_GENERATE_BLOCK_ARRAY:
            if _DEEPFIND_TRACE_FH is not None:
                _DEEPFIND_TRACE_FH.write(
                    f"{_depth}\t{type(m).__name__}\tGenerateBlockArray\t\n")
            if getattr(m, 'isUninstantiated', False):
                continue
            found = _find_elab_inst_in_array(m, child_name, _depth + 1, _owner_path)
            if found is not None:
                return found
            continue
        if branch == _DF_GENERATE_BLOCK:
            if _DEEPFIND_TRACE_FH is not None:
                _DEEPFIND_TRACE_FH.write(
                    f"{_depth}\t{type(m).__name__}\tGenerateBlock\t\n")
            # SELECTED blocks only (single criterion: isUninstantiated).
            # Unselected arms can carry a SAME-NAME instance of a different
            # parameterization/branch (condgen's pred_truncated_unit) --
            # descending into them threads the dead arm's body and
            # cross-wires its cone (condgen_ld 1.0 -> 7.0, caught by the
            # suite's counter-example gate).
            if getattr(m, 'isUninstantiated', False):
                continue
            found = _find_elab_inst_deep(m, child_name, _depth + 1, _owner_path)
            if found is not None:
                return found
        elif branch == _DF_INSTANCE:
            m_name = getattr(m, 'name', '')
            if _DEEPFIND_TRACE_FH is not None:
                _DEEPFIND_TRACE_FH.write(
                    f"{_depth}\t{type(m).__name__}\tInstance\t{m_name}\n")
            if m_name == child_name and getattr(m, 'body', None) is not None:
                return m
        elif _DEEPFIND_TRACE_FH is not None:
            # Classified and ignored; logged for the branch-taken proof only.
            _DEEPFIND_TRACE_FH.write(
                f"{_depth}\t{type(m).__name__}\tskip\t\n")
    return None



def _sitefold_sel_fingerprint(inst):
    """W5-C1b: generate-arm SELECTION fingerprint of an elaborated slot body
    -- the ordered tuple of selected generate-scope names (nested, depth-
    tagged), instances excluded. Two slots with equal fingerprints selected
    the SAME arms: their psig divergence is TRIVIAL for arm selection (ID-
    like params), so no worst-slot substitution is needed. This implements
    the ruled divergent-keys x ifgen-condition intersection test one level
    stronger: it directly measures the selection outcome, so it also
    neutralizes intersecting params that happen to select the same arm
    (e.g. Width 4 vs 8, both > 3)."""
    out = []

    def _visit(scope, depth=0):
        if depth > 8:
            return
        try:
            members = list(scope)
        except TypeError:
            return
        for m in members:
            cell = _DEEPFIND_BRANCH.get(type(m))
            if cell is None:
                cell = _deepfind_classify(m)
            branch = cell[0]
            if branch != _DF_GENERATE_BLOCK and branch != _DF_GENERATE_BLOCK_ARRAY:
                continue
            if getattr(m, "isUninstantiated", False):
                out.append((depth, getattr(m, "name", "") or "?", "UNSEL"))
                continue
            out.append((depth, getattr(m, "name", "") or "?", "SEL"))
            _visit(m, depth + 1)

    _visit(getattr(inst, "body", inst))
    return tuple(out)


def _sitefold_arm_score(inst):
    """W5-C1 worst-slot ranking heuristic: weighted operator census over the
    slot instance's SELECTED body syntax. The body is ELABORATED, so slang
    already chose the generate arms per this slot's params -- the census sees
    only the surviving arm(s). Weights mirror op_fo4 per-op costs (family-
    exact for the reduction case: an XOR arm outranks OR/AND); character-level
    counting is a documented heuristic (|| counts as two |) -- ties fall to
    the psig-int tiebreak, then FIRST + a [SITEFOLD] unranked event."""
    weights = {"^": 1.6, "*": 4.0, "?": 1.7, "+": 2.0, "-": 2.0,
               "&": 1.0, "|": 1.0}
    score = 0.0

    def _visit(scope, depth=0):
        nonlocal score
        if depth > 8:
            return
        try:
            members = list(scope)
        except TypeError:
            return
        for m in members:
            if getattr(m, "isUninstantiated", False):
                continue
            if getattr(m, "body", None) is not None:
                continue          # never cross a child instance boundary
            cell = _DEEPFIND_BRANCH.get(type(m))
            if cell is None:
                cell = _deepfind_classify(m)
            branch = cell[0]
            if branch == _DF_GENERATE_BLOCK or branch == _DF_GENERATE_BLOCK_ARRAY:
                _visit(m, depth + 1)
                continue
            syn = getattr(m, "syntax", None)
            if syn is None:
                continue
            try:
                txt = str(syn)
            except Exception:
                continue
            for ch, w in weights.items():
                score += txt.count(ch) * w

    _visit(getattr(inst, "body", inst))
    return score


def _psig_int_sum(psig):
    """Tiebreak: sum of int-parseable psig values (bigger params -- e.g. a
    larger NumIn -- rank as costlier)."""
    total = 0
    try:
        for _n, _v in psig:
            try:
                total += abs(int(str(_v), 0))
            except (TypeError, ValueError):
                continue
    except Exception:
        pass
    return total


def _find_elab_inst_in_array(arr, child_name, _depth, _owner_path=None):
    """Controlled GenerateBlockArray penetration for _find_elab_inst_deep.
    EVERY slot is searched (selected-only deep descent, so per-slot
    if-generate selection is respected) and the first hit is adopted only
    when ALL hit slots agree on the psig (A: full-slot guard -- the
    slot[0]/slot[last] sampling could miss a middle-slot divergence; the
    per-slot psig probe is O(slots x params) per call, NOT memoized --
    _psig_of_body_memo is a plain pass-through today). A failed probe
    returns None (body-less per-def fallback, one-shot named warn).
    Differing psigs (genvar-dependent parameterization) now fold per the
    WORST slot (W5-C1, Option C' minimal form -- see the divergence branch);
    the historic "never pick" rule applied when picking meant GUESSING --
    the ranked worst-slot fold is deterministic and errs OVER. W24-A-ii:
    when a fold picks one slot's body, the OTHER hit slots (never an
    unselected arm -- `hits` only ever holds SELECTED, elaborated slots) are
    stashed under `_owner_path` in fo4_state._SITEFOLD_ALT_BODIES for the
    fold-contagion retry (see _find_elab_inst_deep / the psig call site)."""
    try:
        slots = []
        for s in arr:
            # Same cascade, same memo as _find_elab_inst_deep: this function's
            # historic predicate ('GenerateBlock' in kind and
            # 'GenerateBlockArray' not in kind) IS the GenerateBlock branch --
            # machine-checked over every live SymbolKind by
            # scripts/perf_c1b_deepfind_tests.py.
            cell = _DEEPFIND_BRANCH.get(type(s))
            if cell is None:
                cell = _deepfind_classify(s)
            cell[1] += 1
            branch = cell[0]
            if _DEEPFIND_TRACE_FH is not None:
                _DEEPFIND_TRACE_FH.write(
                    f"{_depth}\t{type(s).__name__}\t"
                    f"{_DF_BRANCH_NAMES[branch]}\t\n")
            if (branch == _DF_GENERATE_BLOCK
                    and not getattr(s, 'isUninstantiated', False)):
                slots.append(s)
    except TypeError:
        return None
    hits = [f for f in (_find_elab_inst_deep(s, child_name, _depth, _owner_path)
                        for s in slots) if f is not None]
    if not hits:
        return None
    if len(hits) == 1:
        return hits[0]  # lone hit: trivially consistent

    def _stash_alts(chosen):
        if _owner_path is None:
            return
        _merge_sitefold_alt_bodies(
            _owner_path,
            [getattr(h, 'body', None) for h in hits if h is not chosen],
            primary_body=getattr(chosen, 'body', None),
        )
    arr_name = str(getattr(arr, 'name', '')) or '<anon>'
    try:
        psigs = [_psig_of_body_memo(getattr(h, 'body')) for h in hits]
    except Exception as _pe:
        _psig_warn_once(("arrpsig-probe", arr_name, child_name),
                        f"array-generate {arr_name!r} slot psig probe for "
                        f"instance {child_name!r} failed ({_pe!r}) -> "
                        "body-less per-def fallback")
        return None
    if any(p != psigs[0] for p in psigs[1:]):
        # W5-C1 (ruled, Option C' minimal form): pick the WORST slot instead
        # of the body-less per-def fallback. Rationale: body-less meant the
        # AST walk could not select generate arms -> ALL arms survived ->
        # mixed-op branches -> priority-mux over-count + dead-arm leakage
        # (docs/REDUCTION_MISPARSE_DIAG.md sec 7). Generate-if conditions are
        # elaboration constants BY CONSTRUCTION (LRM) -- there is no runtime-
        # select generate arm -- so folding per slot is always semantically
        # sound; taking the WORST slot keeps the _LAZY_SITES one-site
        # invariant and errs OVER (safe direction) for the cheaper slots
        # (counted as conservative events in [SITEFOLD]).
        _groups = {}
        for _h, _p in zip(hits, psigs):
            _groups.setdefault(_p, _h)
        # W5-C1b (ruled): if every distinct-psig slot selected the SAME
        # generate arms, the divergence is TRIVIAL (ID-like params: SegNum /
        # IsSmbx0Seg0 class) -- fold normally with zero substitution and zero
        # residue. Adoption picks the max-psig-int representative so any
        # width-like divergence that does NOT gate arms still resolves
        # conservatively (bigger params = wider cones).
        try:
            _fps = {_p: _sitefold_sel_fingerprint(_h)
                    for _p, _h in _groups.items()}
        except Exception:
            _fps = None
        if _fps is not None and len(set(_fps.values())) == 1:
            _sf = fo4_state._DIAG_SITEFOLD
            _sf["trivial"] += 1
            _site = f"{arr_name}.{child_name}"
            _sf["site_counts"][_site] = _sf["site_counts"].get(_site, 0) + 1
            _div = sorted({_n for _pp in _groups for _n, _v in _pp
                           if any(dict(_qq).get(_n) != _v
                                  for _qq in _groups if _qq is not _pp)})
            if len(_sf["trivial_samples"]) < 5 and                     _site not in {t[0] for t in _sf["trivial_samples"]}:
                _sf["trivial_samples"].append((_site, _div))
            _pick = max(_groups.items(), key=lambda kv: _psig_int_sum(kv[0]))
            _stash_alts(_pick[1])
            return _pick[1]
        _scored = []
        for _p, _h in _groups.items():
            try:
                _sc = _sitefold_arm_score(_h)
            except Exception:
                _sc = -1.0
            _scored.append((_sc, _psig_int_sum(_p), _p, _h))
        _scored.sort(key=lambda t: (t[0], t[1]), reverse=True)
        _best = _scored[0]
        _unranked = (len(_scored) > 1
                     and (_scored[1][0], _scored[1][1]) == (_best[0], _best[1]))
        _conservative = sum(1 for t in _scored[1:]
                            if (t[0], t[1]) != (_best[0], _best[1]))
        _sf = fo4_state._DIAG_SITEFOLD
        _sf["count"] += 1
        _sf["conservative"] += _conservative
        if _unranked:
            _sf["unranked"] += 1
        _site = f"{arr_name}.{child_name}"
        _sf["site_counts"][_site] = _sf["site_counts"].get(_site, 0) + 1
        # W5-C1c: samples carry ONLY the divergent keys + the chosen values,
        # one sample per site, cap 5.
        _divkeys = sorted({_n for _pp in _groups for _n, _v in _pp
                           if any(dict(_qq).get(_n) != _v
                                  for _qq in _groups if _qq is not _pp)})
        _chosen = {k: dict(_best[2]).get(k) for k in _divkeys}
        if len(_sf["samples"]) < 5 and                 _site not in {t[0] for t in _sf["samples"]}:
            _sf["samples"].append(
                (_site, len(hits), len(_groups), _chosen, round(_best[0], 1)))
        # ruled: the warn is superseded -- per-slot fold takes over; INFO.
        _key = ("sitefold", arr_name, child_name)
        if _key not in fo4_state._PSIG_WARNED:
            fo4_state._PSIG_WARNED.add(_key)
            logging.getLogger(__name__).info(
                "[PSIG] %s: array-generate %r slot-divergent psig for "
                "instance %r (%d slots, %d distinct) -> folded per WORST "
                "slot %r (score %.1f%s)", _key, arr_name, child_name,
                len(hits), len(_groups), dict(_best[2]), _best[0],
                ", UNRANKED tie -> first" if _unranked else "")
        _stash_alts(_best[3])
        return _best[3]
    _stash_alts(hits[0])
    return hits[0]



def _is_parameter_name(name, elaborator_inst_map):
    """True if `name` (an absolute path) resolves to a Parameter / Localparam /
    EnumValue / Genvar in the elaborator. Walks the deepest matching instance
    prefix and recurses into generate-block scopes so a genvar declared inside
    `for (genvar g = 0; ...)` is still recognised.

    Two caches, both cleared per-run:
      - fo4_state._PARAM_NAME_CACHE keyed by (id(body), leaf): per-body result.
      - fo4_state._PARAM_LEAF_NEGATIVE_CACHE keyed by leaf name: global negative cache
        for leaves proven absent from EVERY body + package. Hot path on large
        designs where most identifiers are not parameters."""
    if not name: return False

    parts = name.split('.')
    if len(parts) < 2: return False
    leaf = parts[-1]

    # Strip array indices from the leaf, as pyslang's elaborator `find` expects
    # raw symbol names without brackets.
    _idx = leaf.find('[')
    if _idx >= 0:
        leaf = leaf[:_idx]
        parts[-1] = leaf

    # O(1) global negative fast path. The positive-leaf set was built ONCE at
    # hierarchy time by a single walk over the elaborator tree. If `leaf` is
    # absent there, no scope contains a parameter with this name -- skip the
    # expensive scope-aware Pass 1-3 entirely. Real-design profile evidence:
    # this converted 3.5s of _find_in_elab_recursive (134k recursive calls,
    # 478k getattrs) into a single O(1) `in` test.
    if fo4_state._GLOBAL_PARAM_LEAVES_BUILT[0] and leaf not in fo4_state._GLOBAL_PARAM_LEAVES:
        return False

    # Per-leaf negative cache for the case where the leaf IS in the global set
    # but didn't resolve in any specific (body, leaf) pair we walked before.
    if leaf in fo4_state._PARAM_LEAF_NEGATIVE_CACHE:
        return False

    # With fo4_state._GLOBAL_PARAM_LEAVES populated, `leaf` IS the name of a parameter /
    # localparam / enum value / genvar SOMEWHERE in the design. For the common
    # case (no signal shares the name) that O(1) answer is correct and the
    # expensive scope walk is redundant -- keep the shortcut (it converted 35s
    # of 38s scope-walk on a 3000-instance design into O(1)).
    #
    # bug(b): when a real SIGNAL also carries this leaf name (sec.8.10 collision --
    # `logic [31:0] i; assign i = opc;` while `for(genvar i)` lives elsewhere),
    # the blind `return True` mis-folded that signal's reads to Const/Param (a
    # ~200-term SOP-of-i[*] collapsed to 0). The OLD legacy Pass 1-3 did NOT fix
    # this either: Pass 1 found the Variable in its own scope but Pass 2 then
    # re-found the genvar name-globally and returned True. Fix: for collision
    # leaves ONLY, resolve in the name's OWN hierarchical scope and treat that
    # as authoritative -- a Variable/Net there is NOT a parameter.
    if fo4_state._GLOBAL_PARAM_LEAVES_BUILT[0]:
        if leaf not in fo4_state._SIGNAL_LEAF_NAMES and leaf not in fo4_state._KNOWN_PORTS:
            return True   # no same-named signal -> O(1), unchanged hot path
        cached_scope = fo4_state._PARAM_SCOPE_CACHE.get(name)
        if cached_scope is not None:
            return cached_scope
        for split_at in range(len(parts) - 1, 0, -1):
            inst_path = ".".join(parts[:split_at])
            if inst_path not in elaborator_inst_map:
                continue
            sym = _find_in_elab_recursive(elaborator_inst_map[inst_path], parts[split_at])
            if sym is None:
                continue
            sk = str(getattr(sym, "kind", ""))
            # Authoritative in the name's OWN scope: param/genvar/enum -> const;
            # a Variable/Net (or anything else) -> a real signal, NOT a param.
            # Do NOT fall through to a name-global lookup (that is the bug).
            res = ("Parameter" in sk or "EnumValue" in sk or "Genvar" in sk)
            fo4_state._PARAM_SCOPE_CACHE[name] = res
            return res
        # M4 (W2-C3, ruled): before defaulting, try on-demand BODY RECOVERY
        # for scope prefixes that never entered elab_inst_map (generate-nested
        # sites) -- the same recovery the width probe uses.
        for split_at in range(len(parts) - 1, 0, -1):
            inst_path = ".".join(parts[:split_at])
            if inst_path in elaborator_inst_map:
                continue      # already tried in the own-scope walk above
            body = _w1_recover_width_body(inst_path, elaborator_inst_map)
            if body is None:
                continue
            sym = _find_in_elab_recursive(body, parts[split_at])
            if sym is None:
                continue
            sk = str(getattr(sym, "kind", ""))
            res = ("Parameter" in sk or "EnumValue" in sk or "Genvar" in sk)
            fo4_state._PARAM_SCOPE_CACHE[name] = res
            fo4_state._DIAG_M4_REC[0] += 1
            return res
        # Collision leaf not resolvable in any own-scope prefix (recovered
        # bodies included) -> keep the historical param interpretation, but
        # LOUDLY (was a silent default; a wrong True folds real reads to
        # Const/Param -- the bug(b) class).
        fo4_state._DIAG_M4_REC[1] += 1
        fo4_state._PARAM_COLLISION_DEFAULTED.add(name)   # W8-M(a) confidence
        _psig_warn_once(("param-collision-default", name),
                        f"collision leaf {name!r} unresolvable in any "
                        f"own-scope prefix (incl. recovered bodies) -> "
                        f"defaulting to the param/const interpretation")
        fo4_state._PARAM_SCOPE_CACHE[name] = True
        return True

    # Legacy fallback: param-index hasn't been built yet (e.g. called before
    # _build_global_param_leaves at startup). Walk scopes directly.
    for split_at in range(len(parts) - 1, 0, -1):
        inst_path = ".".join(parts[:split_at])
        if inst_path not in elaborator_inst_map: continue
        body = elaborator_inst_map[inst_path]
        sig = parts[split_at]
        key = (id(body), sig)
        cached = fo4_state._PARAM_NAME_CACHE.get(key)
        if cached is True: return True
        if cached is False: continue
        sym = _find_in_elab_recursive(body, sig)
        if sym is None:
            fo4_state._PARAM_NAME_CACHE[key] = False
            continue
        sk = str(getattr(sym, "kind", ""))
        is_param = ("Parameter" in sk or "EnumValue" in sk or "Genvar" in sk)
        fo4_state._PARAM_NAME_CACHE[key] = is_param
        if is_param: return True

    for inst_path, body in elaborator_inst_map.items():
        key = (id(body), leaf)
        cached = fo4_state._PARAM_NAME_CACHE.get(key)
        if cached is True: return True
        if cached is False: continue
        sym = _find_in_elab_recursive(body, leaf)
        if sym is None:
            fo4_state._PARAM_NAME_CACHE[key] = False
            continue
        sk = str(getattr(sym, "kind", ""))
        is_param = ("Parameter" in sk or "EnumValue" in sk or "Genvar" in sk)
        fo4_state._PARAM_NAME_CACHE[key] = is_param
        if is_param: return True

    for pkg_body in fo4_state._PACKAGE_BODIES:
        key = (id(pkg_body), leaf)
        cached = fo4_state._PARAM_NAME_CACHE.get(key)
        if cached is True: return True
        if cached is False: continue
        try:
            sym = pkg_body.find(leaf)
        except Exception:
            sym = None
        if sym is None:
            fo4_state._PARAM_NAME_CACHE[key] = False
            continue
        sk = str(getattr(sym, "kind", ""))
        is_param = ("Parameter" in sk or "EnumValue" in sk or "Genvar" in sk)
        fo4_state._PARAM_NAME_CACHE[key] = is_param
        if is_param: return True

    fo4_state._PARAM_LEAF_NEGATIVE_CACHE.add(leaf)

    try:
        _d = logging.getLogger(__name__)
        if _d.isEnabledFor(logging.DEBUG):
            _d.debug("[PARAM-MISS] name=%r not resolved as Parameter/Genvar/EnumValue", name)
    except Exception:
        pass
    return False


_PROC_CONFLICT = object()


def _sym_type_sig(t, _depth=0):
    """Canonical structural signature for merging procedural-block local declarations."""
    if t is None or _depth > 8:
        return None
    ct = getattr(t, "canonicalType", t)
    ck = str(getattr(ct, "kind", ""))
    try:
        bw = int(getattr(ct, "bitWidth", 0))
    except Exception:
        return None
    if bw <= 0:
        return None
    if "StructType" in ck or "UnionType" in ck:
        kind_tag = "struct" if "StructType" in ck else "union"
        mems = []
        try:
            for fm in ct:
                fnm = str(getattr(fm, "name", "") or "")
                fsig = _sym_type_sig(getattr(fm, "type", None), _depth + 1)
                if fsig is None:
                    return None
                mems.append((fnm, fsig))
        except Exception:
            return None
        return (kind_tag, bw, tuple(mems))
    if getattr(ct, "isUnpackedArray", False):
        elem = getattr(ct, "arrayElementType", None) or getattr(ct, "elementType", None)
        esig = _sym_type_sig(elem, _depth + 1)
        return ("unpacked", bw, esig) if esig is not None else None
    if getattr(ct, "isPackedArray", False):
        elem = getattr(ct, "arrayElementType", None) or getattr(ct, "elementType", None)
        if elem is not None:
            ect = getattr(elem, "canonicalType", elem)
            eck = str(getattr(ect, "kind", ""))
            if "StructType" in eck or "UnionType" in eck:
                esig = _sym_type_sig(elem, _depth + 1)
                return ("packed_arr", bw, esig) if esig is not None else None
    if getattr(ct, "isIntegral", False):
        return ("packed_vec", bw, None)
    return None


def _proc_sym_compat_pick(existing_sym, new_sym):
    """Merge two same-named procedural-block locals: widest for packed vectors, exact match else conflict."""
    if existing_sym is _PROC_CONFLICT:
        return _PROC_CONFLICT
    s_old = _sym_type_sig(getattr(existing_sym, "type", None))
    s_new = _sym_type_sig(getattr(new_sym, "type", None))
    if s_old is None or s_new is None:
        return _PROC_CONFLICT
    if s_old[0] == "packed_vec" and s_new[0] == "packed_vec":
        return new_sym if s_new[1] > s_old[1] else existing_sym
    if s_old == s_new:
        return existing_sym
    return _PROC_CONFLICT


@functools.lru_cache(maxsize=1)
def _get_pa_ast_types():
    """Lazily resolve pyslang.ast symbol classes on first elaborated-tree probe."""
    try:
        import pyslang.ast as _pa_ast
        return (
            getattr(_pa_ast, "Symbol", None),
            getattr(_pa_ast, "GenerateBlockArraySymbol", None),
            getattr(_pa_ast, "GenerateBlockSymbol", None),
            getattr(_pa_ast, "VariableSymbol", None),
            getattr(_pa_ast, "NetSymbol", None),
            getattr(_pa_ast, "ProceduralBlockSymbol", None),
            getattr(_pa_ast, "StatementBlockSymbol", None),
            frozenset(
                c for c in (
                    getattr(_pa_ast, "ContinuousAssignSymbol", None),
                    getattr(_pa_ast, "ParameterSymbol", None),
                    getattr(_pa_ast, "TypeParameterSymbol", None),
                    getattr(_pa_ast, "TypeAliasType", None),
                    getattr(_pa_ast, "PortSymbol", None),
                    getattr(_pa_ast, "MultiPortSymbol", None),
                    getattr(_pa_ast, "InstanceSymbol", None),
                    getattr(_pa_ast, "InstanceArraySymbol", None),
                    getattr(_pa_ast, "SubroutineSymbol", None),
                    getattr(_pa_ast, "GenvarSymbol", None),
                ) if c is not None
            ),
        )
    except Exception:
        return (None, None, None, None, None, None, None, frozenset())


def _walk_stmt_block_vars(blk, proc_map, target_name=None, _depth=0, _seen_blks=None):
    if blk is None or _depth > 16:
        return
    if _seen_blks is not None:
        _bid = id(blk)
        if _bid in _seen_blks:
            return
        _seen_blks[_bid] = blk
    try:
        members = list(blk)
    except TypeError:
        return
    _pa_sym, _, _, _pa_var, _, _, _pa_sblk, _ = _get_pa_ast_types()
    for bm in members:
        btp = type(bm)
        if btp is _pa_sblk:
            _walk_stmt_block_vars(bm, proc_map, target_name, _depth + 1, _seen_blks)
        elif btp is _pa_var:
            bnm = getattr(bm, "name", "") or ""
            if not bnm or (target_name is not None and bnm != target_name):
                continue
            prev = proc_map.get(bnm)
            if prev is None:
                proc_map[bnm] = bm
            else:
                proc_map[bnm] = _proc_sym_compat_pick(prev, bm)
        elif _pa_sym is None or not isinstance(bm, _pa_sym):
            bmk = str(getattr(bm, "kind", ""))
            if "StatementBlock" in bmk:
                _walk_stmt_block_vars(bm, proc_map, target_name, _depth + 1, _seen_blks)
            elif "Variable" in bmk:
                bnm = getattr(bm, "name", "") or ""
                if not bnm or (target_name is not None and bnm != target_name):
                    continue
                prev = proc_map.get(bnm)
                if prev is None:
                    proc_map[bnm] = bm
                else:
                    proc_map[bnm] = _proc_sym_compat_pick(prev, bm)
    sub_blocks = getattr(blk, "blocks", None)
    if sub_blocks:
        for sb in sub_blocks:
            _walk_stmt_block_vars(sb, proc_map, target_name, _depth + 1, _seen_blks)


def _iter_gen_array_slots(m):
    """Return instantiated GenerateBlock entries of a GenerateBlockArray."""
    entries = getattr(m, "entries", None)
    if entries is not None:
        return [s for s in entries if not getattr(s, "isUninstantiated", False)]
    _pa_sym, _, _pa_gb, _, _, _, _, _ = _get_pa_ast_types()
    out = []
    for s in m:
        if getattr(s, "isUninstantiated", False):
            continue
        stp = type(s)
        if stp is _pa_gb:
            out.append(s)
        elif _pa_sym is None or not isinstance(s, _pa_sym):
            sk = str(getattr(s, "kind", ""))
            if "GenerateBlock" in sk and "GenerateBlockArray" not in sk:
                out.append(s)
    return out


def _collect_proc_locals_into(scope, proc_map, target_name=None, _depth=0, _seen_blks=None):
    if scope is None or _depth > 16:
        return
    if _seen_blks is None:
        _seen_blks = {}
    try:
        members = list(scope)
    except TypeError:
        return
    _pa_sym, _pa_gba, _pa_gb, _, _, _pa_proc, _, _pa_skip = _get_pa_ast_types()
    for m in members:
        tp = type(m)
        if tp in _pa_skip:
            continue
        if tp is _pa_proc:
            for blk in (getattr(m, "blocks", None) or ()):
                _walk_stmt_block_vars(blk, proc_map, target_name, _depth + 1, _seen_blks)
        elif tp is _pa_gba:
            if getattr(m, "isUninstantiated", False):
                continue
            try:
                slots = _iter_gen_array_slots(m)
            except TypeError:
                continue
            for s in slots:
                _collect_proc_locals_into(s, proc_map, target_name, _depth + 1, _seen_blks)
        elif tp is _pa_gb:
            if getattr(m, "isUninstantiated", False):
                continue
            _collect_proc_locals_into(m, proc_map, target_name, _depth + 1, _seen_blks)
        elif _pa_sym is None or not isinstance(m, _pa_sym):
            mkind = str(getattr(m, "kind", ""))
            if "ProceduralBlock" in mkind:
                for blk in (getattr(m, "blocks", None) or ()):
                    _walk_stmt_block_vars(blk, proc_map, target_name, _depth + 1, _seen_blks)
            elif "GenerateBlockArray" in mkind:
                if getattr(m, "isUninstantiated", False):
                    continue
                try:
                    slots = _iter_gen_array_slots(m)
                except TypeError:
                    continue
                for s in slots:
                    _collect_proc_locals_into(s, proc_map, target_name, _depth + 1, _seen_blks)
            elif "GenerateBlock" in mkind:
                if getattr(m, "isUninstantiated", False):
                    continue
                _collect_proc_locals_into(m, proc_map, target_name, _depth + 1, _seen_blks)


def _find_elab_proc_local_deep(scope, name):
    proc_map = {}
    _collect_proc_locals_into(scope, proc_map, target_name=name)
    sym = proc_map.get(name)
    return None if (sym is None or sym is _PROC_CONFLICT) else sym


def _build_elab_symbol_index(body):
    """Single linear O(S) pass building (direct_map, arr_warn_map, proc_map) for `body`."""
    raw_proc = {}
    seen_blks = {}
    _pa_sym, _pa_gba, _pa_gb, _pa_var, _pa_net, _pa_proc, _, _pa_skip = _get_pa_ast_types()

    def _scan_all(scope, _depth=0):
        syms = {}
        warns = {}
        if scope is None or _depth > 16:
            return syms, warns
        try:
            members = list(scope)
        except TypeError:
            return syms, warns
        for m in members:
            tp = type(m)
            if tp in _pa_skip:
                continue
            if tp is _pa_var or tp is _pa_net:
                nm = getattr(m, "name", "")
                if nm and nm not in syms:
                    syms[nm] = m
            elif tp is _pa_proc:
                for blk in (getattr(m, "blocks", None) or ()):
                    _walk_stmt_block_vars(blk, raw_proc, None, _depth + 1, seen_blks)
            elif tp is _pa_gba:
                if getattr(m, "isUninstantiated", False):
                    continue
                try:
                    slots = _iter_gen_array_slots(m)
                except TypeError:
                    continue
                arr_name = str(getattr(m, "name", "")) or "<anon>"
                slot_hits = {}
                for s in slots:
                    csyms, cwarns = _scan_all(s, _depth + 1)
                    for nm, wlist in cwarns.items():
                        if nm not in syms:
                            warns.setdefault(nm, []).extend(wlist)
                    for nm, sym in csyms.items():
                        if nm not in syms:
                            slot_hits.setdefault(nm, []).append(sym)
                for nm, hits in slot_hits.items():
                    if nm in syms:
                        continue
                    widths = set()
                    for h in hits:
                        try:
                            widths.add(int(getattr(getattr(h, "type", None), "bitWidth", 0)))
                        except Exception:
                            widths.add(-1)
                    if len(widths) != 1 or -1 in widths:
                        warns.setdefault(nm, []).append((arr_name, sorted(widths)))
                        continue
                    syms[nm] = hits[0]
            elif tp is _pa_gb:
                if getattr(m, "isUninstantiated", False):
                    continue
                csyms, cwarns = _scan_all(m, _depth + 1)
                for nm, wlist in cwarns.items():
                    if nm not in syms:
                        warns.setdefault(nm, []).extend(wlist)
                for nm, sym in csyms.items():
                    if nm not in syms:
                        syms[nm] = sym
            elif _pa_sym is None or not isinstance(m, _pa_sym):
                mkind = str(getattr(m, "kind", ""))
                if "GenerateBlockArray" in mkind:
                    if getattr(m, "isUninstantiated", False):
                        continue
                    try:
                        slots = _iter_gen_array_slots(m)
                    except TypeError:
                        continue
                    arr_name = str(getattr(m, "name", "")) or "<anon>"
                    slot_hits = {}
                    for s in slots:
                        csyms, cwarns = _scan_all(s, _depth + 1)
                        for nm, wlist in cwarns.items():
                            if nm not in syms:
                                warns.setdefault(nm, []).extend(wlist)
                        for nm, sym in csyms.items():
                            if nm not in syms:
                                slot_hits.setdefault(nm, []).append(sym)
                    for nm, hits in slot_hits.items():
                        if nm in syms:
                            continue
                        widths = set()
                        for h in hits:
                            try:
                                widths.add(int(getattr(getattr(h, "type", None), "bitWidth", 0)))
                            except Exception:
                                widths.add(-1)
                        if len(widths) != 1 or -1 in widths:
                            warns.setdefault(nm, []).append((arr_name, sorted(widths)))
                            continue
                        syms[nm] = hits[0]
                elif "GenerateBlock" in mkind:
                    if getattr(m, "isUninstantiated", False):
                        continue
                    csyms, cwarns = _scan_all(m, _depth + 1)
                    for nm, wlist in cwarns.items():
                        if nm not in syms:
                            warns.setdefault(nm, []).extend(wlist)
                    for nm, sym in csyms.items():
                        if nm not in syms:
                            syms[nm] = sym
                elif "ProceduralBlock" in mkind:
                    for blk in (getattr(m, "blocks", None) or ()):
                        _walk_stmt_block_vars(blk, raw_proc, None, _depth + 1, seen_blks)
                elif "Variable" in mkind or "Net" in mkind:
                    nm = getattr(m, "name", "")
                    if nm and nm not in syms:
                        syms[nm] = m
        return syms, warns

    direct_map, arr_warn_map = _scan_all(body, 0)
    proc_map = {nm: sym for nm, sym in raw_proc.items() if sym is not _PROC_CONFLICT}
    return (direct_map, arr_warn_map, proc_map)


def _find_elab_symbol_deep(scope, name, _depth=0):
    """beta2: find a named Variable/Net symbol by descending through
    SELECTED generate blocks (`.find()` only sees direct members, so a
    generate-LOCAL decl like gen_map_reduce's `in_trans` is invisible and
    the width probe returned 1). GenerateBlockArray slots are searched with
    a bitWidth consistency guard across ALL hit slots: genvar-dependent
    dims (per-slot widths differing under one psig) keep the pre-fix path
    -- do not pick a slot, do not guess. Restricted to Variable/Net kinds
    so genvars/params/instances never shadow a signal probe."""
    if scope is None or _depth > 16:
        return None
    result = None
    try:
        members = list(scope)
    except TypeError:
        members = []
    _pa_sym, _pa_gba, _pa_gb, _pa_var, _pa_net, _, _, _pa_skip = _get_pa_ast_types()
    for m in members:
        tp = type(m)
        if tp in _pa_skip:
            continue
        if tp is _pa_gba:
            if getattr(m, 'isUninstantiated', False):
                continue
            try:
                slots = _iter_gen_array_slots(m)
            except TypeError:
                continue
            hits = [f for f in (_find_elab_symbol_deep(s, name, _depth + 1)
                                for s in slots) if f is not None]
            if not hits:
                continue
            widths = set()
            for h in hits:
                try:
                    widths.add(int(getattr(getattr(h, 'type', None),
                                           'bitWidth', 0)))
                except Exception:
                    widths.add(-1)
            if len(widths) != 1 or -1 in widths:
                _psig_warn_once(
                    ("arrwidth", str(getattr(m, 'name', '')) or '<anon>', name),
                    f"array-generate slots disagree on width of {name!r} "
                    f"({sorted(widths)}) -> width probe keeps pre-fix path")
                continue
            result = hits[0]
            break
        elif tp is _pa_gb:
            if getattr(m, 'isUninstantiated', False):
                continue
            found = _find_elab_symbol_deep(m, name, _depth + 1)
            if found is not None:
                result = found
                break
        elif tp is _pa_var or tp is _pa_net:
            if getattr(m, 'name', '') == name:
                result = m
                break
        elif _pa_sym is None or not isinstance(m, _pa_sym):
            mkind = str(getattr(m, 'kind', ''))
            if 'GenerateBlockArray' in mkind:
                if getattr(m, 'isUninstantiated', False):
                    continue
                try:
                    slots = _iter_gen_array_slots(m)
                except TypeError:
                    continue
                hits = [f for f in (_find_elab_symbol_deep(s, name, _depth + 1)
                                    for s in slots) if f is not None]
                if not hits:
                    continue
                widths = set()
                for h in hits:
                    try:
                        widths.add(int(getattr(getattr(h, 'type', None),
                                               'bitWidth', 0)))
                    except Exception:
                        widths.add(-1)
                if len(widths) != 1 or -1 in widths:
                    _psig_warn_once(
                        ("arrwidth", str(getattr(m, 'name', '')) or '<anon>', name),
                        f"array-generate slots disagree on width of {name!r} "
                        f"({sorted(widths)}) -> width probe keeps pre-fix path")
                    continue
                result = hits[0]
                break
            if 'GenerateBlock' in mkind:
                if getattr(m, 'isUninstantiated', False):
                    continue
                found = _find_elab_symbol_deep(m, name, _depth + 1)
                if found is not None:
                    result = found
                    break
            elif (getattr(m, 'name', '') == name
                  and ('Variable' in mkind or 'Net' in mkind)):
                result = m
                break
    if result is None and _depth == 0:
        result = _find_elab_proc_local_deep(scope, name)
    return result


# SCANCACHE (ledger 50.54) -- LDE_SCANCACHE_OFF=1 (read once at import; a
# bad value falls back to 0, cache on, with ONE loud WARNING naming it --
# the _env_flag01 idiom) restores the uncached scan on every call.
_SCANCACHE_OFF = _env_flag01("LDE_SCANCACHE_OFF", "SCANCACHE", "cache on")


def _find_elab_symbol_cached(body, name):
    """SCANCACHE (ledger 50.54): get_bit_width_from_elaborator's TOP-LEVEL
    _find_elab_symbol_deep(body, name), memoised per run in
    fo4_state._SCAN_CACHE. _BIT_WIDTH_CACHE is keyed by the full indexed
    path, so every new index of one generate-local array (accum_or[k])
    missed it and re-scanned the whole elaborated tree for the same name
    (find4_w64: 252 scans of 4 distinct inputs, ~80 % of the W31-off run's
    instructions). On cache miss, a single O(S) per-body symbol index
    (fo4_state._SCAN_BODY_INDEX) avoids O(N^2) rescans across many
    distinct generate-local names (KEEP-61-a) while resolving
    ProceduralBlock.blocks locals (KEEP-57).
    The census counts every call either way ([SCANCACHE] in cli.py; off:
    hits=0, misses=calls)."""
    stat = fo4_state._SCAN_CACHE_STAT
    stat[0] += 1
    if _SCANCACHE_OFF:
        return _find_elab_symbol_deep(body, name)
    key = (body, name)
    cache = fo4_state._SCAN_CACHE
    if key in cache:
        stat[1] += 1
        return cache[key]
    body_idx = fo4_state._SCAN_BODY_INDEX.get(body)
    if body_idx is None:
        body_idx = _build_elab_symbol_index(body)
        fo4_state._SCAN_BODY_INDEX[body] = body_idx
    direct_map, arr_warn_map, proc_map = body_idx
    for arr_name, widths in (arr_warn_map.get(name) or ()):
        _psig_warn_once(
            ("arrwidth", arr_name, name),
            f"array-generate slots disagree on width of {name!r} "
            f"({widths}) -> width probe keeps pre-fix path")
    sym = direct_map.get(name)
    if sym is None:
        sym = proc_map.get(name)
    cache[key] = sym
    return sym


def scancache_census_line(proc):
    """The per-process [SCANCACHE] line (cli.py: end of the run, beside the
    deep-find census, in the single run, every --shard-out worker and the
    --shard-merge process)."""
    calls, hits = fo4_state._SCAN_CACHE_STAT
    return ("[SCANCACHE] proc=%s state=%s calls=%d hits=%d misses=%d"
            % (proc, "off" if _SCANCACHE_OFF else "on", calls, hits,
               calls - hits))



def _w1_recover_width_body(inst_path, elaborator_inst_map):
    """W1 (step-10, 2026-07-06): on-demand recover a generate-nested / deferred
    instance's elaborated body for WIDTH probes. A deferred site never enters
    elab_inst_map (its regular body is None) and its beta2 psig-width body is
    only populated for psig-ACTIVE defs -- so a plain generate-collapsed
    submodule (e.g. form_nested's deep_unit) has no width body, its arith
    operands probe width 1, and arith bills at the collapsed width (8b add ->
    0.0, a silent UNDER-count). Recover the body by finding the longest
    ancestor prefix present in elab_inst_map (or the psig-width map) and
    deep-finding the descendant instance chain from it; cache in
    _PSIG_WIDTH_BODIES. WIDTH-ONLY: _PSIG_WIDTH_BODIES has a single reader
    (get_bit_width_from_elaborator), so this never touches psig resolution or
    connection mapping and cannot inflate the lazy-splice family. On-demand +
    cached -> the deep-find runs only for inst_paths actually width-probed.

    W22 A2 (W1/W2, ledger 44.x): a FAILED recovery used to be
    invisible to caching -- the same missing inst_path re-ran this entire
    loop (incl. every _find_elab_inst_deep call) on every probe that reached
    it. Two memos, both generation-stamped against fo4_state._W1_GENERATION
    (bumped at every elab_inst_map / _PSIG_WIDTH_BODIES write -- hierarchy.py
    :126, :132, and the positive-memo write below -- so a stale entry can
    never survive a map growth):
      - a NEGATIVE memo keyed by `inst_path` (this function's own miss);
      - a memo for the per-segment ancestor deep-find, keyed by the STRING
        pair (ancestor_path_so_far, seg) -- never id() (pyslang hands back a
        fresh wrapper per access to the same underlying node). The SAME
        (ancestor_path, seg) pair recurs across DIFFERENT target inst_paths
        that share a common prefix (e.g. probing top.a.b.c.x and
        top.a.b.c.y both walk (top.a, b) then (top.a.b, c)), which is
        exactly the case the width audit identified as reachable via
        struct-field / generate-array probes."""
    fo4_state._W22["w1_calls"] += 1
    fo4_state._w22_width_poll()
    _gen = fo4_state._W1_GENERATION[0]
    if fo4_state._W1_NEGATIVE_CACHE.get(inst_path) == _gen:
        return None
    ip = inst_path.split(".")
    for a in range(len(ip) - 1, 0, -1):
        anc = ".".join(ip[:a])
        anc_body = elaborator_inst_map.get(anc) or fo4_state._PSIG_WIDTH_BODIES.get(anc)
        if anc_body is None:
            continue
        body = anc_body
        ok = True
        cur_path = anc
        for seg in ip[a:]:
            next_path = f"{cur_path}.{seg}"
            _dfk = (cur_path, seg)
            _cached = fo4_state._W2_DEEPFIND_CACHE.get(_dfk)
            if _cached is not None and _cached[0] == _gen:
                found = _cached[1]
            else:
                found = _find_elab_inst_deep(body, seg, _owner_path=next_path)
                _cur_alts = fo4_state._SITEFOLD_ALT_BODIES.get(cur_path)
                if _cur_alts:
                    _extra_insts = []
                    for _ab in _cur_alts:
                        _find_all_elab_insts_deep(_ab, seg, _out=_extra_insts, _owner_path=next_path)
                    if _extra_insts:
                        if found is None:
                            _ranked_extra = _rank_and_dedup_inst_bodies(_extra_insts)
                            if _ranked_extra:
                                _r0_sig = _body_visit_sig(_ranked_extra[0])
                                for _ei in _extra_insts:
                                    _eb = getattr(_ei, "body", None)
                                    if _eb is not None and _body_visit_sig(_eb) == _r0_sig:
                                        found = _ei
                                        break
                                if len(_ranked_extra) > 1:
                                    _merge_sitefold_alt_bodies(
                                        next_path, _ranked_extra[1:], primary_body=_ranked_extra[0],
                                    )
                        else:
                            _merge_sitefold_alt_bodies(
                                next_path,
                                [getattr(_ei, "body", None) for _ei in _extra_insts],
                                primary_body=getattr(found, "body", None),
                            )
                _gen = fo4_state._W1_GENERATION[0]
                fo4_state._W2_DEEPFIND_CACHE[_dfk] = (_gen, found)
            if found is None:
                ok = False; break
            try:
                body = getattr(found, "body")
            except Exception:
                ok = False; break
            if body is None:
                ok = False; break
            cur_path = next_path
        if ok and body is not None:
            fo4_state._PSIG_WIDTH_BODIES[inst_path] = body
            fo4_state._W1_GENERATION[0] += 1
            return body
    fo4_state._W1_NEGATIVE_CACHE[inst_path] = _gen
    return None


def _all_width_bodies(inst_path, elaborator_inst_map, primary_body=None):
    """Return deduplicated (primary_body, ...) tuple of all live bodies for `inst_path`."""
    if primary_body is None:
        primary_body = elaborator_inst_map.get(inst_path)
        if primary_body is None:
            primary_body = fo4_state._PSIG_WIDTH_BODIES.get(inst_path)
        if primary_body is None:
            primary_body = _w1_recover_width_body(inst_path, elaborator_inst_map)
    if primary_body is None:
        return ()
    _pdefn = getattr(primary_body, "definition", None)
    _pdname = getattr(_pdefn, "name", "") if _pdefn is not None else ""
    _alts = fo4_state._SITEFOLD_ALT_BODIES.get(inst_path)
    _path_bodies = fo4_state._PATH_PSIG_BODIES.get((inst_path, _pdname)) if _pdname else None
    if not _alts and (not _path_bodies or len(_path_bodies) <= 1):
        return (primary_body,)
    _gen = fo4_state._W1_GENERATION[0]
    _ckey = (inst_path, _pdname)
    _cached = fo4_state._ALL_WIDTH_BODIES_CACHE.get(_ckey)
    if _cached is not None and _cached[0] == _gen:
        return _cached[1]
    out = [primary_body]
    seen = {_body_visit_sig(primary_body)}
    for _src in (_alts or (), _path_bodies or ()):
        for _b in _src:
            if _b is None:
                continue
            if _pdname:
                _bdn = getattr(getattr(_b, "definition", None), "name", "")
                if _bdn and _bdn != _pdname:
                    continue
            _sig = _body_visit_sig(_b)
            if _sig not in seen:
                seen.add(_sig)
                out.append(_b)
    res = tuple(out)
    fo4_state._ALL_WIDTH_BODIES_CACHE[_ckey] = (_gen, res)
    return res


def _inst_params(inst_path, elaborator_inst_map):
    """W23-C (ledger 45.0 part C): {name: int} of ALL parameters elaborated
    for the instance at inst_path -- header AND body localparams alike (via
    ast_extract._int_params_of_body on the SAME body the width ladder
    resolves). Fixes the module-default TEXT fold's blindness to an
    instance override: `localparam int WP = $clog2(NEnts)` is
    $clog2-unresolvable from syntax text alone (ast_extract.
    extract_param_values / _eval_const_int have no $clog2 support, by
    design -- extending them would move the mux-classifier goldens, U2
    risk (b)), but pyslang has ALREADY elaborated it per instance; this
    reads that elaborated VALUE, never re-derives it.

    Reuses the EXACT width-body ladder _w1_recover_width_body documents
    (elab_inst_map -> _PSIG_WIDTH_BODIES -> on-demand deep-find recovery)
    -- a pure READ, never grows elab_inst_map / _PSIG_WIDTH_BODIES itself
    beyond what that ladder already does. Positive results are cached
    without a generation check on HIT (a found body's parameter VALUES are
    permanent -- the same reasoning that makes _BIT_WIDTH_CACHE itself
    ungated on read); a miss is negative-memoed at the CURRENT generation
    so a LATER elab_inst_map / _PSIG_WIDTH_BODIES growth (on-demand
    recovery elsewhere) can unlock a retry, exactly like
    _W1_NEGATIVE_CACHE. Keyed by inst_path STRING, never id() (pyslang
    hands back a fresh wrapper per access). Returns {} (never None) on any
    miss, so callers can .update() it unconditionally."""
    _cached = fo4_state._INST_PARAMS.get(inst_path)
    if _cached is not None:
        return _cached[1]
    _gen = fo4_state._W1_GENERATION[0]
    if fo4_state._INST_PARAMS_NEG.get(inst_path) == _gen:
        return {}
    body = elaborator_inst_map.get(inst_path)
    if body is None:
        body = fo4_state._PSIG_WIDTH_BODIES.get(inst_path)
    if body is None:
        body = _w1_recover_width_body(inst_path, elaborator_inst_map)
    if body is None:
        fo4_state._INST_PARAMS_NEG[inst_path] = _gen
        return {}
    vals = _int_params_of_body(body)
    fo4_state._INST_PARAMS[inst_path] = (fo4_state._W1_GENERATION[0], vals)
    if vals:
        fo4_state._INST_OVERLAY_RESOLVED_NAMES.update(vals)
        # W24-C (hygiene C.i): stamp the instance body's OWN defining-module
        # name here (the one place _int_params_of_body used to derive it,
        # for its now-removed whole-body census mark) so the three overlay
        # plug points can attribute a successful BY-NAME lookup to
        # (module, name) via fo4_state._census_mark_overlay.
        _defn = getattr(body, "definition", None)
        _mod = str(getattr(_defn, "name", "") or "") if _defn is not None else ""
        if _mod:
            fo4_state._INST_PARAMS_MOD[inst_path] = _mod
    return vals


def _inst_all_params(inst_path, elaborator_inst_map):
    """Return tuple of non-empty elaborated param dicts across all live slot bodies at `inst_path`."""
    _gen = fo4_state._W1_GENERATION[0]
    _cached = fo4_state._INST_ALL_PARAMS_CACHE.get(inst_path)
    if _cached is not None and _cached[0] == _gen:
        return _cached[1]
    ov0 = _inst_params(inst_path, elaborator_inst_map)
    primary_body = elaborator_inst_map.get(inst_path) or fo4_state._PSIG_WIDTH_BODIES.get(inst_path)
    if primary_body is None:
        res = (ov0,) if ov0 else ()
        fo4_state._INST_ALL_PARAMS_CACHE[inst_path] = (fo4_state._W1_GENERATION[0], res)
        return res
    bodies = _all_width_bodies(inst_path, elaborator_inst_map, primary_body)
    if len(bodies) <= 1:
        res = (ov0,) if ov0 else ()
    else:
        res = tuple(v for v in (ov0, *(_int_params_of_body(b) for b in bodies[1:])) if v)
    fo4_state._INST_ALL_PARAMS_CACHE[inst_path] = (fo4_state._W1_GENERATION[0], res)
    return res


def _b4_record(path, site, exc=None):
    """B4 (W2-C2, ruled): a width-probe failure is RECORDED (dedup by path)
    instead of silently cached as width-1; the caller still gets 1 for THIS
    walk (explicit-unknown) but the run ends with an ERROR list + non-zero
    exit when any genuine failure was collected (batch-collect fail-loud:
    one run surfaces every site, not just the first)."""
    rec = fo4_state._DIAG_B4
    if path in rec["paths"]:
        return
    rec["paths"].add(path)
    rec["by_site"][site] = rec["by_site"].get(site, 0) + 1
    if len(rec["samples"]) < 20:
        rec["samples"].append((path, site, repr(exc)[:80] if exc else ""))


def get_bit_width_from_elaborator(elaborator_inst_map, absolute_path):
    """Resolve the bit width of `absolute_path` (inst.path.signal[.field]) from
    the ELABORATED tree: try the deepest instance-path split first, find the
    member symbol (deep-find for generate-locals; W1 on-demand body recovery
    for deferred sites), drill packed-struct/array member types, return
    int(type.bitWidth). Results cached in fo4_state._BIT_WIDTH_CACHE for the
    run. FAILURE PATHS DEFAULT TO 1 (the documented W1-family under-count
    surface; see the width-default inventory in the f105bf1 code review) --
    callers bill arithmetic at that width."""
    if not absolute_path:
        fo4_state._LAST_WIDTH_DEFAULTED[0] = True
        return 1
    cached = fo4_state._BIT_WIDTH_CACHE.get(absolute_path)
    if cached is not None:
        # W8-W1: a cached value keeps its provenance -- a cached DEFAULT is
        # still a default, otherwise the second reader of the same name would
        # look resolved.
        fo4_state._LAST_WIDTH_DEFAULTED[0] = (
            absolute_path in fo4_state._WIDTH_DEFAULTED_NAMES)
        # W22 A2 (W3, ledger 44.x): three exits below (minted-dotted
        # member / B4 member-drill / split-exception) are cached here for
        # the FIRST time -- they used to re-run the whole split loop (incl.
        # every W1 ancestor deep-find) on EVERY probe of the same path. Their
        # per-call diagnostic counters must still bump once per CALL, not
        # once per unique path, so the exact bump is replayed here from a
        # tag stored alongside the cache entry. _b4_record is deliberately
        # NOT re-invoked: it dedups by path internally (its own `if path in
        # rec["paths"]: return` guard), so calling it again would already be
        # a no-op -- the ONLY visible effect of a repeat visit is the
        # per-call counter, which this replays exactly.
        _replay = fo4_state._WIDTH_CACHE_REPLAY.get(absolute_path)
        if _replay == "minted_dotted":
            _rrec = fo4_state._DIAG_B4
            _rrec["minted_dotted"][0] += 1
            _rrec["minted_dotted_paths"].add(absolute_path)
            if len(_rrec["minted_dotted_samples"]) < 8:
                _rrec["minted_dotted_samples"].append(absolute_path)
        elif _replay == "crash":
            fo4_state._DIAG_WIDTH_UNRES["crash"] += 1
        return cached
    fo4_state._LAST_WIDTH_DEFAULTED[0] = False

    # W23-C: capture a trailing RANGE group's raw text (if any) BEFORE the
    # generic bracket-stripping loop below discards it -- the only evidence
    # available if the slice needs a retry against the instance parameter
    # overlay further down. None when the path doesn't end in a `[a:b]`
    # range (a plain index, or no bracket at all).
    _m_trail = _TRAIL_RANGE_RE.search(absolute_path)
    _trail_range_text = _m_trail.group(1) if _m_trail else None

    # Strip balanced top-level [...] selector groups so inner brackets inside
    # index expressions (e.g. m[s[0]]) do not over-count array nesting or
    # falsely set saw_range_group (KEEP-58).
    cleaned, nesting, saw_range_group = strip_top_level_brackets(absolute_path)
    parts = cleaned.split(".")
    if len(parts) < 2:
        # bare (un-prefixed) name: a name-form miss, not a probe failure --
        # counted separately, still cached (B4 keeps this site non-fatal).
        fo4_state._DIAG_B4["bare_name"][0] += 1
        fo4_state._DIAG_WIDTH_UNRES["bare"] += 1          # W8-W1
        fo4_state._WIDTH_DEFAULTED_NAMES.add(absolute_path)
        fo4_state._LAST_WIDTH_DEFAULTED[0] = True
        fo4_state._BIT_WIDTH_CACHE[absolute_path] = 1
        return 1

    # Try the deepest matching instance path first; remaining parts are member names
    # that we walk via the canonical type (handles packed struct/union fields).
    _b4_last_exc = None
    for split_at in range(len(parts) - 1, 0, -1):
        inst_path = ".".join(parts[:split_at])
        member_path = parts[split_at:]
        body = elaborator_inst_map.get(inst_path)
        if body is None:
            # beta2: deferred-chain sites never enter elab_inst_map (their
            # regular body is None); the deep-found psig body is the SAME
            # elaborated body eager composition would have used -- exact
            # types/params for the width probe.
            body = fo4_state._PSIG_WIDTH_BODIES.get(inst_path)
        if body is None:
            # W1 (step-10): non-psig-active generate-nested site -> recover the
            # width body on demand (see _w1_recover_width_body).
            body = _w1_recover_width_body(inst_path, elaborator_inst_map)
        if body is None: continue
        _bodies = _all_width_bodies(inst_path, elaborator_inst_map, body)
        if len(_bodies) > 1:
            _exact_hits = []
            _def_hits = []
            _minted_hit = False
            _drill_hit = False
            _mb_exc = None
            _mb_slice_a_t = _mb_slice_b_t = None
            _mb_slice_any_a = _mb_slice_any_b = False
            _mb_slice_hit = False
            if len(member_path) == 1 and nesting == 0:
                _m0 = member_path[0]
                for _mb in _bodies:
                    try:
                        sym = _mb.find(_m0)
                        if sym is None:
                            sym = _find_elab_symbol_cached(_mb, _m0)
                        if sym is None:
                            continue
                        t = getattr(sym, "type", None)
                        if t is None:
                            continue
                        bw = getattr(t, "bitWidth", None)
                        if bw is not None:
                            _exact_hits.append((int(bw), None))
                        else:
                            _def_hits.append((1, "no_bitwidth_attr"))
                    except Exception as _b4e:
                        _mb_exc = _b4e
                        continue
            else:
                for _mb in _bodies:
                    try:
                        sym = _mb.find(member_path[0])
                        if sym is None:
                            sym = _find_elab_symbol_cached(_mb, member_path[0])
                        if sym is None:
                            continue
                        t = getattr(sym, "type", None)
                        if t is None:
                            continue
                        remaining_nesting = nesting
                        _mb_fail = None
                        for nm in member_path[1:]:
                            ct = getattr(t, "canonicalType", t)
                            while True:
                                is_array = (getattr(ct, "isPackedArray", False)
                                            or getattr(ct, "isUnpackedArray", False))
                                if not is_array: break
                                elem = (getattr(ct, "arrayElementType", None)
                                        or getattr(ct, "elementType", None))
                                if elem is None: break
                                if remaining_nesting > 0:
                                    remaining_nesting -= 1
                                t = elem
                                ct = getattr(t, "canonicalType", t)
                            found = False
                            try:
                                for m in ct:
                                    if getattr(m, "name", "") == nm:
                                        t = getattr(m, "type", t)
                                        found = True
                                        break
                            except Exception:
                                pass
                            if not found:
                                _mb_fail = "minted_dotted" if nm.isdigit() else "member_drill"
                                break
                        if _mb_fail == "minted_dotted":
                            _minted_hit = True
                            continue
                        if _mb_fail == "member_drill":
                            _drill_hit = True
                            continue
                        _nest_break = False
                        for _ in range(remaining_nesting):
                            ct = getattr(t, "canonicalType", t)
                            elem = (getattr(ct, "arrayElementType", None) or getattr(ct, "elementType", None)
                                    or getattr(t, "arrayElementType", None) or getattr(t, "elementType", None))
                            if elem is None:
                                _bw = getattr(ct, "bitWidth", None)
                                if _bw is None:
                                    _bw = getattr(t, "bitWidth", None)
                                if (not saw_range_group
                                        and _bw is not None and int(_bw) >= 1 and (
                                        getattr(ct, "isIntegral", False)
                                        or getattr(t, "isIntegral", False))):
                                    t = None
                                    break
                                _nest_break = True
                                break
                            t = elem
                        if _nest_break:
                            _ov_w = None
                            _ov_meta = None
                            if _trail_range_text is not None:
                                _ov = _int_params_of_body(_mb)
                                if _ov:
                                    _coll = fo4_state._PARAM_COLLISION_DEFAULTED
                                    _pm = ({k: v for k, v in (fo4_state._GLOBAL_PARAM_VALUES or {}).items()
                                            if k not in _coll and k.rsplit(".", 1)[-1] not in _coll}
                                           if _coll else dict(fo4_state._GLOBAL_PARAM_VALUES or {}))
                                    _pm.update(_ov)
                                    _range_text = _trail_range_text
                                    if inst_path:
                                        _range_text = _range_text.replace(inst_path + ".", "")
                                    _a_t, _, _b_t = _range_text.partition(":")
                                    _a = _r3_eval(_a_t, _pm)
                                    _b = _r3_eval(_b_t, _pm)
                                    _mb_slice_a_t, _mb_slice_b_t = _a_t, _b_t
                                    if _a is not None:
                                        _mb_slice_any_a = True
                                    if _b is not None:
                                        _mb_slice_any_b = True
                                    if _a is not None and _b is not None:
                                        _mb_slice_hit = True
                                        _ov_w = abs(_a - _b) + 1
                                        _ov_meta = (_ov, _a_t, _b_t)
                            if _ov_w is not None:
                                _exact_hits.append((_ov_w, _ov_meta))
                                continue
                            _def_w = int(getattr(t, "bitWidth", 1)) if t is not None else 1
                            _def_hits.append((_def_w, "nesting_break"))
                            continue
                        if t is None:
                            _exact_hits.append((1, None))
                            continue
                        if not hasattr(t, "bitWidth"):
                            _def_hits.append((1, "no_bitwidth_attr"))
                            continue
                        _exact_hits.append((int(getattr(t, "bitWidth", 1)), None))
                    except Exception as _b4e:
                        _mb_exc = _b4e
                        continue
            if _mb_slice_a_t is not None:
                _w25_mod = fo4_state._INST_PARAMS_MOD.get(inst_path)
                if _w25_mod:
                    _mb_pair_unres = (not _mb_slice_hit and _mb_slice_any_a and _mb_slice_any_b)
                    fo4_state._census_record_ref(
                        fo4_state._PARAM_REF_WIDTH, "elab-slice",
                        _w25_mod, _mb_slice_a_t, not _mb_slice_any_a or _mb_pair_unres)
                    fo4_state._census_record_ref(
                        fo4_state._PARAM_REF_WIDTH, "elab-slice",
                        _w25_mod, _mb_slice_b_t, not _mb_slice_any_b or _mb_pair_unres)
            if _exact_hits:
                _best_w, _best_meta = max(_exact_hits, key=lambda pair: (pair[0], pair[1] is not None))
                fo4_state._BIT_WIDTH_CACHE[absolute_path] = _best_w
                if _best_meta is not None:
                    _b_ov, _b_at, _b_bt = _best_meta
                    fo4_state._census_mark_overlay(
                        _b_ov, inst_path,
                        fo4_state._IDENT_RE.findall(_b_at) + fo4_state._IDENT_RE.findall(_b_bt))
                    if fo4_state._WIDTH_DUMP is not None:
                        fo4_state._WDUMP_RECORDS.append({
                            "class": "slice-from-instance-params",
                            "op": "",
                            "operand": absolute_path,
                            "operand_base": inst_path,
                            "select": _trail_range_text,
                            "scope": inst_path,
                            "leaf": member_path[-1] if member_path else "",
                            "lhs": fo4_state._WDUMP_ENDPOINT[0],
                            "endpoint": fo4_state._WDUMP_ENDPOINT[0],
                            "billed_width": int(_best_w),
                            "billed_cost": 0.0,
                            "via": "inst-param-overlay",
                        })
                return _best_w
            if _def_hits:
                _best_w, _best_tag = max(_def_hits, key=lambda pair: pair[0])
                fo4_state._DIAG_WIDTH_UNRES[_best_tag] += 1
                fo4_state._WIDTH_DEFAULTED_NAMES.add(absolute_path)
                fo4_state._LAST_WIDTH_DEFAULTED[0] = True
                fo4_state._BIT_WIDTH_CACHE[absolute_path] = _best_w
                return _best_w
            if _minted_hit and not _drill_hit:
                _rec = fo4_state._DIAG_B4
                _rec["minted_dotted"][0] += 1
                _rec["minted_dotted_paths"].add(absolute_path)
                if len(_rec["minted_dotted_samples"]) < 8:
                    _rec["minted_dotted_samples"].append(absolute_path)
                fo4_state._WIDTH_DEFAULTED_NAMES.add(absolute_path)
                fo4_state._LAST_WIDTH_DEFAULTED[0] = True
                fo4_state._BIT_WIDTH_CACHE[absolute_path] = 1
                fo4_state._WIDTH_CACHE_REPLAY[absolute_path] = "minted_dotted"
                return 1
            if _drill_hit:
                _b4_record(absolute_path, "member-drill")
                fo4_state._DIAG_WIDTH_UNRES["crash"] += 1
                fo4_state._WIDTH_DEFAULTED_NAMES.add(absolute_path)
                fo4_state._LAST_WIDTH_DEFAULTED[0] = True
                fo4_state._BIT_WIDTH_CACHE[absolute_path] = 1
                fo4_state._WIDTH_CACHE_REPLAY[absolute_path] = "crash"
                return 1
            if _mb_exc is not None:
                _b4_last_exc = _mb_exc
            continue
        try:
            sym = body.find(member_path[0])
            if sym is None:
                # beta2: generate-local decl (find only sees direct members).
                # SCANCACHE (ledger 50.54): memoised per run by (body, name).
                sym = _find_elab_symbol_cached(body, member_path[0])
            if sym is None: continue
            t = getattr(sym, "type", None)
            if t is None: continue
            remaining_nesting = nesting
            for nm in member_path[1:]:
                ct = getattr(t, "canonicalType", t)
                # Drill past array dimensions before searching for a struct
                # member. `arr[idx].reenc_opc` strips its `[idx]` group into
                # `nesting` and resolves `arr` to `cmd_t$[N]`; to locate the
                # `reenc_opc` field we must unwrap the array to its element
                # type first. Without this the member lookup iterates the
                # array type (not iterable for unpacked) and the resolver
                # would fall back to the parent struct's full width.
                while True:
                    is_array = (getattr(ct, "isPackedArray", False)
                                or getattr(ct, "isUnpackedArray", False))
                    if not is_array: break
                    elem = (getattr(ct, "arrayElementType", None)
                            or getattr(ct, "elementType", None))
                    if elem is None: break
                    if remaining_nesting > 0:
                        remaining_nesting -= 1
                    t = elem
                    ct = getattr(t, "canonicalType", t)
                found = False
                try:
                    for m in ct:
                        if getattr(m, "name", "") == nm:
                            t = getattr(m, "type", t)
                            found = True
                            break
                except Exception:
                    pass
                if not found:
                    if nm.isdigit():
                        # W18b (ruled 2026-08-23): a dot-DIGIT member segment
                        # is a MINTED POSITIONAL ARTEFACT -- a TOOL DEFECT,
                        # not a design shape (real RTL reads named fields,
                        # not ".0"). Producer root-caused and reproduced
                        # locally:
                        # _substitute_idents' generic tail recurses into
                        # ScopedName RIGHT legs, so a member leaf whose name
                        # collides with a function local/formal is replaced
                        # by that local's VALUE node -- and an uninitialized
                        # local's placeholder is IntegerLiteral "0"
                        # (_process_stmt_inline), rendering the leaf as
                        # ".0". W19 fixes the producer; until then the
                        # class is LOUD-but-nonfatal: counted + sampled on
                        # the [B4] line, DEFAULT provenance, width stays
                        # explicit-unknown 1 -- numerically identical to
                        # the fatal branch and to the pre-W18 default. A
                        # genuinely absent NON-numeric member still falls
                        # through to _b4_record and exits 2 (negative
                        # witness: w18b_dot0 gate pair).
                        _rec = fo4_state._DIAG_B4
                        _rec["minted_dotted"][0] += 1
                        _rec["minted_dotted_paths"].add(absolute_path)
                        if len(_rec["minted_dotted_samples"]) < 8:
                            _rec["minted_dotted_samples"].append(absolute_path)
                        fo4_state._WIDTH_DEFAULTED_NAMES.add(absolute_path)
                        fo4_state._LAST_WIDTH_DEFAULTED[0] = True
                        # W22 A2 (W3): this exit is a pure function of
                        # (absolute_path, frozen elab state) during the delay
                        # walk -- now cached, with a replay tag so the counter
                        # bumps above still fire once per CALL (see the
                        # cache-hit block near the top of this function).
                        fo4_state._BIT_WIDTH_CACHE[absolute_path] = 1
                        fo4_state._WIDTH_CACHE_REPLAY[absolute_path] = "minted_dotted"
                        return 1
                    # B4: member drill failed on a RESOLVED symbol -- genuine
                    # probe failure; record, return explicit-unknown for this
                    # walk. W22 A2 (W3): the outcome is a pure
                    # function of (absolute_path, frozen elab state) during
                    # the delay walk (the original "do NOT cache" comment
                    # predates that determinism proof -- it was never about
                    # correctness, only that nobody had shown it safe), so it
                    # is now cached too, with the "crash" replay tag so
                    # _DIAG_WIDTH_UNRES["crash"] still bumps once per CALL.
                    _b4_record(absolute_path, "member-drill")
                    fo4_state._DIAG_WIDTH_UNRES["crash"] += 1      # W8-W1
                    fo4_state._WIDTH_DEFAULTED_NAMES.add(absolute_path)
                    fo4_state._LAST_WIDTH_DEFAULTED[0] = True
                    fo4_state._BIT_WIDTH_CACHE[absolute_path] = 1
                    fo4_state._WIDTH_CACHE_REPLAY[absolute_path] = "crash"
                    return 1
            _nest_break = False
            for _ in range(remaining_nesting):
                ct = getattr(t, "canonicalType", t)
                elem = (getattr(ct, "arrayElementType", None) or getattr(ct, "elementType", None)
                        or getattr(t, "arrayElementType", None) or getattr(t, "elementType", None))
                if elem is None:
                    # W18 Family-D collateral (measured on w8w2_litneg): a
                    # TRAILING select on an ENUM / packed-struct typed leaf
                    # has no arrayElementType, so this loop used to break
                    # and return the leaf's FULL width -- a bit-select of
                    # nt_t billed 2 instead of 1. An integral leaf with a
                    # remaining bracket group IS a bit-select (enums and
                    # packed structs select down to bits exactly like the
                    # plain packed vector whose element unwrap already
                    # lands at 1). Range-selects on such leaves also land
                    # here and also return 1 -- same contract as the
                    # existing vector path, where callers run
                    # _part_select_width BEFORE this probe.
                    _bw = getattr(ct, "bitWidth", None)
                    if _bw is None:
                        _bw = getattr(t, "bitWidth", None)
                    if (not saw_range_group
                            and _bw is not None and int(_bw) >= 1 and (
                            getattr(ct, "isIntegral", False)
                            or getattr(t, "isIntegral", False))):
                        # All groups are plain selects: a remaining group
                        # on an integral leaf is a bit-select -> 1,
                        # MEASURED. Any range group anywhere in the path
                        # falls through to _nest_break instead: the leaf
                        # width is then an OVER-safe upper bound (a slice
                        # is a subset of its leaf) and the DEFAULT flags
                        # stay set, exactly the pre-W18 contract.
                        t = None            # sentinel: resolved to 1 bit
                        break
                    _nest_break = True
                    break
                t = elem
            # W8-R1: two evidence-free exits that used to look like clean
            # resolutions -- a type with no bitWidth attribute silently
            # became width 1, and an array-unwrap that ran out of element
            # types left `t` at the wrong level. Both are counted and the
            # DEFAULT one is flagged so nothing downstream certifies it.
            # W8-W1b (ruled): every default-to-1 surface is counted, and the
            # ones that CACHE must carry provenance exactly as the probe's
            # own branches do -- otherwise the second reader of the name sees
            # a clean resolution. Instrumented even though the corpus count
            # is 0: "corpus-zero" has twice failed as evidence of absence
            # (synthetic fixture depth 21 vs large design 762; synthetic SUSPECT 0 vs real 80).
            if _nest_break:
                # W23-C (ledger 45.0 part C): a range group was stripped
                # from the LAST segment (_trail_range_text) -- before
                # defaulting to the leaf's full width, retry the slice
                # against THIS OPERAND's own instance-scoped parameter
                # overlay (module-default table layered UNDER the
                # ELABORATED values at inst_path), so an instance override
                # (e.g. WPhysPtr = $clog2(NEnts) at a NEnts=16 site) wins
                # over the syntax-default text fold that left it
                # unresolved. NEVER guesses: any unresolved identifier in
                # the range text (or no body for inst_path) falls straight
                # through to the DEFAULT below, UNCHANGED.
                _ov_w = None
                if _trail_range_text is not None:
                    _ov = _inst_params(inst_path, elaborator_inst_map)
                    if _ov:
                        _coll = fo4_state._PARAM_COLLISION_DEFAULTED
                        _pm = ({k: v for k, v in (fo4_state._GLOBAL_PARAM_VALUES or {}).items()
                                if k not in _coll and k.rsplit(".", 1)[-1] not in _coll}
                               if _coll else dict(fo4_state._GLOBAL_PARAM_VALUES or {}))
                        _pm.update(_ov)
                        # prefix_identifiers prepends inst_path onto EVERY
                        # identifier in the RHS subtree, including ones
                        # inside a bracket-select ('WP' -> 'top.u16.WP') --
                        # strip it so _r3_eval's bare \w+ lookup matches the
                        # overlay's bare-name keys (same fix _eval_const_int
                        # already applies via its own leaf-strip fallback).
                        _range_text = _trail_range_text
                        if inst_path:
                            _range_text = _range_text.replace(inst_path + ".", "")
                        _a_t, _, _b_t = _range_text.partition(":")
                        _a = _r3_eval(_a_t, _pm)
                        _b = _r3_eval(_b_t, _pm)
                        # W25-C (ledger 47.2 part C): census reference
                        # recording -- module via the SAME _INST_PARAMS_MOD
                        # stamp _census_mark_overlay below reads (only
                        # recorded once there is an overlay to attempt
                        # against; an empty overlay means this site never
                        # even tries, matching plug-point B's "legitimately
                        # empty, not a key mismatch" finding).
                        _w25_mod = fo4_state._INST_PARAMS_MOD.get(inst_path)
                        if _w25_mod:
                            fo4_state._census_record_ref(
                                fo4_state._PARAM_REF_WIDTH, "elab-slice",
                                _w25_mod, _a_t, _a is None)
                            fo4_state._census_record_ref(
                                fo4_state._PARAM_REF_WIDTH, "elab-slice",
                                _w25_mod, _b_t, _b is None)
                        if _a is not None and _b is not None:
                            _ov_w = abs(_a - _b) + 1
                            # W24-C (hygiene C.i): census-mark by name, only
                            # the identifiers THIS successful eval actually
                            # consumed FROM the overlay (never the global
                            # table _pm also carries).
                            fo4_state._census_mark_overlay(
                                _ov, inst_path,
                                fo4_state._IDENT_RE.findall(_a_t)
                                + fo4_state._IDENT_RE.findall(_b_t))
                if _ov_w is not None:
                    fo4_state._BIT_WIDTH_CACHE[absolute_path] = _ov_w
                    if fo4_state._WIDTH_DUMP is not None:
                        fo4_state._WDUMP_RECORDS.append({
                            "class": "slice-from-instance-params",
                            "op": "",
                            "operand": absolute_path,
                            "operand_base": inst_path,
                            "select": _trail_range_text,
                            "scope": inst_path,
                            "leaf": member_path[-1] if member_path else "",
                            "lhs": fo4_state._WDUMP_ENDPOINT[0],
                            "endpoint": fo4_state._WDUMP_ENDPOINT[0],
                            "billed_width": int(_ov_w),
                            "billed_cost": 0.0,
                            "via": "inst-param-overlay",
                        })
                    return _ov_w
                fo4_state._DIAG_WIDTH_UNRES["nesting_break"] += 1
                fo4_state._WIDTH_DEFAULTED_NAMES.add(absolute_path)
                fo4_state._LAST_WIDTH_DEFAULTED[0] = True
            if t is None:
                # W18: integral-leaf bit-select resolved above -- a MEASURED
                # 1, not a default (no provenance flag).
                fo4_state._BIT_WIDTH_CACHE[absolute_path] = 1
                return 1
            if not hasattr(t, "bitWidth"):
                fo4_state._DIAG_WIDTH_UNRES["no_bitwidth_attr"] += 1
                fo4_state._WIDTH_DEFAULTED_NAMES.add(absolute_path)
                fo4_state._LAST_WIDTH_DEFAULTED[0] = True
            w = int(getattr(t, "bitWidth", 1))
            fo4_state._BIT_WIDTH_CACHE[absolute_path] = w
            return w
        except Exception as _b4e:
            _b4_last_exc = _b4e
            continue
    # B4: every instance-path split exhausted without resolving a symbol.
    # A miss here is routinely SPECULATIVE (probes on non-signal names), so
    # this site records ONLY when a split raised (genuine resolution crash);
    # the plain not-found miss keeps the old cached width-1 behavior.
    if _b4_last_exc is not None:
        _b4_record(absolute_path, "split-exception", _b4_last_exc)
        fo4_state._DIAG_WIDTH_UNRES["crash"] += 1              # W8-W1
        fo4_state._WIDTH_DEFAULTED_NAMES.add(absolute_path)
        fo4_state._LAST_WIDTH_DEFAULTED[0] = True
        # W22 A2 (W3): same determinism argument as the member-drill
        # exit above -- now cached, "crash" replay tag.
        fo4_state._BIT_WIDTH_CACHE[absolute_path] = 1
        fo4_state._WIDTH_CACHE_REPLAY[absolute_path] = "crash"
        return 1
    fo4_state._DIAG_WIDTH_UNRES["notfound"] += 1               # W8-W1
    fo4_state._WIDTH_DEFAULTED_NAMES.add(absolute_path)
    fo4_state._LAST_WIDTH_DEFAULTED[0] = True
    fo4_state._BIT_WIDTH_CACHE[absolute_path] = 1
    return 1


def _find_in_elab_recursive(body, sig_name, depth=0, depth_limit=8):
    """Search `body.find(sig_name)` and, on miss, recurse into any member that
    has a body of its own (generate blocks, GenerateBlockArray children, sub-
    instances). Genvars inside generate scopes are NOT visible at the parent
    body's top, so a flat `body.find` misses them; this helper recovers them."""
    if depth > depth_limit: return None
    try:
        sym = body.find(sig_name)
        if sym is not None: return sym
    except Exception:
        pass
    try:
        for m in body:
            sub = getattr(m, "body", None)
            if sub is not None:
                s = _find_in_elab_recursive(sub, sig_name, depth + 1, depth_limit)
                if s is not None: return s
            # GenerateBlockArray exposes its children via iteration.
            try:
                if "Array" in str(getattr(m, "kind", "")):
                    for child in m:
                        sub2 = getattr(child, "body", None) or child
                        s = _find_in_elab_recursive(sub2, sig_name, depth + 1, depth_limit)
                        if s is not None: return s
            except Exception:
                continue
    except Exception:
        pass
    return None

# Per-run cache for _is_parameter_name. Cleared at the top of main(). Key is
# (id(body), sig_name); value is True / False. _find_in_elab_recursive walks
# the whole elaborator tree (depth 8 per call) -- on a 1100-module design with
# 288 reachable signals each calling _is_parameter_name multiple times, the
# uncached version took 34s. With this cache the same run finishes in <1s.
# Global negative cache for leaf names that miss in every body + package.
# Cleared per run. Avoids re-scanning all bodies for the same leaf when the
# same identifier appears under multiple instance prefixes (common in large
# designs: a parameter named `WIDTH` is referenced in dozens of places).

# Global POSITIVE set: every leaf name that exists as a Parameter / Localparam /
# EnumValue / Genvar anywhere in the elaborator tree (all instance bodies +
# all packages). Built once at hierarchy-build time by a single walk; queried
# by _is_parameter_name as an O(1) negative-fast-path:
#   - leaf NOT in this set  -> definitely not a parameter (skip scope passes)
#   - leaf IN this set      -> potentially a param OR a coincidentally-named
#                              signal; fall through to scope-aware Pass 1-3.
# This converted real-design `_is_parameter_name` from O(elab_tree_size) per
# negative call (134k recursive _find_in_elab_recursive calls in the profile
# trace) into O(1) for the common case.

# bug(b) scope-aware fix: leaf names that ALSO name a driven signal/net, built
# ONCE from global_signal_map keys after hierarchy build. A leaf present in BOTH
# fo4_state._GLOBAL_PARAM_LEAVES and this set is a sec.8.10 name collision -- e.g. a real
# signal `logic [31:0] i; assign i = opc;` whose leaf `i` collides with a
# `for (genvar i ...)` elsewhere in the (globally-collected) leaf set. For those
# (and only those) _is_parameter_name resolves the name in its OWN hierarchical
# scope instead of blindly folding it to a parameter (which mis-folded a whole
# SOP-of-i[*] to Const/Param). Non-colliding param-leaves keep the O(1) shortcut.
# full-name -> authoritative bool (collision leaves only)

# Global map of statically-evaluable parameter leaf-name -> int value. Built
# alongside fo4_state._GLOBAL_PARAM_LEAVES. Used by _part_select_width so that ranges
# like `arr[NEnt:NEnt-G_RDY]` can be sized correctly when both bounds resolve
# to ints. Leaf-keyed (same caveat as fo4_state._GLOBAL_PARAM_LEAVES: name collisions
# across scopes resolve to the first-seen value, which is fine for width
# estimation since width is a structural property of the type).

# SyntaxKind NAMES whose `declarators` list directly carries parameter names.
# NOTE: `ParameterDeclarationStatement` is an outer wrapper whose declarators
# live inside its inner `parameter` field, so it's NOT in this set -- visit()
# descends through it natively and the inner ParameterDeclaration handler
# runs. Failing to reach there silently drops every package-scope localparam
# (caught in regression: PKG_NENT / PKG_NALLOC / PKG_WPTR went missing).
# `LocalParameterDeclaration` was in this set while it held JSON kind strings
# and never matched a node: pyslang 11.0.0 has no such kind -- a localparam is
# a ParameterDeclaration whose keyword is LocalParamKeyword.
# Single-sourced in fo4_state.



def _node_kind_path(node):
    """`/`-joined ancestor kinds of a syntax node -- the visit-side stand-in for
    the JSON walk's field path, printed under --dump-genvars only."""
    parts = []
    while node is not None:
        parts.append(str(node.kind).rsplit(".", 1)[-1])
        node = node.parent
    return "/" + "/".join(reversed(parts))


def _param_leaf_lookup_table(out, dump_genvars: bool = False):
    """Build the `SyntaxNode.visit(lookup_table=...)` table that adds every
    parameter / localparam / genvar / enum-value NAME into `out` (and every
    statically-evaluable initializer into fo4_state._GLOBAL_PARAM_VALUES).

    pyslang 11.0.0 checks each node's kind in C++ and crosses into Python ONLY
    for a kind that is in the table, so the tree is never serialised: the JSON
    walk this replaced (ledger 49.5) paid to_json + json.loads + a generic
    Python walk on EVERY syntax tree, a cost linear in AST bytes.

    Matched kinds -- exactly the ones the JSON walk matched:
      ParameterDeclaration / TypeParameterDeclaration  -> declarators[].name
      GenvarDeclaration    -> identifiers[].identifier
      LoopGenerate         -> identifier (inline `for (genvar g = 0; ...)`)
      EnumType             -> members[].name
    Token text is read as `rawText`, which is exactly what the JSON writer put
    in a token's "text" field (an escaped identifier keeps its backslash).
    """
    from pyslang.parsing import TokenKind
    from pyslang.syntax import SyntaxKind

    # The JSON walk RETURNED at these kinds, so a matched node NESTED under one
    # was never reached. A lookup_table handler cannot prune (VisitAction.Skip
    # is honoured only in visit()'s single-callback form), so the one construct
    # that can nest -- an EnumType inside a parameter declaration, e.g.
    # `localparam type T = enum { A, B };` -- is excluded by looking UP instead.
    # Only EnumType needs it: no grammar path puts a parameter, genvar or
    # loop-generate declaration inside a parameter declaration, a genvar
    # declaration or an enum type.
    pruned_under = frozenset(
        [getattr(SyntaxKind, k) for k in fo4_state._PARAM_DECL_KINDS]
        + [SyntaxKind.GenvarDeclaration, SyntaxKind.EnumType])
    _unresolved_param_names = set()

    def _has_unsized_fill_one(expr_json):
        stack = [expr_json]
        while stack:
            cur = stack.pop()
            if isinstance(cur, synth_ir.AST_NODE_TYPES):
                if is_unsized_fill_one(cur):
                    return True
                for v in cur.values():
                    if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                        stack.append(v)
            elif isinstance(cur, list):
                for it in cur:
                    if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                        stack.append(it)
        return False

    def _refs_any_ident(expr_json, names):
        if expr_json is None or not names:
            return False
        stack = [expr_json]
        while stack:
            cur = stack.pop()
            if isinstance(cur, synth_ir.AST_NODE_TYPES):
                tok = cur.get("identifier")
                if isinstance(tok, dict):
                    txt = (tok.get("text") or "").strip()
                    if txt and txt in names:
                        return True
                for v in cur.values():
                    if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                        stack.append(v)
            elif isinstance(cur, list):
                for it in cur:
                    if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                        stack.append(it)
        return False

    def _init_value_ex(decl):
        """Return (int_value_or_None, expr_json_or_None), failing closed on '1 (K3)."""
        init = getattr(decl, "initializer", None)   # TypeAssignment has none
        if init is None:
            return (None, None)
        expr = getattr(init, "expr", init)          # EqualsValueClause -> expr
        expr_json = json.loads(expr.to_json())
        if _has_unsized_fill_one(expr_json):
            return (None, expr_json)
        return (_eval_const_int(expr_json, fo4_state._GLOBAL_PARAM_VALUES), expr_json)

    def _record_param_value(nm, val, expr_json, is_overridable=False):
        if is_overridable or _refs_any_ident(expr_json, fo4_state._OVERRIDABLE_PARAM_NAMES):
            fo4_state._OVERRIDABLE_PARAM_NAMES.add(nm)
        if (_refs_any_ident(expr_json, fo4_state._PARAM_COLLISION_DEFAULTED)
                or _refs_any_ident(expr_json, _unresolved_param_names)):
            fo4_state._PARAM_COLLISION_DEFAULTED.add(nm)
            val = None
        if nm in fo4_state._GLOBAL_PARAM_VALUES:
            if val is None or fo4_state._GLOBAL_PARAM_VALUES[nm] != val:
                fo4_state._PARAM_COLLISION_DEFAULTED.add(nm)
        elif nm in _unresolved_param_names:
            fo4_state._PARAM_COLLISION_DEFAULTED.add(nm)
        elif val is not None:
            fo4_state._GLOBAL_PARAM_VALUES[nm] = val
        else:
            _unresolved_param_names.add(nm)

    def _is_signed_token(dt_node):
        tok = getattr(dt_node, "signing", None)
        if tok is None:
            return False
        if getattr(tok, "kind", None) == TokenKind.SignedKeyword:
            return True
        return (getattr(tok, "rawText", "") or "").strip().lower() == "signed"

    def _on_param_decl(node):
        kw_kind = getattr(getattr(node, "keyword", None), "kind", None)
        is_param_kw = (
            kw_kind == TokenKind.ParameterKeyword
            or (
                kw_kind == TokenKind.Unknown
                and getattr(getattr(node, "parent", None), "kind", None)
                == SyntaxKind.ParameterPortList
            )
        )
        dt = getattr(node, "type", None)
        dt_kind = getattr(dt, "kind", None)
        dt_dims = getattr(dt, "dimensions", None)
        has_dt_dims = bool(dt_dims is not None and len(dt_dims) > 0)
        for d in node.declarators:
            # A SEPARATED list: its Comma tokens come through as items and have
            # no `.name` (the JSON walk skipped them on the missing "name" field).
            tok = getattr(d, "name", None)
            if tok is None:
                continue
            nm = tok.rawText.strip()
            if not nm:
                continue
            out.add(nm)
            # Also try to record the int value when statically resolvable, so
            # part-select width sizing works on bounds like `arr[NEnt:NEnt-G_RDY]`.
            val, expr_json = _init_value_ex(d)
            d_dims = getattr(d, "dimensions", None)
            has_d_dims = bool(d_dims is not None and len(d_dims) > 0)
            v_lit = eval_safe_unsigned_leaf_int(expr_json, None) if expr_json is not None else None
            lit_ok = (
                (v_lit is not None and 0 <= v_lit < (1 << 31))
                or (expr_json is not None and is_safe_zero_leaf(expr_json, None))
            )
            type_ok = (
                dt_kind in (SyntaxKind.ImplicitType, SyntaxKind.IntType, SyntaxKind.IntegerType)
                and not _is_signed_token(dt)
                and not has_dt_dims
                and not has_d_dims
            )
            _record_param_value(nm, val, expr_json, is_overridable=(is_param_kw or not (type_ok and lit_ok)))

    def _on_genvar_decl(node):
        for ident in node.identifiers:
            # Spec: GenvarDeclaration.identifiers is a list of IdentifierName
            # nodes whose `identifier` is the actual Identifier token. A bare
            # separator Token falls back to ITSELF, which is what the JSON
            # walk's `ident.get("identifier", ident)` did -- so a multi-name
            # `genvar g1, g2;` contributes its "," to the set exactly as before.
            tok = getattr(ident, "identifier", ident)
            nm = getattr(tok, "rawText", "").strip()
            if nm:
                out.add(nm)
                if dump_genvars: print(f"[GENVAR] {nm}  (kind=GenvarDeclaration, path={_node_kind_path(node)!r})")

    def _on_loop_generate(node):
        # Inline `for (genvar g = 0; ...)` -- the genvar identifier sits at the
        # LoopGenerate node level, NOT inside a GenvarDeclaration child. The
        # body keeps being visited: it can contain nested params/genvars too.
        nm = node.identifier.rawText.strip()
        if nm:
            out.add(nm)
            if dump_genvars: print(f"[GENVAR] {nm}  (kind=LoopGenerate, path={_node_kind_path(node)!r})")

    def _on_enum_type(node):
        # PERF-CAMPAIGN iteration 3 (ledger 49.20): the pre-visitor JSON walk
        # pruned enums under a parameter declaration STRUCTURALLY (it was
        # inside that subtree, so it could not miss). This ancestor walk is
        # only equivalent if the .parent chain is complete up to the
        # CompilationUnit. A chain that ends early would silently let an
        # enum member inside a parameter leak into the leaf set, and
        # _is_parameter_name would then const-fold a same-named signal --
        # an under-count with no message. So the chain's END is checked and
        # a short chain is COUNTED and warned once, never assumed benign.
        anc = node.parent
        last = None
        while anc is not None:
            if anc.kind in pruned_under:
                return
            last = anc
            anc = anc.parent
        if last is None or last.kind != SyntaxKind.CompilationUnit:
            fo4_state._DIAG_PARAMLEAF_CHAINBREAK[0] += 1
            _psig_warn_once(
                ("paramleaf-chainbreak",),
                "[PARAM-LEAF] an EnumType's .parent chain ended at %s, not "
                "CompilationUnit -- the enum-under-parameter prune could not "
                "be decided structurally; counted in "
                "_DIAG_PARAMLEAF_CHAINBREAK" % (getattr(last, "kind", None),))
        # SystemVerilog enum members auto-increment: an unvalued member is
        # prev+1, the first defaulting to 0. Record both the NAME (leaf set)
        # and the resolved VALUE (param-values map) so `sig == kMember`
        # comparisons can be const-folded (e.g. the 1-bit complementary-==
        # tautology fold).
        bt = getattr(node, "baseType", None)
        bt_kind = getattr(bt, "kind", None)
        bt_is_signed = _is_signed_token(bt)
        if bt is None:
            enum_untrusted_base = False
            enum_max_val = (1 << 31) - 1
        elif bt_kind in (SyntaxKind.IntType, SyntaxKind.IntegerType):
            bt_dims = getattr(bt, "dimensions", None)
            if not bt_is_signed and not (bt_dims is not None and len(bt_dims) > 0):
                enum_untrusted_base = False
                enum_max_val = (1 << 31) - 1
            else:
                enum_untrusted_base = True
                enum_max_val = -1
        elif bt_kind in (SyntaxKind.LogicType, SyntaxKind.BitType) and not bt_is_signed:
            bt_dims = getattr(bt, "dimensions", None)
            if bt_dims is None or len(bt_dims) == 0:
                bt_w = 1
            elif len(bt_dims) == 1:
                _em = re.fullmatch(r"\[\s*(\d+)\s*:\s*(\d+)\s*\]", str(bt_dims[0]).strip())
                bt_w = (abs(int(_em.group(1)) - int(_em.group(2))) + 1) if _em else None
            else:
                bt_w = None
            if bt_w is not None and 1 <= bt_w <= 31:
                enum_untrusted_base = False
                enum_max_val = (1 << bt_w) - 1
            else:
                enum_untrusted_base = True
                enum_max_val = -1
        else:
            enum_untrusted_base = True
            enum_max_val = -1
        _auto = 0  # None once an explicit initializer fails to resolve (K6b)
        _auto_overridable = enum_untrusted_base
        for mem in node.members:
            if mem.kind != SyntaxKind.Declarator:
                continue  # skip Comma / punctuation tokens
            nm = mem.name.rawText.strip()
            if not nm:
                continue
            out.add(nm)
            has_init = getattr(mem, "initializer", None) is not None
            val, expr_json = _init_value_ex(mem)
            m_dims = getattr(mem, "dimensions", None)
            if m_dims is not None and len(m_dims) > 0:
                _auto = None
                _auto_overridable = True
                _record_param_value(nm, None, expr_json, is_overridable=True)
                continue
            mem_over = enum_untrusted_base or _auto_overridable if not has_init else enum_untrusted_base
            if val is None:
                if has_init or _auto is None:
                    _auto = None
                    _auto_overridable = False
                    _record_param_value(nm, None, expr_json, is_overridable=mem_over)
                    continue
                val = _auto  # auto-increment fallback only when predecessor resolved
            elif (_refs_any_ident(expr_json, fo4_state._PARAM_COLLISION_DEFAULTED)
                  or _refs_any_ident(expr_json, _unresolved_param_names)):
                _auto = None
                _auto_overridable = False
                _record_param_value(nm, None, expr_json, is_overridable=mem_over)
                continue
            if has_init:
                v_lit = eval_safe_unsigned_leaf_int(expr_json, None) if expr_json is not None else None
                init_ok = (
                    (v_lit is not None and 0 <= v_lit <= enum_max_val)
                    or (expr_json is not None and is_safe_zero_leaf(expr_json, None) and enum_max_val >= 0)
                )
                mem_over = (
                    enum_untrusted_base
                    or not init_ok
                    or _refs_any_ident(expr_json, fo4_state._OVERRIDABLE_PARAM_NAMES)
                )
            else:
                mem_over = (
                    enum_untrusted_base
                    or _auto_overridable
                    or not (isinstance(val, int) and not isinstance(val, bool) and 0 <= val <= enum_max_val)
                )
            _record_param_value(nm, val, expr_json, is_overridable=mem_over)
            _auto = val + 1
            _auto_overridable = mem_over

    table = {getattr(SyntaxKind, k): _on_param_decl
             for k in fo4_state._PARAM_DECL_KINDS}
    table[SyntaxKind.GenvarDeclaration] = _on_genvar_decl
    table[SyntaxKind.LoopGenerate] = _on_loop_generate
    table[SyntaxKind.EnumType] = _on_enum_type
    return table



def _build_global_param_leaves(comp, package_bodies, logger=None,
                                dump_genvars: bool = False):
    """Collect parameter/genvar/enum names from every pre-elaboration syntax
    tree, one kind-dispatched `SyntaxNode.visit()` per tree (ledger 49.5).

    Staying on the SYNTAX tree is the point: forcing pyslang to lazily
    elaborate the entire compilation just to enumerate symbol names is what
    made the original Symbol.visit approach 70s on large designs. The visit
    replaces a to_json + json.loads + generic Python walk of every tree, whose
    cost was linear in AST BYTES (~152 MB/s, 38 s on the field design) rather
    than in the number of names collected.

    Idempotent: subsequent calls return immediately.
    """
    if fo4_state._GLOBAL_PARAM_LEAVES_BUILT[0]: return
    leaves = fo4_state._GLOBAL_PARAM_LEAVES
    n_trees = 0
    if comp is not None:
        try:
            trees = list(comp.getSyntaxTrees())
        except Exception:
            trees = []
        table = _param_leaf_lookup_table(leaves, dump_genvars)
        for tree in trees:
            tree.root.visit(lookup_table=table)
            n_trees += 1

    fo4_state._GLOBAL_PARAM_LEAVES_BUILT[0] = True
    if logger is not None:
        logger.debug(f"[PARAM-INDEX] global param-leaf set: {len(leaves)} unique names "
                     f"(walked {n_trees} syntax tree(s))")
    if dump_genvars:
        print(f"[GENVAR] total unique leaf names: {len(leaves)}")
    _dump_param_leaves(leaves)


def _dump_param_leaves(leaves):
    """LDE_PARAMLEAF_DUMP=<path> (inert when unset): write this phase's COMPLETE
    output right after it runs, so a before/after set-identity proof is a byte
    comparison (ledger 49.5 neutrality proof (1)).

    Two files, because the phase has TWO outputs -- 49.5 calls the leaf set the
    only one, but `_GLOBAL_PARAM_VALUES` (the statically-evaluable initializers,
    read by _part_select_width and the const folds) is filled by the same pass:
      <path>          sorted leaf names, one per line
      <path>.values   sorted `name=value` of fo4_state._GLOBAL_PARAM_VALUES
    """
    path = env_raw("LDE_PARAMLEAF_DUMP")
    if not path:
        return
    with open(path, "w") as fh:
        for nm in sorted(leaves):
            fh.write(f"{nm}\n")
    with open(path + ".values", "w") as fh:
        for nm in sorted(fo4_state._GLOBAL_PARAM_VALUES):
            fh.write(f"{nm}={fo4_state._GLOBAL_PARAM_VALUES[nm]}\n")

# Per-run list of PackageSymbol bodies (filled at main()). Package-imported
# parameters (`import pkg::*; ... pkg::PARAM`) don't live in any instance body
# in elaborator_inst_map -- they live in their package scope. _is_parameter_name
# walks this list as a last resort after the instance-body passes fail.

# Per-run set of all port names across every reachable module (filled at main()
# after port_map is built). Used by the IdentifierName-resolution fallback in
# calculate_tree_delay: an identifier that fails to resolve as signal/parameter
# and whose leaf name is NOT a port anywhere in the design cannot be a runtime
# signal -- by elimination it must be a genvar / localparam / enum value that
# escaped _is_parameter_name (e.g. genvar living inside a GenerateBlockArray
# scope that _find_in_elab_recursive cannot reach).

# Per-run index from `array_base + "["` -> list of global_signal_map keys with
# that prefix. Built once after global_signal_map is finalized so the enum-
# entry fallback in calculate_tree_delay is O(1) instead of O(len(signal_map))
# per miss. Without this, a 6500-signal design re-scanned the entire map on
# every unresolved `name[i]` reference -> seconds per slow endpoint.


def _lazy_splice_for(name):
    """Compose the deferred instance site underneath identifier `name`, if any.
    Returns True when a site was composed (caller should retry its lookup).
    Pops the site either way so each site is composed (or refused) once."""
    if not fo4_state._LAZY_SITES or not name:
        return False
    base = _BRACKET_RE.sub('', name) if '[' in name else name
    parts = base.split('.')
    for i in range(len(parts) - 1, 0, -1):
        prefix = '.'.join(parts[:i])
        if prefix not in fo4_state._LAZY_SITES:
            continue
        entry = fo4_state._LAZY_SITES.pop(prefix)
        if entry is None:
            return False  # globally-unselected site: stays a leaf forever
        gm = entry[5]  # global_map positional arg
        n_before = len(gm)
        build_hybrid_hierarchy(*entry)
        # [DIAG] S3.3 counters 2/3: this site was composed; record keys added.
        fo4_state._DIAG_LAZY_SPLICED[0] += 1
        if len(fo4_state._DIAG_LAZY_KEYDELTA) < 50:
            fo4_state._DIAG_LAZY_KEYDELTA.append((prefix, len(gm) - n_before))
        # Incremental fo4_state._ARRAY_BASE_INDEX update for spliced keys (the index is
        # otherwise built once, after the eager hierarchy build). Python dicts
        # preserve insertion order, so the new keys are exactly the tail.
        if len(gm) > n_before:
            for _k in itertools.islice(iter(gm.keys()), n_before, None):
                if _k.endswith("_dpin"):
                    continue
                _br = _k.find('[')
                if _br >= 0:
                    fo4_state._ARRAY_BASE_INDEX.setdefault(_k[:_br + 1], []).append(_k)
                    fo4_state.index_array_sym_key(_k)
                    fo4_state.index_array_param_sym_key(_k)
                fo4_state.index_partial_override_key(_k)
        return True
    return False


is_parameter_name = _is_parameter_name
lazy_splice_for = _lazy_splice_for
inst_params = _inst_params
inst_all_params = _inst_all_params


def hotspot_scope(wrap_fn, es_wrapped):
    g = globals()
    ipn_w = wrap_fn("_is_parameter_name", _is_parameter_name)
    gbw_w = wrap_fn("get_bit_width_from_elaborator", get_bit_width_from_elaborator)
    return fo4_state.CompositeScope(
        fo4_state.DictEntryScope(g, "_is_parameter_name", ipn_w),
        fo4_state.DictEntryScope(g, "is_parameter_name", ipn_w),
        fo4_state.DictEntryScope(g, "get_bit_width_from_elaborator", gbw_w),
        fo4_state.DictEntryScope(g, "extract_signals", es_wrapped),
    )
