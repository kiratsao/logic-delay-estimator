import sys
import os
import re
import math
import json
import logging
import copy
import csv
import functools
import hashlib
import fo4_state
import synth_ir

_EMPTY_BRACKETS_RE = re.compile(r'\[\]')
_AST_NODE_TYPES = synth_ir.AST_NODE_TYPES
_AST_CONTAINER_TYPES = synth_ir.AST_CONTAINER_TYPES

__all__ = ['_log2_ceil', 'setup_logger', 'get_safe', 'get_text_safe', 'get_base_name', '_selector_idx_text', 'get_node_name', 'extract_signals', 'extract_single_name', 'prefix_identifiers', '_psig_warn_once', '_psig_warn_summary', '_syntax_text', '_normalize_brackets', 'strip_top_level_brackets', '_sanitize_signal', '_stages_with_endpoint', '_build_path_records', '_format_op_label', '_print_path_block', 'export_report', '_canonical_ast', '_make_stage', '_strip_bracket_prefixes', 'LazySignal', 'LazySignalError', '_materialize_stages', 'ChunkedDepSet']


@functools.lru_cache(maxsize=None)
def _log2_ceil(n):
    return math.ceil(math.log2(n)) if n > 1 else 0


def setup_logger(verbose):
    level = logging.DEBUG if verbose else logging.INFO
    # C1: log to STDOUT, same stream as the print()-based path report.
    # logging's default stderr + report's stdout are buffered independently;
    # under `... > file 2>&1` they interleave mid-line (real-design log line
    # 75399 glued a path row into a log record). One stream = one buffer =
    # stable ordering.
    logging._srcfile = None
    logging.logThreads = False
    logging.logProcesses = False
    logging.logMultiprocessing = False
    logging.basicConfig(level=level, stream=sys.stdout,
                        format='%(asctime)s [%(levelname)s] %(message)s', datefmt='%H:%M:%S')
    return logging.getLogger(__name__)


def get_safe(obj, attr_name, default=None):
    """Duck-typed attribute fetch: getattr(obj, attr_name) -- calling it if
    callable -- returning `default` on absence or ANY exception. SWALLOW-BY-
    DESIGN for heterogeneous pyslang nodes; do NOT use it where a failure must
    be distinguished from a legitimately-absent attribute (see the get_safe
    call-site census in the f105bf1 code review -- the tier-3 connection
    fallback is the cautionary example)."""
    if obj is None: return default
    if not hasattr(obj, attr_name): return default
    try:
        attr = getattr(obj, attr_name)
        return attr() if callable(attr) else attr
    except Exception:
        return default


def get_text_safe(obj):
    if type(obj) is dict or isinstance(obj, _AST_NODE_TYPES):
        return str(obj.get("text", "")).strip()
    if obj is not None and not isinstance(obj, list):
        return str(obj).strip()
    return ""


def get_base_name(n):
    if not isinstance(n, synth_ir.AST_NODE_TYPES): return get_text_safe(n)
    k = n.get("kind", "")
    if k == "IdentifierName": return get_text_safe(n.get("identifier"))
    if "name" in n: return get_base_name(n["name"])
    if "text" in n: return str(n["text"]).strip()
    return ""

# ---------------------------------------------------------
# Indestructible Struct, Array, Cast & Parenthesis Engine
# ---------------------------------------------------------
fo4_state._NAME_MAX_DEPTH = 50


def _selector_idx_text(expr, _depth=0, _visited=None, use_orig=False):
    """Render a selector index expression as a short string for display + name
    matching. Tries get_node_name first; on miss, handles range-selects /
    function calls / generic binary so `arr[i+1]`, `arr[NEnt-1]`, `arr[w<<2]`,
    `arr[$bits(x)]`, `arr[a:b]`, `arr[start+:w]` all produce readable,
    non-empty bracket content (the report renderer needs that to keep
    distinct indexed signals from collapsing into the bare base)."""
    if not isinstance(expr, synth_ir.AST_NODE_TYPES): return get_text_safe(expr) or "?"
    if use_orig and isinstance(expr.get("__orig_src"), str) and expr["__orig_src"]:
        return expr["__orig_src"]
    kind = expr.get("kind", "")
    if kind == "ArtificialExprSelect" and not expr.get("selectors") and isinstance(expr.get("expr"), synth_ir.AST_NODE_TYPES):
        return _selector_idx_text(expr["expr"], _depth + 1, _visited, use_orig=use_orig)

    # Range-select wrappers (when called directly on these as the top expr).
    if kind in ("SimpleRangeSelect", "RangeSelect"):
        l = _selector_idx_text(expr.get("left", {}), _depth + 1, _visited, use_orig=use_orig)
        r = _selector_idx_text(expr.get("right", {}), _depth + 1, _visited, use_orig=use_orig)
        return f"{l}:{r}"
    if kind == "AscendingRangeSelect":
        l = _selector_idx_text(expr.get("left", {}), _depth + 1, _visited, use_orig=use_orig)
        r = _selector_idx_text(expr.get("right", {}), _depth + 1, _visited, use_orig=use_orig)
        return f"{l}+:{r}"
    if kind == "DescendingRangeSelect":
        l = _selector_idx_text(expr.get("left", {}), _depth + 1, _visited, use_orig=use_orig)
        r = _selector_idx_text(expr.get("right", {}), _depth + 1, _visited, use_orig=use_orig)
        return f"{l}-:{r}"

    # System / user function call: $bits(x), $clog2(N), my_func(a,b)
    if kind == "InvocationExpression":
        left = expr.get("left", {})
        if isinstance(left, synth_ir.AST_NODE_TYPES):
            func_name = get_node_name(left, _depth + 1, _visited, use_orig=use_orig)
            if not func_name:
                func_name = get_text_safe(left.get("identifier", {})) or get_text_safe(left)
        else:
            func_name = get_text_safe(left)
        return f"{func_name or 'func'}(...)"

    name = get_node_name(expr, _depth, _visited, use_orig=use_orig)
    if name: return name

    # Generic binary fallback: SubtractExpression / AddExpression / shifts /
    # MultiplyExpression / etc. all share left+right+operatorToken shape.
    op_tok = expr.get("operatorToken", {})
    op = get_text_safe(op_tok) if isinstance(op_tok, dict) else ""
    left = expr.get("left"); right = expr.get("right")
    if op and isinstance(left, synth_ir.AST_NODE_TYPES) and isinstance(right, synth_ir.AST_NODE_TYPES):
        l = _selector_idx_text(left, _depth + 1, _visited, use_orig=use_orig)
        r = _selector_idx_text(right, _depth + 1, _visited, use_orig=use_orig)
        return f"{l}{op}{r}"

    fallback = get_text_safe(expr) or "?"
    if fallback == "?":
        try:
            logging.getLogger(__name__).debug(
                "[SEL-MISS] _selector_idx_text: unresolved kind=%r keys=%s",
                expr.get("kind"), list(expr.keys()))
        except Exception:
            pass
    return fallback


def get_node_name(node, _depth=0, _visited=None, use_orig=False):
    if _depth > fo4_state._NAME_MAX_DEPTH: return ""
    if not isinstance(node, synth_ir.AST_NODE_TYPES): return ""
    kind = node.get("kind", "")
    if _visited is None and _depth == 0:
        if kind == "IdentifierName":
            ident = node.get("identifier")
            if isinstance(ident, dict):
                t = ident.get("text")
                if isinstance(t, str):
                    return t.strip()
        elif kind == "IdentifierSelectName" and not use_orig:
            sels = node.get("selectors")
            if (isinstance(sels, list) and len(sels) == 1
                    and isinstance(sels[0], dict) and sels[0].get("kind") == "ElementSelect"):
                sel = sels[0].get("selector")
                if isinstance(sel, dict) and sel.get("kind") == "BitSelect":
                    expr = sel.get("expr")
                    if isinstance(expr, dict) and expr.get("kind") == "IntegerLiteralExpression":
                        ident = node.get("identifier")
                        lit = expr.get("literal")
                        if isinstance(ident, dict) and isinstance(lit, dict):
                            base = ident.get("text")
                            idx = lit.get("text")
                            if isinstance(base, str) and isinstance(idx, str):
                                base_s = base.strip()
                                idx_s = idx.strip()
                                if base_s and idx_s:
                                    return f"{base_s}[{idx_s}]"
    if _visited is None: _visited = set()
    nid = id(node)
    if nid in _visited: return ""
    _visited.add(nid)
    if kind == "ArtificialExprSelect" and not node.get("selectors") and isinstance(node.get("expr"), synth_ir.AST_NODE_TYPES):
        return get_node_name(node["expr"], _depth + 1, _visited, use_orig=use_orig)

    if kind == "IdentifierName":
        return get_text_safe(node.get("identifier", node))

    # Literals embedded as a name fragment (e.g. the index of arr[0] after a
    # for-loop unroller substitutes the loop var with a literal). Without this
    # branch the index would resolve to "" and the surrounding name would
    # collapse to `arr[?]`, defeating _is_simple_index downstream.
    elif kind == "IntegerLiteralExpression":
        lit = node.get("literal", {})
        return get_text_safe(lit) if isinstance(lit, dict) else str(lit)
    elif kind == "IntegerVectorExpression":
        sz = node.get("size", {})
        base_t = node.get("base", {})
        val = node.get("value", {})
        s = get_text_safe(sz) if isinstance(sz, dict) else ""
        b = get_text_safe(base_t) if isinstance(base_t, dict) else ""
        v = get_text_safe(val) if isinstance(val, dict) else ""
        return f"{s}{b}{v}"
    elif kind == "UnbasedUnsizedLiteralExpression":
        lit = node.get("literal", {})
        return get_text_safe(lit) if isinstance(lit, dict) else str(lit)

    elif kind == "IdentifierSelectName":
        base = get_text_safe(node.get("identifier", {}))
        for sel in node.get("selectors", []):
            sel_kind = sel.get("kind", "")
            if sel_kind == "MemberSelect":
                member = get_text_safe(sel.get("name", {}))
                base = f"{base}.{member}"
            elif sel_kind in ["ElementSelect", "BitSelect"]:
                idx_node = sel.get("selector", sel)
                expr = idx_node.get("expr") or idx_node.get("value") or idx_node
                idx = _selector_idx_text(expr, _depth + 1, _visited, use_orig=use_orig)
                base = f"{base}[{idx}]"
            elif sel_kind in ("RangeSelect", "SimpleRangeSelect"):
                # Standard part-select [MSB:LSB].
                left_sel = sel.get("left", {})
                right_sel = sel.get("right", {})
                l_text = _selector_idx_text(left_sel, _depth + 1, _visited, use_orig=use_orig)
                r_text = _selector_idx_text(right_sel, _depth + 1, _visited, use_orig=use_orig)
                base = f"{base}[{l_text}:{r_text}]"
            elif sel_kind == "AscendingRangeSelect":
                # data[start +: width]
                l_text = _selector_idx_text(sel.get("left", {}), _depth + 1, _visited, use_orig=use_orig)
                r_text = _selector_idx_text(sel.get("right", {}), _depth + 1, _visited, use_orig=use_orig)
                base = f"{base}[{l_text}+:{r_text}]"
            elif sel_kind == "DescendingRangeSelect":
                # data[end -: width]
                l_text = _selector_idx_text(sel.get("left", {}), _depth + 1, _visited, use_orig=use_orig)
                r_text = _selector_idx_text(sel.get("right", {}), _depth + 1, _visited, use_orig=use_orig)
                base = f"{base}[{l_text}-:{r_text}]"
        return base

    elif kind == "MemberAccessExpression":
        base_expr = node.get("value") or node.get("expression") or node.get("expr") or node.get("left") or {}
        base = get_node_name(base_expr, _depth + 1, _visited, use_orig=use_orig)
        member = get_text_safe(node.get("name"))
        if base and member: return f"{base}.{member}"
        return base

    elif kind == "ScopedName":
        left = node.get("left", {})
        right = node.get("right", {})
        l_name = get_node_name(left, _depth + 1, _visited, use_orig=use_orig) if isinstance(left, synth_ir.AST_NODE_TYPES) else get_text_safe(left)
        r_name = get_node_name(right, _depth + 1, _visited, use_orig=use_orig) if isinstance(right, synth_ir.AST_NODE_TYPES) else get_text_safe(right)
        if l_name and r_name: return f"{l_name}.{r_name}"
        return l_name or r_name

    elif kind in ["ElementSelectExpression", "ElementSelect"]:
        left_expr = node.get("left") or node.get("value") or node.get("expr") or {}
        base = get_node_name(left_expr, _depth + 1, _visited, use_orig=use_orig)
        selector = node.get("selector", {})
        sel_kind = selector.get("kind", "")
        if sel_kind in ("RangeSelect", "SimpleRangeSelect"):
            l_text = _selector_idx_text(selector.get("left", {}), _depth + 1, _visited, use_orig=use_orig)
            r_text = _selector_idx_text(selector.get("right", {}), _depth + 1, _visited, use_orig=use_orig)
            return f"{base}[{l_text}:{r_text}]"
        if sel_kind == "AscendingRangeSelect":
            l_text = _selector_idx_text(selector.get("left", {}), _depth + 1, _visited, use_orig=use_orig)
            r_text = _selector_idx_text(selector.get("right", {}), _depth + 1, _visited, use_orig=use_orig)
            return f"{base}[{l_text}+:{r_text}]"
        if sel_kind == "DescendingRangeSelect":
            l_text = _selector_idx_text(selector.get("left", {}), _depth + 1, _visited, use_orig=use_orig)
            r_text = _selector_idx_text(selector.get("right", {}), _depth + 1, _visited, use_orig=use_orig)
            return f"{base}[{l_text}-:{r_text}]"

        sel_expr = selector.get("expr") or selector.get("value") or selector
        sel_text = _selector_idx_text(sel_expr, _depth + 1, _visited, use_orig=use_orig) if isinstance(sel_expr, synth_ir.AST_NODE_TYPES) else (get_text_safe(sel_expr) or "?")
        if base: return f"{base}[{sel_text}]"
        return ""

    return ""


def extract_signals(node, _depth=0, _visited=None):
    """Collect every signal identifier read by an expression AST-JSON subtree,
    in reading order (duplicates preserved): IdentifierName/SelectName/
    MemberAccess/Scoped names, recursing through operators/selects/concats.
    Depth-capped by fo4_state._NAME_MAX_DEPTH; `_visited` breaks reference
    cycles. Returns list[str]."""
    idents = []
    if _depth > fo4_state._NAME_MAX_DEPTH: return idents
    if not isinstance(node, synth_ir.AST_NODE_TYPES): return idents
    if _visited is None: _visited = set()
    nid = id(node)
    if nid in _visited: return idents
    _visited.add(nid)
    kind = node.get("kind", "")

    if kind in ["IdentifierName", "IdentifierSelectName", "MemberAccessExpression", "ElementSelectExpression", "ElementSelect", "ScopedName"]:
        name = get_node_name(node)
        if name: idents.append(name)
        return idents

    for k, v in node.items():
        if k in ["kind", "operator", "operatorToken", "attributes", "type", "selector", "name", "key", "port", "port_name"]: continue
        if isinstance(v, synth_ir.AST_NODE_TYPES):
            idents.extend(extract_signals(v, _depth + 1, _visited))
        elif isinstance(v, list):
            for item in v:
                if isinstance(item, synth_ir.AST_NODE_TYPES):
                    idents.extend(extract_signals(item, _depth + 1, _visited))

    seen = set()
    return [x for x in idents if not (x in seen or seen.add(x))]


def _first_signal_name(node, _depth=0, _visited=None):
    """Return the first signal name extract_signals(node) would emit, exiting early."""
    if _depth > fo4_state._NAME_MAX_DEPTH:
        return ""
    if not isinstance(node, synth_ir.AST_NODE_TYPES):
        return ""
    if _visited is None:
        _visited = set()
    nid = id(node)
    if nid in _visited:
        return ""
    _visited.add(nid)
    kind = node.get("kind", "")
    if kind in ("IdentifierName", "IdentifierSelectName", "MemberAccessExpression", "ElementSelectExpression", "ElementSelect", "ScopedName"):
        return get_node_name(node) or ""
    for k, v in node.items():
        if k in ("kind", "operator", "operatorToken", "attributes", "type", "selector", "name", "key", "port", "port_name"):
            continue
        if isinstance(v, synth_ir.AST_NODE_TYPES):
            res = _first_signal_name(v, _depth + 1, _visited)
            if res:
                return res
        elif isinstance(v, list):
            for item in v:
                if isinstance(item, synth_ir.AST_NODE_TYPES):
                    res = _first_signal_name(item, _depth + 1, _visited)
                    if res:
                        return res
    return ""


def extract_single_name(node):
    if isinstance(node, synth_ir.AST_NODE_TYPES) and node.get("kind") == "IdentifierName":
        ident = node.get("identifier")
        return ident.get("text", "") if isinstance(ident, dict) else ""
    return _first_signal_name(node)


def mux_trace_idents(node, cap=4000):
    """W8 LDE_MUX_TRACE helper: ordered-dedup list of every identifier text
    in a subtree. LOCAL iterative walk on purpose -- the trace must not add
    calls to any pinned hotspot helper (extract_signals et al.). Only ever
    invoked when the LDE_MUX_TRACE env var is set."""
    out, seen, visits = [], set(), 0
    stack = [node]
    while stack:
        n = stack.pop()
        visits += 1
        if visits > cap:
            out.append("<ident-walk-cap>")
            break
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            ident = n.get("identifier")
            if isinstance(ident, dict):
                t = ident.get("text", "")
                if t and t not in seen:
                    seen.add(t)
                    out.append(t)
            for v in n.values():
                if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(v)
        elif isinstance(n, list):
            stack.extend(x for x in n if isinstance(x, synth_ir.AST_CONTAINER_TYPES))
    return out


class AstDepthError(RuntimeError):
    """W7-DCREC C1 structured hard-fail: pathological AST nesting. The
    message carries (module definition, hierarchy path, lhs, node kind,
    measured depth) so the failure identifies its construct -- never a
    bare stdlib RecursionError."""


# W7-DCREC C1 (ruled): LOUD WARN threshold / structured hard-fail threshold
# for the nesting depth of any node entering prefix_identifiers, plus a
# total-visit cap that turns a (theoretical) cyclic/exploding node graph
# into a structured failure instead of a hang.
ASTDEPTH_WARN = 2048
ASTDEPTH_FAIL = 65536
_ASTDEPTH_VISIT_CAP = 5_000_000


def _astdepth_measure(node, _shared_memo=None):
    """Iterative post-order DAG (max_depth, unique_visits) over a dict/list AST-JSON graph."""
    if not isinstance(node, synth_ir.AST_CONTAINER_TYPES):
        return 1, 1
    memo = _shared_memo if _shared_memo is not None else {}
    in_progress = set()
    visits = 0
    frames = [(0, node)]
    val_stack = []
    while frames:
        state, cur = frames.pop()
        if state == 0:
            if not isinstance(cur, synth_ir.AST_CONTAINER_TYPES):
                val_stack.append(0)
                continue
            cid = id(cur)
            if cid in memo:
                val_stack.append(memo[cid])
                continue
            if cid in in_progress:
                return ASTDEPTH_FAIL, _ASTDEPTH_VISIT_CAP + 1
            visits += 1
            if visits > _ASTDEPTH_VISIT_CAP:
                return max(memo.values(), default=0), visits
            if type(cur) is dict and "text" in cur:
                _tr = cur.get("trivia")
                if _tr is None:
                    if len(cur) <= 2:
                        memo[cid] = 1
                        val_stack.append(1)
                        continue
                elif isinstance(_tr, list) and len(cur) <= 3:
                    if not _tr:
                        memo[cid] = 2
                        val_stack.append(2)
                        continue
                    if all(isinstance(_ti, dict) and "text" in _ti and len(_ti) <= 2 for _ti in _tr):
                        memo[cid] = 3
                        val_stack.append(3)
                        continue
            if isinstance(cur, synth_ir.AST_NODE_TYPES):
                n_ch = 0
                marker_idx = -1
                for v in cur.values():
                    if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                        if n_ch == 0:
                            in_progress.add(cid)
                            marker_idx = len(frames)
                            frames.append(None)
                        frames.append((0, v))
                        n_ch += 1
                if n_ch == 0:
                    memo[cid] = 1
                    val_stack.append(1)
                    continue
                frames[marker_idx] = (1, (cid, n_ch))
            else:
                n_ch = 0
                marker_idx = -1
                for v in cur:
                    if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                        if n_ch == 0:
                            in_progress.add(cid)
                            marker_idx = len(frames)
                            frames.append(None)
                        frames.append((0, v))
                        n_ch += 1
                if n_ch == 0:
                    memo[cid] = 1
                    val_stack.append(1)
                    continue
                frames[marker_idx] = (1, (cid, n_ch))
        else:
            cid, n_ch = cur
            in_progress.discard(cid)
            if n_ch == 1:
                h = 1 + val_stack.pop()
            elif n_ch == 2:
                _hb = val_stack.pop()
                _ha = val_stack.pop()
                h = 1 + (_ha if _ha >= _hb else _hb)
            elif n_ch:
                heights = val_stack[len(val_stack) - n_ch:]
                del val_stack[len(val_stack) - n_ch:]
                h = 1 + max(heights)
            else:
                h = 1
            memo[cid] = h
            val_stack.append(h)
    return (val_stack[-1] if val_stack else 0), visits


def prefix_identifiers(node, prefix, diag_ident=None, count_reads=True, _shared_cloned=None, _shared_depth_memo=None):
    """Return a DEEP COPY of an expression AST-JSON subtree with every leaf
    identifier rewritten to '<prefix>.<name>' -- how a child instance's port
    expression is re-scoped into the parent during hierarchy composition.
    Non-dict input is returned unchanged; the original node is never
    mutated (the copy is built fresh; the source is only read).

    W7-DCREC C1: single-pass EXPLICIT-STACK iterative transform -- the copy
    and the prefixing happen in one traversal with no recursion in either
    leg (the old deepcopy+recursive-walk pair died at ~470 dict levels:
    docs/DEEPCOPY_RECURSION_DIAG.md). Semantics preserved exactly:
      - ScopedName: only the subtree under its 'left' key keeps prefixing
        active (member names on the right are copied but never prefixed);
      - IdentifierName / IdentifierSelectName: the 'identifier' child dict
        gets text -> '<prefix>.<text>' with the idempotence guard;
      - everything else is copied verbatim (scalars by reference --
        immutable in AST-JSON).
    diag_ident = optional (module_def, hier_path, lhs) for the [ASTDEPTH]
    DIAG and the depth guard's structured identity."""
    if not isinstance(node, synth_ir.AST_NODE_TYPES): return node
    _pref = f"{prefix}."

    # W21-FSPROBE (ledger 43.0.1): composition-time reader accounting.
    # Armed only when LDE_FANOUT_DUMP is set. When off the cost is the
    # single `_fan is not None` test per identifier leaf inside the copy
    # loop (measured: invariant walltime 0.95x -> 0.96x, noise).
    # count_reads=False suppresses counting for trees built but discarded
    # (the AST-tier OUTPUT connection expr -- its signals are sinks there)
    # and for the whole-struct InlinedStructReturn duplicate (43.3).
    _fan = fo4_state._FANOUT_READS \
        if (count_reads and fo4_state._FANOUT_DUMP is not None) else None
    if _fan is not None:
        _site = (prefix, (diag_ident or ("?", prefix, "?"))[2])

    # ---- depth guard + [ASTDEPTH] DIAG (always-on, numeric-neutral) ----
    _depth, _visits = _astdepth_measure(node, _shared_memo=_shared_depth_memo)
    _mod, _hier, _lhs = (diag_ident or ("?", prefix, "?"))
    _ad = fo4_state._DIAG_ASTDEPTH
    if _depth > _ad["max"]: _ad["max"] = _depth
    if not _ad["top"] or _depth > _ad["top"][-1][0] or len(_ad["top"]) < 5:
        _ad["top"].append((_depth, _mod, _lhs))
        _ad["top"].sort(key=lambda t: -t[0])
        del _ad["top"][5:]
    if _depth >= ASTDEPTH_FAIL or _visits > _ASTDEPTH_VISIT_CAP:
        raise AstDepthError(
            f"[ASTDEPTH] pathological AST nesting: module={_mod!r} "
            f"hierarchy_path={_hier!r} lhs={_lhs!r} "
            f"node_kind={node.get('kind', '')!r} measured_depth={_depth} "
            f"visits={_visits} (fail threshold {ASTDEPTH_FAIL}; refusing "
            f"to compose a construct this deep -- see "
            f"docs/DEEPCOPY_RECURSION_DIAG.md)")
    if _depth >= ASTDEPTH_WARN:
        logging.getLogger(__name__).warning(
            "[ASTDEPTH] deep AST node: module=%r hierarchy_path=%r lhs=%r "
            "node_kind=%r measured_depth=%d (warn threshold %d)",
            _mod, _hier, _lhs, node.get("kind", ""), _depth, ASTDEPTH_WARN)

    # ---- single-pass iterative copy + selective prefixing ----
    def _new_like(obj):
        return obj.copy() if isinstance(obj, synth_ir.SynthNode) else {}

    if _fan is None:
        cloned = _shared_cloned if _shared_cloned is not None else {}
        if node.get("kind") != "ArtificialMux":
            _root_ck = (id(node), True, False)
            if _root_ck in cloned:
                return cloned[_root_ck]
            root = _new_like(node)
            cloned[_root_ck] = root
        else:
            root = _new_like(node)
    else:
        cloned = None
        root = _new_like(node)
    # stack entries: (src_container, dst_container, prefix_active, is_ident_slot)
    stack = [(node, root, True, False)]
    while stack:
        src, dst, active, is_ident = stack.pop()
        if isinstance(src, synth_ir.AST_NODE_TYPES):
            kind = src.get("kind", "")
            _is_identifier_node = active and kind in ("IdentifierName",
                                                      "IdentifierSelectName")
            _src_is_synth = isinstance(src, synth_ir.SynthNode)
            for k, v in src.items():
                if _src_is_synth and k == "kind":
                    continue
                if k == "trivia":
                    dst[k] = v
                elif active and k in ("__opt_hold_parent", "__opt_is_hold_parent") and isinstance(v, str) and v:
                    dst[k] = v if v.startswith(_pref) else (_pref + v)
                elif isinstance(v, synth_ir.AST_NODE_TYPES):
                    a = (active and k == "left") if kind == "ScopedName" else active
                    ci = _is_identifier_node and k == "identifier"
                    if not ci and type(v) is dict and "text" in v:
                        _tr = v.get("trivia")
                        _fast_tok = False
                        if _tr is None and len(v) <= 2:
                            _fast_tok = True
                        elif (isinstance(_tr, list) and len(v) <= 3
                              and all(isinstance(_ti, dict) and "text" in _ti and len(_ti) <= 2 for _ti in _tr)):
                            _fast_tok = True
                        if _fast_tok:
                            if cloned is not None:
                                ck = (id(v), a, False)
                                if ck in cloned:
                                    dst[k] = cloned[ck]
                                    continue
                                nd = dict(v)
                                cloned[ck] = nd
                                dst[k] = nd
                                continue
                            dst[k] = dict(v)
                            continue
                    if cloned is not None:
                        ck = (id(v), a, ci)
                        if ck in cloned:
                            dst[k] = cloned[ck]
                            continue
                        nd = _new_like(v)
                        cloned[ck] = nd
                    else:
                        nd = _new_like(v)
                    dst[k] = nd
                    stack.append((v, nd, a, ci))
                elif isinstance(v, list):
                    a = (active and k == "left") if kind == "ScopedName" else active
                    if cloned is not None:
                        ck = (id(v), a)
                        if ck in cloned:
                            dst[k] = cloned[ck]
                            continue
                        nl = []
                        cloned[ck] = nl
                    else:
                        nl = []
                    dst[k] = nl
                    stack.append((v, nl, a, False))
                else:
                    if (active and kind == "ArtificialDynWriteSel"
                            and k == "target_base" and isinstance(v, str) and v
                            and not v.startswith(_pref)):
                        dst[k] = _pref + v
                    else:
                        dst[k] = v
            if is_ident and "text" in dst and isinstance(dst["text"], str):
                if not dst["text"].startswith(_pref):
                    dst["text"] = _pref + dst["text"]
                if _fan is not None:
                    _t = dst["text"]
                    _e = _fan.get(_t)
                    if _e is None:
                        _e = _fan[_t] = [0, set(), set(), False]
                    _e[0] += 1
                    _e[1].add(_site)
                    if len(_e[2]) < 4:
                        _e[2].add(prefix)
                    elif prefix not in _e[2]:
                        _e[3] = True
        else:  # list
            for v in src:
                if isinstance(v, synth_ir.AST_NODE_TYPES):
                    if cloned is not None:
                        ck = (id(v), active, False)
                        if ck in cloned:
                            dst.append(cloned[ck])
                            continue
                        nd = _new_like(v)
                        cloned[ck] = nd
                    else:
                        nd = _new_like(v)
                    dst.append(nd)
                    stack.append((v, nd, active, False))
                elif isinstance(v, list):
                    if cloned is not None:
                        ck = (id(v), active)
                        if ck in cloned:
                            dst.append(cloned[ck])
                            continue
                        nl = []
                        cloned[ck] = nl
                    else:
                        nl = []
                    dst.append(nl)
                    stack.append((v, nl, active, False))
                else:
                    dst.append(v)
    return root

# ---------------------------------------------------------
# Function Body Inlining
# ---------------------------------------------------------

def _psig_warn_once(key, msg):
    if key in fo4_state._PSIG_WARNED:
        return
    fo4_state._PSIG_WARNED.add(key)
    # W15-C5 (ruled, summary-first families): the first 5 unique warnings of
    # a capped family print at WARNING; the remainder at DEBUG (full text
    # preserved); _psig_warn_summary emits the per-family total at the end of
    # the run. Non-capped families are untouched.
    fam = key[0] if isinstance(key, tuple) and key else str(key)
    if fam in fo4_state._PSIG_FAMILY_CAPPED:
        n = fo4_state._PSIG_FAMILY_COUNTS.get(fam, 0) + 1
        fo4_state._PSIG_FAMILY_COUNTS[fam] = n
        if n > 5:
            logging.getLogger(__name__).debug("[PSIG] %s: %s", key, msg)
            return
    logging.getLogger(__name__).warning("[PSIG] %s: %s", key, msg)


def _psig_warn_summary(logger):
    """W15-C5: one summary line per capped family that overflowed the first-5
    WARNING window (total known only at end of run).

    W24-C (hygiene C.i): the 'param-unresolved' family's line states its
    OWN unit -- N here is unique bare NAMEs (this warn key is
    ("param-unresolved", name), module-blind, by design: it carries the
    W15-C5 5-line cap) -- and points at the (module, name)-keyed
    [PARAM-UNRESOLVED-CENSUS], which is the one that actually counts
    events and pairs."""
    for fam, n in sorted(fo4_state._PSIG_FAMILY_COUNTS.items()):
        if n > 5:
            if fam == "param-unresolved":
                _pu = fo4_state._PARAM_UNRESOLVED
                _events = sum(_r["events"] for _r in _pu.values())
                logger.warning(
                    f"[PSIG] family 'param-unresolved': {n} unique NAME(s) "
                    f"(events={_events}, (module,name) pairs={len(_pu)} -- "
                    f"see [PARAM-UNRESOLVED-CENSUS])")
                continue
            logger.warning(f"[PSIG] family '{fam}': {n} unique warning(s) "
                           f"total (first 5 at WARNING, remainder at DEBUG)")



def _syntax_text(n):
    """Concatenated token text of a syntax-JSON subtree (trivia excluded)."""
    if isinstance(n, synth_ir.AST_NODE_TYPES):
        t = n.get("text")
        return (t if isinstance(t, str) else "") + "".join(
            _syntax_text(v) for k, v in n.items() if k != "trivia")
    if isinstance(n, list):
        return "".join(_syntax_text(x) for x in n)
    return ""


# SV literal forms that would otherwise tokenize as identifiers ("1'b1" ->
# "b1"): based literals (sized or not) and unbased-unsized ('0/'1/'x/'z).
fo4_state._SV_LITERAL_RE = re.compile(
    r"\d*\s*'\s*[sS]?[bBoOdDhH]\s*[0-9a-fA-FxXzZ_?]+|'[01xXzZ]")
fo4_state._IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_$]*")



def _normalize_brackets(name):
    """Strip dotted prefixes from inside `[...]` groups so that lookups
    against signal_map (whose keys carry the UNPREFIXED bracket content from
    the original AST walk) match references that went through
    prefix_identifiers (which prepends the scope inside the brackets too).

    Example: `mod.arr[mod.g_id]` -> `mod.arr[g_id]`.
    Comma-separated bracket items are each leaf-stripped individually."""
    if not name:
        return name
    bpos = name.find('[')
    if bpos < 0:
        return name
    tail_b = name[bpos:]
    if '.' not in tail_b and ' ' not in tail_b and '\t' not in tail_b and '\n' not in tail_b:
        return name
    def _repl(m):
        items = []
        for p in m.group(1).split(','):
            p = p.strip()
            if '.' in p:
                # leaf-strip, but preserve any trailing arithmetic / slice
                # suffix attached to the leaf (e.g. `mod.WCnt-1` -> `WCnt-1`).
                head, _, tail = p.rpartition('.')
                p = tail
            items.append(p)
        return '[' + ','.join(items) + ']'
    out = fo4_state._BRACKET_RE.sub(_repl, name)
    # Repeat once in case of nested-style content; idempotent for non-nested.
    return fo4_state._BRACKET_RE.sub(_repl, out)


def strip_top_level_brackets(path):
    """Strip balanced top-level `[...]` selector groups from `path`.

    Returns `(cleaned, top_count, saw_range)` where `top_count` counts only
    depth 0->1 bracket groups (never inner brackets inside an index like
    `m[s[0]]`) and `saw_range` is True iff a top-level group contains `:`
    at bracket depth 1 (never inside nested `m[s[1:0]]`). Falls back to
    innermost-first `_BRACKET_RE` stripping on unbalanced brackets.
    """
    if not path or '[' not in path:
        return path, 0, False
    out = []
    depth = 0
    top_count = 0
    saw_range = False
    cur_has_colon = False
    unbalanced = False
    for ch in path:
        if ch == '[':
            if depth == 0:
                cur_has_colon = False
            depth += 1
        elif ch == ']':
            if depth == 0:
                unbalanced = True
                break
            depth -= 1
            if depth == 0:
                top_count += 1
                if cur_has_colon:
                    saw_range = True
        elif ch == ':' and depth == 1:
            cur_has_colon = True
        elif depth == 0:
            out.append(ch)
    if not unbalanced and depth == 0:
        return "".join(out), top_count, saw_range
    # Unbalanced fallback: strip innermost-first to preserve malformed-path safety.
    cleaned = path
    nesting = 0
    saw_rng = False
    while True:
        m = fo4_state._BRACKET_RE.search(cleaned)
        if m is None:
            break
        if ':' in m.group(0):
            saw_rng = True
        cleaned = cleaned[:m.start()] + cleaned[m.end():]
        nesting += 1
    return cleaned, nesting, saw_rng



def _sanitize_signal(name):
    """Strip stray formatting artefacts from signal names emitted into the report.
    - Trailing empty `[]` (left over from a base-strip that lost its index)
    - Orphan right-brackets without a matching left-bracket
    - Dotted prefixes inside `[...]` (see _strip_bracket_prefixes)"""
    if not name: return name
    name = _EMPTY_BRACKETS_RE.sub('', name)
    diff = name.count(']') - name.count('[')
    if diff > 0:
        # remove the rightmost `diff` orphan ']' chars
        out, removed = [], 0
        for ch in reversed(name):
            if ch == ']' and removed < diff:
                removed += 1
                continue
            out.append(ch)
        name = ''.join(reversed(out))
    name = _strip_bracket_prefixes(name)
    return name


def _stages_with_endpoint(stages, endpoint, is_terminal, ff_split=None):
    """Rename the last stage to the endpoint, then add an FF-Overhead stage
    (W2-C1: the per-path launch/setup split -- 3.5 reg2reg, 1.5 in2reg,
    2.0 reg2out; None falls back to the pre-split flat constant) or a
    [TOP OUTPUT] marker for top-port terminals."""
    out = list(stages)
    if out:
        out[-1] = {**out[-1], "signal": endpoint}
    _ff = fo4_state.FF_TOTAL_OVERHEAD if ff_split is None else ff_split
    if is_terminal and endpoint.endswith("_dpin"):
        if _ff > 0:
            out.append(_make_stage(_ff, "FF Overhead", signal=f"-> {endpoint}"))
    elif is_terminal and out:
        # Top-level output port -- annotate the final stage's signal so reports
        # distinguish FF-pin paths from top-port paths.
        last = out[-1]
        out[-1] = {**last, "signal": f"{last.get('signal', endpoint)} -> [TOP OUTPUT]"}
        if _ff > 0:
            # W2-C1: FF-launched output path (reg2out) -- the launch rides as
            # an explicit stage so the header split stays column-consistent.
            out.append(_make_stage(_ff, "FF Overhead", signal=f"-> {endpoint}"))
    return out


def _build_path_records(final_delays):
    """Sort by total_delay desc and build path dicts with normalized stages + summary fields."""
    sorted_items = sorted(final_delays.items(), key=lambda x: x[1]["total_delay"], reverse=True)
    paths = []
    _san_cache = {}
    for rank, (sig, d) in enumerate(sorted_items, start=1):
        stages = _stages_with_endpoint(d.get("stages") or [], sig,
                                       d["is_terminal"], d.get("ff_split"))
        # Cumulative deltas + sanitize signal-name formatting artefacts.
        cum = 0.0
        for st in stages:
            sname = st.get("signal", "")
            if sname:
                cached = _san_cache.get(sname)
                if cached is None:
                    cached = _sanitize_signal(sname)
                    _san_cache[sname] = cached
                st["signal"] = cached
            cum += float(st.get("delay", 0.0))
            st["cumulative"] = round(cum, 2)
            st["delay"] = round(float(st["delay"]), 2)
        # Worst-stage summary (skip Startpoint/Wire/FF Overhead)
        worst_stage = None
        for st in stages:
            op = st.get("operator", "")
            if op in ("Startpoint", "Wire", "FF Overhead", "Constant", "Empty", "LoopBreak"): continue
            if worst_stage is None or st["delay"] > worst_stage["delay"]:
                worst_stage = st
        startpoint = stages[0]["signal"] if stages else ""
        paths.append({
            "rank": rank,
            "endpoint": sig,
            "is_terminal": d["is_terminal"],
            "total_fo4": round(d["total_delay"], 2),
            "comb_fo4": round(d["comb_delay"], 2),
            "ff_overhead": round(d["ff_split"] if d.get("ff_split") is not None
                                 else (fo4_state.FF_TOTAL_OVERHEAD
                                       if (d["is_terminal"] and sig.endswith("_dpin"))
                                       else 0.0), 2),
            "startpoint": startpoint,
            "worst_operator": worst_stage["operator"] if worst_stage else "",
            "worst_op_delay": worst_stage["delay"] if worst_stage else 0.0,
            "stages": stages,
        })
    return paths


def _format_op_label(stage):
    op = stage.get("operator", "")
    bw = stage.get("bit_width")
    if bw: return f"{op} ({bw}b)"
    return op


def _print_path_block(path):
    # W15-C5 (ruled): unit is LDE (LD collided with the CPU load term); the
    # Comb/FF split prints unconditionally (FF: 0 for terminal paths) and the
    # unit appears once, on the Total.
    print(f"Path #{path['rank']} -- Total: {path['total_fo4']} LDE "
          f"(Comb: {path['comb_fo4']} + FF: {path['ff_overhead'] or 0})"
          + ("  [TERMINAL]" if path['is_terminal'] else "")
          + ("  [ZERO-COMB]" if path.get("zero_comb") else "")
          + ("  [LOOPBRK]" if path.get("_loopbrk") else ""))
    print(f"Endpoint: {path['endpoint']}")
    print("-" * 80)
    print(f"  {'Stage':<5}  {'Delay(LDE)':>10}  {'Cumulative':>10}  {'Operator':<22}  Signal/Node")
    print(f"  {'-'*5}  {'-'*10}  {'-'*10}  {'-'*22}  {'-'*30}")
    n = len(path['stages'])
    for i, st in enumerate(path['stages']):
        op = st.get("operator", "")
        if i == 0 and op == "Startpoint":   tag = "[S]"
        elif i == n - 1 and op == "FF Overhead": tag = "[E]"
        elif i == n - 1 and path['is_terminal']: tag = "[E]"
        else: tag = f"{i:>3}"
        # W23-LOOPFORM: a stage whose arm set came from a capped unroll loop
        # (delay_calc._capped, an underscore key -- stripped from JSON/CSV
        # export, so goldens on any fixture that never caps stay byte-
        # identical) gets ` [UNROLL-CAP]` appended after the signal column,
        # identically for stdout and the .rpt body (same _print_path_block).
        _cap_suffix = " [UNROLL-CAP]" if st.get("_capped") else ""
        print(f"  {tag:<5}  {st['delay']:>10.2f}  {st['cumulative']:>10.2f}   {_format_op_label(st):<22}  {st.get('signal','')}{_cap_suffix}")
    print("-" * 80)
    print()


def _export_sanitize_paths(paths):
    """W6a-C1: strip internal `_`-prefixed keys (stage `_stop` metadata,
    path-level `_loopbrk` flags) from the export view. Keeps every external
    JSON byte-identical to the pre-W6a format unless the NUMBERS moved."""
    out = []
    for p in paths:
        q = {k: v for k, v in p.items() if not k.startswith("_")}
        q["stages"] = [{k: v for k, v in st.items() if not k.startswith("_")}
                       for st in p.get("stages", [])]
        out.append(q)
    return out


def export_report(paths, output_format, output_file, top_name, logger, detail=False):
    paths = _export_sanitize_paths(paths)
    if output_format == 'json':
        report = {
            "metadata": {
                "top_module": top_name,
                "total_paths": len(paths),
                "ff_launch": fo4_state.FF_LAUNCH,
                "ff_setup": fo4_state.FF_SETUP,
                "ff_overhead": fo4_state.FF_TOTAL_OVERHEAD,
            },
            "paths": paths,
        }
        with open(output_file, 'w') as f:
            json.dump(report, f, indent=2, allow_nan=False)
    elif output_format == 'csv':
        with open(output_file, 'w', newline='') as f:
            writer = csv.writer(f)
            writer.writerow(["Rank", "Endpoint", "Terminal", "Total_LD", "Comb_LD",
                             "FF_Overhead", "Num_Stages", "Startpoint", "Worst_Operator", "Worst_Op_Delay"])
            for p in paths:
                writer.writerow([p["rank"], p["endpoint"], p["is_terminal"],
                                 p["total_fo4"], p["comb_fo4"], p["ff_overhead"],
                                 len(p["stages"]), p["startpoint"],
                                 p["worst_operator"], p["worst_op_delay"]])
        if detail:
            base, ext = os.path.splitext(output_file)
            detail_file = f"{base}_detail{ext or '.csv'}"
            with open(detail_file, 'w', newline='') as f:
                writer = csv.writer(f)
                writer.writerow(["Path_ID", "Stage", "Delay_LD", "Cumulative_LD",
                                 "Operator", "Bit_Width", "Signal"])
                for p in paths:
                    for i, st in enumerate(p["stages"]):
                        writer.writerow([p["rank"], i, st["delay"], st["cumulative"],
                                         st.get("operator", ""), st.get("bit_width", ""),
                                         st.get("signal", "")])
            logger.info(f"Detail report exported to {detail_file}")
    logger.info(f"Report exported successfully to {output_file}")



def _canonical_ast(node, _memo=None):
    """Deterministic STRUCTURAL serialization of an AST subtree, used as a
    branch-dedup key for the ArtificialMux identical-branch collapse. Replaces
    the old first-leaf `extract_single_name` key, which collapsed N distinct
    accumulator branches `prev | (mask & data[i])` because their first leaf is
    always `prev`.

    Canonical form (recursive: kind + token text + children):
      dict  -> "<kind>{<key>:<canon>,...}"  child keys visited in SORTED order
               (independent of dict insertion order); the scalar `text` token
               emitted as "text:<value>"; `trivia` and every other scalar key
               skipped (so NO whitespace/comment/source-location leaks in).
      list  -> "[<canon>,...]"  list order preserved (it is semantic, e.g.
               selectors / call args).
      other -> ""  (bare scalars carry no structural identity).

    Subtrees serialized past 256 bytes are deterministically compressed with
    a 128-bit blake2b digest (#H:/#L:) so shared DAGs stay O(|V|+|E|) time and
    O(1) output size per node while preserving equal-subtree equality.

    Determinism: sorted keys + trivia skipped + text-only scalars => the same
    AST serializes byte-identically on every call and across re-parses. NOT for
    display."""
    node_types = _AST_NODE_TYPES
    cont_types = _AST_CONTAINER_TYPES
    if not (type(node) is dict or type(node) is list or isinstance(node, cont_types)):
        return ""
    memo = _memo if _memo is not None else {}
    in_progress = set()
    frames = [(0, node)]
    val_stack = []
    cycle_flags = []
    while frames:
        state, cur = frames.pop()
        if state == 0:
            if not (type(cur) is dict or type(cur) is list or isinstance(cur, cont_types)):
                val_stack.append("")
                continue
            oid = id(cur)
            cached = memo.get(oid)
            if cached is not None and cached[0] is cur:
                val_stack.append(cached[1])
                continue
            if oid in in_progress:
                val_stack.append("<CYCLE>")
                if cycle_flags:
                    cycle_flags[-1] = True
                continue
            in_progress.add(oid)
            cycle_flags.append(False)
            if type(cur) is dict or isinstance(cur, node_types):
                kind = cur.get("kind", "")
                plan = []
                children = []
                for key in sorted(cur.keys()):
                    if key == "trivia":
                        continue
                    v = cur[key]
                    if type(v) is dict or type(v) is list or isinstance(v, cont_types):
                        plan.append((True, key))
                        children.append(v)
                    elif key == "text":
                        plan.append((False, f"text:{v}"))
                    elif key in ("__mux_width", "__array_dims") and isinstance(v, int) and not isinstance(v, bool):
                        plan.append((False, f"{key}:{v}"))
                frames.append((1, (oid, cur, True, kind, plan, len(children))))
                for ch in reversed(children):
                    frames.append((0, ch))
            else:
                frames.append((1, (oid, cur, False, "", None, len(cur))))
                for ch in reversed(cur):
                    frames.append((0, ch))
        else:
            oid, cur, is_dict, kind, plan, n_ch = cur
            in_progress.discard(oid)
            hit_cycle = cycle_flags.pop()
            if hit_cycle and cycle_flags:
                cycle_flags[-1] = True
            if n_ch:
                child_vals = val_stack[len(val_stack) - n_ch:]
                del val_stack[len(val_stack) - n_ch:]
            else:
                child_vals = ()
            if is_dict:
                parts = []
                ci = 0
                for is_child, payload in plan:
                    if is_child:
                        parts.append(f"{payload}:{child_vals[ci]}")
                        ci += 1
                    else:
                        parts.append(payload)
                s = kind + "{" + ",".join(parts) + "}"
                if len(s) > 256:
                    s = "#H:" + hashlib.blake2b(
                        s.encode("utf-8", errors="surrogateescape"), digest_size=16
                    ).hexdigest()
            else:
                s = "[" + ",".join(child_vals) + "]"
                if len(s) > 256:
                    s = "#L:" + hashlib.blake2b(
                        s.encode("utf-8", errors="surrogateescape"), digest_size=16
                    ).hexdigest()
            if not hit_cycle:
                memo[oid] = (cur, s)
            val_stack.append(s)
    return val_stack[-1] if val_stack else ""


class LazySignalError(RuntimeError):
    """A stage's `signal` was read as text before it was materialised."""


class LazySignal:
    """C1a (ledger 49.7): a stage's DISPLAY-ONLY `signal` text, deferred.

    `_operand_snippet` / `_compound_snippet` / `_mux_signal` render a stage's
    signal column at stage-CREATION time, for every stage the walk creates --
    but only the stages on each root's WINNING chain are ever shown. This
    carries the renderer plus its arguments instead, and `_materialize_stages`
    turns it into the IDENTICAL plain string at one point: the temp_delays
    write in cli.py, for that root's chain only.

    The render is a pure function of the frozen AST node dicts (`node.get` /
    extract_single_name / extract_signals -- no ctx, no elaborator state), so
    it yields the same string whenever it runs. Stage dicts are shared objects
    across roots (the walk memo serves the same chain to many terminals), so
    materialisation is IN PLACE and a chain rendered for one root is already
    text for the next.

    Any consumer that reads it as text before materialisation raises
    LazySignalError -- it must never silently render as something else.
    """
    __slots__ = ("fn", "args")

    def __init__(self, fn, *args):
        self.fn = fn
        self.args = args

    def render(self):
        return self.fn(*self.args)

    def _unmaterialised(self):
        raise LazySignalError(
            f"stage signal read before materialisation (renderer "
            f"{getattr(self.fn, '__name__', self.fn)!r}) -- every consumer "
            f"must run after _materialize_stages at the temp_delays write")

    __str__ = _unmaterialised
    __repr__ = _unmaterialised


def _materialize_stages(stages):
    """Render every LazySignal in `stages` to its plain string, IN PLACE.
    Called once per root at the temp_delays write, before _build_path_records,
    --find, the FEATAB error path, the diagnostic samplers, P1-XCHECK and the
    --shard-out JSON dump (a shard worker never reaches report assembly, so
    anything not plain text by then is lost across the process boundary)."""
    for st in stages:
        sig = st.get("signal")
        if type(sig) is LazySignal:
            st["signal"] = sig.render()
    return stages


def _make_stage(delay, operator, signal="", bit_width=None, stop=None, capped=None):
    s = {"delay": float(delay), "operator": operator, "signal": signal}
    if bit_width is not None: s["bit_width"] = int(bit_width)
    # W6a-C1: walk-side stop metadata (stop_class / resolved flop key / raw
    # creation-time signal). Stored under an UNDERSCORE key: _with_signal's
    # `{**stage, ...}` copy carries it through every alias re-tag untouched
    # (alias-immunity), and the export layer strips `_`-prefixed keys so
    # goldens stay byte-identical.
    if stop is not None: s["_stop"] = stop
    # W23-LOOPFORM: `capped` is the "module:var" site id when this stage's
    # arm set came from a capped-out unroll loop (delay_calc.py priority/
    # decoded/case mux label sites). Same underscore-key alias-immunity /
    # export-strip treatment as `_stop`; the print path (_print_path_block
    # below) appends ` [UNROLL-CAP]` to the row when it's set.
    if capped is not None: s["_capped"] = capped
    return s


def _strip_bracket_prefixes(name):
    """Leaf-strip dotted tokens inside every `[...]` group, leaving the
    hierarchical path OUTSIDE the brackets untouched. Range bounds (`a:b`)
    and arithmetic operands (`a-b`, `a+b`, ...) are each handled token-by-
    token so each side of the operator is independently stripped.

    Examples:
      [mod.scope.g_idx]             -> [g_idx]
      [mod.NEntries-1:0]            -> [NEntries-1:0]
      [mod.a.NEnt:mod.a.NEnt-mod.a.g_rdy] -> [NEnt:NEnt-g_rdy]
      [g_tgt][g_src]                -> [g_tgt][g_src]
    The path outside the brackets (the signal's own hierarchy) is preserved
    -- only bracket contents are normalised."""
    if not name or '[' not in name: return name
    out = []
    i = 0
    n = len(name)
    while i < n:
        c = name[i]
        if c == '[':
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if name[j] == '[': depth += 1
                elif name[j] == ']': depth -= 1
                j += 1
            inner = name[i + 1:j - 1] if j > i + 1 else ""
            # Recurse so nested [...] groups inside the bracket content are
            # normalised first (rare in practice but cheap to support).
            if '[' in inner:
                inner = _strip_bracket_prefixes(inner)
            inner = fo4_state._BRACKET_TOKEN_RE.sub(
                lambda m: m.group(0).rsplit('.', 1)[-1] if '.' in m.group(0) else m.group(0),
                inner,
            )
            out.append('[' + inner + ']')
            i = j
        else:
            out.append(c)
            i += 1
    return ''.join(out)


class ChunkedDepSet:
    """Pairwise-disjoint chunked set container for large dependency sets.

    Keeps a single active set chunk while small (fast path) and spills newly
    inserted items into additional chunks once the tail chunk reaches
    chunk_size, avoiding repeated large-table reallocations. Membership,
    disjointness, and subset checks use C-level set operations per chunk.
    """
    __slots__ = ("_chunks", "_len", "_chunk_size")

    def __init__(self, iterable=None, chunk_size=64):
        if not isinstance(chunk_size, int) or isinstance(chunk_size, bool) or chunk_size < 1:
            raise ValueError(f"chunk_size must be a positive int, got {chunk_size!r}")
        self._chunk_size = chunk_size
        self._chunks = []
        self._len = 0
        if iterable is not None:
            self.update(iterable)

    def __contains__(self, item):
        for ch in self._chunks:
            if item in ch:
                return True
        return False

    def __len__(self):
        return self._len

    def __bool__(self):
        return self._len > 0

    def __iter__(self):
        for ch in self._chunks:
            yield from ch

    def add(self, item):
        chunks = self._chunks
        for ch in chunks:
            if item in ch:
                return
        if not chunks or len(chunks[-1]) >= self._chunk_size:
            chunks.append({item})
        else:
            chunks[-1].add(item)
        self._len += 1

    def update(self, iterable):
        if isinstance(iterable, ChunkedDepSet):
            for ch in iterable._chunks:
                for item in ch:
                    self.add(item)
            return
        for item in iterable:
            self.add(item)

    def discard(self, item):
        chunks = self._chunks
        for idx, ch in enumerate(chunks):
            if item in ch:
                ch.remove(item)
                self._len -= 1
                if not ch:
                    del chunks[idx]
                return

    def isdisjoint(self, other):
        if isinstance(other, ChunkedDepSet):
            if not self._chunks or not other._chunks:
                return True
            for c1 in self._chunks:
                for c2 in other._chunks:
                    if not c1.isdisjoint(c2):
                        return False
            return True
        other_s = other if isinstance(other, (set, frozenset)) else set(other)
        if not self._chunks or not other_s:
            return True
        for ch in self._chunks:
            if not ch.isdisjoint(other_s):
                return False
        return True

    def issubset(self, other):
        if isinstance(other, ChunkedDepSet):
            if not self._chunks:
                return True
            if len(self) > len(other):
                return False
            if len(other._chunks) == 1:
                tgt = other._chunks[0]
                return all(ch <= tgt for ch in self._chunks)
            tgt = other.to_frozenset()
            return all(ch <= tgt for ch in self._chunks)
        other_s = other if isinstance(other, (set, frozenset)) else set(other)
        if not self._chunks:
            return True
        return all(ch <= other_s for ch in self._chunks)

    def copy(self):
        dup = ChunkedDepSet(chunk_size=self._chunk_size)
        dup._chunks = [set(ch) for ch in self._chunks]
        dup._len = self._len
        return dup

    def to_frozenset(self):
        if not self._chunks:
            return frozenset()
        if len(self._chunks) == 1:
            return frozenset(self._chunks[0])
        merged = set()
        for ch in self._chunks:
            merged.update(ch)
        return frozenset(merged)
