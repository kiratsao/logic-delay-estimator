"""Move-only split from src/delay_calc.py (Wave A1a)."""

import re
import logging
import fo4_state
import synth_ir
import delay_memo
import delay_w31
import delay_width
from collections import deque
from const_eval import _eval_const_int, _unwrap_prop_seq_expr
from utils import (
    _canonical_ast, _make_stage, _normalize_brackets, mux_trace_idents, extract_signals,
    extract_single_name, get_node_name, strip_top_level_brackets, LazySignal,
)

def _agg_relation(request, winner):
    """Is `winner` INSIDE what a read of `request` touches, provably OUTSIDE
    it, or UNDECIDABLE?

    THIS IS THE PREDICATE S2 GOT WRONG, so it is deliberately conservative:
    UNDECIDABLE IS THE DEFAULT and every answer other than a proof lands
    there. A phantom `outside` would manufacture evidence for a residual that
    is not firing and send the next wave chasing nothing; an undercounted
    `outside` only makes the reported size a LOWER BOUND, which is stated
    wherever the number is printed.

      inside      winner is a bracket-boundary sub-path of request AND every
                  corresponding selector of the winner is CONTAINED in the
                  request's.
      outside     the literal path matches up to some bracket, and there the
                  two selectors are provably DISJOINT.
      undecidable everything else -- differing field paths, partial overlap
                  (v[2:1] vs v[1:0]), a request narrower than the winner, or
                  any selector that _agg_sig could not decide.
    """
    _rs, _ws = delay_width._agg_sig(request), delay_width._agg_sig(winner)
    if _rs is None or _ws is None:
        return "undecidable"
    _rt, _wt = delay_width._agg_tokens(_rs), delay_width._agg_tokens(_ws)
    if _rt is None or _wt is None:
        return "undecidable"
    _rtoks, _rtail = _rt
    _wtoks, _wtail = _wt
    if len(_wtoks) < len(_rtoks):
        return "undecidable"            # request deeper than the winner
    for _i, (_rtext, (_rlo, _rhi)) in enumerate(_rtoks):
        _wtext, (_wlo, _whi) = _wtoks[_i]
        if _rtext != _wtext:
            return "undecidable"        # different field path: not proven
        if _whi < _rlo or _wlo > _rhi:
            return "outside"            # provably disjoint bits
        if not (_rlo <= _wlo and _whi <= _rhi):
            return "undecidable"        # partial overlap: NOT distinct (S2)
    # every selector contained; the winner may carry a deeper tail/path
    _rest = _wtoks[len(_rtoks)][0] if len(_wtoks) > len(_rtoks) else _wtail
    if _rtail and not (_rest == _rtail or _rest.startswith(_rtail)):
        return "undecidable"
    return "inside"


# The classifier's OWN acceptance table (ruled: the instrument must not run
# without it passing). S1 rows pin the [N:N] collapse; the six S2 rows pin
# alias / containment / overlap as NOT-outside. The POSITIVE rows are what
# stop a classifier that answers "undecidable" to everything from passing
# vacuously -- the w13_foldneg lesson.
_AGG_SELFTEST_SIG = fo4_state.external_state_var("delay_scc_prep", "_AGG_SELFTEST_SIG", lambda: [
    ("v[2:2]", "v[2]"), ("tgt_sel[0][1-1:0]", "tgt_sel[0][0]"),
    ("v[1-1]", "v[0]"), ("r[1-1][0]", "r[0][0]"),
    ("acc[idx[0]]", None), ("acc[g]", None), ("x[1 +: 2]", None),
    ("x[2'd1]", None),
], "preserve_across_runs", "shared_readonly", "delay_walk")


_AGG_SELFTEST_NOT_OUTSIDE = fo4_state.external_state_var("delay_scc_prep", "_AGG_SELFTEST_NOT_OUTSIDE", lambda: [
    ("v[2]", "v[2:2]"), ("x[0]", "x[0:0]"),          # ALIAS: same bit
    ("r[0]", "r[0][1]"), ("arr[0]", "arr[0].f"),     # CONTAINMENT
    ("v[1:0]", "v[0]"), ("v[2:1]", "v[1:0]"),        # OVERLAP
], "preserve_across_runs", "shared_readonly", "delay_walk")


_AGG_SELFTEST_OUTSIDE = fo4_state.external_state_var("delay_scc_prep", "_AGG_SELFTEST_OUTSIDE", lambda: [
    ("v[1:0]", "v[3]"), ("r[0][0]", "r[1][0]"), ("v[0]", "v[1]"),
    ("v[1:0]", "v[3:2]"),
], "preserve_across_runs", "shared_readonly", "delay_walk")


def _agg_selftest():
    """Fail LOUD before the instrument produces a single number."""
    if fo4_state._AGG_SELFTEST_DONE[0]:
        return
    bad = []
    for _k, _want in _AGG_SELFTEST_SIG:
        _got = delay_width._agg_sig(_k)
        if _got != _want:
            bad.append(f"_agg_sig({_k!r}) = {_got!r}, expected {_want!r}")
    for _a, _b in _AGG_SELFTEST_NOT_OUTSIDE:
        if _agg_relation(_a, _b) == "outside":
            bad.append(f"_agg_relation({_a!r}, {_b!r}) = 'outside' -- alias/"
                       f"containment/overlap is NOT provably outside (S2)")
    for _a, _b in _AGG_SELFTEST_OUTSIDE:
        if _agg_relation(_a, _b) != "outside":
            bad.append(f"_agg_relation({_a!r}, {_b!r}) = "
                       f"{_agg_relation(_a, _b)!r}, expected 'outside' -- "
                       f"a classifier that never proves 'outside' would pass "
                       f"the S2 rows vacuously and size residual (a) as zero")
    if bad:
        raise RuntimeError(
            "[AGG-REACH] classifier self-test FAILED; refusing to emit "
            "sizing numbers from a predicate that cannot be trusted. This is "
            "the same predicate S2 got wrong, so a bug here would manufacture "
            "phantom OUTSIDE counts. Failures:\n  " + "\n  ".join(bad))
    fo4_state._AGG_SELFTEST_DONE[0] = True


def _agg_note(site, request, winner, worst_d, best_inside_d, relation,
              inside_seen=False):
    """Book one aggregate resolution. LOG-ONLY: nothing here touches billing.
    Counts are NEVER capped (W10); only the printed samples are."""
    fo4_state._AGG_COUNTS[site][relation] += 1
    if relation != "outside":
        return
    # TRIAGE FIELD, and it matters: `outside` proves the winner is a
    # DIFFERENT element from the one read -- it does NOT prove an over-count,
    # because the winner may still sit in the read's transitive fan-in (a
    # non-unrolled `acc[g] = acc[g-1] | a` chain is exactly that: a read of
    # acc[3] winning on acc[0] is NOT inflated, acc[0] really is upstream).
    # The discriminator is whether a candidate the read PROVABLY DOES touch
    # was available and lost: then a lossy max was preferred over a covered
    # answer, which is the unambiguous sub-class.
    # (A first cut asked instead whether an EXACT key for the read existed.
    # That was wrong for precisely the family that matters: a RANGE request
    # folds to `v[1:0]`, which is never itself a key even though every bit it
    # covers is one -- it graded the strongest witness as weak.)
    fo4_state._AGG_RECORDS.append({
        "inside_candidate_available": bool(inside_seen),
        "site": site,
        "endpoint_cut": fo4_state._CUR_ROOT[0],
        "request": request,
        "winner": winner,
        "request_sig": delay_width._agg_sig(request),
        "winner_sig": delay_width._agg_sig(winner),
        "worst_d": round(worst_d, 4),
        "best_inside_d": round(best_inside_d, 4),
        "delta": round(worst_d - best_inside_d, 4),
    })


def _big_mux_census(node, branches, label, capped_site, signal=""):
    """W23-LOOPFORM section B item 6: log-only, once per SITE, for every
    priority/decoded/case mux stage with >= 64 branches -- helps the field
    adjudicate a large fan-in mux that is NOT a cap hit (a cap hit mints
    exactly fo4_state._UNROLL_CAP arms; a big mux under the cap is genuine
    RTL structure, e.g. the ~948-arm variant in ledger 45.0). Cheap: scans
    only the first 8 branches for loop-induction identifiers.
    Verifier fix V2c: `__key` (set by register_assignment's merge path) is
    ABSENT for a top-level, unconditioned case-statement's first write
    (register_assignment's plain-store branch never stamps a key) -- every
    such case mux shared the literal '?' dedup key and only the FIRST one
    in the whole run ever logged. Dedup key is `__key` when present, else
    (label, signal) -- the stage's own rendered text.
    Round-3 fix: (label, signal) alone still collides when two case muxes
    share the SAME select/signal rendering but write DIFFERENT lhs (the
    select is what the rendered snippet shows, not the lhs) -- e.g. two
    70-way case statements on the same `sel` writing to different
    variables. fo4_state._W4_LHS[0] (the terminal cli.py is CURRENTLY
    computing -- set once per root, unchanged for the whole walk of that
    root's RHS, so it is still correct here deep inside the recursion) is
    now part of the key when `__key` is absent, and is also what prints in
    the `lhs=` field instead of the honest-but-uninformative '?'."""
    if len(branches) < 64:
        return
    # C1a: the dedup key is the stage's RENDERED text, so force the lazy
    # signal here -- the census is one of the few EAGER consumers (it fires
    # only for >= 64-arm muxes, so this costs nothing on the common path).
    if type(signal) is LazySignal:
        signal = signal.render()
    _key_field = node.get("__key")
    lhs = _key_field or fo4_state._W4_LHS[0] or "?"
    dedup_key = _key_field if _key_field else (label, signal, fo4_state._W4_LHS[0])
    if dedup_key in fo4_state._BIG_MUX_LOGGED:
        return
    fo4_state._BIG_MUX_LOGGED.add(dedup_key)
    loop_idents = set()
    for b in branches[:8]:
        for ident in mux_trace_idents(b):
            if ident in fo4_state._LOOPVAR_LEAVES:
                loop_idents.add(ident)
    logging.getLogger(__name__).info(
        "[BIG-MUX] lhs=%s branches=%d label=%s capped=%s loop_vars=%s",
        lhs, len(branches), label, "yes" if capped_site else "no",
        ",".join(sorted(loop_idents)) if loop_idents else "-")


def _bill_power_op(left_node, l_d, l_st, r_d, r_st, width, sig):
    """Shared billing for PowerExpression and binary '**'."""
    if delay_width._eval_const_int_scoped(left_node) == 2:
        op_delay = delay_memo.op_fo4("<<", max(width, 2))
        label = "Pow2Shift"
        out = list(r_st)
        out.append(_make_stage(op_delay, label, bit_width=width, signal=sig))
        return (r_d + op_delay, out)
    fo4_state._DIAG_B3_OPS["**"] = fo4_state._DIAG_B3_OPS.get("**", 0) + 1
    if fo4_state._DIAG_B3_OPS["**"] == 1:
        logging.getLogger(__name__).warning(
            "[B3-POWER] non-constant general exponent '**' -- "
            "conservative multiply fallback billed (width=%d)", width)
    op_delay = delay_memo.op_fo4("*", width)
    out = list(l_st if l_d >= r_d else r_st)
    out.append(_make_stage(op_delay, "PowerFallback", bit_width=width, signal=sig))
    return (max(l_d, r_d) + op_delay, out)


def _subtree_contains_obj(root, target):
    """Iterative identity check: True iff exact dict `target` appears anywhere inside `root`."""
    if root is target:
        return True
    if not isinstance(root, synth_ir.AST_CONTAINER_TYPES) or not isinstance(target, synth_ir.AST_NODE_TYPES):
        return False
    stack = [root]
    seen = set()
    while stack:
        cur = stack.pop()
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            if cur is target:
                return True
            if cur.get("kind") in ("ArtificialSsaSlot", "IdentifierName"):
                continue
            for v in cur.values():
                if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(v)
        else:
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
    return False


def _lookup_ssa_expr(sid):
    """Return the bound AST dict for `sid` from the innermost active SSA expr frame."""
    if not sid:
        return None
    for env in reversed(fo4_state._SSA_EXPR_STACK):
        expr = env.get(sid)
        if expr is not None:
            return expr
    return None


def _subtrees_use_ssa_slot(roots, target_sid):
    """Iterative check: True iff any root reaches `ArtificialSsaSlot(target_sid)`."""
    if not target_sid or not roots:
        return False
    stack = list(roots)
    seen_ids = set()
    seen_sids = set()
    while stack:
        cur = stack.pop()
        if not isinstance(cur, synth_ir.AST_CONTAINER_TYPES):
            continue
        cid = id(cur)
        if cid in seen_ids:
            continue
        seen_ids.add(cid)
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            kind = cur.get("kind")
            if kind == "IdentifierName":
                continue
            if kind == "ArtificialSsaSlot":
                sid = (cur.get("slot_tag") or {}).get("text", "")
                if sid == target_sid:
                    return True
                if sid and sid not in seen_sids:
                    seen_sids.add(sid)
                    bexpr = _lookup_ssa_expr(sid)
                    if isinstance(bexpr, synth_ir.AST_NODE_TYPES):
                        stack.append(bexpr)
                continue
            for v in cur.values():
                if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(v)
        else:
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
    return False


def _ast_has_seq_graph(node, memo=None):
    """Iterative check: True iff `node` contains an ArtificialSeqGraph before crossing identifiers."""
    if not isinstance(node, synth_ir.AST_CONTAINER_TYPES):
        return False
    if memo is not None and isinstance(node, synth_ir.AST_NODE_TYPES):
        ent = memo.get(id(node))
        if ent is not None and ent[0] is node:
            return ent[1]
    stack = [node]
    seen = set()
    res = False
    while stack:
        cur = stack.pop()
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            k = cur.get("kind", "")
            if k == "ArtificialSeqGraph":
                res = True
                break
            if k in ("ArtificialSsaSlot", "IdentifierName", "IdentifierSelectName"):
                continue
            for kk, vv in cur.items():
                if kk not in delay_w31._W31_PURE_TOKEN_KEYS and isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(vv)
        else:
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
    if memo is not None and isinstance(node, synth_ir.AST_NODE_TYPES) and len(memo) < 16384:
        memo[id(node)] = (node, res)
    return res


def _collect_seq_graph_targets(bindings, gmap, sg_memo=None, has_sg_memo=None):
    """Collect signal keys in `gmap` referenced by `bindings` whose drivers contain ArtificialSeqGraph."""
    out = []
    seen_targets = set()
    for b in bindings:
        if not isinstance(b, synth_ir.AST_NODE_TYPES):
            continue
        bexpr = b.get("expr")
        if not isinstance(bexpr, synth_ir.AST_NODE_TYPES):
            continue
        bid = id(bexpr)
        b_targets = None
        if sg_memo is not None:
            ent = sg_memo.get(bid)
            if ent is not None and ent[0] is bexpr:
                b_targets = ent[1]
        if b_targets is None:
            found = []
            seen_b = set()
            seen_nodes = set()
            stack = [bexpr]
            while stack:
                cur = stack.pop()
                cid = id(cur)
                if cid in seen_nodes:
                    continue
                seen_nodes.add(cid)
                if isinstance(cur, synth_ir.AST_NODE_TYPES):
                    k = cur.get("kind", "")
                    if k == "ArtificialSsaSlot":
                        continue
                    if k in ("IdentifierName", "IdentifierSelectName", "MemberAccessExpression", "ScopedName"):
                        nm = extract_single_name(cur)
                        if nm:
                            cand = nm if nm in gmap else _normalize_brackets(nm)
                            if cand not in gmap and "[" in nm:
                                p = nm.rfind("[")
                                if p > 0 and nm[:p] in gmap:
                                    cand = nm[:p]
                            if cand in gmap and cand not in seen_b:
                                seen_b.add(cand)
                                if _ast_has_seq_graph(gmap[cand], memo=has_sg_memo):
                                    found.append(cand)
                        continue
                    for kk, vv in cur.items():
                        if kk not in delay_w31._W31_PURE_TOKEN_KEYS and isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                            stack.append(vv)
                else:
                    for it in cur:
                        if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                            stack.append(it)
            b_targets = tuple(found)
            if sg_memo is not None and len(sg_memo) < 16384:
                sg_memo[bid] = (bexpr, b_targets)
        for cand in b_targets:
            if cand not in seen_targets:
                seen_targets.add(cand)
                out.append(cand)
    return out


def _flatten_priority_ternary(node, is_self_q_fn):
    """Flatten a right-nested ConditionalExpression chain with no inner self-Q.

    Returns (sels, datas) with len(datas) == len(sels) + 1, or None if not a
    pure N>=3 chain.
    """
    sels = []
    datas = []
    seen_sids = set()
    cur = node
    while isinstance(cur, synth_ir.AST_NODE_TYPES):
        for _ in range(6):
            cur = _unwrap_prop_seq_expr(cur)
            if isinstance(cur, synth_ir.AST_NODE_TYPES) and cur.get("kind") == "ParenthesizedExpression":
                nxt = cur.get("expression") or cur.get("expr")
                if isinstance(nxt, synth_ir.AST_NODE_TYPES):
                    cur = nxt
                    continue
            break
        if isinstance(cur, synth_ir.AST_NODE_TYPES) and cur.get("kind") == "ArtificialSsaSlot":
            sid = (cur.get("slot_tag") or {}).get("text", "")
            if not sid or sid in seen_sids:
                break
            s_expr = _lookup_ssa_expr(sid)
            if not isinstance(s_expr, synth_ir.AST_NODE_TYPES):
                break
            for _ in range(6):
                s_expr = _unwrap_prop_seq_expr(s_expr)
                if isinstance(s_expr, synth_ir.AST_NODE_TYPES) and s_expr.get("kind") == "ParenthesizedExpression":
                    nxt = s_expr.get("expression") or s_expr.get("expr")
                    if isinstance(nxt, synth_ir.AST_NODE_TYPES):
                        s_expr = nxt
                        continue
                break
            if not isinstance(s_expr, synth_ir.AST_NODE_TYPES) or s_expr.get("kind") != "ConditionalExpression":
                break
            if _subtrees_use_ssa_slot(sels + datas, sid):
                return None
            seen_sids.add(sid)
            cur = s_expr
        if not isinstance(cur, synth_ir.AST_NODE_TYPES) or cur.get("kind") != "ConditionalExpression":
            break
        pred = cur.get("predicate")
        left = cur.get("left")
        right = cur.get("right")
        if pred is None or not isinstance(left, synth_ir.AST_NODE_TYPES) or not isinstance(right, synth_ir.AST_NODE_TYPES):
            return None
        if is_self_q_fn(left) or is_self_q_fn(right):
            return None
        r_unw = right
        for _ in range(6):
            r_unw = _unwrap_prop_seq_expr(r_unw)
            if isinstance(r_unw, synth_ir.AST_NODE_TYPES) and r_unw.get("kind") == "ParenthesizedExpression":
                nxt = r_unw.get("expression") or r_unw.get("expr")
                if isinstance(nxt, synth_ir.AST_NODE_TYPES):
                    r_unw = nxt
                    continue
            break
        if isinstance(r_unw, synth_ir.AST_NODE_TYPES) and r_unw.get("kind") == "ConditionalExpression":
            if _subtree_contains_obj(left, r_unw):
                return None
        elif isinstance(r_unw, synth_ir.AST_NODE_TYPES) and r_unw.get("kind") == "ArtificialSsaSlot":
            rsid = (r_unw.get("slot_tag") or {}).get("text", "")
            if rsid and _subtrees_use_ssa_slot([pred, left], rsid):
                return None
        sels.append(pred)
        datas.append(left)
        cur = right
    if len(sels) < 2 or not isinstance(cur, synth_ir.AST_NODE_TYPES):
        return None
    if is_self_q_fn(cur):
        return None
    datas.append(cur)
    return (sels, datas)


_DAG_MEMO_SKIP_KINDS = frozenset((
    "IdentifierName", "IdentifierSelectName", "MemberAccessExpression",
    "ElementSelectExpression", "ScopedName",
    "IntegerLiteralExpression", "IntegerVectorExpression",
    "UnbasedUnsizedLiteralExpression", "RealLiteralExpression",
    "TimeLiteralExpression", "StringLiteralExpression",
    "ArtificialSsaSlot", "ParenthesizedExpression",
))


_DAG_MEMO_CAP = 4


_EMPTY_FS = frozenset()


def _is_runtime_selector_expr(expr, elaborator_inst_map):
    """Conservative runtime-selector check shared by IdentifierSelectName and ArtificialExprSelect."""
    if not isinstance(expr, synth_ir.AST_NODE_TYPES):
        return False
    if expr.get("__uninit_decl"):
        return True
    if expr.get("kind") == "IntegerLiteralExpression":
        _lt = expr.get("literal")
        if isinstance(_lt, synth_ir.AST_NODE_TYPES):
            _txt = _lt.get("text", "")
            if _txt and _txt.isascii() and _txt.isdigit():
                return False
    if _eval_const_int(expr) is not None:
        return False
    _stk = [expr]
    _seen = set()
    while _stk:
        _cur = _stk.pop()
        _cid = id(_cur)
        if _cid in _seen:
            continue
        _seen.add(_cid)
        if isinstance(_cur, synth_ir.AST_NODE_TYPES):
            if _cur.get("kind") == "ArtificialSsaSlot" or _cur.get("__uninit_decl"):
                return True
            for _kk, _vv in _cur.items():
                if _kk not in ("trivia", "operatorToken", "identifier", "literal") and isinstance(_vv, synth_ir.AST_CONTAINER_TYPES):
                    _stk.append(_vv)
        elif isinstance(_cur, list):
            for _it in _cur:
                if isinstance(_it, synth_ir.AST_CONTAINER_TYPES):
                    _stk.append(_it)
    nm0 = extract_single_name(expr)
    _is_param = delay_memo._ACTIVE_SERVICES[0].is_parameter_name
    if nm0 and _is_param(nm0, elaborator_inst_map):
        return False
    if nm0 and '[' in nm0 and _is_param(nm0.split('[')[0], elaborator_inst_map):
        return False
    for nm in extract_signals(expr):
        cleaned = nm
        while '[' in cleaned:
            nxt = delay_memo._BRACKET_RE.sub('', cleaned, count=1)
            if nxt == cleaned:
                break
            cleaned = nxt
        parts = cleaned.split(".")
        if len(parts) < 2:
            continue
        sig = parts[-1]
        inst_path = ".".join(parts[:-1])
        if inst_path not in elaborator_inst_map:
            continue
        try:
            sym = elaborator_inst_map[inst_path].find(sig)
            if sym is None:
                continue
            sk_str = str(getattr(sym, "kind", ""))
            if any(k in sk_str for k in ("Port", "Net", "Variable")):
                return True
            continue
        except Exception as _e:
            fo4_state._DYNSEL_PROBE_EXC[0] += 1
            logging.getLogger(__name__).debug(
                "[DynSel] selector probe raised (%r) -- treated as static", _e)
            continue
    return False


def _swap_w4_lhs_tok(ctx, name, node=None):
    """Track active 2-D/slice LHS only when its RHS AST directly mentions itself."""
    prev = ctx.w4_lhs_tok
    if prev is not None:
        ctx.current_path.discard(prev)
    tok = None
    if (name and node is not None and ctx.scc_step is None
            and (name.count('[') >= 2 or ':' in name)):
        norm_nm = _normalize_brackets(name) if '[' in name else name
        if _ast_mentions_signal(node, name, norm_nm, ctx.seq_self_ref_memo):
            tok = ("<w4-lhs-2d>", name)
    ctx.w4_lhs_tok = tok
    if tok is not None:
        ctx.current_path.add(tok)
    return (prev, tok)


def _ast_mentions_signal(node, target, norm_target, cache):
    """Return True iff AST `node` contains a direct reference matching `target` or `norm_target`."""
    if not target or not isinstance(node, synth_ir.AST_CONTAINER_TYPES):
        return False
    ck = (id(node), target)
    hit = cache.get(ck)
    if hit is not None and hit[0] is node:
        return hit[1]
    found = False
    stack = [node]
    seen = set()
    while stack:
        cur = stack.pop()
        if not isinstance(cur, synth_ir.AST_CONTAINER_TYPES):
            continue
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            if cur.get("kind", "") in _OPT_REF_KS:
                nm = get_node_name(cur)
                if nm:
                    if nm == target or nm == norm_target:
                        found = True
                        break
                    if '[' in nm:
                        nn = _normalize_brackets(nm)
                        if nn == target or nn == norm_target:
                            found = True
                            break
            for kk, vv in cur.items():
                if kk not in _OPT_SKIP_KS and isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(vv)
        else:
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
    if len(cache) >= 32768:
        cache.clear()
    cache[ck] = (node, found)
    return found


def _selfref_accumulate_op(branches, own_key=""):
    """OP in ('|','&','^') when the branches are an explicit self-referential
    accumulate `lhs = lhs OP term` per loop iteration (the idiom slang does NOT
    tag with __compound_op, unlike `|=`/`&=`); else None. Lets such a mux take
    the SAME AOI/parallel-OR-tree path the `|=` masked-AOI already uses (the
    fixed Bug-X shape), instead of falling through to priority.

    Caller must FIRST confirm `loop_branches` (>=2 branches, every non-init
    branch loop-origin). GATE here (all required, else None):
      * every non-init branch is `X OP term` with OP in ('|','&','^');
      * OP is uniform across all non-init branches;
      * all those `X` (leftmost spine root) share ONE _canonical_ast == the self-ref
        LHS (so it is a genuine accumulate, not `a|b`,`c|d` from distinct srcs)
        and are bare references matching `own_key` when given.
    The init branch (branches[0]) is not inspected (handled by the AOI path)."""
    op_seen = None
    left_sig = None
    own_has_brk = "[" in (own_key or "")
    own_bare = own_key or ""
    while "[" in own_bare:
        _lb = own_bare.find("[")
        _rb = own_bare.find("]", _lb)
        if _rb < 0:
            break
        own_bare = own_bare[:_lb] + own_bare[_rb + 1:]
    for b in branches[1:]:
        if not isinstance(b, synth_ir.AST_NODE_TYPES):
            return None
        op = delay_width._node_binop_text(b)
        if op not in ("|", "&", "^"):
            return None
        if op_seen is None:
            op_seen = op
        elif op != op_seen:
            return None
        root_l = b.get("left")
        while isinstance(root_l, synth_ir.AST_NODE_TYPES):
            u_l = delay_width._unwrap_parens_shallow(root_l)
            if isinstance(u_l, synth_ir.AST_NODE_TYPES) and delay_width._node_binop_text(u_l) == op:
                root_l = u_l.get("left")
            else:
                root_l = u_l
                break
        if not isinstance(root_l, synth_ir.AST_NODE_TYPES):
            return None
        rk = root_l.get("kind", "")
        if own_key:
            if own_has_brk:
                if rk not in ("IdentifierSelectName", "IdentifierName", "MemberAccessExpression", "ScopedName"):
                    return None
                rnm = get_node_name(root_l)
                if not (rnm and (rnm == own_key or rnm.endswith("." + own_key) or own_key.endswith("." + rnm))):
                    return None
            else:
                if rk not in ("IdentifierName", "MemberAccessExpression", "ScopedName"):
                    return None
                rnm = get_node_name(root_l)
                if not (rnm and (rnm == own_bare or rnm.endswith("." + own_bare) or own_bare.endswith("." + rnm))):
                    return None
        elif rk not in ("IdentifierName", "IdentifierSelectName", "MemberAccessExpression", "ScopedName"):
            return None
        sig = _canonical_ast(root_l)
        if left_sig is None:
            left_sig = sig
        elif sig != left_sig:
            return None
    return op_seen


def _is_decoded_select_chain(selects):
    """True if every operand in `selects` describes a parallel/decoded
    one-hot selector fanout. Two shapes count:

    (a) `BASE[<const>]` on the same BASE with distinct constant indices
        (>= 2). e.g. `wr_ptr[0]`, `wr_ptr[1]`, ... from a generate-for
        loop or `for (i) if (sel[i]) ...` after behavioural unroll.

    (b) Address-decoder: `signal == const0`, `signal == const1`, ...
        (>= 2) -- all on the same LHS signal, RHS are distinct compile-
        time constants. Real-design hit: `for (i) if (addr == BASE+i)
        rd = mem[i]` (spr_decode / register-file decoders). Synthesis
        always implements this as a one-hot parallel comparator + mux,
        NOT a priority chain.
    """
    if len(selects) < 2: return False
    # ---- shape (a): BASE[...][<const>] one-hot fanout ----------------
    # Generalised to multi-dimensional selects. The TRAILING index is the
    # one-hot decoder (a distinct compile-time const per branch -- e.g. i_ent
    # unrolled to 0..N-1). Any LEADING indices must be LOOP-INVARIANT: identical
    # across every branch (e.g. the outer i_rd of `rd_ptr[i_rd][i_ent]`, the
    # same for all N branches that write the one LHS `head_entry[i_rd]`).
    # That is a one-hot decoder over the trailing dimension, NOT a priority chain.
    #
    # Stays PRIORITY (not decoded) when ANY holds: trailing index isn't a
    # distinct const; a LEADING index VARIES across branches (a genuine 2D
    # selection, not a single-dim one-hot fanout); or mixed base. (This branch
    # is only reached for loop-origin branches -- a hand-written 2D priority
    # if/else chain is `stmt`-origin -> loop_branches=False -> never here.)
    def _sel_key(sel):
        # Stable identity (const value or signal name) of one selector's index,
        # used to verify the LEADING indices are loop-invariant.
        if not isinstance(sel, synth_ir.AST_NODE_TYPES): return None
        inner = sel.get("selector", sel) if sel.get("kind") == "ElementSelect" else sel
        for _ in range(4):
            if not isinstance(inner, synth_ir.AST_NODE_TYPES): break
            if inner.get("kind") in ("BitSelect", "ElementSelect"):
                nxt = inner.get("expr") or inner.get("selector")
                if nxt is None: break
                inner = nxt; continue
            break
        cv = _eval_const_int(inner)
        if cv is not None: return ("c", cv)
        nm = extract_single_name(inner)
        return ("n", nm) if nm else None

    base_seen = None
    lead_seen = None          # signature of the loop-invariant leading indices
    indices = set()           # trailing one-hot const indices (must be distinct)
    shape_a_ok = True
    for s in selects:
        if not isinstance(s, synth_ir.AST_NODE_TYPES) or s.get("kind") != "IdentifierSelectName":
            shape_a_ok = False; break
        sels = s.get("selectors", []) or []
        if len(sels) < 1:
            shape_a_ok = False; break
        # trailing selector -> the one-hot decoder index (distinct const)
        sel = sels[-1]
        if not isinstance(sel, dict) or sel.get("kind") not in ("BitSelect", "ElementSelect"):
            shape_a_ok = False; break
        e = sel.get("selector") if sel.get("kind") == "ElementSelect" else sel
        for _ in range(4):
            if not isinstance(e, synth_ir.AST_NODE_TYPES): break
            ek = e.get("kind", "")
            if ek in ("BitSelect", "ElementSelect"):
                inner = e.get("expr") or e.get("selector")
                if inner is None: break
                e = inner
                continue
            break
        idx = _eval_const_int(e)
        if idx is None: shape_a_ok = False; break
        # leading selectors (all but the trailing one) must be loop-invariant
        # -- identical across every branch. Empty for the 1D case (unchanged).
        lead_sig = tuple(_sel_key(x) for x in sels[:-1])
        if any(k is None for k in lead_sig):
            shape_a_ok = False; break
        if lead_seen is None: lead_seen = lead_sig
        elif lead_sig != lead_seen: shape_a_ok = False; break
        ident = s.get("identifier", {})
        base = ident.get("text", "") if isinstance(ident, dict) else ""
        if not base: shape_a_ok = False; break
        if base_seen is None: base_seen = base
        elif base != base_seen: shape_a_ok = False; break
        if idx in indices: shape_a_ok = False; break
        indices.add(idx)
    if shape_a_ok:
        return True

    # ---- shape (b): address-decoder `addr == const_i` ----------------
    # Allowed AST kinds for the comparison node. slang uses
    # EqualityExpression (==) most often; we also accept Case(*) flavours
    # so `case (1'b1)` lowering through this code path stays consistent.
    _EQ_KINDS = ("EqualityExpression", "CaseEqualityExpression",
                 "WildcardEqualityExpression")
    addr_seen = None
    rhs_consts: set = set()
    for s in selects:
        if not isinstance(s, synth_ir.AST_NODE_TYPES): return False
        if s.get("kind") not in _EQ_KINDS: return False
        left = s.get("left"); right = s.get("right")
        if not isinstance(left, synth_ir.AST_NODE_TYPES) or not isinstance(right, synth_ir.AST_NODE_TYPES):
            return False
        # Identify which side is the runtime signal (the "address") and
        # which is the const. Try LHS=signal first; swap on failure
        # (synth-style writes sometimes flip operand order). Allowing
        # the const side to be unresolvable is intentional -- patterns
        # like `addr == j[ADDR_W-1:0]` keep `j[ADDR_W-1:0]` as an
        # IdentifierSelectName after unroll (because the outer
        # IdentifierName text stays "j" even when j is substituted to a
        # literal). The loop unroll still guarantees each iteration
        # produces a structurally distinct RHS sub-tree, so a same-LHS
        # chain of comparisons remains a one-hot decoder by construction.
        sig_name = None
        const_val = None
        for cand_sig, cand_const in ((left, right), (right, left)):
            nm = extract_single_name(cand_sig)
            if not nm: continue
            sig_name = nm
            const_val = delay_width._eval_const_int_scoped(cand_const)
            break
        if sig_name is None:
            return False
        if addr_seen is None:
            addr_seen = sig_name
        elif sig_name != addr_seen:
            return False
        if const_val is not None:
            if const_val in rhs_consts:
                return False
            rhs_consts.add(const_val)
    # If we resolved every RHS, the distinct-set check above already
    # passed. If some RHSes were unresolvable, accept only when the
    # caller has already proven the chain came from a loop body (the
    # dispatcher gates shape (b) on `loop_branches`). Same-LHS plus
    # loop-origin is enough to call this a decoder; the unresolved
    # RHSes are necessarily distinct because each loop iteration
    # produces its own subtree via deep-copy substitution.
    return True


def _is_const_init_entry(node):
    """True if `node` is an all-zero init placeholder (`'0` / `'{default:'0}` /
    sized 0) -- the always_comb top-of-block reset that a whole-vector read
    folds to. Used (with the deeper-entries gate) to decide whether to override
    the init with the per-element max-delay aggregation. A scalar const-init
    signal has no deeper entries, so the aggregation gate rejects it anyway."""
    if not isinstance(node, synth_ir.AST_NODE_TYPES):
        return False
    k = node.get("kind", "")
    if k == "UnbasedUnsizedLiteralExpression":      # '0
        return True
    if "AssignmentPattern" in k:                    # '{default:'0}, '{0,0,...}
        return True
    if k in ("IntegerLiteralExpression", "IntegerVectorExpression"):
        return _eval_const_int(node) == 0
    return False


def _is_multi_write_entry(v):
    """True iff signal-map entry `v` represents a multi-write procedural variable."""
    return isinstance(v, synth_ir.AST_NODE_TYPES) and (
        (v.get("kind") == "ArtificialMux" and len(v.get("branches") or ()) > 1)
        or bool(v.get("__multi_write"))
    )


def _leaf_mentions_multi_write(leaf, global_signal_map):
    """Bounded cycle-safe check for whether XOR leaf references a multi-write variable."""
    if not isinstance(leaf, synth_ir.AST_CONTAINER_TYPES) or not global_signal_map:
        return False
    _REF_KS = (
        "IdentifierName", "IdentifierSelectName", "ScopedName",
        "MemberAccessExpression", "ElementSelectExpression",
    )
    _SKIP_KS = ("trivia", "operatorToken", "type", "attributes")
    stack = [leaf]
    seen = set()
    visited_cnt = 0
    while stack:
        cur = stack.pop()
        if not isinstance(cur, synth_ir.AST_CONTAINER_TYPES):
            continue
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        visited_cnt += 1
        if visited_cnt > 256:
            return False
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            if cur.get("kind") in _REF_KS:
                nm = get_node_name(cur)
                if nm:
                    if _is_multi_write_entry(global_signal_map.get(nm)):
                        return True
                    base = nm.split('[', 1)[0]
                    if base != nm and _is_multi_write_entry(global_signal_map.get(base)):
                        return True
                    if '[' not in nm:
                        for ak in fo4_state._ARRAY_BASE_INDEX.get(nm + "[", ())[:64]:
                            if _is_multi_write_entry(global_signal_map.get(ak)):
                                return True
                    if nm in fo4_state._DOT_CHILD_BASES:
                        smc = fo4_state._STRUCT_MEMBER_CHILDREN.get(nm, ())
                        if any(_is_multi_write_entry(global_signal_map.get(sk)) for sk in smc):
                            return True
                        p_dot = nm + "."
                        if any(k.startswith(p_dot) and _is_multi_write_entry(global_signal_map[k]) for k in global_signal_map):
                            return True
            for kk, vv in cur.items():
                if kk not in _SKIP_KS and isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(vv)
        else:
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
    return False


def _mux_branches_selfref(branches, mux_own):
    """True iff any branch references `mux_own`, preserving struct qualifiers."""
    if not mux_own or not branches:
        return False

    def _split_seg_brackets(s):
        segs = []
        base_chars = []
        groups = []
        depth = 0
        bstart = -1
        for idx, ch in enumerate(s):
            if ch == "[":
                if depth == 0:
                    bstart = idx
                depth += 1
            elif ch == "]" and depth > 0:
                depth -= 1
                if depth == 0 and bstart >= 0:
                    groups.append(s[bstart:idx + 1])
                    bstart = -1
            elif depth == 0 and ch == ".":
                segs.append(("".join(base_chars), groups))
                base_chars = []
                groups = []
            elif depth == 0:
                base_chars.append(ch)
        if depth > 0 and bstart >= 0:
            groups.append(s[bstart:])
        if base_chars or groups:
            segs.append(("".join(base_chars), groups))
        return segs

    def _segs_may_overlap(own_segs, cand_segs):
        k = min(len(own_segs), len(cand_segs))
        for (_, ogroups), (_, cgroups) in zip(own_segs[-k:], cand_segs[-k:]):
            if not ogroups or not cgroups:
                continue
            for og, cg in zip(ogroups, cgroups):
                if delay_width._all_literal_int_brackets(og) and delay_width._all_literal_int_brackets(cg) and og != cg:
                    return False
        return True

    _own_segs = _split_seg_brackets(mux_own)
    _own_base = ".".join(sb for sb, _ in _own_segs) if _own_segs else strip_top_level_brackets(mux_own)[0]
    _own_has_idx = any(grps for _, grps in _own_segs)

    def _name_matches(nm):
        cand_segs = _split_seg_brackets(nm)
        cand_base = ".".join(sb for sb, _ in cand_segs) if cand_segs else strip_top_level_brackets(nm)[0]
        if not cand_base:
            return False
        _same_root = (
            "." in cand_base
            and "." in _own_base
            and cand_base.split(".", 1)[0] == _own_base.split(".", 1)[0]
        )
        if _same_root:
            if cand_base == _own_base:
                return True if not _own_has_idx else _segs_may_overlap(_own_segs, cand_segs)
            return (
                _own_base.startswith(cand_base + ".")
                or cand_base.startswith(_own_base + ".")
            )
        if cand_base == _own_base or cand_base.endswith("." + _own_base):
            return True if not _own_has_idx else _segs_may_overlap(_own_segs, cand_segs)
        # Whole-struct write vs field read (and vice versa).
        if _own_base.startswith(cand_base + ".") or cand_base.startswith(_own_base + "."):
            return True
        if "." in _own_base:
            if "." in cand_base:
                pfx = _own_base.rsplit(".", 1)[0]
                while "." in pfx:
                    if cand_base.endswith("." + pfx):
                        return True
                    pfx = pfx.rsplit(".", 1)[0]
        else:
            if f".{_own_base}." in cand_base:
                return True
        if "." not in cand_base and _own_base.count(".") <= 1 and _own_base.endswith("." + cand_base):
            return True if not _own_has_idx else _segs_may_overlap(_own_segs, cand_segs)
        return False

    _REF_KS = (
        "IdentifierName", "IdentifierSelectName", "ScopedName",
        "MemberAccessExpression", "ElementSelectExpression",
    )
    _SKIP_KS = ("trivia", "operatorToken", "type", "attributes")
    stack = list(branches)
    seen = set()

    def _push_ref_subexprs(root_node):
        rstack = [(root_node, True)]
        rseen = set()
        while rstack:
            bc, allow_non_ref = rstack.pop()
            if not isinstance(bc, synth_ir.AST_NODE_TYPES):
                continue
            rkey = (id(bc), allow_non_ref)
            if rkey in rseen:
                continue
            rseen.add(rkey)
            bk = bc.get("kind", "")
            if bk == "IdentifierName":
                continue
            if bk == "IdentifierSelectName":
                sels = bc.get("selectors")
                if isinstance(sels, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(sels)
            elif bk == "ElementSelectExpression":
                for sk in ("select", "selector"):
                    sv = bc.get(sk)
                    if isinstance(sv, synth_ir.AST_CONTAINER_TYPES):
                        stack.append(sv)
                rstack.append((bc.get("left") or bc.get("value") or bc.get("expr"), allow_non_ref))
            elif bk == "ScopedName":
                rstack.append((bc.get("left"), allow_non_ref))
                rstack.append((bc.get("right"), False))
            elif bk == "MemberAccessExpression":
                rstack.append((
                    bc.get("value") or bc.get("expression") or bc.get("expr") or bc.get("left"),
                    allow_non_ref,
                ))
            elif allow_non_ref:
                stack.append(bc)

    while stack:
        cur = stack.pop()
        if not isinstance(cur, synth_ir.AST_CONTAINER_TYPES):
            continue
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        if isinstance(cur, list):
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
            continue
        ck = cur.get("kind", "")
        if ck in _REF_KS:
            nm = get_node_name(cur)
            if nm and _name_matches(nm):
                return True
            _push_ref_subexprs(cur)
            continue
        for kk, vv in cur.items():
            if kk not in _SKIP_KS and isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                stack.append(vv)
    return False


def _is_folded_select_read(read_key):
    """True iff read_key (or an indexed dot-prefix of it) was folded from a non-literal selector."""
    freads = fo4_state._FOLDED_SELECT_READS
    if not freads or not read_key or '[' not in read_key:
        return False
    if read_key in freads:
        return True
    cur = read_key
    while '.' in cur:
        cur = cur.rsplit('.', 1)[0]
        if '[' not in cur:
            break
        if cur in freads:
            return True
    return False


def _get_sym_alias_keys(read_key, global_signal_map, include_dyn_sym=False):
    """Return (candidate_keys, pool_len) for symbolic aliases of `read_key`."""
    if not read_key or '[' not in read_key or read_key.endswith("_dpin"):
        return ((), 0)
    if not fo4_state._ARRAY_BASE_INDEX:
        return ((), 0)
    pfx = read_key[:read_key.find('[') + 1]
    read_is_param_sym = (
        read_key in fo4_state._PARAM_SYM_KEYS
        or read_key in fo4_state._PARAM_SYM_READS
    )
    if read_is_param_sym:
        pool = fo4_state._ARRAY_BASE_INDEX.get(pfx, ())
    elif include_dyn_sym or _is_folded_select_read(read_key):
        pool = fo4_state._ARRAY_SYM_INDEX.get(pfx, ())
    else:
        pool = fo4_state._ARRAY_PARAM_SYM_INDEX.get(pfx, ())
    if not pool:
        return ((), 0)
    return ([k for k in pool if fo4_state.sym_key_may_alias(read_key, k, ext_part_sel=True)], len(pool))


_OPT_FB_SCC = "\x01opt_fb_scc:"


_OPT_REF_KS = (
    "IdentifierName", "IdentifierSelectName", "ScopedName",
    "MemberAccessExpression", "ElementSelectExpression",
)


_OPT_SKIP_KS = ("trivia", "operatorToken", "type", "attributes")


def _opt_bucket_info(ctx, pfx, indexed):
    """Return cached (pbucket, has_nested_brk, dot_map) for an _ARRAY_BASE_INDEX bucket."""
    if not indexed:
        return ((), False, {})
    bk = (pfx, id(indexed), len(indexed))
    memo = ctx.opt_bucket_memo
    info = memo.get(bk)
    if info is None:
        info = fo4_state.build_opt_bucket_info(pfx, indexed)
        memo[bk] = info
    return info


def _opt_deeper_map(ctx, pfx, indexed):
    """Return cached dict mapping nested bracket prefixes under `pfx` to matching keys."""
    if not indexed:
        return {}
    bk = (pfx, id(indexed), len(indexed))
    memo = ctx.opt_deeper_memo
    dmap = memo.get(bk)
    if dmap is None:
        dmap = fo4_state.build_deeper_brk_map(pfx, indexed)
        memo[bk] = dmap
    return dmap


def _opt_overlapping_siblings_cached(ctx, key, indexed):
    """Return cached overlapping sibling keys for `key` within `indexed`."""
    if not key or '[' not in key or not indexed:
        return ()
    ck = (key, id(indexed), len(indexed))
    memo = ctx.opt_sib_memo
    res = memo.get(ck)
    if res is None:
        pbucket, _, _ = _opt_bucket_info(ctx, key[:key.find('[') + 1], indexed)
        res = fo4_state.opt_overlapping_siblings_bucket(key, pbucket)
        memo[ck] = res
    return res


def _has_nonlit_opt_bracket(k):
    """True iff `k` has a top-level bracket group that is unclosed or non-literal (not int, hi:lo, +:, or -:)."""
    if not k or '[' not in k or not fo4_state.has_symbolic_bracket(k):
        return False
    pos = k.find('[')
    n = len(k)
    while pos < n:
        br = k.find('[', pos)
        if br < 0:
            break
        depth = 0
        end = -1
        for i in range(br, n):
            ch = k[i]
            if ch == '[':
                depth += 1
            elif ch == ']':
                depth -= 1
                if depth == 0:
                    end = i
                    break
        if end < 0:
            return True
        if fo4_state._lit_bracket_range_ext(k[br + 1:end]) is None:
            return True
        pos = end + 1
    return False


def _collect_opt_refs(node, ctx, gmap, opt_set, opt_by_pfx=None, sym_alias_cache=None):
    """Collect deterministic referenced signal/optional-slice keys inside `node`."""
    if not isinstance(node, synth_ir.AST_CONTAINER_TYPES):
        return ()
    out = set()
    stack = [node]
    seen = set()
    while stack:
        cur = stack.pop()
        if not isinstance(cur, synth_ir.AST_CONTAINER_TYPES):
            continue
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            ck = cur.get("kind")
            if ck in _OPT_REF_KS:
                nm = get_node_name(cur)
                if nm:
                    nn = _normalize_brackets(nm) if '[' in nm else nm
                    _resolved_in_gmap = False
                    if nm in gmap:
                        _resolved_in_gmap = True
                        out.add(nm)
                        if '[' not in nm and (
                            not (isinstance(gmap[nm], synth_ir.AST_NODE_TYPES) and gmap[nm].get("kind") == "ArtificialMux")
                            or nm in fo4_state._OPTIONAL_WRITE_KEYS
                        ):
                            pool = (
                                opt_by_pfx.get(nm + "[", ())
                                if opt_by_pfx is not None
                                else fo4_state._ARRAY_BASE_INDEX.get(nm + "[", ())[:64]
                            )
                            for s in pool:
                                if s in opt_set:
                                    out.add(s)
                    elif nn in gmap:
                        _resolved_in_gmap = True
                        out.add(nn)
                    elif '[' in nm:
                        b = nm.split('[', 1)[0]
                        if b in gmap:
                            out.add(b)
                        if '[' in nn:
                            pfx = nn[:nn.find('[') + 1]
                            idx = fo4_state._ARRAY_BASE_INDEX.get(pfx, ())
                            if idx:
                                for s in _opt_overlapping_siblings_cached(ctx, nn, idx):
                                    if s in gmap and not s.endswith("_dpin"):
                                        out.add(s)
                            _sym_idx = fo4_state._ARRAY_SYM_INDEX.get(pfx, ())
                            if _sym_idx:
                                for _sk in _sym_idx:
                                    if (_sk in gmap and not _sk.endswith("_dpin")
                                            and fo4_state.sym_key_may_alias(nn, _sk, ext_part_sel=True)):
                                        out.add(_sk)
                    else:
                        pool = (
                            opt_by_pfx.get(nm + "[", ())
                            if opt_by_pfx is not None
                            else fo4_state._ARRAY_BASE_INDEX.get(nm + "[", ())[:64]
                        )
                        for s in pool:
                            if s in opt_set:
                                out.add(s)
                    if _has_nonlit_opt_bracket(nn):
                        pfx = nn[:nn.find('[') + 1]
                        idx = fo4_state._ARRAY_BASE_INDEX.get(pfx, ())
                        if idx:
                            b_nn = nn.split('[', 1)[0]
                            if nm not in gmap and nn not in gmap and b_nn not in gmap:
                                pool = opt_by_pfx.get(pfx, ()) if opt_by_pfx is not None else idx[:64]
                                for s in pool:
                                    if s in opt_set:
                                        out.add(s)
                            else:
                                ck_alias = (nn, pfx, id(opt_set)) if sym_alias_cache is not None else None
                                matched = sym_alias_cache.get(ck_alias) if ck_alias is not None else None
                                if matched is None:
                                    pool = opt_by_pfx.get(pfx, ()) if opt_by_pfx is not None else idx[:64]
                                    matched = tuple(
                                        s for s in pool
                                        if s in opt_set and fo4_state.sym_key_may_alias(nn, s, ext_part_sel=True)
                                    )
                                    if ck_alias is not None:
                                        sym_alias_cache[ck_alias] = matched
                                for s in matched:
                                    out.add(s)
                    if (_resolved_in_gmap
                            and ck in ("ElementSelectExpression", "IdentifierSelectName", "MemberAccessExpression", "ScopedName")):
                        chain_stk = [cur]
                        while chain_stk:
                            chain = chain_stk.pop()
                            if not isinstance(chain, synth_ir.AST_NODE_TYPES):
                                continue
                            chk = chain.get("kind", "")
                            if chk == "DynSel":
                                for sk in ("index", "selectors", "selector"):
                                    sv = chain.get(sk)
                                    if isinstance(sv, synth_ir.AST_CONTAINER_TYPES):
                                        stack.append(sv)
                            elif chk == "ElementSelectExpression":
                                sv = chain.get("selector")
                                if isinstance(sv, synth_ir.AST_CONTAINER_TYPES):
                                    stack.append(sv)
                                chain_stk.append(chain.get("left") or chain.get("value") or chain.get("expr"))
                            elif chk == "IdentifierSelectName":
                                sv = chain.get("selectors")
                                if isinstance(sv, synth_ir.AST_CONTAINER_TYPES):
                                    stack.append(sv)
                            elif chk == "MemberAccessExpression":
                                chain_stk.append(
                                    chain.get("value") or chain.get("expression")
                                    or chain.get("expr") or chain.get("left")
                                )
                            elif chk == "ScopedName":
                                chain_stk.append(chain.get("left"))
                                chain_stk.append(chain.get("right"))
                        continue
            for kk, vv in cur.items():
                if kk not in _OPT_SKIP_KS and isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(vv)
        else:
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
    return tuple(sorted(out))


def _opt_dense_scc_info(ctx):
    """Return (smap, agg_smap, comp_by_tag, safe_anc_cache, wire_ctx) for directed BFS_1hop SCCs."""
    cached = ctx.opt_scc_map
    if cached is not None:
        return cached
    empty = ({}, {}, {}, {}, None)
    gmap = ctx.signal_map
    by_pfx = {}
    if fo4_state._OPTIONAL_WRITE_KEYS:
        for k in fo4_state._OPTIONAL_WRITE_KEYS:
            if '[' in k and not k.endswith("_dpin") and k in gmap:
                by_pfx.setdefault(k[:k.find('[') + 1], []).append(k)
    cand_sibs = {}
    def _sym_elem_alias(a, b):
        if fo4_state.sym_key_may_alias(a, b, ext_part_sel=True):
            return True
        ba = a.rfind(']')
        bb = b.rfind(']')
        if ba > 0 and bb > 0:
            ae, be = a[:ba + 1], b[:bb + 1]
            if (ae == a or be == b) and fo4_state.sym_key_may_alias(ae, be, ext_part_sel=True):
                return True
        return False

    for pfx in sorted(by_pfx):
        idx = fo4_state._ARRAY_BASE_INDEX.get(pfx, ())
        if not idx:
            continue
        pbucket, _, dot_map = _opt_bucket_info(ctx, pfx, idx)
        if not pbucket:
            continue
        keys_in_pfx = by_pfx[pfx]
        _large_struct_arr = (sum(1 for _dk in dot_map if _dk in gmap) >= 32)
        sym_pool = (
            [
                sk for sk in fo4_state._ARRAY_SYM_INDEX.get(pfx, ())
                if sk in gmap and not sk.endswith("_dpin") and _has_nonlit_opt_bracket(sk)
            ]
            if _large_struct_arr else []
        )
        has_dot_rel = bool(dot_map) or any(
            '.' in u[u.find('['):] or fo4_state._STRUCT_MEMBER_CHILDREN.get(u)
            for u in keys_in_pfx
        )
        if not pbucket[-1] and not sym_pool and not has_dot_rel and len(keys_in_pfx) < 16 and all(
            ':' not in u and u.count('[') == 1 and '.' not in u[u.find('['):]
            for u in keys_in_pfx
        ):
            continue
        for u in sorted(keys_in_pfx):
            sibs = [s for s in _opt_overlapping_siblings_cached(ctx, u, idx) if s in gmap]
            seen_s = set(sibs)
            seen_s.add(u)
            for ck in fo4_state._STRUCT_MEMBER_CHILDREN.get(u, ()):
                if ck not in seen_s and ck in gmap and not ck.endswith("_dpin") and '[' in ck:
                    seen_s.add(ck)
                    sibs.append(ck)
            for ck in dot_map.get(u, ()):
                if ck not in seen_s and ck in gmap and not ck.endswith("_dpin") and '[' in ck:
                    seen_s.add(ck)
                    sibs.append(ck)
            bpos = u.find('[')
            if '.' in u[bpos:]:
                dp = u.rsplit('.', 1)[0]
                if dp not in seen_s and dp in gmap and not dp.endswith("_dpin") and '[' in dp:
                    seen_s.add(dp)
                    sibs.append(dp)
            if sym_pool:
                if _has_nonlit_opt_bracket(u):
                    for lk in keys_in_pfx:
                        if lk not in seen_s and _sym_elem_alias(u, lk):
                            seen_s.add(lk)
                            sibs.append(lk)
                else:
                    for sk in sym_pool:
                        if sk not in seen_s and _sym_elem_alias(u, sk):
                            seen_s.add(sk)
                            sibs.append(sk)
            if sibs or len(keys_in_pfx) >= 16:
                cand_sibs[u] = sibs
    _q_expand = list(cand_sibs)
    _qi = 0
    while _qi < len(_q_expand):
        u = _q_expand[_qi]
        _qi += 1
        pfx_u = u[:u.find('[') + 1]
        idx_u = fo4_state._ARRAY_BASE_INDEX.get(pfx_u, ())
        _, _, dot_u = _opt_bucket_info(ctx, pfx_u, idx_u) if idx_u else ((), False, {})
        for s in cand_sibs[u]:
            if s not in cand_sibs and not s.endswith("_dpin") and '[' in s and s in gmap:
                s_sibs = [s2 for s2 in _opt_overlapping_siblings_cached(ctx, s, idx_u) if s2 in gmap] if idx_u else []
                s_seen = set(s_sibs); s_seen.add(s)
                for ck in fo4_state._STRUCT_MEMBER_CHILDREN.get(s, ()):
                    if ck not in s_seen and ck in gmap and not ck.endswith("_dpin") and '[' in ck:
                        s_seen.add(ck); s_sibs.append(ck)
                for ck in dot_u.get(s, ()):
                    if ck not in s_seen and ck in gmap and not ck.endswith("_dpin") and '[' in ck:
                        s_seen.add(ck); s_sibs.append(ck)
                if '.' in s[s.find('['):]:
                    dp = s.rsplit('.', 1)[0]
                    if dp not in s_seen and dp in gmap and not dp.endswith("_dpin") and '[' in dp:
                        s_seen.add(dp); s_sibs.append(dp)
                cand_sibs[s] = s_sibs
                if (':' in u and ':' in s and u.count('[') == 1 and s.count('[') == 1
                        and not _has_nonlit_opt_bracket(s)):
                    _q_expand.append(s)
    for pfx in sorted(fo4_state._ARRAY_BASE_INDEX):
        idx = fo4_state._ARRAY_BASE_INDEX[pfx]
        if len(idx) < 4:
            continue
        dyn_keys = []
        ov_keys = []
        uncond_slice_keys = []
        for k in idx:
            if k in cand_sibs or k.endswith("_dpin") or k not in gmap:
                continue
            node_k = gmap[k]
            if (isinstance(node_k, synth_ir.AST_NODE_TYPES) and node_k.get("kind") == "ArtificialMux"
                    and any(isinstance(b, synth_ir.AST_NODE_TYPES) and b.get("kind") == "ArtificialDynWriteSel"
                            for b in (node_k.get("branches") or ()))):
                dyn_keys.append(k)
            elif ':' in k and isinstance(node_k, synth_ir.AST_NODE_TYPES) and node_k.get("kind") == "ArtificialMux":
                sibs = [
                    s for s in _opt_overlapping_siblings_cached(ctx, k, idx)
                    if s in gmap and ':' in s
                ]
                if sibs:
                    ov_keys.append((k, sibs))
            elif ':' in k and k.count('[') == 1 and isinstance(node_k, synth_ir.AST_NODE_TYPES):
                uncond_slice_keys.append(k)
        if len(dyn_keys) >= 4:
            for k in dyn_keys:
                cand_sibs[k] = ()
        if len(ov_keys) >= 4:
            for k, sibs in ov_keys:
                cand_sibs[k] = sibs
            for _, sibs in ov_keys:
                for s in sibs:
                    if (s not in cand_sibs and not s.endswith("_dpin")
                            and '[' in s and ':' in s and s in gmap
                            and isinstance(gmap[s], synth_ir.AST_NODE_TYPES)
                            and gmap[s].get("kind") == "ArtificialMux"):
                        cand_sibs[s] = [
                            s2 for s2 in _opt_overlapping_siblings_cached(ctx, s, idx)
                            if s2 in gmap and ':' in s2
                        ]
        if len(uncond_slice_keys) >= 32:
            for k in uncond_slice_keys:
                if k not in cand_sibs:
                    cand_sibs[k] = ()
        if len(idx) <= 32:
            _opt_wkeys = fo4_state._OPTIONAL_WRITE_KEYS
            _sym_cl = [
                sk for sk in fo4_state._ARRAY_SYM_INDEX.get(pfx, ())
                if sk in gmap and sk in _opt_wkeys
                and not sk.endswith("_dpin") and _has_nonlit_opt_bracket(sk)
            ]
            if len(_sym_cl) >= 2:
                _act_k = [
                    k for k in idx
                    if k in gmap and k in _opt_wkeys and not k.endswith("_dpin")
                ]
                if len(_act_k) >= 7:
                    _nonlit_rd_cnt = 0
                    for _ak in _act_k:
                        _an = gmap[_ak]
                        if isinstance(_an, synth_ir.AST_NODE_TYPES) and any(
                            _has_nonlit_opt_bracket(r) for r in extract_signals(_an) if r.startswith(pfx)
                        ):
                            _nonlit_rd_cnt += 1
                            if _nonlit_rd_cnt >= 2:
                                break
                    if _nonlit_rd_cnt >= 2:
                        for _ak in _act_k:
                            _cur_s = list(cand_sibs.get(_ak, ()))
                            _cur_seen = set(_cur_s)
                            _cur_seen.add(_ak)
                            if _has_nonlit_opt_bracket(_ak):
                                for _ok in _act_k:
                                    if _ok not in _cur_seen and _sym_elem_alias(_ak, _ok):
                                        _cur_seen.add(_ok)
                                        _cur_s.append(_ok)
                            else:
                                for _sk in _sym_cl:
                                    if _sk not in _cur_seen and _sym_elem_alias(_ak, _sk):
                                        _cur_seen.add(_sk)
                                        _cur_s.append(_sk)
                            cand_sibs[_ak] = _cur_s
    for u in list(cand_sibs):
        cand = u
        while cand.endswith(']'):
            nxt = delay_width._strip_trailing_bracket_group(cand)
            if not nxt:
                break
            cand = nxt
            if (cand in gmap and cand not in cand_sibs and not cand.endswith("_dpin")
                    and '[' in cand and isinstance(gmap[cand], synth_ir.AST_NODE_TYPES)
                    and gmap[cand].get("kind") == "ArtificialMux"):
                cand_sibs[cand] = ()
    if len(cand_sibs) <= 3:
        ctx.opt_scc_map = empty
        return empty
    def _build_wire_sccs(csibs):
        _ckeys = sorted(csibs)
        _cset = set(_ckeys)
        _cidx = {k: i for i, k in enumerate(_ckeys)}
        _obp = {}
        for k in _ckeys:
            _obp.setdefault(k[:k.find('[') + 1], []).append(k)
        _sac = {}
        _dc = {}

        def _gd(k):
            r = _dc.get(k)
            if r is None:
                r = _collect_opt_refs(
                    gmap.get(k), ctx, gmap, _cset,
                    opt_by_pfx=_obp, sym_alias_cache=_sac,
                )
                _dc[k] = r
            return r

        _cdm = {}
        _cwr = {}
        _wdm = {}
        _wadj = {}
        _wseen = set()
        _wnodes = []
        for u in _ckeys:
            refs = _gd(u)
            dm = 0
            wrefs = []
            for r in refs:
                ri = _cidx.get(r)
                if ri is not None:
                    dm |= (1 << ri)
                elif r in gmap:
                    wrefs.append(r)
                    if r not in _wseen:
                        _wseen.add(r)
                        _wnodes.append(r)
            _cdm[u] = dm
            _cwr[u] = wrefs
            for s in csibs[u]:
                if s not in _cidx and s in gmap and s not in _wseen:
                    _wseen.add(s)
                    _wnodes.append(s)
        _wi_q = 0
        while _wi_q < len(_wnodes):
            w = _wnodes[_wi_q]
            _wi_q += 1
            refs = _gd(w)
            dm = 0
            nxt_ws = []
            for r in refs:
                ri = _cidx.get(r)
                if ri is not None:
                    dm |= (1 << ri)
                elif r in gmap:
                    nxt_ws.append(r)
                    if r not in _wseen:
                        _wseen.add(r)
                        _wnodes.append(r)
            _wdm[w] = dm
            _wadj[w] = nxt_ws

        _wreach = {}
        _w_idx_cnt = 0
        _w_indices = {}
        _w_low = {}
        _w_stack = []
        _w_on = set()
        for wroot in _wnodes:
            if wroot in _w_indices:
                continue
            w_cs = [(wroot, iter(_wadj[wroot]))]
            _w_indices[wroot] = _w_low[wroot] = _w_idx_cnt
            _w_idx_cnt += 1
            _w_stack.append(wroot)
            _w_on.add(wroot)
            while w_cs:
                wv, wit = w_cs[-1]
                try:
                    ww = next(wit)
                    if ww not in _w_indices:
                        _w_indices[ww] = _w_low[ww] = _w_idx_cnt
                        _w_idx_cnt += 1
                        _w_stack.append(ww)
                        _w_on.add(ww)
                        w_cs.append((ww, iter(_wadj[ww])))
                    elif ww in _w_on:
                        if _w_indices[ww] < _w_low[wv]:
                            _w_low[wv] = _w_indices[ww]
                except StopIteration:
                    w_cs.pop()
                    if w_cs:
                        wpar = w_cs[-1][0]
                        if _w_low[wv] < _w_low[wpar]:
                            _w_low[wpar] = _w_low[wv]
                    if _w_low[wv] == _w_indices[wv]:
                        wcomp = []
                        while True:
                            ww = _w_stack.pop()
                            _w_on.discard(ww)
                            wcomp.append(ww)
                            if ww == wv:
                                break
                        wcomp_set = set(wcomp)
                        cmask = 0
                        for ww in wcomp:
                            cmask |= _wdm[ww]
                            for nxt in _wadj[ww]:
                                if nxt not in wcomp_set:
                                    cmask |= _wreach[nxt]
                        for ww in wcomp:
                            _wreach[ww] = cmask

        _rmbc = {}
        for u in _ckeys:
            rm = _cdm[u]
            for w in _cwr[u]:
                rm |= _wreach[w]
            rm &= ~(1 << _cidx[u])
            _rmbc[u] = rm

        _smask = {}
        _sadj = {}
        for u in _ckeys:
            sm = _rmbc[u]
            _u_nonlit = _has_nonlit_opt_bracket(u)
            for s in csibs[u]:
                if s in _cidx:
                    sm |= _rmbc[s]
                    if _u_nonlit or _has_nonlit_opt_bracket(s) or s.startswith(u + ".") or u.startswith(s + "."):
                        sm |= (1 << _cidx[s])
                else:
                    sm |= _wreach.get(s, 0)
            sm &= ~(1 << _cidx[u])
            _smask[u] = sm
            adj = []
            m = sm
            while m:
                lsb = m & -m
                adj.append(_ckeys[lsb.bit_length() - 1])
                m ^= lsb
            _sadj[u] = adj

        _idx_cnt = 0
        _inds = {}
        _low = {}
        _stk = []
        _on = set()
        _sccs = []
        for root in _ckeys:
            if root in _inds:
                continue
            call_stack = [(root, iter(_sadj[root]))]
            _inds[root] = _low[root] = _idx_cnt
            _idx_cnt += 1
            _stk.append(root)
            _on.add(root)
            while call_stack:
                v, it = call_stack[-1]
                try:
                    w = next(it)
                    if w not in _inds:
                        _inds[w] = _low[w] = _idx_cnt
                        _idx_cnt += 1
                        _stk.append(w)
                        _on.add(w)
                        call_stack.append((w, iter(_sadj[w])))
                    elif w in _on:
                        if _inds[w] < _low[v]:
                            _low[v] = _inds[w]
                except StopIteration:
                    call_stack.pop()
                    if call_stack:
                        parent = call_stack[-1][0]
                        if _low[v] < _low[parent]:
                            _low[parent] = _low[v]
                    if _low[v] == _inds[v]:
                        comp = set()
                        while True:
                            w = _stk.pop()
                            _on.discard(w)
                            comp.add(w)
                            if w == v:
                                break
                        _sccs.append(comp)
        return (_ckeys, _cidx, _obp, _cwr, _wdm, _wadj, _wreach, _smask, _sccs)

    (cand_keys, cand_idx, opt_by_pfx, cand_wire_refs, wire_direct_mask,
     wire_adj, wire_reach, step_mask, sccs) = _build_wire_sccs(cand_sibs)

    # Single-pass promotion of indexed bridge-wire arrays (>= 4 distinct elements) into cand_sibs.
    _promo_by_pfx = {}
    for comp in sccs:
        if len(comp) <= 6:
            continue
        comp_mask = 0
        for u in comp:
            comp_mask |= (1 << cand_idx[u])
        if len(comp) < 32 and not any((step_mask[u] & comp_mask).bit_count() >= 2 for u in comp):
            continue
        _p_seen = set()
        _p_q = []
        for u in comp:
            for _w in cand_wire_refs[u]:
                if _w not in _p_seen and (wire_reach[_w] & comp_mask):
                    _p_seen.add(_w)
                    _p_q.append(_w)
        _pi = 0
        while _pi < len(_p_q):
            _w = _p_q[_pi]
            _pi += 1
            for _nw in wire_adj[_w]:
                if _nw not in _p_seen and (wire_reach[_nw] & comp_mask):
                    _p_seen.add(_nw)
                    _p_q.append(_nw)
        _comp_ancs = set()
        for u in comp:
            _cu = u
            while _cu.endswith(']'):
                _nu = delay_width._strip_trailing_bracket_group(_cu)
                if not _nu:
                    break
                _cu = _nu
                _comp_ancs.add(_cu)
            _b0 = u.split('[', 1)[0]
            if _b0:
                _comp_ancs.add(_b0)
            _cd = _b0
            while '.' in _cd:
                _cd = _cd.rsplit('.', 1)[0]
                _comp_ancs.add(_cd)
        for _w in _p_seen:
            if ('[' in _w and not _w.endswith("_dpin") and _w in gmap
                    and _w not in cand_sibs and _w not in _comp_ancs):
                _wpfx = _w[:_w.find('[') + 1]
                _promo_by_pfx.setdefault(_wpfx, set()).add(_w)
    _opt_wkeys_p = fo4_state._OPTIONAL_WRITE_KEYS
    _promo_groups = []
    for _wpfx, _ws in sorted(_promo_by_pfx.items()):
        if len(_ws) >= 4:
            _promo_groups.append((_wpfx, _ws))
        else:
            _dyn_ws = {_w for _w in _ws if _w in _opt_wkeys_p and _has_nonlit_opt_bracket(_w)}
            if _dyn_ws:
                _promo_groups.append((_wpfx, _dyn_ws))
    if _promo_groups:
        for _wpfx, _ws in _promo_groups:
            _idx_w = fo4_state._ARRAY_BASE_INDEX.get(_wpfx, ())
            _, _, _dot_w = _opt_bucket_info(ctx, _wpfx, _idx_w) if _idx_w else ((), False, {})
            _sym_w = (
                [
                    sk for sk in fo4_state._ARRAY_SYM_INDEX.get(_wpfx, ())
                    if sk in gmap and not sk.endswith("_dpin") and _has_nonlit_opt_bracket(sk)
                ]
                if len(_ws) >= 8 else []
            )
            for _w in sorted(_ws):
                _wsibs = [s for s in _opt_overlapping_siblings_cached(ctx, _w, _idx_w) if s in gmap] if _idx_w else []
                _wseen_s = set(_wsibs)
                _wseen_s.add(_w)
                for _ck in fo4_state._STRUCT_MEMBER_CHILDREN.get(_w, ()):
                    if _ck not in _wseen_s and _ck in gmap and not _ck.endswith("_dpin") and '[' in _ck:
                        _wseen_s.add(_ck)
                        _wsibs.append(_ck)
                for _ck in _dot_w.get(_w, ()):
                    if _ck not in _wseen_s and _ck in gmap and not _ck.endswith("_dpin") and '[' in _ck:
                        _wseen_s.add(_ck)
                        _wsibs.append(_ck)
                if '.' in _w[_w.find('['):]:
                    _dp = _w.rsplit('.', 1)[0]
                    if _dp not in _wseen_s and _dp in gmap and not _dp.endswith("_dpin") and '[' in _dp:
                        _wseen_s.add(_dp)
                        _wsibs.append(_dp)
                if _sym_w:
                    if _has_nonlit_opt_bracket(_w):
                        for _lk in _ws:
                            if _lk not in _wseen_s and _sym_elem_alias(_w, _lk):
                                _wseen_s.add(_lk)
                                _wsibs.append(_lk)
                    else:
                        for _sk in _sym_w:
                            if _sk not in _wseen_s and _sym_elem_alias(_w, _sk):
                                _wseen_s.add(_sk)
                                _wsibs.append(_sk)
                cand_sibs[_w] = _wsibs
        (cand_keys, cand_idx, opt_by_pfx, cand_wire_refs, wire_direct_mask,
         wire_adj, wire_reach, step_mask, sccs) = _build_wire_sccs(cand_sibs)

    smap = {}
    agg_smap = {}
    comp_by_tag = {}
    safe_cache = {}
    accepted = []
    _pfx_to_acc = {}
    sid = 0
    for comp in sccs:
        if len(comp) <= 6:
            continue
        comp_mask = 0
        for u in comp:
            comp_mask |= (1 << cand_idx[u])
        if len(comp) < 32 and not any((step_mask[u] & comp_mask).bit_count() >= 2 for u in comp):
            continue
        _bw_direct = set()
        _bw_in = {}
        _bw_src_all = 0
        for u in comp:
            _ub = 1 << cand_idx[u]
            for _w in cand_wire_refs[u]:
                if wire_reach[_w] & comp_mask:
                    _bw_direct.add(_w)
                    _bw_in[_w] = _bw_in.get(_w, 0) | _ub
                    _bw_src_all |= _ub
        _bw_seen = set(_bw_direct)
        _bw_q = list(_bw_direct)
        _bwi = 0
        while _bwi < len(_bw_q):
            _w = _bw_q[_bwi]
            _bwi += 1
            for _nw in wire_adj[_w]:
                if _nw not in _bw_seen and (wire_reach[_nw] & comp_mask):
                    _bw_seen.add(_nw)
                    _bw_q.append(_nw)
        if _bw_src_all.bit_count() >= 4:
            _pq = deque(_bw_direct)
            _in_pq = set(_bw_direct)
            while _pq:
                _w = _pq.popleft()
                _in_pq.discard(_w)
                _im = _bw_in.get(_w, 0)
                for _nw in wire_adj[_w]:
                    if _nw in _bw_seen:
                        _old = _bw_in.get(_nw, 0)
                        _nv = _old | _im
                        if _nv != _old:
                            _bw_in[_nw] = _nv
                            if _nw not in _in_pq:
                                _in_pq.add(_nw)
                                _pq.append(_nw)
            _hub_wires = frozenset(_w for _w, _im in _bw_in.items() if _im.bit_count() >= 4)
        else:
            _hub_wires = frozenset()
        tag = f"{_OPT_FB_SCC}{sid}"
        sid += 1
        safe_cache[("_hub_wires", tag)] = _hub_wires
        _acc_idx = len(accepted)
        accepted.append([tag, set(comp), comp_mask, comp])
        _seen_pfxs = set()
        for u in comp:
            smap[u] = tag
            if '[' in u:
                _cpfx = u[:u.find('[') + 1]
                if _cpfx not in _seen_pfxs:
                    _seen_pfxs.add(_cpfx)
                    _pfx_to_acc.setdefault(_cpfx, []).append(_acc_idx)
    for _cpfx, _acc_idxs in _pfx_to_acc.items():
        for _sk in fo4_state._ARRAY_SYM_INDEX.get(_cpfx, ()):
            if (_sk in smap or _sk not in gmap
                    or _sk.endswith("_dpin") or not _has_nonlit_opt_bracket(_sk)):
                continue
            _matches = [
                _ai for _ai in _acc_idxs
                if any(_sym_elem_alias(_sk, u) for u in accepted[_ai][3] if u.startswith(_cpfx))
            ]
            if len(_matches) == 1:
                _entry = accepted[_matches[0]]
                _entry[1].add(_sk)
                smap[_sk] = _entry[0]
                if _sk in cand_idx:
                    _entry[2] |= (1 << cand_idx[_sk])
    for tag, _comp_ext, comp_mask, _ in accepted:
        comp_by_tag[tag] = (frozenset(_comp_ext), comp_mask)
        for u in _comp_ext:
            cand = u
            while cand.endswith(']'):
                nxt = delay_width._strip_trailing_bracket_group(cand)
                if not nxt:
                    break
                cand = nxt
                if cand not in smap and '[' in cand:
                    agg_smap.setdefault(cand, tag)
    wire_ctx = (wire_reach, cand_keys, opt_by_pfx, {})
    res = (smap, agg_smap, comp_by_tag, safe_cache, wire_ctx)
    ctx.opt_scc_map = res
    return res


def _safe_anc_default_node(ctx, anc, tag, comp_by_tag, safe_cache, wire_ctx=None):
    """Return ('full'|'synth', node) for ancestor branches that do not reach SCC `tag`, or None."""
    ck = (anc, tag)
    if ck in safe_cache:
        return safe_cache[ck]
    gmap = ctx.signal_map
    node = gmap.get(anc)
    comp_entry = comp_by_tag.get(tag)
    if not isinstance(node, synth_ir.AST_NODE_TYPES) or not comp_entry:
        safe_cache[ck] = None
        return None
    comp, comp_mask = comp_entry
    if wire_ctx is not None:
        wire_reach, cand_keys, opt_by_pfx, sym_alias_cache = wire_ctx
    else:
        wire_reach, cand_keys, opt_by_pfx, sym_alias_cache = None, (), None, None

    def _reaches_comp(ast_n):
        q = list(_collect_opt_refs(
            ast_n, ctx, gmap, comp,
            opt_by_pfx=opt_by_pfx, sym_alias_cache=sym_alias_cache,
        ))
        seen = {anc}
        steps = 0
        while q and steps < 4096:
            w = q.pop()
            if w in seen:
                continue
            seen.add(w)
            steps += 1
            if w in comp:
                return True
            if wire_reach and w in wire_reach:
                wm = wire_reach[w]
                if wm & comp_mask:
                    return True
                while wm:
                    lsb = wm & -wm
                    nxt = cand_keys[lsb.bit_length() - 1]
                    if nxt not in seen:
                        q.append(nxt)
                    wm ^= lsb
                continue
            wn = gmap.get(w)
            if wn is not None:
                for nxt in _collect_opt_refs(
                    wn, ctx, gmap, comp,
                    opt_by_pfx=opt_by_pfx, sym_alias_cache=sym_alias_cache,
                ):
                    if nxt not in seen:
                        q.append(nxt)
        return False

    if node.get("kind") == "ArtificialMux":
        bkey = "branches" if node.get("branches") is not None else "operands"
        brs = node.get(bkey) or []
        safe_idx = [i for i, b in enumerate(brs) if not _reaches_comp(b)]
        safe_brs = [brs[i] for i in safe_idx]
        if not safe_brs:
            safe_cache[ck] = None
            return None
        sels = node.get("selects") or []
        safe_sels = [s for s in sels if not _reaches_comp(s)]
        ljc = node.get("__loop_jump_conds") or []
        safe_ljc = [c for c in ljc if not _reaches_comp(c)]
        if len(safe_brs) == len(brs) and len(safe_sels) == len(sels) and len(safe_ljc) == len(ljc):
            safe_cache[ck] = ("full", node)
        elif len(safe_brs) == 1 and not safe_sels and not safe_ljc:
            safe_cache[ck] = ("synth", safe_brs[0])
        else:
            synth = synth_ir.shallow_copy(node)
            synth[bkey] = safe_brs
            orig_bo = node.get("branch_origins")
            if isinstance(orig_bo, (list, tuple)) and len(orig_bo) == len(brs):
                synth["branch_origins"] = [orig_bo[i] for i in safe_idx]
            elif "branch_origins" in synth:
                del synth["branch_origins"]
            if "__loop_jump_conds" in synth or safe_ljc:
                synth["__loop_jump_conds"] = safe_ljc
            orig_sne = node.get("__seq_non_else")
            if orig_sne:
                idx_map = {oi: ni for ni, oi in enumerate(safe_idx)}
                mapped_sne = [idx_map[oi] for oi in orig_sne if oi in idx_map]
                if mapped_sne:
                    synth["__seq_non_else"] = mapped_sne
                else:
                    synth.pop("__seq_non_else", None)
            if len(safe_brs) >= 2 and sels and not safe_sels:
                # Preserve mux stage delay without polluting _DIAG_NOSEL_MUX.
                synth["selects"] = [{"kind": "IntegerLiteralExpression", "literal": {"text": "1'b0"}}]
            elif "selects" in synth or safe_sels:
                synth["selects"] = safe_sels
            safe_cache[ck] = ("synth", synth)
    else:
        if _reaches_comp(node):
            safe_cache[ck] = None
        else:
            safe_cache[ck] = ("full", node)
    return safe_cache[ck]


def _scc_ext_ancestors(tag, comp, gmap, safe_cache):
    """Return sorted tuple of non-SCC ancestor keys in gmap that enclose any member of `comp`."""
    ck = ("_ext_ancs", tag)
    cached = safe_cache.get(ck)
    if cached is not None:
        return cached
    ancs = set()
    for u in comp:
        if '.' in u:
            parts = u.split('.')
            for i in range(len(parts) - 1, 0, -1):
                pfx = '.'.join(parts[:i])
                if pfx in gmap and pfx not in comp:
                    ancs.add(pfx)
        if '[' in u:
            cand = u
            while cand.endswith(']'):
                nxt = delay_width._strip_trailing_bracket_group(cand)
                if not nxt:
                    break
                cand = nxt
                if cand in gmap and cand not in comp:
                    ancs.add(cand)
            base0 = u.split('[', 1)[0]
            if base0 and base0 in gmap and base0 not in comp:
                ancs.add(base0)
    res = tuple(sorted(ancs))
    safe_cache[ck] = res
    return res


_NAT_SPLIT_RE = re.compile(r"(\d+)")


def _natural_sig_sort_key(s):
    """Canonical natural sort key so dense-SCC order is independent of gmap insertion order."""
    return tuple((0, int(p)) if p.isdigit() else (1, p) for p in _NAT_SPLIT_RE.split(s))


def _interleaved_scc_order(comp_ordered):
    """Round-robin interleave multi-array or multi-row keys while keeping canonical natural order."""
    groups = {}
    for u in comp_ordered:
        base = u.split('[', 1)[0] if '[' in u else u
        groups.setdefault(base, []).append(u)
    if len(groups) < 2:
        groups = {}
        for u in comp_ordered:
            par = delay_width._strip_trailing_bracket_group(u) if u.endswith(']') else u
            groups.setdefault(par or u, []).append(u)
    if len(groups) < 2:
        return comp_ordered
    streams = [groups[k] for k in sorted(groups, key=_natural_sig_sort_key)]
    out = []
    max_len = max(len(st) for st in streams)
    for i in range(max_len):
        for st in streams:
            if i < len(st):
                out.append(st[i])
    return tuple(out)


def _scc_direct_dep_graph(ctx, comp, comp_ordered, ext_ancs_set, gmap,
                          scc_tag=None, comp_by_tag=None, safe_cache=None, wire_ctx=None,
                          outer_blocked=frozenset(), tested_out=None, ext_cands_out=None):
    """Build non-DynSel direct/overlapping-sibling dependency graph (preds, succs, has_dynsel) over `comp`."""
    comp_idx = {u: i for i, u in enumerate(comp_ordered)}
    comp_by_pfx = {}
    for u in comp_ordered:
        if '[' in u:
            comp_by_pfx.setdefault(u[:u.find('[') + 1], []).append(u)
    has_dynsel = any(_has_nonlit_opt_bracket(u) for u in comp_ordered)

    def _wire_is_blocked(name):
        if tested_out is not None:
            tested_out.add(name)
        if delay_memo._M3_ON and delay_memo._M3_STACK:
            delay_memo._M3_STACK[-1][0].add(name)
            delay_memo._M3_STACK[-1][5].add(name)
        return name in outer_blocked

    def _ext_anc_walks_full(name, check_blocked=True):
        if scc_tag is None or name not in gmap:
            return False
        if check_blocked and _wire_is_blocked(name):
            return False
        safe = _safe_anc_default_node(
            ctx, name, scc_tag, comp_by_tag, safe_cache, wire_ctx=wire_ctx
        )
        return safe is None or safe[0] != "full"

    def _collect_direct_refs(node, allow_ext_anc=True):
        nonlocal has_dynsel
        if not isinstance(node, synth_ir.AST_CONTAINER_TYPES):
            return ((), (), ())
        comp_refs = set()
        wire_refs = set()
        ext_refs = set()
        stack = [node]
        seen = set()
        while stack:
            cur = stack.pop()
            if not isinstance(cur, synth_ir.AST_CONTAINER_TYPES):
                continue
            cid = id(cur)
            if cid in seen:
                continue
            seen.add(cid)
            if isinstance(cur, synth_ir.AST_NODE_TYPES):
                ck = cur.get("kind", "")
                if ck == "DynSel":
                    has_dynsel = True
                    for sk in ("index", "selectors", "selector"):
                        sv = cur.get(sk)
                        if isinstance(sv, synth_ir.AST_CONTAINER_TYPES):
                            stack.append(sv)
                    continue
                if ck in _OPT_REF_KS:
                    nm = get_node_name(cur)
                    if nm:
                        nn = _normalize_brackets(nm) if '[' in nm else nm
                        if nm in comp:
                            comp_refs.add(nm)
                            if _has_nonlit_opt_bracket(nn):
                                has_dynsel = True
                        elif nn in comp:
                            comp_refs.add(nn)
                            if _has_nonlit_opt_bracket(nn):
                                has_dynsel = True
                        elif _has_nonlit_opt_bracket(nn):
                            pfx = nn[:nn.find('[') + 1]
                            pool = comp_by_pfx.get(pfx, ())
                            if pool:
                                matched = [s for s in pool if fo4_state.sym_key_may_alias(nn, s, ext_part_sel=True)]
                                if matched:
                                    has_dynsel = True
                                    if ((len(pool) <= 16 and any(_has_nonlit_opt_bracket(p) for p in pool))
                                            or 0 < len(matched) * 2 < len(pool)):
                                        comp_refs.update(matched)
                                    else:
                                        for _ms in matched:
                                            if _has_nonlit_opt_bracket(_ms):
                                                comp_refs.add(_ms)
                        else:
                            _direct_hit = nm if nm in gmap else (nn if nn in gmap else None)
                            if _direct_hit is not None:
                                if _direct_hit not in ext_ancs_set:
                                    if not _wire_is_blocked(_direct_hit):
                                        wire_refs.add(_direct_hit)
                                elif allow_ext_anc and _ext_anc_walks_full(_direct_hit):
                                    ext_refs.add(_direct_hit)
                            _is_sub_b = False
                            _dot_hit = None
                            if '.' in nn:
                                _parts_nn = nn.split('.')
                                for _pi in range(len(_parts_nn) - 1, 0, -1):
                                    _pref_nn = '.'.join(_parts_nn[:_pi])
                                    if _pref_nn in gmap:
                                        _dot_hit = _pref_nn
                                        if ('[' in _pref_nn
                                                and (nn.endswith(']') or '.' in nn[len(_pref_nn):])):
                                            _is_sub_b = True
                                        break
                            if '[' in nn:
                                pfx = nn[:nn.find('[') + 1]
                                idx = fo4_state._ARRAY_BASE_INDEX.get(pfx, ())
                                deeper_hits = ()
                                if idx:
                                    deeper_hits = _opt_deeper_map(ctx, pfx, idx).get(nn + "[", ())
                                    for s in deeper_hits:
                                        if s in comp:
                                            comp_refs.add(s)
                                _base_arr = None
                                _cand_b = nn
                                while _cand_b.endswith(']'):
                                    _nxt_b = delay_width._strip_trailing_bracket_group(_cand_b)
                                    if not _nxt_b:
                                        break
                                    _cand_b = _nxt_b
                                    if _cand_b in gmap:
                                        _base_arr = _cand_b
                                        break
                                if _base_arr is None:
                                    _fb_b = nn.split('[', 1)[0]
                                    if _fb_b in gmap:
                                        _base_arr = _fb_b
                            else:
                                idx = ()
                                deeper_hits = ()
                                _base_arr = None
                                if not nn.endswith("_dpin"):
                                    _arr_base_hits = fo4_state._ARRAY_BASE_INDEX.get(nn + "[", ())
                                    if _arr_base_hits and (
                                        _direct_hit is None
                                        or _is_const_init_entry(gmap[_direct_hit])
                                        or (isinstance(gmap[_direct_hit], synth_ir.AST_NODE_TYPES)
                                            and gmap[_direct_hit].get("kind") != "ArtificialMux")
                                    ):
                                        for s in _arr_base_hits:
                                            if s in comp:
                                                comp_refs.add(s)
                            if _direct_hit is None:
                                _fb_tgt = _dot_hit if _dot_hit is not None else _base_arr
                                if _fb_tgt is not None:
                                    if _fb_tgt in comp:
                                        comp_refs.add(_fb_tgt)
                                    elif _fb_tgt not in ext_ancs_set:
                                        if _dot_hit is not None or not _wire_is_blocked(_fb_tgt):
                                            wire_refs.add(_fb_tgt)
                                    elif allow_ext_anc and _ext_anc_walks_full(_fb_tgt, check_blocked=(_dot_hit is None)):
                                        ext_refs.add(_fb_tgt)
                            if idx and (deeper_hits
                                    or _is_sub_b
                                    or _is_folded_select_read(nn)
                                    or (_direct_hit is None and (
                                        _base_arr is None
                                        or '[' in _base_arr
                                        or _base_arr in fo4_state._OPTIONAL_WRITE_KEYS
                                    ))
                                    or (_direct_hit is not None and (
                                        nn.count('[') >= 2
                                        or nm in fo4_state._OPTIONAL_WRITE_KEYS
                                        or nn in fo4_state._OPTIONAL_WRITE_KEYS
                                    ))):
                                for s in _opt_overlapping_siblings_cached(ctx, nn, idx):
                                    if s in comp:
                                        comp_refs.add(s)
                        if ck in ("ElementSelectExpression", "IdentifierSelectName", "MemberAccessExpression", "ScopedName"):
                            chain_stk = [cur]
                            chain_seen = set()
                            while chain_stk:
                                chain = chain_stk.pop()
                                if not isinstance(chain, synth_ir.AST_NODE_TYPES):
                                    continue
                                _chid = id(chain)
                                if _chid in chain_seen:
                                    continue
                                chain_seen.add(_chid)
                                chk = chain.get("kind", "")
                                if chk == "DynSel":
                                    has_dynsel = True
                                    for sk in ("index", "selectors", "selector"):
                                        sv = chain.get(sk)
                                        if isinstance(sv, synth_ir.AST_CONTAINER_TYPES):
                                            stack.append(sv)
                                elif chk == "ElementSelectExpression":
                                    sv = chain.get("selector")
                                    if isinstance(sv, synth_ir.AST_CONTAINER_TYPES):
                                        stack.append(sv)
                                    chain_stk.append(chain.get("left") or chain.get("value") or chain.get("expr"))
                                elif chk == "IdentifierSelectName":
                                    sv = chain.get("selectors")
                                    if isinstance(sv, synth_ir.AST_CONTAINER_TYPES):
                                        stack.append(sv)
                                elif chk == "MemberAccessExpression":
                                    chain_stk.append(
                                        chain.get("value") or chain.get("expression")
                                        or chain.get("expr") or chain.get("left")
                                    )
                                elif chk == "ScopedName":
                                    chain_stk.append(chain.get("left"))
                                    chain_stk.append(chain.get("right"))
                            continue
                for kk, vv in cur.items():
                    if kk not in _OPT_SKIP_KS and isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                        stack.append(vv)
            else:
                for it in cur:
                    if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                        stack.append(it)
        return (comp_refs, wire_refs, ext_refs)

    comp_direct_mask = {}
    comp_wire_refs = {}
    wire_direct_mask = {}
    wire_adj = {}
    wire_seen = set()
    wire_nodes = []
    ext_queue = []
    ext_seen = set()
    for v in comp_ordered:
        crefs, wrefs, erefs = _collect_direct_refs(gmap.get(v), allow_ext_anc=True)
        dm = 0
        for r in crefs:
            dm |= (1 << comp_idx[r])
        comp_direct_mask[v] = dm
        comp_wire_refs[v] = list(wrefs) + list(erefs)
        for w in wrefs:
            if w not in wire_seen:
                wire_seen.add(w)
                wire_nodes.append(w)
        for ea in erefs:
            if ea not in ext_seen:
                ext_seen.add(ea)
                ext_queue.append(ea)

    wi = 0
    while wi < len(wire_nodes):
        w = wire_nodes[wi]
        wi += 1
        crefs, wrefs, erefs = _collect_direct_refs(gmap.get(w), allow_ext_anc=True)
        dm = 0
        for r in crefs:
            dm |= (1 << comp_idx[r])
        wire_direct_mask[w] = dm
        nxt_ws = []
        for nw in wrefs:
            nxt_ws.append(nw)
            if nw not in wire_seen:
                wire_seen.add(nw)
                wire_nodes.append(nw)
        for ea in erefs:
            nxt_ws.append(ea)
            if ea not in ext_seen:
                ext_seen.add(ea)
                ext_queue.append(ea)
        wire_adj[w] = nxt_ws

    # Phase 2: scan ext_anc nodes (and any newly reached wires) with allow_ext_anc=False
    # matching runtime in_ext_tok re-entry prevention.
    for ea in ext_queue:
        if ea not in wire_seen:
            wire_seen.add(ea)
            wire_nodes.append(ea)
    while wi < len(wire_nodes):
        w = wire_nodes[wi]
        wi += 1
        crefs, wrefs, _ = _collect_direct_refs(gmap.get(w), allow_ext_anc=False)
        dm = 0
        for r in crefs:
            dm |= (1 << comp_idx[r])
        wire_direct_mask[w] = dm
        nxt_ws = []
        for nw in wrefs:
            nxt_ws.append(nw)
            if nw not in wire_seen:
                wire_seen.add(nw)
                wire_nodes.append(nw)
        wire_adj[w] = nxt_ws

    # Condense the induced wire subgraph via iterative Tarjan SCC (no hop cap).
    wire_reach = {}
    wire_has_ext = {}
    w_cnt = 0
    w_indices = {}
    w_low = {}
    w_stack = []
    w_on = set()
    for wroot in wire_nodes:
        if wroot in w_indices:
            continue
        w_cs = [(wroot, iter(wire_adj[wroot]))]
        w_indices[wroot] = w_low[wroot] = w_cnt
        w_cnt += 1
        w_stack.append(wroot)
        w_on.add(wroot)
        while w_cs:
            wv, wit = w_cs[-1]
            try:
                ww = next(wit)
                if ww not in w_indices:
                    w_indices[ww] = w_low[ww] = w_cnt
                    w_cnt += 1
                    w_stack.append(ww)
                    w_on.add(ww)
                    w_cs.append((ww, iter(wire_adj[ww])))
                elif ww in w_on:
                    if w_indices[ww] < w_low[wv]:
                        w_low[wv] = w_indices[ww]
            except StopIteration:
                w_cs.pop()
                if w_cs:
                    wpar = w_cs[-1][0]
                    if w_low[wv] < w_low[wpar]:
                        w_low[wpar] = w_low[wv]
                if w_low[wv] == w_indices[wv]:
                    wcomp = []
                    while True:
                        ww = w_stack.pop()
                        w_on.discard(ww)
                        wcomp.append(ww)
                        if ww == wv:
                            break
                    wcomp_set = set(wcomp)
                    cmask = 0
                    cext = False
                    for ww in wcomp:
                        cmask |= wire_direct_mask[ww]
                        if ww in ext_seen:
                            cext = True
                        for nxt in wire_adj[ww]:
                            if nxt not in wcomp_set:
                                cmask |= wire_reach[nxt]
                                if wire_has_ext[nxt]:
                                    cext = True
                    if cmask == 0:
                        cext = True
                    for ww in wcomp:
                        wire_reach[ww] = cmask
                        wire_has_ext[ww] = cext

    dir_preds = {}
    dir_succs = {u: [] for u in comp_ordered}
    for v in comp_ordered:
        rm = comp_direct_mask[v]
        for w in comp_wire_refs[v]:
            rm |= wire_reach[w]
            if ext_cands_out is not None and wire_has_ext[w]:
                ext_cands_out.add(v)
        if ext_cands_out is not None:
            nv = gmap.get(v)
            if isinstance(nv, synth_ir.AST_NODE_TYPES) and nv.get("kind") == "ArtificialMux" and len(nv.get("branches") or ()) >= 2:
                ext_cands_out.add(v)
        rm &= ~(1 << comp_idx[v])
        preds = set()
        m = rm
        while m:
            lsb = m & -m
            u = comp_ordered[lsb.bit_length() - 1]
            preds.add(u)
            dir_succs[u].append(v)
            m ^= lsb
        dir_preds[v] = preds
    for u in comp_ordered:
        if '[' not in u:
            continue
        _pfx_u = u[:u.find('[') + 1]
        _idx_u = fo4_state._ARRAY_BASE_INDEX.get(_pfx_u, ())
        if not _idx_u:
            continue
        for _dk in _opt_deeper_map(ctx, _pfx_u, _idx_u).get(u + "[", ()):
            if _dk in comp_idx and _dk != u:
                dir_preds[u].add(_dk)
                if u not in dir_succs[_dk]:
                    dir_succs[_dk].append(u)
                dir_preds[_dk].add(u)
                if _dk not in dir_succs[u]:
                    dir_succs[u].append(_dk)
    return (dir_preds, dir_succs, has_dynsel)


def _scc_kahn_order(comp_ordered, dir_preds, dir_succs, tie_rank, seed_first=None):
    """Deterministic Kahn topological ordering with cycle-breaking min-in-degree heuristic."""
    in_deg = {u: len(dir_preds[u]) for u in comp_ordered}
    unplaced = set(comp_ordered)
    order = []
    q = deque()
    had_cycle = False
    if seed_first is not None and seed_first in unplaced:
        unplaced.discard(seed_first)
        order.append(seed_first)
        for v in dir_succs[seed_first]:
            if v in unplaced:
                in_deg[v] -= 1
    zeros = [u for u in comp_ordered if u in unplaced and in_deg[u] == 0]
    zeros.sort(key=lambda u: tie_rank[u])
    q.extend(zeros)
    while unplaced:
        if not q:
            had_cycle = True
            pick = min(unplaced, key=lambda u: (in_deg[u], -len(dir_succs[u]), tie_rank[u]))
            q.append(pick)
        u = q.popleft()
        if u not in unplaced:
            continue
        unplaced.discard(u)
        order.append(u)
        new_zeros = []
        for v in dir_succs[u]:
            if v in unplaced:
                in_deg[v] -= 1
                if in_deg[v] == 0:
                    new_zeros.append(v)
        if new_zeros:
            new_zeros.sort(key=lambda x: tie_rank[x])
            q.extend(new_zeros)
    return (tuple(order), had_cycle)


def _in_comp_or_field_alias(k, comp, gmap, ctx=None):
    """True iff `k` is internal to `comp` (member, pass token, or pure non-gmap struct-field/slice resolving into `comp`)."""
    if k in comp:
        return True
    if isinstance(k, tuple) and k:
        if k[0] in ("<scc-ready>", "<scc-cur>", "<scc-r-no>", "<scc-hub-local>"):
            return True
        if k[0] == "<w4-lhs-2d>" and len(k) > 1 and k[1] in comp:
            return True
    if isinstance(k, str) and k.startswith(delay_w31._W31B_ANC) and k[len(delay_w31._W31B_ANC):] in comp:
        return True
    if isinstance(k, str) and ('.' in k or '[' in k) and k not in gmap:
        if k in fo4_state._OPTIONAL_WRITE_KEYS:
            return False
        _pref_cands = []
        if k.endswith(']') and '[' in k:
            _c = k
            while _c.endswith(']'):
                _n = delay_width._strip_trailing_bracket_group(_c)
                if not _n:
                    break
                _c = _n
                if _c in gmap:
                    _pref_cands.append((_c, True))
                    break
        if not _pref_cands and '.' in k:
            parts = k.split('.')
            for i in range(len(parts) - 1, 0, -1):
                _p = '.'.join(parts[:i])
                if _p in gmap:
                    _pref_cands.append((_p, False))
                    break
        for pref, _is_br_slice in _pref_cands:
            if pref not in comp:
                return False
            if _is_br_slice:
                if '[' not in pref:
                    return False
            elif '[' in k[len(pref) + 1:]:
                return False
            tn = gmap[pref]
            if isinstance(tn, synth_ir.AST_NODE_TYPES):
                tk = tn.get("kind", "")
                if tk == "PortCrossing" and extract_single_name(tn.get("expr", {})):
                    return False
                if tk in ("IdentifierName", "IdentifierSelectName", "MemberAccessExpression",
                          "ElementSelectExpression", "ScopedName") and extract_single_name(tn):
                    return False
            if fo4_state._STRUCT_MEMBER_CHILDREN.get(k):
                return False
            nk = _normalize_brackets(k) if '[' in k else k
            if nk != k and (
                nk in gmap
                or nk in fo4_state._OPTIONAL_WRITE_KEYS
                or fo4_state._STRUCT_MEMBER_CHILDREN.get(nk)
            ):
                return False
            if '[' in nk:
                sym_cands, _ = _get_sym_alias_keys(nk, gmap, include_dyn_sym=True)
                if sym_cands and any(sk not in comp for sk in sym_cands):
                    return False
                _kpfx = nk[:nk.find('[') + 1]
                _kidx = fo4_state._ARRAY_BASE_INDEX.get(_kpfx, ())
                if _kidx:
                    if ctx is None:
                        return False
                    _kdeep = _opt_deeper_map(ctx, _kpfx, _kidx).get(nk + "[", ())
                    if _kdeep and (_is_br_slice or any(ck not in comp for ck in _kdeep)):
                        return False
                    _, _, _kdot = _opt_bucket_info(ctx, _kpfx, _kidx)
                    _kdk = _kdot.get(nk)
                    if _kdk and any(ck not in comp for ck in _kdk):
                        return False
                    for _sib in _opt_overlapping_siblings_cached(ctx, nk, _kidx):
                        if _sib != pref and _sib in gmap and _sib not in comp:
                            return False
                elif _is_br_slice:
                    for _sk in fo4_state._ARRAY_SYM_INDEX.get(_kpfx, ()):
                        if _sk not in comp and fo4_state.sym_key_may_alias(nk, _sk, ext_part_sel=True):
                            return False
            return True
    return False
