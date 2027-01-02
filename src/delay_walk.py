"""Move-only split from src/delay_calc.py (Wave A1a)."""

import time
import logging
import fo4_state
import synth_ir
import delay_memo
import delay_scc_prep
import delay_w31
import delay_width
from collections import deque
from bool_opt import (
    find_absorbed_indices, flatten_gf2_xor, flatten_gf2_xor_terms, huffman_xor_tree_delay,
    qm_sop_delay, simplify_const_eq_disjunction,
)
from comb_models import (
    analyze_onehot_decode_or_bit, analyze_root_self_hold, barrel_shift_delay,
    dadda_csa_cpa_delay, match_factored_add_mux, match_unsigned_abs_diff, naf_nonzero_count,
    priority_mux_envelope, prove_mutually_exclusive_predicates, simplify_masked_eq,
)
from const_eval import (
    _eval_const_int, _extract_invocation_args, _extract_sys_name, _unwrap_prop_seq_expr,
)
from type_algebra import (
    Signedness, can_simplify_unsigned_div_mod, eval_interval, fold_unsigned_add_cmp,
    infer_signedness, is_high_slice_provably_zero,
)
from knobs import (
    env_flag01 as _env_flag01, W31_A_ON as _W31_A_ON, W31_DM_ON as _W31_DM_ON,
    W31_E_ON as _W31_E_ON, W31_PS_ON as _W31_PS_ON,
)
from utils import (
    _canonical_ast, _log2_ceil, _make_stage, _materialize_stages, _normalize_brackets,
    mux_trace_idents, extract_signals, extract_single_name, get_node_name, get_text_safe,
    LazySignal,
)

def _w31_book_arm(gmap):
    """cli.py, once per run after the map is frozen and the W31 indexes are
    built: item (e)'s cost variant arms the guard bookkeeping only for a
    design with a candidate -- a W30 chain, or a structure a W31 item can
    change (an enumeration over more than 32 elements, an eligible 2-D base,
    a key only a W31-unrolled loop produced). Returns the reasons (empty =
    unarmed), or None with (e) off (always armed). [DEPTHMEMO] (ledger 50.45
    R2 (i)) reads the same bookkeeping on EVERY terminal of every W31 run, so
    it arms it unconditionally (reason "depthmemo"): an entry stored before
    a late arming has no extent, and the hidden depth of hits beneath it is
    exactly what the census must see (D-DEPTHMEMO)."""
    if not _W31_E_ON:
        delay_memo._W30_BOOKL[0] = True
        return None
    why = ["depthmemo"] if _W31_DM_ON else []
    if not _W30_OFF and delay_w31._w30_book_prescan(gmap):
        why.append("w30-chain")
    if _W31_A_ON and (
            any(len(v) > 32 for v in fo4_state._ARRAY_BASE_INDEX.values())
            or any(len(v) > 32 for v in fo4_state._STRUCT_MEMBER_CHILDREN.values())):
        why.append("w31-uncap")
    if delay_w31._W31B:
        why.append("w31-slice2d")
    if delay_w31._W31_LP_KEYS:
        why.append("w31-looplp")
    delay_memo._W30_BOOKL[0] = bool(why)
    return why


def _w31_dynsel_walk(base, indexed, enum_keys, ctx, _depth, m3ix, m3w):
    """The dynamic-select fallback's enumeration: today's 32 elements, or
    every element (W31(a)) -> (worst_d, worst_st, M3 winner kid)."""
    current_path = ctx.current_path
    gmap = ctx.signal_map
    worst_d, worst_st = -1.0, []
    cw = None
    _scc_step = ctx.scc_step
    _smap = delay_scc_prep._opt_dense_scc_info(ctx)[0]
    _ds_ready = _scc_step[3] if _scc_step is not None else None
    _ds_ext_cache = _scc_step[9] if (_scc_step is not None and len(_scc_step) > 9) else None
    _ds_fast = (_scc_step is not None and not (delay_memo._M3_ON or delay_memo._W27_AGREE_ON or delay_memo._M23_ON or delay_memo._M2_ON))
    for i, k in enumerate(enum_keys if (len(enum_keys) > 32 and
                                        delay_w31._w31_uncap(len(indexed)))
                          else enum_keys[:32]):
        if i == 32:
            cw = worst_d
        if _scc_step is not None and k in _scc_step[1] and not _scc_is_ready(k, current_path, _ds_ready, _scc_step[11], _scc_step[12]):
            continue
        if _ds_fast:
            if k in _ds_ready:
                d, st = _ds_ready[k]
                if d > worst_d:
                    worst_d, worst_st = d, st
                continue
            if (_ds_ext_cache is not None and (k, "full") in _ds_ext_cache
                    and k not in fo4_state._OPTIONAL_WRITE_KEYS):
                d, st, _cspan = _ds_ext_cache[(k, "full")]
                if fo4_state._TAINT_STACK and _depth + 1 + _cspan > fo4_state._TAINT_STACK[-1][3]:
                    fo4_state._TAINT_STACK[-1][3] = _depth + 1 + _cspan
                if d > worst_d:
                    worst_d, worst_st = d, st
                continue
        _k_start = len(delay_memo._M3_STACK[-1][1]) if (m3ix is not None and delay_memo._M3_STACK) else 0
        current_path.add(k)
        try:
            d, st = _w4_walk_signal(k, gmap[k], ctx, _depth + 1)
            _k_win = delay_memo._m3_kid() if (m3ix is not None and delay_memo._M3_STACK and len(delay_memo._M3_STACK[-1][1]) > _k_start) else None
            if k in fo4_state._OPTIONAL_WRITE_KEYS and not k.endswith("_dpin") and k not in _smap:
                d, st, _k_win = _walk_optional_write_fallback_m3(k, ctx, _depth, d, st, _k_win)
        finally:
            current_path.discard(k)
        if m3ix is not None and delay_memo._M3_STACK:
            m3ix.extend(range(_k_start, len(delay_memo._M3_STACK[-1][1])))
        if d > worst_d:
            worst_d, worst_st = d, st
            if m3ix is not None: m3w = _k_win
    if cw is not None:          # walked past the old cap
        delay_w31._w31_uncap_walked("dynsel", base)
        if worst_d > cw:
            delay_w31._w31_uncap_hit("dynsel", base, len(indexed))
    return worst_d, worst_st, m3w


def _w31_portagg_walk(name, base, indexed, enum_keys, blocks, ctx, _depth,
                      m3ix, agg_on, agg_win, agg_best_in, agg_inside, node,
                      block_per_elem=False):
    """Bug-3b's enumeration: today's 32 elements, or (W31(a)) every element
    -- a select read: today's 32 plus the in-range ones -- with the blocked
    set `blocks` pushed ONCE around the walks (the hoist) -> (worst_d,
    worst_st, M3 winner kid, the W15 diag state)."""
    current_path = ctx.current_path
    gmap = ctx.signal_map
    worst_d, worst_st, m3w = -1.0, [], None
    walk = (delay_w31._w31_in_range(name, base, indexed, enum_keys, node)
            if len(enum_keys) > 32 and delay_w31._w31_uncap(len(indexed))
            else enum_keys[:32])  # the cap: today's pathological-scan guard
    _scc_step = ctx.scc_step
    for s in blocks: current_path.add(s)
    cw = None
    try:
        for i, k in enumerate(walk):
            if i == 32:
                if not worst_st:
                    # nothing to extend: today's fall-through
                    delay_w31._w31_still_capped("port-agg", base, len(enum_keys))
                    break
                cw = worst_d
            if _scc_step is not None and k in _scc_step[1] and not _scc_is_ready(k, current_path, _scc_step[3], _scc_step[11], _scc_step[12]):
                continue
            if block_per_elem:
                current_path.add(k)
                try:
                    d, st = _w4_walk_signal(k, gmap[k], ctx, _depth + 1)
                finally:
                    current_path.discard(k)
            else:
                d, st = _w4_walk_signal(k, gmap[k], ctx, _depth + 1)
            if m3ix is not None: m3ix.append(delay_memo._m3_kid())
            if d > worst_d:
                worst_d, worst_st = d, st
                if m3ix is not None: m3w = delay_memo._m3_kid()
                if agg_on:
                    agg_win = k
            if agg_on:
                rel = delay_scc_prep._agg_relation(name, k)
                if rel == "inside":
                    agg_inside = True
                if d > agg_best_in and rel != "outside":
                    agg_best_in = d
    finally:
        for s in blocks: current_path.discard(s)
    if cw is not None:          # walked past the old cap
        delay_w31._w31_uncap_walked("port-agg", base)
        if worst_d > cw:
            delay_w31._w31_uncap_hit("port-agg", base, len(indexed))
    delay_memo._W31_WIDE[0] = cw is not None
    return worst_d, worst_st, m3w, agg_win, agg_best_in, agg_inside


def _w31_smc_walk(name, smc, blocks, ctx, _depth, m3ix):
    """The whole-struct read's member-children enumeration (from its S11
    reroute-site hook on): today's 32 children, or (W31(a)) every child,
    the blocked set pushed ONCE around the walks -> (worst_d, worst_st, M3
    winner kid)."""
    current_path = ctx.current_path
    gmap = ctx.signal_map
    if delay_memo._M23_ON:
        delay_memo._m23_reroute_test(11)
    uncap = len(smc) > 32 and delay_w31._w31_uncap(len(smc))
    if len(smc) > 32 and not uncap:
        # P-1 (ledger 50.36), struct-member-children kind.
        _pc = fo4_state._DIAG_PORTCAP32
        if "struct-member:" + name not in _pc:
            _pc["struct-member:" + name] = len(smc)
    # The children walked: those off the caller's stack, tested on it
    # before the blocks go up (the S11 site's DepSet test; the caller's
    # blocked list already recorded every child, so TESTED is as today's).
    walk, ncap = [], 0
    for j, _c in enumerate(smc if uncap else smc[:32]):
        if _c in current_path:
            continue
        walk.append(_c)
        if j < 32:
            ncap += 1
    if uncap and not ncap and walk:
        # nothing to extend: today's fall-through
        delay_w31._w31_still_capped("struct-member", name, len(smc))
        walk = []
    worst_d, worst_st, m3w = -1.0, [], None
    if walk:
        for _b in blocks:
            current_path.add(_b)
        current_path.add(name)
    cw = None
    try:
        for i, _c in enumerate(walk):
            if i == ncap:
                if not worst_st:
                    delay_w31._w31_still_capped("struct-member", name, len(smc))
                    break
                cw = worst_d
            _d, _st = _w4_walk_signal(_c, gmap[_c], ctx, _depth + 1)
            if m3ix is not None: m3ix.append(delay_memo._m3_kid())
            if _d > worst_d:
                worst_d, worst_st = _d, _st
                if m3ix is not None: m3w = delay_memo._m3_kid()
    finally:
        if walk:
            current_path.discard(name)
            for _b in blocks:
                current_path.discard(_b)
    if cw is not None:          # walked past the old cap
        delay_w31._w31_uncap_walked("struct-member", name)
        if worst_d > cw:
            delay_w31._w31_uncap_hit("struct-member", name, len(smc))
    delay_memo._W31_WIDE[0] = cw is not None
    return worst_d, worst_st, m3w


def _w31_agg_walk(base, deeper_prefix, cand, deeper, ctx, _depth, m3ix,
                  agg_on, agg_win, agg_best_in, agg_inside):
    """The per-element aggregate's enumeration: today's 64 elements, or
    (W31(a)) every element -> (worst_d, worst_st, M3 winner kid, the W15
    diag state)."""
    current_path = ctx.current_path
    gmap = ctx.signal_map
    worst_d, worst_st, m3w = -1.0, [], None
    uncap, n = False, 0
    if len(deeper) > 64 and _W31_A_ON:
        n = len(cand)
        uncap = delay_w31._w31_uncap(n)
    if len(deeper) > 64 and not uncap:
        # P-1 (ledger 50.36), the per-element aggregate's 64-element kind.
        _pc = fo4_state._DIAG_PORTCAP32
        if "agg64:" + base not in _pc:
            _pc["agg64:" + base] = len(deeper)
    cw = None
    _smap = delay_scc_prep._opt_dense_scc_info(ctx)[0]
    for i, k in enumerate(deeper if uncap else deeper[:64]):
        if i == 64:
            if not worst_st:
                # nothing to extend: today's fall-through
                delay_w31._w31_still_capped("agg64", base, len(deeper))
                break
            cw = worst_d
        _k_start = len(delay_memo._M3_STACK[-1][1]) if (m3ix is not None and delay_memo._M3_STACK) else 0
        current_path.add(k)
        try:
            d, st = _w4_walk_signal(k, gmap[k], ctx, _depth + 1)
            _k_win = delay_memo._m3_kid() if (m3ix is not None and delay_memo._M3_STACK and len(delay_memo._M3_STACK[-1][1]) > _k_start) else None
            if k in fo4_state._OPTIONAL_WRITE_KEYS and not k.endswith("_dpin") and k not in _smap:
                d, st, _k_win = _walk_optional_write_fallback_m3(k, ctx, _depth, d, st, _k_win)
        finally:
            current_path.discard(k)
        if m3ix is not None and delay_memo._M3_STACK:
            m3ix.extend(range(_k_start, len(delay_memo._M3_STACK[-1][1])))
        if d > worst_d:
            worst_d, worst_st = d, st
            if m3ix is not None: m3w = _k_win
            if agg_on:
                agg_win = k
        if agg_on:
            rel = delay_scc_prep._agg_relation(base, k)
            if rel == "inside":
                agg_inside = True
            if d > agg_best_in and rel != "outside":
                agg_best_in = d
    if cw is not None:          # walked past the old cap
        delay_w31._w31_uncap_walked("agg64", base)
        if worst_d > cw:
            delay_w31._w31_uncap_hit("agg64", base, n)
    delay_memo._W31_WIDE[0] = cw is not None
    return worst_d, worst_st, m3w, agg_win, agg_best_in, agg_inside


def _w31b_rung(node, name, norm_name, ctx, _depth):
    """Item (c)'s rung check for a read (the impl's frame keeps HEAD's
    locals): its covering writes, then the floor marker -- a DepSet test, so
    the memo keeps the floor's context apart -- then _w31b_resolve; None =
    not eligible, or today's route."""
    cov = delay_w31._w31b_cover(name)
    if cov is None and norm_name != name:
        cov = delay_w31._w31b_cover(norm_name)
    if cov and delay_w31._W31B_OFFM not in ctx.current_path:
        if cov[1] < 2 and delay_w31._w31_dskip(name, cov[0]):
            return None         # item (d)'s static guard: today's route
        return _w31b_resolve(node, name, cov[0], ctx, _depth, cov[1])
    return None


def _w31b_resolve(node, name, cov, ctx, _depth, dims):
    """The covering-write rung for one read (`cov` = its covering writes):
    the covering writes' worst against TODAY'S resolution of the same read
    (walked with the rung off, its truncations not booked):
      cover > today          -> the cover (a rise; [W31-SLICE2D] / -1D);
      cover < today, and today's winning chain starts at a FALSE CUT -- a
        LoopBreak, or a TRUNCATION startpoint (a sibling-blocked name that
        did not resolve): spurious gate(s) over the vector's whole-bucket /
        merged driver, the P-4 class -> the cover (a FALL, ruled R1 = (i),
        tagged for [W31-COVER] 'P-4');
      otherwise              -> today's result byte for byte (a genuine
        deeper element today's bucket reached stays: the G1 floor).
    The floor is walked at the OUTERMOST rung only: a read met inside a
    covering walk (_W31B_INM on the stack) bills its cover as is, so the
    floor never feeds the cover chain. A covering write whose ancestor
    marker is on the stack is a real cycle and is refused; the cover key
    itself is NOT pushed (only the read name), so the walks under sibling
    covers share one memo context (linear on DAG-shared slice chains).
    None = today's route (every write refused, or nothing walked produced
    a stage)."""
    current_path = ctx.current_path
    gmap = ctx.signal_map
    if delay_memo._M3_ON: _m3w = None; _m3ix = []
    outer = delay_w31._W31B_INM not in current_path
    if outer: current_path.add(delay_w31._W31B_INM)
    wd, wst, anc = -1.0, [], False
    try:
        for ck in cov:
            if (delay_w31._W31B_ANC + ck) in current_path:      # a real cycle
                anc = True
                continue
            addn = not set.__contains__(current_path, name)
            if addn: current_path.add(name)
            try:
                cd, cst = _w4_walk_signal(ck, gmap[ck], ctx, _depth + 1)
            finally:
                if addn: current_path.discard(name)
            if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
            if cd > wd:
                wd, wst = cd, cst
                if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()
    finally:
        if outer: current_path.discard(delay_w31._W31B_INM)
    if anc:
        fo4_state._DIAG_W31["slice2d_anc"].add(name)
    if not wst:
        return None
    item = "slice2d" if dims >= 2 else "slice1d"
    delay_w31._w31_ran(item)
    if not outer:
        result = (max(0.0, wd), delay_width._with_signal(wst, name))
        if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
        delay_memo._memo_store_x(ctx.memo, name, result, current_path, _depth)
        return result
    current_path.add(delay_w31._W31B_OFFM)
    delay_w31._W31C_MUTE[0] += 1
    try:
        td, tst = calculate_tree_delay(node, ctx, _depth)
    finally:
        delay_w31._W31C_MUTE[0] -= 1
        current_path.discard(delay_w31._W31B_OFFM)
    if delay_memo._M3_ON: _m3f = delay_memo._m3_kid(); _m3ix.append(_m3f)
    cv = max(0.0, wd)
    if cv > td:
        s = fo4_state._DIAG_W31[item + "_sites"]
        if name not in s:
            s[name] = len(cov)
        delay_w31._w31_tag("<W31-SLICE2D>" if dims >= 2 else "<W31-SLICE1D>")
        result = (cv, delay_width._with_signal(wst, name))
    elif cv < td and tst and delay_w31._w31_false_cut(tst[0]):
        # the mechanism is P-4's; a 2-D base's rung is item (c) (ruled 50.47)
        s = fo4_state._DIAG_W31["cover_sites"]
        if name not in s:
            s[name] = "P-4" if dims < 2 else "P-4 via (c)"
        delay_w31._w31_tag("<W31-COVER-P4>" if dims < 2 else "<W31-COVER-P4C>")
        result = (cv, delay_width._with_signal(wst, name))
    else:
        if cv < td:
            fo4_state._DIAG_W31["slice2d_floor"].add(name)
        result = (td, tst)
        if delay_memo._M3_ON: _m3w = _m3f
    if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
    delay_memo._memo_store_x(ctx.memo, name, result, current_path, _depth)
    return result


def _w31_ps_slice(name, base, node, result, ctx, _depth):
    """Item (4) at the strip route: `result` is today's whole-name result
    for the read `name` (node `node`) of `base`; returns it, or the worst of
    the slice's own elements where that is below it. The slice's elements
    are walked as Bug-3b walks them -- every bucket key and the chain's names
    on the stack (pushed by C-level set algebra: per read, the cost is the
    slice's, not the vector's), today's first-32 cap when (a) is off. A rise
    against the W31-off build is impossible here without the whole route's
    own [W31-UNCAP] tag (its worst then lay past the cap)."""
    ch = delay_w31._w31_ps_chain(base, ctx.signal_map, ctx.inst_map)
    if ch is None:
        return result
    bucket, idx, (dlo, dhi), names, blk = ch
    tail = delay_w31._w31_sel_tail(name, base, node)
    rg = delay_w31._w31_groups(tail) if tail is not None else None
    r = delay_w31._w31_range(rg[0], delay_w31._w31_pm(base)) if rg and len(rg) == 1 else None
    if r is None or r[0] < dlo or r[1] > dhi:
        return result
    inside = [idx[i] for i in sorted(idx) if r[0] <= i <= r[1]]
    if not inside or len(inside) == len(idx):
        return result
    delay_w31._w31_ran("portslice")
    current_path = ctx.current_path
    gmap = ctx.signal_map
    pfx = bucket + "["
    indexed = fo4_state._ARRAY_BASE_INDEX[pfx]
    if delay_w31._w31_uncap(len(indexed)):
        walk = [k for k in inside if k not in current_path]
    else:                       # today's cap: the first 32 walked
        ins = set(inside)
        walk = [k for k in indexed if k not in current_path]
        if delay_w31._W31B and walk and pfx in delay_w31._W31B:
            walk = delay_w31._w31b_unmarked(walk, current_path)
        walk = [k for k in walk[:32] if k in ins]
    if delay_w31._W31B and walk and pfx in delay_w31._W31B:
        walk = delay_w31._w31b_unmarked(walk, current_path)
    if not walk:
        return result
    add = blk.difference(current_path)
    if not set.__contains__(current_path, name):
        add = add.union((name,))
    if delay_memo._M3_ON: _m3b = delay_memo._m3_kid(); _m3w = None; _m3ix = [_m3b]
    wd, wst = -1.0, []
    current_path.update(add)
    try:
        for k in walk:
            d, st = _w4_walk_signal(k, gmap[k], ctx, _depth + 1)
            if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
            if d > wd:
                wd, wst = d, st
                if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()
    finally:
        current_path.difference_update(add)
    if wst and max(0.0, wd) < result[0]:
        s = fo4_state._DIAG_W31["cover_sites"]
        if name not in s:
            s[name] = "port-slice"
        delay_w31._w31_tag("<W31-COVER-PS>")
        result = (max(0.0, wd), delay_width._with_signal(wst, name))
    elif delay_memo._M3_ON:
        _m3w = _m3b
    if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
    return result


def _w4_walk_signal(name, node, ctx, depth, _w27_framed=False):
    """W-4b: descend into another signal's RHS with the CURRENT
    assignment target set to that signal (exact -- the caller already
    holds the name). Restored on the way out, including on the
    AstDepthError / _SignalTimeout unwind.

    W24-B (ledger 46.1b) walked-key memo: every caller of this function
    pushes `name` onto ctx.current_path before calling and discards it
    after (the identifier branch's exact-key / prefix / array-base-strip /
    enum-fallback / struct-member-children / nameform / symbolic routes,
    the DynSel base + enumerated-sibling walks, and _aggregate_elem_max's
    per-element walk -- all 10 call sites the B1 audit named), so `name`'s
    own evaluation is exactly the isolated subtree calculate_tree_delay
    walks here. Memoizing it under ctx.wmemo (a SEPARATE namespace from
    ctx.memo: keyed by the WALKED signal, not the READ spelling) catches
    reuse ACROSS different read spellings that resolve to the same
    underlying signal (two struct-field reads of the same prefix instance,
    two array readers landing on the same enum-fallback sibling, ...) --
    something a read-spelling-keyed memo alone cannot see. An isolated
    _TAINT_STACK frame is pushed around the call so the wmemo entry's E/N
    reflect only what THIS walk tested; it is unconditionally merged into
    the caller's frame in the finally (same discipline as the wrapper
    below), and the wmemo write -- using the isolated frame explicitly,
    since by then the caller's (already-merged) frame is back on top --
    only runs when the call returned normally.

    W28-M1 P1 (armed only): a wmemo hit IS this call's result, so the call
    is an evaluation and runs inside its own W27 evaluation frame (the
    frame re-enters it with `_w27_framed=True`); its wmemo rejection is
    judged against what it returns.

    W28-M2/M3 (armed only): the walk also gets its own M2 frame (route 0,
    never counted: it gives the wmemo entry its own site bit) and shadow
    frame, both closed after the wmemo store."""
    if delay_memo._W27_AGREE_ON and not _w27_framed:
        return delay_memo._w27_eval_frame(_w4_walk_signal, name, node, ctx, depth, True)
    fo4_state._W22["w4_calls"] += 1
    if delay_w31._W31_LP_KEYS and name in delay_w31._W31_LP_KEYS:
        delay_w31._w31_lp_read(name)
    if delay_w31._W31_UM_KEYS and name in delay_w31._W31_UM_KEYS:
        delay_w31._w31_um_read(name)
    _seq_susp = delay_width._suspend_seq_self(ctx)
    _prev_svcs = delay_memo._ACTIVE_SERVICES[0]
    _swap_svcs = _prev_svcs is not ctx.services
    if _swap_svcs:
        delay_memo._ACTIVE_SERVICES[0] = ctx.services
    try:
        _prev = fo4_state._W4_LHS[0]
        _prev_root = fo4_state._W4_RHS_ROOT[0]
        fo4_state._W4_LHS[0] = name or ""
        fo4_state._W4_RHS_ROOT[0] = node
        if name:
            _hit = delay_memo._memo_lookup(ctx.wmemo, name, ctx.current_path, depth)
            if _hit is not None:
                if delay_memo._W30_BOOKL[0]: delay_w31._w30x_hit(name, depth)
                fo4_state._W4_LHS[0] = _prev
                fo4_state._W4_RHS_ROOT[0] = _prev_root
                return _hit
        if delay_memo._M23_ON:
            _m23f = delay_memo._m23_open_w4()
        fo4_state._TAINT_STACK.append([set(), set(), False, 0])
        _dt = fo4_state._DYN_TRACKER[0]
        if _dt is not None:
            _dt.push_frame()
        _entered_w31b = False
        _lhs_tok_fr = delay_scc_prep._swap_w4_lhs_tok(ctx, name, node)
        try:
            result = _w4_scc_dispatch(name, node, ctx, depth) if name else None
            if result is None:
                # W31(c): a key of an eligible 2-D base is an ANCESTOR while its own
                # RHS is walked (the covering-write rung refuses it: a real cycle).
                if delay_w31._W31B_KEYS and name in delay_w31._W31B_KEYS:
                    delay_w31._w31b_enter(name, ctx)
                    _entered_w31b = True
                result = calculate_tree_delay(node, ctx, depth, _ctx_signed=True)
        except BaseException:
            if delay_memo._M23_ON:
                delay_memo._m23_abort(_m23f)
            raise
        finally:
            delay_width._restore_w4_lhs_tok(ctx, _lhs_tok_fr)
            if _entered_w31b:
                delay_w31._w31b_exit(ctx)
            _dyn_frame = _dt.pop_frame() if _dt is not None else None
            _frame = fo4_state._TAINT_STACK.pop()
            if fo4_state._TAINT_STACK:
                fo4_state._TAINT_STACK[-1][0] |= _frame[0]
                if delay_memo._W27_AGREE_ON:
                    delay_memo._w27_merge(fo4_state._TAINT_STACK[-1], _frame[1])
                else:
                    fo4_state._TAINT_STACK[-1][1] |= _frame[1]
                fo4_state._TAINT_STACK[-1][2] = fo4_state._TAINT_STACK[-1][2] or _frame[2]
                fo4_state._TAINT_STACK[-1][3] = max(fo4_state._TAINT_STACK[-1][3], _frame[3])
            fo4_state._W4_LHS[0] = _prev
            fo4_state._W4_RHS_ROOT[0] = _prev_root
        if name and result[1]:
            result = (result[0], delay_width._tag_walk_sig(result[1], name))
        if delay_memo._M23_ON:
            _m3fr = delay_memo._m3_pop_merge(result) if delay_memo._M3_ON else None
            if name:
                delay_memo._memo_store_x(ctx.wmemo, name, result, ctx.current_path, depth,
                              frame=_frame, m3_fr=_m3fr, dyn_frame=_dyn_frame)
            if _m23f is not None:
                delay_memo._m2_close(_m23f, False)
            return result
        if name:
            delay_memo._memo_store_x(ctx.wmemo, name, result, ctx.current_path, depth,
                          frame=_frame, dyn_frame=_dyn_frame)
        return result
    finally:
        delay_width._resume_seq_self(ctx, _seq_susp)
        if _swap_svcs:
            delay_memo._ACTIVE_SERVICES[0] = _prev_svcs


def _try_onehot_decode_or(terms, raw_d, ctx, _depth, sig):
    """Attempt consumer-side one-hot decode OR materialization (data cone only)."""
    if ctx.in_icg_en or not terms or len(terms) < 2:
        return None
    gsm = ctx.signal_map
    emap = ctx.inst_map
    strict_w = delay_width._make_strict_width_fn(gsm, emap)
    sgn_fn = delay_width._make_signed_lookup(emap, path_cache=ctx.signed_path_memo)
    cmap = delay_width._safe_param_map()

    def _resolve_bit_sel(term):
        t = delay_width._unwrap_parens_shallow(term)
        if not isinstance(t, synth_ir.AST_NODE_TYPES) or t.get("kind") not in ("IdentifierSelectName", "ElementSelectExpression"):
            return None
        nm = extract_single_name(t)
        parsed = delay_width._parse_static_bit_select(nm)
        if parsed is None:
            return None
        base_nm, bit_idx = parsed
        if base_nm in ctx.current_path:
            return None
        if fo4_state._ARRAY_BASE_INDEX.get(base_nm + "[", ()):
            return None
        ok_vec, dec_w = delay_width._is_lsb0_packed_vector(emap, base_nm)
        if not ok_vec:
            return None
        drv = gsm.get(base_nm)
        if not isinstance(drv, synth_ir.AST_NODE_TYPES):
            return None
        return (drv, bit_idx, dec_w)

    matched = analyze_onehot_decode_or_bit(
        terms,
        _resolve_bit_sel,
        const_map=cmap,
        signed_fn=lambda n: infer_signedness(n, signed_lookup=sgn_fn),
        width_fn=strict_w,
        en_ok_fn=lambda p: delay_width._is_bool_or_1b_en(p, emap, gsm),
    )
    if not matched:
        return None

    port_ds = []
    win_d, win_st = -1.0, []
    for item in matched:
        ed, est = calculate_tree_delay(item["en"], ctx, _depth + 1)
        ad, ast = calculate_tree_delay(item["addr"], ctx, _depth + 1)
        if delay_width._has_incomplete_stop(est) or delay_width._has_incomplete_stop(ast):
            return None
        ed = max(0.0, ed)
        ad = max(0.0, ad)
        en_inv = item["en_inverted"]
        en_total = ed + (0.5 if en_inv else 0.0)
        cmp_d = delay_memo.op_fo4("==", item["addr_width"])
        cmp_total = ad + cmp_d
        if en_total >= cmp_total:
            p_base_d, p_base_st = en_total, list(est)
            if en_inv:
                p_base_st.append(_make_stage(0.5, "Unary LogNot", signal="!en"))
        else:
            p_base_d, p_base_st = cmp_total, list(ast)
            p_base_st.append(_make_stage(cmp_d, "Eq (onehot-dec)", bit_width=item["addr_width"], signal=f"addr=={item['bit_idx']}"))
        p_d = p_base_d + 1.0
        p_st = p_base_st + [_make_stage(1.0, "And (onehot-en)", bit_width=1, signal=f"en&&addr=={item['bit_idx']}")]
        port_ds.append(p_d)
        if p_d > win_d:
            win_d, win_st = p_d, p_st
    mat_d = huffman_xor_tree_delay(port_ds, xor_delay=1.0)
    if mat_d >= raw_d:
        return None
    or_d = round(max(0.0, mat_d - win_d), 6)
    out = list(win_st)
    out.append(_make_stage(or_d, f"OneHotDecOr {len(matched)}-p", bit_width=1, signal=sig))
    return (win_d + or_d, out)


def _flatten_gf2_cached(node, ctx):
    """Memoize flatten_gf2_xor(node) (including overflow None) within ctx.gf2_flatten_memo."""
    memo = ctx.gf2_flatten_memo
    nid = id(node)
    ent = memo.get(nid)
    if ent is not None and ent[0] is node:
        return ent[1]
    res = flatten_gf2_xor(
        node, const_map=delay_width._safe_param_map(), max_nodes=256,
        _canon_memo=fo4_state._NODE_CANON_CACHE,
    )
    if len(memo) < 16384:
        memo[nid] = (node, res)
    return res


def _try_gf2_xor(gf2_res, raw_d, ctx, _depth, sig, width):
    """Price a flattened GF(2) XOR result with stop-safety and min(gf2, raw)."""
    if gf2_res is None:
        return None
    surv = gf2_res["surviving"]
    canc = gf2_res["cancelled"]
    had_cancel = gf2_res["had_cancellation"]
    if gf2_res.get("had_raw"):
        return None
    if not had_cancel and len(surv) < 3:
        return None
    for c_leaf in canc:
        _, cst = calculate_tree_delay(c_leaf, ctx, _depth + 1)
        if delay_width._has_incomplete_stop(cst):
            return None
    if not surv:
        return (0.0, [_make_stage(0.0, "Const/Param", signal="[gf2-xor-0]")])
    surv_arrs = []
    worst_d, worst_st = -1.0, []
    for s_leaf in surv:
        sd, sst = calculate_tree_delay(s_leaf, ctx, _depth + 1)
        if delay_width._has_loopbreak_or_trunc(sst):
            return None
        sd = max(0.0, sd)
        surv_arrs.append(sd)
        if (sd > worst_d
                or (sd == worst_d and delay_memo._is_const_only(worst_st) and not delay_memo._is_const_only(sst))):
            worst_d, worst_st = sd, sst
    if len(surv) == 1:
        out = list(worst_st)
        out.append(_make_stage(0.0, "GF2-Xor (cancel)", bit_width=width, signal=sig))
        return (max(0.0, worst_d), out)
    gf2_d = huffman_xor_tree_delay(surv_arrs, xor_delay=1.6)
    if gf2_d > raw_d or (not had_cancel and gf2_d >= raw_d):
        return None
    worst_d = max(0.0, worst_d)
    step_d = round(max(0.0, gf2_d - worst_d), 6)
    out = list(worst_st)
    out.append(_make_stage(step_d, f"GF2-Xor {len(surv)}-op", bit_width=width, signal=sig))
    return (worst_d + step_d, out)


def calculate_tree_delay(node, ctx, _depth=0, _ctx_signed=None):
    """Recursively bill an expression-AST `node` and return (delay, stages).

    THE numeric core: dispatches on node['kind'] (identifiers -> signal-map
    lookup with memoization + LoopBreak self-reference cut; binary/unary ops ->
    op_fo4(op, width); ternary -> mux model incl. the C1 en-pin case; concat /
    select / reduction / compound-adder / decoded-vs-priority mux dispatch;
    const folding), walking operands depth-first and keeping the WORST operand
    chain. `ctx` is the per-run RunCtx (signal map, shared memo, per-root
    current_path seed, elab services); `_depth` guards runaway recursion
    (DEPTH_LIMIT -> truncation counted via fo4_state._DEPTH_LIMIT_HITS).
    Returns (comb_delay_LD: float, stages: list of _make_stage dicts, worst
    chain first-to-last).

    W23-LOOPFORM round-4 fix 1(a) (memo-safe stamp -- closes the round-3
    taint-vs-memo BLOCKER): this is now a thin wrapper around
    _calculate_tree_delay_impl (the original body, moved verbatim below,
    unchanged). ctx.memo caches (delay, stages) keyed by signal name for
    the WHOLE run; a LATER terminal that hits the memo for a name whose
    evaluation touched a capped site never re-enters this function for
    that subtree, so adding the site to fo4_state._CAPPED_TAINT alone
    (round-3) is invisible to it. Tagging the FIRST stage of THIS call's
    own return value with `_capped=<site>` when `node` itself carries
    `__capped` means the memoized STAGES list carries the mark forever --
    the in-report scan's stamp check (cli.py) reads stage `_capped`
    regardless of how the stage got into the path (fresh walk or memo
    hit), so no wrapper restructuring of the memo read/write sites is
    needed for this half of the fix (see fix 1(b), the companion restore-
    on-hit half -- folded into MemoEntry.taint and _memo_lookup by W24-B,
    ledger 46.1b, replacing the original round-4/5 _MEMO_TAINT dict).

    W23-LOOPFORM round-5 fix 1 (BLOCKER, frame stack): the wrapper also
    pushes/pops fo4_state._TAINT_STACK, one frame per node visited (a
    strict superset of "identifier evaluation" -- see the docstring on
    _TAINT_STACK in fo4_state.py for why a non-identifier node's frame is
    a harmless pass-through). Push happens unconditionally before calling
    the impl; the try/finally guarantees the matching pop fires even on
    an exception unwind (_SignalTimeout/_GlobalTimeout), and the popped
    frame is merged into the new top-of-stack (the caller's frame) so
    taint recorded arbitrarily deep in a subtree surfaces at every
    enclosing identifier's own memo-taint snapshot.

    W24-B (ledger 46.1b): each frame is now `[taint_set, tested_set]`
    (slot 0 unchanged from round-5; slot 1 is the new TESTED set DepSet.
    __contains__ records into) -- the merge-on-pop below ORs BOTH slots,
    so a dependency-memo write anywhere in this subtree sees everything
    tested underneath it, exactly like taint already did.

    W28-M1 P1 (armed only): _impl returns its DynSel / identifier memo hit
    as this call's result, so every call is a W27 evaluation and _impl runs
    inside its own evaluation frame; knob off this costs the one test.

    W28-M2/M3 (armed only): the call also opens its shadow frame and, for an
    identifier-kind node, its M2 frame; both close on every exit (an
    exception exit closes the M2 frame as aborted). Knob off: two tests."""
    _capped_tag = node.get("__capped") if isinstance(node, synth_ir.AST_NODE_TYPES) else None
    if _depth == 0:
        _cur_dm_ctx = (
            fo4_state._R3_SCOPE[0],
            fo4_state._W1_GENERATION[0],
            fo4_state._FEATAB_FROM[0],
            len(ctx.signal_map),
        )
        if ctx.dag_memo_ctx != _cur_dm_ctx:
            ctx.dag_memo.clear()
            ctx.ssa_env_ids.clear()
            ctx.ssa_bind_memo.clear()
            ctx.gf2_flatten_memo.clear()
            ctx.sg_target_memo.clear()
            ctx.ast_has_sg_memo.clear()
            ctx.bool_opt_memo.clear()
            ctx.dag_memo_ctx = _cur_dm_ctx
        else:
            if ctx.dag_memo:
                ctx.dag_memo.clear()
            if ctx.ssa_env_ids:
                ctx.ssa_env_ids.clear()
        if ctx.canon_memo:
            ctx.canon_memo.clear()
        if ctx.const_int_memo:
            ctx.const_int_memo.clear()
        if ctx.signed_gen != fo4_state._W1_GENERATION[0] or len(ctx.signed_memo) > 65536:
            if ctx.signed_memo:
                ctx.signed_memo.clear()
            if ctx.signed_path_memo:
                ctx.signed_path_memo.clear()
            if ctx.signed_ssa_memo:
                ctx.signed_ssa_memo.clear()
            if ctx.signed_gen != fo4_state._W1_GENERATION[0] and ctx.bool_opt_memo:
                ctx.bool_opt_memo.clear()
        elif len(ctx.signed_ssa_memo) > 256:
            ctx.signed_ssa_memo.clear()
        if ctx.gf2_skip_ids:
            ctx.gf2_skip_ids.clear()
        if ctx.ssa_frame_ids:
            ctx.ssa_frame_ids.clear()
        ctx.signed_gen = fo4_state._W1_GENERATION[0]
    _use_dag_memo = (
        _depth > 0
        and not delay_memo._M2_ON
        and isinstance(node, synth_ir.AST_NODE_TYPES)
        and node is not delay_w31._W30_RR[0]
        and node is not delay_w31._W30_PI[0]
        and node.get("kind", "") not in delay_scc_prep._DAG_MEMO_SKIP_KINDS
        and not (node is fo4_state._W4_RHS_ROOT[0] and node.get("kind") == "ArtificialMux" and node.get("__seq_non_else"))
    )
    if _use_dag_memo:
        _eff_s = (_depth == 0) if _ctx_signed is None else bool(_ctx_signed)
        _ssa_fid = ctx.ssa_frame_ids[-1] if ctx.ssa_frame_ids else 0
        _dkey = (id(node), _eff_s, ctx.in_icg_en, _ssa_fid)
    if delay_memo._M23_ON:
        _m23f = delay_memo._m23_open(node)
    fo4_state._TAINT_STACK.append([set(), set(), False, 0])
    _dt = fo4_state._DYN_TRACKER[0]
    if _dt is not None:
        _dt.push_frame()
    _root_seq_susp = delay_width._suspend_seq_self(ctx) if (_depth == 0 and ctx.scc_step is None) else None
    _root_lhs_fr = delay_scc_prep._swap_w4_lhs_tok(ctx, fo4_state._W4_LHS[0], node) if (_depth == 0 and ctx.scc_step is None) else None
    _prev_svcs = delay_memo._ACTIVE_SERVICES[0]
    _swap_svcs = _prev_svcs is not ctx.services
    if _swap_svcs:
        delay_memo._ACTIVE_SERVICES[0] = ctx.services
    try:
        _dag_hit = False
        if _use_dag_memo:
            _cur_p = ctx.current_path
            _max_d = fo4_state._DELAY_MAX_DEPTH
            _hit_ent = None
            _hit_trunc = False
            _dm_entries = ctx.dag_memo.get(_dkey)
            if _dm_entries:
                for _ent in _dm_entries:
                    if (_ent[0] is node and _ent[3] <= _cur_p
                            and _cur_p.isdisjoint(_ent[4])
                            and _depth + _ent[6] <= _max_d):
                        _hit_ent = _ent
                        break
            if _hit_ent is None:
                _dm_t_entries = ctx.dag_memo.get((id(node), _eff_s, ctx.in_icg_en, _ssa_fid, _depth))
                if _dm_t_entries:
                    for _ent in _dm_t_entries:
                        if (_ent[0] is node and _ent[3] <= _cur_p
                                and _cur_p.isdisjoint(_ent[4])):
                            _hit_ent = _ent
                            _hit_trunc = True
                            break
            if _hit_ent is not None:
                (_dn_obj, _dv, _dst, _de, _dn, _dtaint, _dspan,
                 _ddh, _ddm, _m3sh, _m3shb, _m3fi, _m3rr) = _hit_ent
                _fr_top = fo4_state._TAINT_STACK[-1]
                if _hit_trunc:
                    _fr_top[2] = True
                if _dtaint:
                    fo4_state._CAPPED_TAINT.update(_dtaint)
                    _fr_top[0] |= _dtaint
                if delay_memo._W27_AGREE_ON:
                    delay_memo._w27_hit_merge(_fr_top, _de, _dn)
                else:
                    _fr_top[1] |= _de
                    _fr_top[1] |= _dn
                if _depth + _dspan > _fr_top[3]:
                    _fr_top[3] = _depth + _dspan
                if delay_memo._W30_BOOKL[0] and _depth + _dspan > delay_memo._W30_HW[0]:
                    delay_memo._W30_HW[0] = _depth + _dspan
                if _dt is not None:
                    if _ddh:
                        _dt._hits |= _ddh
                        _dt._stack[-1][0] |= _ddh
                    if _ddm:
                        _dt._misses |= _ddm
                        _dt._stack[-1][1] |= _ddm
                if delay_memo._M3_ON:
                    _m3_top = delay_memo._M3_STACK[-1]
                    _m3_top[0] |= _m3sh
                    _m3_top[5] |= _m3shb
                    if _m3fi:
                        delay_memo._M3_FIRE[0] += 1
                        delay_memo._M3C["fires_carried"] += 1
                    if _m3rr:
                        delay_memo._M3_RRT[0] += 1
                delay, stages = _dv, _dst
                _dag_hit = True
        if not _dag_hit and _depth == 0 and ctx.scc_step is None and not fo4_state._FEATAB_FROM[0]:
            _root_lhs = fo4_state._W4_LHS[0]
            if _root_lhs and node is ctx.signal_map.get(_root_lhs):
                _rs_smap, _, _rs_cbt, _, _ = delay_scc_prep._opt_dense_scc_info(ctx)
                _rs_tag = _rs_smap.get(_root_lhs) if _rs_smap else None
                if _rs_tag is not None:
                    _rs_comp = _rs_cbt[_rs_tag][0]
                    if len(_rs_comp) > len(ctx.current_path) or not all(set.__contains__(ctx.current_path, _u) for _u in _rs_comp):
                        _root_scc = _w4_scc_dispatch(_root_lhs, node, ctx, 0)
                        if _root_scc is not None:
                            delay, stages = _root_scc
                            _dag_hit = True
        if not _dag_hit:
            if delay_memo._W27_AGREE_ON:
                delay, stages = delay_memo._w27_eval_frame(_calculate_tree_delay_impl,
                                                node, ctx, _depth, _ctx_signed)
            else:
                delay, stages = _calculate_tree_delay_impl(node, ctx, _depth, _ctx_signed)
            if _use_dag_memo:
                _fr_cur = fo4_state._TAINT_STACK[-1]
                if len(_fr_cur[1]) <= delay_memo._O1_TESTED_CAP:
                    if _fr_cur[1]:
                        _ft = frozenset(_fr_cur[1])
                        _de = delay_memo._intern_frozenset(_ft.intersection(ctx.current_path))
                        _dn = delay_memo._intern_frozenset(_ft.difference(_de))
                    else:
                        _de = _dn = delay_scc_prep._EMPTY_FS
                    _dtaint = delay_memo._intern_frozenset(frozenset(_fr_cur[0])) if _fr_cur[0] else delay_scc_prep._EMPTY_FS
                    _dspan = max(0, _fr_cur[3] - _depth)
                    _ddh = (frozenset(_dt._stack[-1][0])
                            if (_dt is not None and _dt._stack and _dt._stack[-1][0])
                            else frozenset())
                    _ddm = (frozenset(_dt._stack[-1][1])
                            if (_dt is not None and _dt._stack and _dt._stack[-1][1])
                            else frozenset())
                    if delay_memo._M3_ON:
                        _m3f = delay_memo._m3_final(delay_memo._M3_STACK[-1])
                        _m3sh = frozenset(_m3f[0])
                        _m3shb = frozenset(_m3f[5])
                        _m3fi = (delay_memo._M3_FIRE[0] != _m3f[2])
                        _m3rr = (delay_memo._M3_RRT[0] != _m3f[4])
                    else:
                        _m3sh = _m3shb = frozenset()
                        _m3fi = _m3rr = False
                    _dm_ent = (node, delay, stages, _de, _dn, _dtaint, _dspan,
                               _ddh, _ddm, _m3sh, _m3shb, _m3fi, _m3rr)
                    _store_key = (id(node), _eff_s, ctx.in_icg_en, _ssa_fid, _depth) if _fr_cur[2] else _dkey
                    _dm_lst = ctx.dag_memo.get(_store_key)
                    if _dm_lst is None:
                        ctx.dag_memo[_store_key] = [_dm_ent]
                    else:
                        _dm_lst.append(_dm_ent)
                        if len(_dm_lst) > delay_scc_prep._DAG_MEMO_CAP:
                            del _dm_lst[0]
    except BaseException:
        if delay_memo._M23_ON:
            delay_memo._m23_abort(_m23f)
        raise
    finally:
        if _swap_svcs:
            delay_memo._ACTIVE_SERVICES[0] = _prev_svcs
        if _root_lhs_fr is not None:
            delay_width._restore_w4_lhs_tok(ctx, _root_lhs_fr)
        if _root_seq_susp is not None:
            delay_width._resume_seq_self(ctx, _root_seq_susp)
        if _dt is not None:
            _dt.pop_frame()
        _frame = fo4_state._TAINT_STACK.pop()
        if fo4_state._TAINT_STACK:
            _p = fo4_state._TAINT_STACK[-1]
            if _frame[0]:
                _p[0] |= _frame[0]
            if delay_memo._W27_AGREE_ON:
                delay_memo._w27_merge(_p, _frame[1], True)
            elif _frame[1]:
                # PERF-2b (ledger 50.24, design alpha): when the parent's
                # TESTED is EMPTY it takes the child's set OBJECT instead of
                # a copy (the same contents; LDE_PERF2B_OFF=1 copies).
                # INVARIANT: the popped child frame is dead after this pop,
                # and nothing else holds its TESTED object; nothing holds
                # the parent's old (empty) one either -- every reader
                # indexes the frame at use. Audited readers: DepSet /
                # M3DepSet.__contains__ and the two lookups' HIT unions
                # re-read _stack[-1][1] each time; _w4_walk_signal's
                # isolated frame is only read by its _memo_store (len,
                # frozenset) and its own pop still copies; _memo_store
                # builds fresh frozensets and keeps no TESTED; the shard
                # capture excludes _TAINT_STACK by name. NEVER alias at a
                # memo HIT: E and N are frozensets shared with memo entries.
                # LDE_PERF2B_CHECK=1 asserts the invariant at every alias.
                if _p[1] or delay_memo._PERF2B_OFF:
                    _p[1] |= _frame[1]
                else:
                    if delay_memo._PERF2B_CHECK:
                        delay_memo._perf2b_alias_check(_frame[1])
                    _p[1] = _frame[1]
            if _frame[2]:
                _p[2] = True
            if _frame[3] > _p[3]:
                _p[3] = _frame[3]
    if delay_memo._M23_ON:
        delay_memo._m23_close(_m23f, delay, stages)
    if _capped_tag and stages and not stages[0].get("_capped"):
        stages = [dict(stages[0], _capped=_capped_tag)] + list(stages[1:])
    return (delay, stages)


def _calculate_tree_delay_impl(node, ctx, _depth=0, _ctx_signed=None):
    """Original calculate_tree_delay dispatch body (unchanged), called
    through the calculate_tree_delay() wrapper above (round-4 fix 1a)."""
    _eff_ctx_signed = (_depth == 0) if _ctx_signed is None else bool(_ctx_signed)
    # W24-fresh-context-V1b (depth-span half of the memo-hole fix): stamp
    # the CURRENT frame's max_depth_seen slot with `_depth` UNCONDITIONALLY,
    # before anything else (including the depth-limit check below), so the
    # deepest point reached is recorded even on the call that trips the
    # cap. See the _TAINT_STACK slot-3 docstring in fo4_state.py.
    if fo4_state._TAINT_STACK:
        _top_frame = fo4_state._TAINT_STACK[-1]
        if _depth > _top_frame[3]:
            _top_frame[3] = _depth
    # W22 A1 (log-only instrument): every entry into the walk.
    fo4_state._W22["walk_entries"] += 1
    # RunCtx (step 8): unpack the invariant delay-phase state into the local
    # names the body already uses, so the body is unchanged and only the
    # recursive calls thread `ctx`. current_path is a shared mutable set (add/
    # discard during recursion); the others are shared across roots.
    global_signal_map = ctx.signal_map
    memo = ctx.memo
    current_path = ctx.current_path
    rhs_dependencies = ctx.rhs_deps
    elaborator_inst_map = ctx.inst_map
    _svcs = ctx.services
    # Cooperative timeout check, throttled to one branch per N entries to keep
    # the per-call overhead negligible. Either the per-signal deadline or the
    # global timeout flag triggers a typed exception that the main loop catches.
    fo4_state._ABORT_COUNTER[0] += 1
    if fo4_state._ABORT_COUNTER[0] >= fo4_state._ABORT_CHECK_PERIOD:
        fo4_state._ABORT_COUNTER[0] = 0
        if fo4_state._GLOBAL_TIMED_OUT[0]: raise fo4_state._GlobalTimeout()
        if fo4_state._SIGNAL_DEADLINE[0] > 0.0 and time.time() > fo4_state._SIGNAL_DEADLINE[0]:
            raise fo4_state._SignalTimeout()
        # W22 A3(iii): heartbeat, in the SAME already-throttled window
        # (zero extra time.time() calls in the common non-firing case beyond
        # the one this branch already pays).
        fo4_state._w22_heartbeat_check(_depth)

    if _depth > fo4_state._DELAY_MAX_DEPTH:
        # m6 (throttled warn): everything below this depth is billed 0.0 --
        # an under-count. Warn on the FIRST hit; total count reported at end
        # of run so a truncated number is never log-silent.
        fo4_state._DEPTH_LIMIT_HITS[0] += 1
        if fo4_state._DEPTH_LIMIT_HITS[0] == 1:
            logging.getLogger(__name__).warning(
                "[DEPTH-LIMIT] expression recursion exceeded %d -- deeper "
                "logic TRUNCATED to 0.0 (under-count); total count reported "
                "at end of run", fo4_state._DELAY_MAX_DEPTH)
        # W24-fresh-context-V1 (memo hole, verifier V1): stamp the CURRENT
        # frame's depth_trunc slot so _memo_store refuses to cache whatever
        # identifier/walked-key evaluation encloses this truncated subtree --
        # a memo entry has no per-entry depth to gate a later, SHALLOWER
        # reader on, so a stored truncated value would silently serve a
        # wrong 0.0 to a caller that never should have hit the cap.
        if fo4_state._TAINT_STACK:
            fo4_state._TAINT_STACK[-1][2] = True
        return (0.0, [_make_stage(0.0, "DEPTH_LIMIT",
                                  signal=f"recursion_limit_hit (>{fo4_state._DELAY_MAX_DEPTH})")])
    if not isinstance(node, synth_ir.AST_NODE_TYPES):
        return (0.0, [_make_stage(0.0, "Unknown", signal=str(node))])

    # W23-LOOPFORM round-3 fix (V1, taint propagation -- replaces the
    # refuted substring name-based fallback). ANY node walked while
    # computing the CURRENT terminal's delay that carries `__capped` (the
    # "module:var" cap-hit site id, stamped at every unroll site: V2a's
    # ArtificialMux, the ArtificialPopcount handler below, and the
    # fn-inline unroller's returned expr tree) marks the whole terminal as
    # touched by that capped loop -- regardless of how deep this node sits
    # or what shape wraps it (an identifier lookup, a struct field, a
    # renamed endpoint stage). cli.py's terminal loop clears
    # fo4_state._CAPPED_TAINT before each root and snapshots it right after
    # calculate_tree_delay returns, so the end-of-run in-report scan can
    # attribute a capped loop to a path structurally instead of by text.
    _capped_tag = node.get("__capped")
    if _capped_tag:
        fo4_state._CAPPED_TAINT.add(_capped_tag)
        # W23-LOOPFORM round-5 fix 1 (BLOCKER): unconditional ADD to the
        # CURRENT frame's own set -- never a diff against a snapshot, so
        # this records the touch even when _CAPPED_TAINT already had the
        # site from an earlier, unrelated part of the same terminal.
        if fo4_state._TAINT_STACK:
            fo4_state._TAINT_STACK[-1][0].add(_capped_tag)

    kind = node.get("kind", "")
    text = node.get("text", "")

    # UNIVERSAL const-binop / const-unary collapse. Any expression whose entire
    # subtree resolves to compile-time constants (parameters, genvars, enum values,
    # literals) folds to 0 delay regardless of operator. Syntactic check only -- no
    # recursion through calculate_tree_delay -- so this is a cheap defensive backstop
    # for paths that bypass the per-handler const-fold checks below.
    if isinstance(node.get("left"), synth_ir.AST_NODE_TYPES) and isinstance(node.get("right"), synth_ir.AST_NODE_TYPES):
        if delay_width._node_is_const_subtree(node, elaborator_inst_map):
            return (0.0, [_make_stage(0.0, "Const/Param",
                                      signal=LazySignal(delay_width._sig_operand, node))])
    elif isinstance(node.get("operand"), synth_ir.AST_NODE_TYPES):
        if delay_width._node_is_const_subtree(node, elaborator_inst_map):
            return (0.0, [_make_stage(0.0, "Const/Param",
                                      signal=LazySignal(delay_width._sig_operand, node))])

    # Numeric literals -- compile-time constants; emit a single Const/Param stage so
    # parent ops can detect "all-const" subtrees and collapse delay.
    if kind in ("IntegerLiteralExpression", "IntegerVectorExpression",
                "UnbasedUnsizedLiteralExpression", "RealLiteralExpression",
                "TimeLiteralExpression", "StringLiteralExpression"):
        if node.get("__uninit_decl"):
            return (0.0, [_make_stage(0.0, "Startpoint",
                                      signal=LazySignal(delay_width._sig_operand, node),
                                      stop={"cls": "TRUNCATION", "raw": "<uninit_decl>"})])
        return (0.0, [_make_stage(0.0, "Const/Param",
                                  signal=LazySignal(delay_width._sig_operand, node))])

    if kind == "PortCrossing":
        port_name = node.get("port_name", "unknown_port")
        expr = node.get("expr")
        d, st = calculate_tree_delay(expr, ctx, _depth + 1)
        out = list(st)
        out.append(_make_stage(0.0, "Wire", signal=f"-> .{port_name}"))
        return (d, out)

    if kind == "ArtificialSeqGraph":
        _bindings = node.get("bindings") or ()
        _can_opt_ssa = (
            not delay_memo._M2_ON
            and not delay_memo._M3_ON
            and not delay_memo._W27_AGREE_ON
            and fo4_state._O1_MEMO_ON[0]
            and fo4_state._DYN_TRACKER[0] is None
            and not delay_memo._PERF2B_CHECK
        )
        if _can_opt_ssa and _bindings and _depth < fo4_state._DELAY_MAX_DEPTH - 64:
            _pw_targets = delay_scc_prep._collect_seq_graph_targets(
                _bindings, global_signal_map,
                sg_memo=ctx.sg_target_memo, has_sg_memo=ctx.ast_has_sg_memo,
            )
            if _pw_targets:
                _cur_p = ctx.current_path
                _max_d = fo4_state._DELAY_MAX_DEPTH
                for _t in _pw_targets:
                    if set.__contains__(_cur_p, _t):
                        continue
                    _t_ents = ctx.memo.get(_t)
                    _t_hit = False
                    if _t_ents:
                        for _te in _t_ents:
                            if (_te[2] <= _cur_p and _cur_p.isdisjoint(_te[3])
                                    and _depth + 64 + _te[5] <= _max_d):
                                _t_hit = True
                                break
                    if _t_hit:
                        continue
                    _saved_deps = set(ctx.rhs_deps)
                    _saved_ct = set(fo4_state._CAPPED_TAINT)
                    fo4_state._TAINT_STACK.append([set(), set(), False, 0])
                    try:
                        calculate_tree_delay(
                            {"kind": "IdentifierName", "identifier": {"text": _t}},
                            ctx,
                            _depth + 1,
                        )
                    finally:
                        fo4_state._TAINT_STACK.pop()
                        fo4_state._CAPPED_TAINT.clear()
                        fo4_state._CAPPED_TAINT.update(_saved_ct)
                        ctx.rhs_deps.clear()
                        ctx.rhs_deps.update(_saved_deps)
        _val_env = {}
        _wid_env = {}
        _expr_env = {}
        _is_top_ssa = not fo4_state._SSA_VAL_STACK
        _use_sb_memo = _can_opt_ssa and _is_top_ssa
        _prev_sig = ()
        _prev_refs = []
        _r3_sc = fo4_state._R3_SCOPE[0]
        _w1_gen = fo4_state._W1_GENERATION[0]
        _ab_f = fo4_state._FEATAB_FROM[0]
        if delay_memo._M3_ON:
            _m3ix = []
        ctx.ssa_frame_seq += 1
        ctx.ssa_frame_ids.append(ctx.ssa_frame_seq)
        _parent_wsig = fo4_state._SSA_WIDTH_SIG[-1] if fo4_state._SSA_WIDTH_SIG else 0
        _fnarg_w = []
        fo4_state._SSA_VAL_STACK.append(_val_env)
        fo4_state._SSA_WIDTH_STACK.append(_wid_env)
        fo4_state._SSA_WIDTH_SIG.append(_parent_wsig)
        fo4_state._SSA_EXPR_STACK.append(_expr_env)
        try:
            _any_btrunc = False
            for _bnd in _bindings:
                if not isinstance(_bnd, synth_ir.AST_NODE_TYPES):
                    continue
                _sid = (_bnd.get("slot_tag") or {}).get("text", "")
                _bexpr = _bnd.get("expr")
                if not _sid or not isinstance(_bexpr, synth_ir.AST_NODE_TYPES):
                    continue
                _expr_env[_sid] = _bexpr
                _sb_hit = False
                _sb_key = None
                _bw = 0
                _bnd_dw = delay_width._decl_node_width(_bnd)
                if _use_sb_memo and len(_prev_sig) <= 64:
                    _sb_key = (id(_bexpr), _prev_sig, _bnd_dw, ctx.in_icg_en, _r3_sc, _w1_gen, _ab_f)
                    _sb_ents = ctx.ssa_bind_memo.get(_sb_key)
                    if _sb_ents:
                        _cur_p = ctx.current_path
                        _max_d = fo4_state._DELAY_MAX_DEPTH
                        for _se in _sb_ents:
                            if (_se[0] is _bexpr and _se[5] <= _cur_p
                                    and _cur_p.isdisjoint(_se[6])
                                    and _depth + 1 + _se[7] <= _max_d):
                                _bd, _bst, _btaint, _btested, _btrunc = _se[1], _se[2], _se[3], _se[4], False
                                _bw = _se[8]
                                if _btaint:
                                    fo4_state._CAPPED_TAINT.update(_btaint)
                                if fo4_state._TAINT_STACK:
                                    _pt = fo4_state._TAINT_STACK[-1]
                                    if _btaint:
                                        _pt[0] |= _btaint
                                    if _btested:
                                        _pt[1] |= _btested
                                    if _depth + 1 + _se[7] > _pt[3]:
                                        _pt[3] = _depth + 1 + _se[7]
                                if delay_memo._W30_BOOKL[0] and _depth + 1 + _se[7] > delay_memo._W30_HW[0]:
                                    delay_memo._W30_HW[0] = _depth + 1 + _se[7]
                                _val_env[_sid] = (_bd, _bst, _btaint, _btested, _btrunc)
                                _sb_hit = True
                                break
                if not _sb_hit:
                    fo4_state._TAINT_STACK.append([set(), set(), False, 0])
                    try:
                        _bd, _bst = calculate_tree_delay(_bexpr, ctx, _depth + 1)
                        if delay_memo._M3_ON:
                            _m3ix.append(delay_memo._m3_kid())
                    finally:
                        _bf = fo4_state._TAINT_STACK.pop()
                        if fo4_state._TAINT_STACK:
                            _pt = fo4_state._TAINT_STACK[-1]
                            _pt[0] |= _bf[0]
                            _pt[1] |= _bf[1]
                            if _bf[2]:
                                _pt[2] = True
                            if _bf[3] > _pt[3]:
                                _pt[3] = _bf[3]
                    _btaint = frozenset(_bf[0])
                    _btested = frozenset(_bf[1])
                    _btrunc = bool(_bf[2])
                    if _btrunc:
                        _any_btrunc = True
                    _val_env[_sid] = (_bd, _bst, _btaint, _btested, _btrunc)
                    _bw = max(_bnd_dw, delay_width._node_width(
                        _bexpr, global_signal_map, elaborator_inst_map
                    ))
                    if (_sb_key is not None and not _btrunc
                            and len(_btested) <= delay_memo._O1_TESTED_CAP
                            and len(ctx.ssa_bind_memo) < 4096):
                        _be = delay_memo._intern_frozenset(_btested.intersection(ctx.current_path))
                        _bn = delay_memo._intern_frozenset(_btested.difference(_be))
                        _bspan = max(0, _bf[3] - (_depth + 1))
                        _sb_ent = (_bexpr, _bd, _bst, delay_memo._intern_frozenset(_btaint),
                                   delay_memo._intern_frozenset(_btested), _be, _bn, _bspan, _bw)
                        _sb_lst = ctx.ssa_bind_memo.get(_sb_key)
                        if _sb_lst is None:
                            ctx.ssa_bind_memo[_sb_key] = [_sb_ent]
                        else:
                            _sb_lst.append(_sb_ent)
                            if len(_sb_lst) > delay_scc_prep._DAG_MEMO_CAP:
                                del _sb_lst[0]
                if _use_sb_memo:
                    _prev_sig = _prev_sig + ((id(_bexpr), _sid, _bw),)
                    _prev_refs.append(_bexpr)
                _wid_env[_sid] = _bw
                if _sid.startswith("__fnarg_"):
                    _fnarg_w.append((_sid, _bw))
                    delay_width._ssa_width_sig_update(_parent_wsig, tuple(_fnarg_w))
            if (_use_sb_memo and not _any_btrunc and len(_prev_sig) <= 64
                    and not delay_memo._W30_IN[0] and delay_w31._W30_PI[0] is None):
                _se_ent = ctx.ssa_env_ids.get(_prev_sig)
                if (_se_ent is not None
                        and all(a is b for a, b in zip(_se_ent[0], _prev_refs))):
                    ctx.ssa_frame_ids[-1] = _se_ent[1]
                elif len(ctx.ssa_env_ids) < 4096:
                    ctx.ssa_env_ids[_prev_sig] = (tuple(_prev_refs), ctx.ssa_frame_ids[-1])
            _rd, _rst = calculate_tree_delay(
                node.get("result"), ctx, _depth + 1, _ctx_signed=_eff_ctx_signed
            )
            if delay_memo._M3_ON:
                _rk = delay_memo._m3_kid()
                _m3ix.append(_rk)
                delay_memo._m3_keep(_rk)
                delay_memo._m3_keepB_from(_m3ix, _rk, union=True)
            return (_rd, _rst)
        finally:
            fo4_state._SSA_EXPR_STACK.pop()
            fo4_state._SSA_WIDTH_SIG.pop()
            fo4_state._SSA_WIDTH_STACK.pop()
            fo4_state._SSA_VAL_STACK.pop()
            ctx.ssa_frame_ids.pop()

    if kind == "ArtificialSsaSlot":
        _sid = (node.get("slot_tag") or {}).get("text", "")
        _slot_ent = None
        for _env in reversed(fo4_state._SSA_VAL_STACK):
            if _sid in _env:
                _slot_ent = _env[_sid]
                break
        if _slot_ent is not None:
            _sd, _sst, _staint, _stested, _strunc = _slot_ent
            if _staint:
                fo4_state._CAPPED_TAINT.update(_staint)
            if fo4_state._TAINT_STACK:
                _fr = fo4_state._TAINT_STACK[-1]
                if _staint:
                    _fr[0] |= _staint
                if _stested:
                    _fr[1] |= _stested
                if _strunc:
                    _fr[2] = True
            return (_sd, _sst)
        return (0.0, [_make_stage(0.0, "Const/Param", signal="[ssa-missing]")])

    if kind == "InlinedStructReturn":
        # Whole-struct read of a struct field-return inline result (B): the
        # struct's critical timing is its deepest field. Field reads resolve
        # directly via the per-field keys registered at assignment time; this
        # branch handles a read of the whole struct value.
        fields = node.get("fields", {})
        best_d, best_st = -1.0, None
        if delay_memo._M3_ON: _m3w = None; _m3ix = []
        _base_expr = node.get("base_expr")
        if isinstance(_base_expr, synth_ir.AST_NODE_TYPES):
            d, st = calculate_tree_delay(_base_expr, ctx, _depth + 1, _ctx_signed=_eff_ctx_signed)
            if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
            if (best_st is None or d > best_d
                    or (d == best_d and delay_memo._is_const_only(best_st) and not delay_memo._is_const_only(st))):
                best_d, best_st = d, st
                if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()
        for _fnode in fields.values():
            d, st = calculate_tree_delay(_fnode, ctx, _depth + 1, _ctx_signed=_eff_ctx_signed)
            if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
            if (best_st is None or d > best_d
                    or (d == best_d and delay_memo._is_const_only(best_st) and not delay_memo._is_const_only(st))):
                best_d, best_st = d, st
                if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()
        if best_st is None:
            best_d, best_st = 0.0, [_make_stage(0.0, "Startpoint", signal=node.get("base", "struct"),
                                                stop={"cls": "TRUNCATION",
                                                      "raw": node.get("base", "struct")})]
        if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
        return (best_d, best_st)

    if kind == "ArtificialCoverMax":
        arms = node.get("arms") or ()
        if not arms:
            return (0.0, [_make_stage(0.0, "Const/Param", signal="0")])
        best_d, best_st = -1.0, None
        if delay_memo._M3_ON: _m3w = None; _m3ix = []
        for _arm in arms:
            if not isinstance(_arm, synth_ir.AST_NODE_TYPES):
                continue
            d, st = calculate_tree_delay(_arm, ctx, _depth + 1, _ctx_signed=_eff_ctx_signed)
            if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
            if (best_st is None or d > best_d
                    or (d == best_d and delay_memo._is_const_only(best_st) and not delay_memo._is_const_only(st))):
                best_d, best_st = d, st
                if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()
        if (best_st is None or delay_memo._is_const_only(best_st)) and node.get("loop_conds"):
            for _lc in node["loop_conds"]:
                if not isinstance(_lc, synth_ir.AST_NODE_TYPES):
                    continue
                d, st = calculate_tree_delay(_lc, ctx, _depth + 1, _ctx_signed=_eff_ctx_signed)
                if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
                if (best_st is None or d > best_d
                        or (d == best_d and delay_memo._is_const_only(best_st) and not delay_memo._is_const_only(st))):
                    best_d, best_st = d, st
                    if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()
        if best_st is None:
            return (0.0, [_make_stage(0.0, "Const/Param", signal="0")])
        if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
        return (best_d, best_st)

    if kind == "ArtificialDynWriteSel":
        inner = node.get("expr")
        if delay_memo._M3_ON: _m3w = None; _m3s = None; _m3ix = []
        if isinstance(inner, synth_ir.AST_NODE_TYPES):
            data_d, data_st = calculate_tree_delay(inner, ctx, _depth + 1, _ctx_signed=_eff_ctx_signed)
            if delay_memo._M3_ON:
                _m3w = delay_memo._m3_kid()
                _m3ix.append(_m3w)
        else:
            data_d, data_st = 0.0, [_make_stage(0.0, "Const/Param", signal="0")]
        target_base = node.get("target_base", "") or ""
        sel_exprs = node.get("selectors") or ()
        dynamic_sels = [s for s in sel_exprs if delay_scc_prep._is_runtime_selector_expr(s, elaborator_inst_map)]
        if not dynamic_sels:
            if delay_memo._M3_ON:
                delay_memo._m3_keep(_m3w)
                delay_memo._m3_keepB_from(_m3ix, _m3w)
            return (data_d, data_st)
        _mw_hint = node.get("__mux_width")
        if isinstance(_mw_hint, int) and _mw_hint > 1:
            mux_w = _mw_hint
        else:
            tw = _svcs.get_bit_width_from_elaborator(elaborator_inst_map, target_base) if target_base else 0
            if tw < 1 and target_base and '[' in target_base:
                tw = _svcs.get_bit_width_from_elaborator(elaborator_inst_map, target_base.split('[', 1)[0] + "[0]")
            if tw < 1 and isinstance(inner, synth_ir.AST_NODE_TYPES):
                tw = delay_width._node_width(inner, global_signal_map, elaborator_inst_map)
            mux_w = tw if tw > 1 else 2
        _dyn_elem_dec = bool(node.get("__dyn_elem_decode"))
        sel_max_d, sel_max_st = 0.0, []
        for s in dynamic_sels:
            sd, sst = calculate_tree_delay(s, ctx, _depth + 1)
            if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
            if _dyn_elem_dec:
                _sw = max(1, delay_width._node_width(s, global_signal_map, elaborator_inst_map))
                _dec_d = delay_memo.op_fo4("==", _sw)
                sd = sd + _dec_d
                sst = list(sst) + [_make_stage(_dec_d, f"DynWriteDec ({_sw}b)",
                                               signal=delay_width._operand_snippet(s), bit_width=_sw)]
            if sd > sel_max_d:
                sel_max_d, sel_max_st = sd, sst
                if delay_memo._M3_ON: _m3s = delay_memo._m3_kid()
        mux_levels = max(1, _log2_ceil(mux_w))
        mux_delay = mux_levels * fo4_state.MUX_DELAY
        if sel_max_d > data_d and sel_max_st:
            chosen = list(sel_max_st)
            if delay_memo._M3_ON:
                delay_memo._m3_keep(_m3s)
                delay_memo._m3_keepB_from(_m3ix, _m3s)
        else:
            chosen = list(data_st)
            if delay_memo._M3_ON:
                delay_memo._m3_keep(_m3w)
                delay_memo._m3_keepB_from(_m3ix, _m3w)
        chosen.append(_make_stage(mux_delay, f"DynWriteSel {mux_w}:1", signal=target_base or None, bit_width=mux_w))
        return (max(data_d, sel_max_d) + mux_delay, chosen)

    if kind in ("ArtificialExprSelect", "ArtificialExprMember"):
        inner = node.get("expr")
        if (kind == "ArtificialExprSelect"
                and isinstance(inner, synth_ir.AST_NODE_TYPES)
                and inner.get("kind") == "ArtificialSsaSlot"
                and node.get("selectors")):
            _slot_id = (inner.get("slot_tag") or {}).get("text", "")
            _bound_e = delay_scc_prep._lookup_ssa_expr(_slot_id)
            if isinstance(_bound_e, synth_ir.AST_NODE_TYPES) and _bound_e.get("kind") in (
                "IdentifierName", "ScopedName", "MemberAccessExpression"
            ):
                _b_nm = get_node_name(_bound_e)
                if _b_nm and (_b_nm not in global_signal_map or delay_scc_prep._is_const_init_entry(global_signal_map[_b_nm])):
                    _sel_cand = {
                        "kind": "IdentifierSelectName",
                        "identifier": {"kind": "Identifier", "text": _b_nm},
                        "selectors": node.get("selectors"),
                    }
                    _sel_nm = get_node_name(_sel_cand)
                    _sel_norm = _normalize_brackets(_sel_nm) if _sel_nm else ""
                    if _sel_nm and (_sel_nm in global_signal_map or _sel_norm in global_signal_map):
                        return calculate_tree_delay(_sel_cand, ctx, _depth + 1, _ctx_signed=_eff_ctx_signed)
        _eval_inner = inner
        if (kind == "ArtificialExprMember"
                and isinstance(inner, synth_ir.AST_NODE_TYPES)
                and inner.get("kind") in ("IdentifierName", "IdentifierSelectName", "ScopedName", "MemberAccessExpression")):
            _m_tag_chk = (node.get("member_tag") or {}).get("text", "")
            _inner_nm = get_node_name(inner) if _m_tag_chk else ""
            _cand_mem = f"{_inner_nm}.{_m_tag_chk}" if _inner_nm else ""
            if _cand_mem:
                _cand_norm = _normalize_brackets(_cand_mem)
                _is_real_mem = (
                    _cand_mem in global_signal_map
                    or _cand_norm in global_signal_map
                    or (_cand_mem + "_dpin") in global_signal_map
                    or (_cand_norm + "_dpin") in global_signal_map
                    or _cand_mem in fo4_state._STRUCT_MEMBER_CHILDREN
                    or _cand_norm in fo4_state._STRUCT_MEMBER_CHILDREN
                    or delay_width._member_width_from_expr(inner, _m_tag_chk, elaborator_inst_map, bare_fallback=False) > 0
                )
                if _is_real_mem:
                    _sels_m = node.get("selectors")
                    _inner_head = inner
                    for _ in range(8):
                        if isinstance(_inner_head, synth_ir.AST_NODE_TYPES) and _inner_head.get("kind") == "ScopedName":
                            _inner_head = _inner_head.get("left")
                        else:
                            break
                    _head_has_dyn = False
                    if isinstance(_inner_head, synth_ir.AST_NODE_TYPES) and _inner_head.get("kind") in ("IdentifierSelectName", "ElementSelectExpression"):
                        _h_sels = []
                        if _inner_head.get("kind") == "IdentifierSelectName":
                            for _hs in (_inner_head.get("selectors") or ()):
                                _h_sels.extend(delay_width._collect_dyn_sels_from_sel(_hs))
                        else:
                            _eh = _inner_head
                            for _ in range(8):
                                if isinstance(_eh, synth_ir.AST_NODE_TYPES) and _eh.get("kind") == "ElementSelectExpression":
                                    _h_sels.extend(delay_width._collect_dyn_sels_from_sel(_eh.get("selector")))
                                    _eh = _eh.get("left") or _eh.get("value") or _eh.get("expr")
                                else:
                                    break
                        _head_has_dyn = any(
                            delay_scc_prep._is_runtime_selector_expr(_se, elaborator_inst_map)
                            for _se in _h_sels
                        )
                    if _head_has_dyn:
                        _m_node = inner
                        for _seg in _m_tag_chk.split("."):
                            if _seg:
                                _m_node = {
                                    "kind": "ScopedName",
                                    "left": _m_node,
                                    "separator": {"kind": "Dot", "text": "."},
                                    "right": {
                                        "kind": "IdentifierName",
                                        "identifier": {"kind": "Identifier", "text": _seg},
                                    },
                                }
                        if not _sels_m:
                            return calculate_tree_delay(_m_node, ctx, _depth + 1, _ctx_signed=_eff_ctx_signed)
                        _eval_inner = _m_node
                    else:
                        if _sels_m:
                            _m_node = {
                                "kind": "IdentifierSelectName",
                                "identifier": {"kind": "Identifier", "text": _cand_mem},
                                "selectors": _sels_m,
                            }
                        else:
                            _m_node = {
                                "kind": "IdentifierName",
                                "identifier": {"kind": "Identifier", "text": _cand_mem},
                            }
                        return calculate_tree_delay(_m_node, ctx, _depth + 1, _ctx_signed=_eff_ctx_signed)
        if delay_memo._M3_ON: _m3w = None; _m3s = None; _m3ix = []
        if isinstance(_eval_inner, synth_ir.AST_NODE_TYPES):
            base_d, base_st = calculate_tree_delay(_eval_inner, ctx, _depth + 1, _ctx_signed=_eff_ctx_signed)
            if delay_memo._M3_ON:
                _m3w = delay_memo._m3_kid()
                _m3ix.append(_m3w)
        else:
            base_d, base_st = 0.0, [_make_stage(0.0, "Const/Param", signal="0")]
        sel_exprs = []
        for s in (node.get("selectors") or ()):
            sel_exprs.extend(delay_width._collect_dyn_sels_from_sel(s))
        dynamic_sels = [s for s in sel_exprs if delay_scc_prep._is_runtime_selector_expr(s, elaborator_inst_map)]
        if not dynamic_sels:
            if delay_memo._M3_ON:
                delay_memo._m3_keep(_m3w)
                delay_memo._m3_keepB_from(_m3ix, _m3w)
            return (base_d, base_st)
        _mw_hint = node.get("__mux_width")
        if kind == "ArtificialExprMember" and not (isinstance(_mw_hint, int) and _mw_hint > 1):
            _m_tag = (node.get("member_tag") or {}).get("text", "")
            _mw = (
                (delay_width._member_width_from_expr(inner, _m_tag, elaborator_inst_map, bare_fallback=False) if _m_tag else 0)
                or delay_width._decl_field_width(node, _m_tag)
                or (delay_width._member_width_from_expr(inner, _m_tag, elaborator_inst_map, bare_fallback=True) if _m_tag else 0)
            )
            if _mw > 1:
                base_width = _mw
            else:
                _bw = delay_width._node_width(inner, global_signal_map, elaborator_inst_map) if isinstance(inner, synth_ir.AST_NODE_TYPES) else 2
                base_width = _bw if _bw > 1 else 2
        elif isinstance(_mw_hint, int) and _mw_hint > 1:
            base_width = _mw_hint
            if kind == "ArtificialExprSelect":
                _arr_dims = node.get("__array_dims") or 0
                _all_sels = node.get("selectors") or ()
                if _arr_dims > 0 and len(_all_sels) > _arr_dims:
                    _tail_dyn = any(
                        delay_scc_prep._is_runtime_selector_expr(_se, elaborator_inst_map)
                        for _ts in _all_sels[_arr_dims:]
                        for _se in delay_width._collect_dyn_sels_from_sel(_ts)
                    )
                    if _tail_dyn:
                        _ew = delay_width._node_width(inner, global_signal_map, elaborator_inst_map) if isinstance(inner, synth_ir.AST_NODE_TYPES) else 2
                        base_width = _mw_hint * (_ew if _ew > 1 else 2)
        else:
            _bw = delay_width._node_width(inner, global_signal_map, elaborator_inst_map) if isinstance(inner, synth_ir.AST_NODE_TYPES) else 2
            base_width = _bw if _bw > 1 else 2
        sel_max_d, sel_max_st = 0.0, []
        for s in dynamic_sels:
            d, st = calculate_tree_delay(s, ctx, _depth + 1)
            if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
            if d > sel_max_d:
                sel_max_d, sel_max_st = d, st
                if delay_memo._M3_ON: _m3s = delay_memo._m3_kid()
        mux_levels = max(1, _log2_ceil(base_width))
        mux_delay = mux_levels * fo4_state.MUX_DELAY
        if sel_max_d > base_d and sel_max_st:
            chosen = list(sel_max_st)
            if delay_memo._M3_ON:
                delay_memo._m3_keep(_m3s)
                delay_memo._m3_keepB_from(_m3ix, _m3s)
        else:
            chosen = list(base_st)
            if delay_memo._M3_ON:
                delay_memo._m3_keep(_m3w)
                delay_memo._m3_keepB_from(_m3ix, _m3w)
        _sig_lbl = extract_single_name(inner) if isinstance(inner, synth_ir.AST_NODE_TYPES) else ""
        chosen.append(_make_stage(mux_delay, f"DynSel {base_width}:1", signal=_sig_lbl, bit_width=base_width))
        return (max(base_d, sel_max_d) + mux_delay, chosen)

    # Concatenation `{a, b, c, ...}` and `MultipleConcatenation` `{N{x}}`.
    # Walk only the operand list and pick the worst chain. Without this,
    # the generic-children walker further down iterates the node's keys
    # in `openBrace, expressions, closeBrace` order -- it hits openBrace
    # first, emits a Passthrough fallback with text='{', sets worst_d=0,
    # and the real operand Startpoints (also delay=0) can't displace
    # worst_st via `d > worst_d`. Result: the path stage shows
    # `Passthrough  {` with no real signal. Real-world hit: Path #24
    # stage 0 had signal == '{' on a hazard-detect concat.
    if kind in ("ConcatenationExpression", "MultipleConcatenation", "MultipleConcatenationExpression"):
        # `expressions` holds the operand list (interleaved with Comma
        # tokens, exactly like ArgumentList). MultipleConcatenation also
        # has `concatenation.expressions` plus a `replicate` count expr.
        operand_lists = []
        if "expressions" in node:
            operand_lists.append(node.get("expressions") or [])
        inner = node.get("concatenation")
        if isinstance(inner, synth_ir.AST_NODE_TYPES) and "expressions" in inner:
            operand_lists.append(inner.get("expressions") or [])
        operands = []
        for lst in operand_lists:
            for it in lst:
                if isinstance(it, synth_ir.AST_NODE_TYPES) and it.get("kind") not in ("Comma", "Token"):
                    operands.append(it)
        # W6a-C1 CONST re-anchor (ruled): on an EQUAL-delay tie, a chain that
        # starts at a non-const stop point displaces a const-literal start --
        # `{1'b0, ff_q[...]}` anchors the path at the flop read, not at 1'b0
        # (e.g. concat with constant padding). Delay is unchanged; only the origin
        # (and therefore launch billing + [S] display) moves. The winning
        # chain's head is COPIED before flagging so memoized sibling readers
        # are never mutated.
        def _starts_const(st):
            return bool(st) and st[0].get("operator") == "Const/Param"
        worst_d, worst_st = -1.0, []
        if delay_memo._M3_ON: _m3w = None; _m3ix = []
        for o in operands:
            d, st = calculate_tree_delay(o, ctx, _depth + 1)
            if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
            if d > worst_d or (d == worst_d and st
                               and _starts_const(worst_st)
                               and not _starts_const(st)):
                if d == worst_d and _starts_const(worst_st):
                    fo4_state._DIAG_CONST_REANCH[0] += 1
                    _h = dict(st[0])
                    _h["_stop"] = dict(_h.get("_stop") or {"cls": "TRUNCATION"})
                    _h["_stop"]["reanchored"] = True
                    st = [_h] + list(st[1:])
                worst_d, worst_st = d, st
                if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()
        # Render the concat itself as one logical Wire stage so the
        # path stays readable.
        snip = LazySignal(delay_width._sig_operand, node)
        if not worst_st:
            worst_st = [_make_stage(0.0, "Const/Param", signal=snip)]
        out = list(worst_st)
        out.append(_make_stage(0.0, "Wire", signal=snip))
        if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
        return (max(0.0, worst_d), out)

    # Parens / casts / conditional-pattern wrappers: recurse into the inner expression.
    if kind == "ParenthesizedExpression":
        inner = node.get("expression") or node.get("expr") or {}
        if isinstance(inner, synth_ir.AST_NODE_TYPES):
            # W30-PREFIX: mark the inner node of a parenthesised RHS root
            # (layer by layer) for the binary-op hook's identity pre-check.
            if node is delay_w31._W30_RR[0] or node is delay_w31._W30_PI[0]:
                delay_w31._W30_PI[0] = inner
            return calculate_tree_delay(inner, ctx, _depth + 1, _ctx_signed=_eff_ctx_signed)
        return (0.0, [_make_stage(0.0, "Empty", signal="()")])
    if kind == "CastExpression":
        inner = node.get("expression") or node.get("expr") or node.get("right") or {}
        if isinstance(inner, synth_ir.AST_NODE_TYPES): return calculate_tree_delay(inner, ctx, _depth + 1)
        return (0.0, [_make_stage(0.0, "Empty", signal="cast")])
    if kind == "SignedCastExpression":
        inner = node.get("inner") or node.get("expression") or node.get("expr") or {}
        if isinstance(inner, synth_ir.AST_NODE_TYPES): return calculate_tree_delay(inner, ctx, _depth + 1)
        return (0.0, [_make_stage(0.0, "Empty", signal="signed_cast")])
    if kind == "InvocationExpression":
        _sys_fn = _extract_sys_name(node.get("left"))
        if _sys_fn in ("$clog2", "$bits", "$countones", "$onehot", "$onehot0"):
            _cv = delay_width._eval_const_int_scoped(node)
            if _cv is not None:
                return (0.0, [_make_stage(0.0, "Const", signal=f"{_sys_fn}({_cv})")])
            if _sys_fn == "$bits":
                # $bits(expr) is always a compile-time constant query; never walk runtime arg delay.
                return (0.0, [_make_stage(0.0, "Const", signal="$bits(...)")])
            _sargs = _extract_invocation_args(node)
            if len(_sargs) == 1:
                _arg = _sargs[0]
                _ad, _ast = calculate_tree_delay(_arg, ctx, _depth + 1)
                _aw = max(1, delay_width._node_width(_arg, global_signal_map, elaborator_inst_map))
                if _sys_fn == "$countones":
                    _sd = max(1, _log2_ceil(_aw)) * 2.0
                    _sl = "Popcount"
                elif _sys_fn in ("$onehot", "$onehot0"):
                    _sd = max(1, _log2_ceil(_aw)) * 2.0
                    _sl = "OneHotCheck"
                else:
                    _sd = _log2_ceil(max(_aw, 2)) * fo4_state.MUX_DELAY
                    _sl = "Clog2"
                _out = list(_ast)
                _out.append(_make_stage(_sd, _sl, bit_width=_aw, signal=f"{_sys_fn}(...)"))
                return (_ad + _sd, _out)
    if kind == "PowerExpression":
        _pcv = delay_width._eval_const_int_scoped(node)
        if _pcv is not None:
            return (0.0, [_make_stage(0.0, "Const", signal=f"pow({_pcv})")])
        _pl = node.get("left") or {}
        _pr = node.get("right") or {}
        _pw = max(1, delay_width._node_width(node, global_signal_map, elaborator_inst_map))
        if delay_width._eval_const_int_scoped(_pl) == 2:
            _rd, _rst = calculate_tree_delay(_pr, ctx, _depth + 1)
            return delay_scc_prep._bill_power_op(_pl, 0.0, [], _rd, _rst, _pw, "2**(...)")
        _ld, _lst = calculate_tree_delay(_pl, ctx, _depth + 1)
        _rd, _rst = calculate_tree_delay(_pr, ctx, _depth + 1)
        return delay_scc_prep._bill_power_op(_pl, _ld, _lst, _rd, _rst, _pw, "(**)")
    if kind == "ConditionalPredicate":
        worst_d, worst_st = -1.0, [_make_stage(0.0, "Empty", signal="[empty pred]")]
        if delay_memo._M3_ON: _m3w = None; _m3ix = []
        for c in node.get("conditions", []) or []:
            if isinstance(c, synth_ir.AST_NODE_TYPES):
                expr = c.get("expr", c)
                d, st = calculate_tree_delay(expr, ctx, _depth + 1)
                if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
                if d > worst_d:
                    worst_d, worst_st = d, st
                    if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()
        if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
        return (max(0.0, worst_d), worst_st)

    # Dynamic bit/part select: data[addr] where addr is a runtime signal -> N:1 MUX.
    # We must distinguish a runtime selector (Port/Variable) from a genvar / parameter
    # (resolved at elaboration time) -- otherwise generate-for loops over arrays would
    # be mis-charged a MUX per iteration. Use the elaborator to query symbol kind.
    _plain_lit_sel = False
    _plain_lit_name = ""
    if kind in ("IdentifierSelectName", "ElementSelectExpression", "ScopedName"):
        # Unwrap nested selectors uniformly via shared module-level helpers so
        # IdentifierSelectName / ScopedName / ArtificialExprSelect never drift.
        sel_exprs = []
        if kind == "IdentifierSelectName":
            _sels = node.get("selectors")
            if (isinstance(_sels, list) and len(_sels) == 1
                    and isinstance(_sels[0], dict) and _sels[0].get("kind") == "ElementSelect"):
                _s0 = _sels[0].get("selector")
                if isinstance(_s0, dict) and _s0.get("kind") == "BitSelect":
                    _e0 = _s0.get("expr")
                    if (isinstance(_e0, dict) and _e0.get("kind") == "IntegerLiteralExpression"
                            and not _e0.get("__uninit_decl")):
                        _l0 = _e0.get("literal")
                        _lt0 = _l0.get("text", "").strip() if isinstance(_l0, dict) and isinstance(_l0.get("text"), str) else ""
                        if _lt0 and _lt0.isascii() and _lt0.isdigit():
                            if not (isinstance(_e0.get("__orig_src"), str) and _e0["__orig_src"]):
                                _id_d = node.get("identifier")
                                if isinstance(_id_d, dict) and isinstance(_id_d.get("text"), str):
                                    _id_t = _id_d["text"].strip()
                                    if _id_t and "[" not in _id_t:
                                        _plain_lit_sel = True
                                        _plain_lit_name = f"{_id_t}[{_lt0}]"
                        else:
                            for s in _sels:
                                sel_exprs.extend(delay_width._collect_dyn_sels_from_sel(s))
                    else:
                        for s in _sels:
                            sel_exprs.extend(delay_width._collect_dyn_sels_from_sel(s))
                else:
                    for s in _sels:
                        sel_exprs.extend(delay_width._collect_dyn_sels_from_sel(s))
            else:
                for s in (_sels or ()):
                    sel_exprs.extend(delay_width._collect_dyn_sels_from_sel(s))
        elif kind == "ScopedName":
            # ETA C2 (adjudicated 2026-07-05): member-access-wrapped element
            # select. `q_arr[i2].a.f` parses as ScopedName(ScopedName(
            # IdentifierSelectName(q_arr, [i2]), a), f) -- the element select
            # sits on the HEAD segment of the dotted chain, so the plain
            # ElementSelectExpression path above never sees it. Descend to
            # the head; only a head-side select is the struct-array read
            # idiom (instance selects are compile-time constant by LRM).
            # Mid-chain selects (s.arr[i].f) stay on the name-lookup path.
            # Billing below is the UNCHANGED DynSel formula (no
            # position-count change).
            head = node
            for _ in range(8):
                if not (isinstance(head, synth_ir.AST_NODE_TYPES) and head.get("kind") == "ScopedName"):
                    break
                head = head.get("left", {})
            if isinstance(head, synth_ir.AST_NODE_TYPES) and head.get("kind") == "IdentifierSelectName":
                for s in head.get("selectors", []) or []:
                    sel_exprs.extend(delay_width._collect_dyn_sels_from_sel(s))
            elif isinstance(head, synth_ir.AST_NODE_TYPES) and head.get("kind") == "ElementSelectExpression":
                _eh = head
                for _ in range(8):
                    if isinstance(_eh, synth_ir.AST_NODE_TYPES) and _eh.get("kind") == "ElementSelectExpression":
                        sel_exprs.extend(delay_width._collect_dyn_sels_from_sel(_eh.get("selector")))
                        _eh = _eh.get("left") or _eh.get("value") or _eh.get("expr")
                    else:
                        break
        else:
            sel_exprs.extend(delay_width._collect_dyn_sels_from_sel(node.get("selector", {})))

        dynamic_sels = [s for s in sel_exprs if delay_scc_prep._is_runtime_selector_expr(s, elaborator_inst_map)] if sel_exprs else ()
        if dynamic_sels:
            if delay_memo._M2_ON:
                delay_memo._M2_STACK[-1][2] = 2
            # W22 A1 (log-only instrument): every dynamic-select read
            # re-walks its base + selector cones in full (Q2-c, never
            # memoized before W24-B; the base walk itself now goes through
            # _w4_walk_signal's wmemo, and the whole composite is memoized
            # under full_name below -- the SELECTOR expression walk further
            # down is left unmemoized, ledger 46.1b item 2).
            fo4_state._W22["dynsel_rewalks"] += 1
            full_name = extract_single_name(node)
            _dynsel_hit = (delay_memo._memo_lookup(memo, full_name, current_path, _depth)
                           if full_name else None)
            if _dynsel_hit is not None:
                if delay_memo._W30_BOOKL[0]: delay_w31._w30x_hit(full_name, _depth)
                if delay_w31._W31_DSM_ON: delay_w31._w31_dsm_hit(node, _dynsel_hit[1])
                return _dynsel_hit
            base_name = full_name.split('[')[0] if full_name and '[' in full_name else full_name
            if base_name and full_name not in global_signal_map:
                # W6a-C1: a dynamic select over registered storage is a
                # flop-Q read -- classify the base stop accordingly (exact
                # whole-vector _dpin key, or the per-element _DPIN_ARRAY_BASES
                # set the enum machinery already maintains).
                if (base_name + "_dpin") in global_signal_map:
                    _bstop = {"cls": "QPIN", "flop_key": base_name + "_dpin",
                              "raw": base_name}
                elif base_name in fo4_state._DPIN_ARRAY_BASES:
                    _bstop = {"cls": "QPIN", "flop_key": base_name + "[*]_dpin",
                              "raw": base_name}
                else:
                    _bstop = {"cls": "TRUNCATION", "raw": base_name}
                base_d, base_st = 0.0, [_make_stage(0.0, "Startpoint", signal=base_name,
                                                    stop=_bstop)]
                if delay_memo._M3_ON: _m3w = None; _m3s = None; _m3ix = []
                if delay_memo._M23_ON and base_name in global_signal_map:
                    delay_memo._m23_reroute_test(1)
                _ds_scc_step = ctx.scc_step
                _ds_need_enum = False
                if base_name in global_signal_map and base_name not in current_path:
                    current_path.add(base_name)
                    try:
                        base_d, base_st = _w4_walk_signal(base_name, global_signal_map[base_name], ctx, _depth + 1)
                        if delay_memo._M3_ON: _m3w = delay_memo._m3_kid(); _m3ix.append(_m3w)
                        if (not base_name.endswith("_dpin")
                                and fo4_state._ARRAY_BASE_INDEX.get(base_name + "[", ())
                                and isinstance(global_signal_map[base_name], synth_ir.AST_NODE_TYPES)
                                and global_signal_map[base_name].get("kind") != "ArtificialMux"):
                            agg = _aggregate_elem_max(base_name, ctx, _depth)
                            if agg is not None and agg[0] > base_d:
                                base_d, base_st = agg
                                if delay_memo._M3_ON:
                                    _m3w = delay_memo._M3_STACK[-1][3][0] if (delay_memo._M3_STACK and delay_memo._M3_STACK[-1][3]) else delay_memo._m3_kid()
                        base_st = delay_width._with_signal(base_st, base_name)
                    finally:
                        current_path.discard(base_name)
                    if _ds_scc_step is not None and base_name in _ds_scc_step[8]:
                        _ds_need_enum = True
                else:
                    # W28-M1 reroute site S1 (ledger 49.2; 2274 at 8979260): a
                    # REGISTERED base that is ON the stack lands here and walks
                    # base[i] -- a different, typically larger cone. The dict
                    # test reads the signal map, never current_path (a DepSet
                    # test would record into TESTED and change the memo).
                    if delay_memo._W27_AGREE_ON and base_name in global_signal_map:
                        fo4_state._W27_REROUTE[0] += 1
                        if delay_memo._M3_ON:
                            delay_memo._m3_fire()
                    _ds_need_enum = True
                if _ds_need_enum:
                    # Base not registered (Bug 3a effect). Fall back to worst
                    # enumerated entry so the data delay is still accounted for.
                    # Exclude _dpin (those are FF inputs, not data outputs).
                    prefix = base_name + "["
                    indexed = fo4_state._ARRAY_BASE_INDEX.get(prefix, ())
                    if delay_memo._M2_ON and indexed:
                        delay_memo._m2_site(2)
                    enum_keys = [k for k in indexed if k not in current_path]
                    if delay_w31._W31B and enum_keys and prefix in delay_w31._W31B:
                        enum_keys = delay_w31._w31b_unmarked(enum_keys, current_path)
                    if enum_keys and _ds_scc_step is not None:
                        _ds_comp, _ds_ready = _ds_scc_step[1], _ds_scc_step[3]
                        enum_keys = [k for k in enum_keys if k not in _ds_comp or _scc_is_ready(k, current_path, _ds_ready, _ds_scc_step[11], _ds_scc_step[12])]
                    if enum_keys:
                        if len(enum_keys) > 32 and not delay_w31._w31_uncap(len(indexed)):
                            # P-1 (ledger 50.36), dynamic-select kind.
                            _pc = fo4_state._DIAG_PORTCAP32
                            if "dynsel:" + base_name not in _pc:
                                _pc["dynsel:" + base_name] = len(enum_keys)
                        # W31(a): every element, unless the structural guard
                        # keeps today's cap (keyed on the map, len(indexed)).
                        worst_d, worst_st, _m3w_e = _w31_dynsel_walk(
                            base_name, indexed, enum_keys, ctx, _depth,
                            _m3ix if delay_memo._M3_ON else None, _m3w if delay_memo._M3_ON else None)
                        if worst_st and (not base_st or worst_d > base_d):
                            base_d, base_st = max(0.0, worst_d), worst_st
                            if delay_memo._M3_ON: _m3w = _m3w_e
                total_w = _svcs.get_bit_width_from_elaborator(elaborator_inst_map, base_name)
                elem_w  = _svcs.get_bit_width_from_elaborator(elaborator_inst_map, base_name + "[0]")
                if total_w >= 1 and elem_w >= 1 and total_w >= elem_w:
                    base_width = total_w // elem_w
                else:
                    base_width = total_w if total_w > 1 else 2
                sel_max_d, sel_max_st = 0.0, []
                for s in dynamic_sels:
                    d, st = calculate_tree_delay(s, ctx, _depth + 1)
                    if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
                    if d > sel_max_d:
                        sel_max_d, sel_max_st = d, st
                        if delay_memo._M3_ON: _m3s = delay_memo._m3_kid()
                mux_levels = max(1, _log2_ceil(base_width))
                mux_delay = mux_levels * fo4_state.MUX_DELAY
                # Pick the worst predecessor cone (data or address) as the path
                if sel_max_d > base_d and sel_max_st:
                    chosen = list(sel_max_st)
                    if delay_memo._M3_ON: delay_memo._m3_keep(_m3s); delay_memo._m3_keepB_from(_m3ix, _m3s)
                else:
                    chosen = list(base_st)
                    if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
                chosen.append(_make_stage(mux_delay, f"DynSel {base_width}:1", signal=full_name, bit_width=base_width))
                _dynsel_result = (max(base_d, sel_max_d) + mux_delay, chosen)
                if full_name:
                    delay_memo._memo_store_x(memo, full_name, _dynsel_result, current_path, _depth)
                    if delay_w31._W31_DSM_ON: delay_w31._w31_dsm_store(node, chosen)
                return _dynsel_result

    if kind in ["IdentifierName", "IdentifierSelectName", "MemberAccessExpression", "ElementSelectExpression", "ScopedName"]:
        if delay_memo._M2_ON:
            delay_memo._M2_STACK[-1][2] = 1
        if _plain_lit_sel:
            name = _plain_lit_name
            norm_name = _plain_lit_name
        else:
            name = extract_single_name(node)
            # Normalised form: signal_map / register_assignment keys carry
            # UNPREFIXED bracket content (e.g. `pend_cnt_nx[g_id]`), but
            # prefix_identifiers walks the RHS so identifier references see
            # PREFIXED bracket content (`pend_cnt_nx[mod.g_id]`). Without this,
            # the lookup at line `name in global_signal_map` misses, the walker
            # falls into enum-fallback under sibling-blocking, returns a default
            # Startpoint, and that wrong result gets cached in memo under the
            # prefixed key -- corrupting every subsequent reader of the signal.
            norm_name = _normalize_brackets(name) if name and '[' in name else name

        if (kind in ("IdentifierSelectName", "ElementSelectExpression")
                and name and "[" in name
                and name not in global_signal_map and norm_name not in global_signal_map
                and isinstance(global_signal_map.get(name.split("[", 1)[0]), synth_ir.AST_NODE_TYPES)):
            _sl_parsed = delay_width._parse_static_slice_bounds(name)
            if _sl_parsed is not None:
                _sl_base, _sl_hi, _sl_lo = _sl_parsed
                if (
                    _sl_base not in ctx.current_path
                    and not fo4_state._ARRAY_BASE_INDEX.get(_sl_base + "[", ())
                ):
                    _ok_vec, _vec_w = delay_width._is_lsb0_packed_vector(elaborator_inst_map, _sl_base)
                    if _ok_vec and _sl_hi < _vec_w:
                        _sl_drv = global_signal_map.get(_sl_base)
                        if isinstance(_sl_drv, synth_ir.AST_NODE_TYPES):
                            _sw = delay_width._make_strict_width_fn(global_signal_map, elaborator_inst_map)
                            _ss = delay_width._make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo)
                            _sl_iv = eval_interval(
                                _sl_drv,
                                width_lookup=_sw,
                                signed_lookup=lambda _n: infer_signedness(_n, signed_lookup=_ss),
                                const_map=delay_width._safe_param_map(),
                            )
                            if is_high_slice_provably_zero(_sl_iv, _sl_lo):
                                ctx.current_path.add(_sl_base)
                                try:
                                    _, _dst = calculate_tree_delay(_sl_drv, ctx, _depth + 1)
                                finally:
                                    ctx.current_path.discard(_sl_base)
                                if not delay_width._has_incomplete_stop(_dst):
                                    return (0.0, [_make_stage(0.0, "Const/Param", signal="[high-slice-0]")])

        # M1 (W2-C3, ruled), SUBSUMED W24-B (ledger 46.1b): a chain that
        # billed an en-pin mux used to be a hard memo-write VOID (an en-pin
        # firing anywhere inside this evaluation's window skipped every
        # memo write for this name outright, because the en?d:q zero-
        # billing keys off THIS root's current_path -- see the detector
        # below, `(_xn + "_dpin") in ctx.current_path`). That test IS one
        # of the DFS-stack membership tests DepSet records into TESTED, so
        # a firing now simply puts `_xn + "_dpin"` into E for this entry --
        # a hit is valid ONLY when that name is back on the stack, which
        # (current_path is seeded with the root endpoint, cli.py) holds
        # exactly for THIS root's own register. The dependency memo is
        # therefore a strictly more precise replacement for the old void:
        # entries that never touched an en-pin are unaffected, and entries
        # that did are correctly reused under the same root instead of
        # being unconditionally denied everywhere (including under the
        # SAME root, where the old void was overly conservative).
        # fo4_state._DIAG_M1_SKIP / _W22["enpin_memo_skips"] are kept at a
        # permanent 0 (field-signature comparability) since nothing voids
        # a write this way anymore.
        #
        # All writes for this identifier now go through the shared
        # _memo_store helper (module scope): it reads TESTED/taint off the
        # CURRENT _TAINT_STACK frame, which by construction (every push
        # made while computing this key's value has already been merged up
        # from child frames, or discarded from current_path by the call
        # site before storing) holds exactly what this key's own
        # evaluation touched -- see fo4_state.py's _TAINT_STACK docstring.
        if name:
            rhs_dependencies.add(name)
            if '[' in name: rhs_dependencies.add(name.split('[')[0])

            # FEAT-AB --from A: A is the LAUNCH point of the constrained
            # query. Its stage is a zero-delay Startpoint (the report shows
            # arrival 0, as ruled) but the returned arrival is a large
            # POSITIVE constant, so every path THROUGH A dominates every
            # path that misses it and the ordinary max-plus recursion
            # reconstructs the worst A->B path with no other change. cli
            # subtracts the constant back out and fails LOUD if no path
            # carried it (= A is not in B's cone).
            #   Why not the dual (negative sentinel on every other leaf):
            #   the walk has 12 `worst_d = -1.0` accumulator seeds, 14
            #   max(0.0, d) clamps and 6 label-gated const folds that each
            #   rewrite a negative back to 0.0 -- it is unsound here.
            # Placed BEFORE the LoopBreak/memo checks so A cuts even when it
            # is on the current path or already cached.
            _ab_from = fo4_state._FEATAB_FROM[0]
            if _ab_from:
                _orig_name = get_node_name(node, use_orig=True) if '[' in name else name
                if name == _ab_from or norm_name == _ab_from or _orig_name == _ab_from:
                    fo4_state._DIAG_FEATAB["launch_hits"] += 1
                    _sig = _orig_name if _orig_name == _ab_from else name
                    return (fo4_state._FEATAB_K,
                            [_make_stage(0.0, "Startpoint", signal=_sig)])

            if name in current_path or norm_name in current_path:
                _ssa = ctx.seq_self_active
                if _ssa is not None and (_ssa[0] == name or _ssa[0] == norm_name) and _ssa[1] in current_path:
                    _sv_d, _sv_st, _sv_taint, _sv_tested, _sv_m3, _sv_span, _ = _ssa[2]
                    if _depth + _sv_span > fo4_state._DELAY_MAX_DEPTH:
                        fo4_state._DEPTH_LIMIT_HITS[0] += 1
                        if fo4_state._TAINT_STACK:
                            fo4_state._TAINT_STACK[-1][2] = True
                        return (0.0, [_make_stage(0.0, "DEPTH_LIMIT",
                                                  signal=f"recursion_limit_hit (>{fo4_state._DELAY_MAX_DEPTH})")])
                    if _sv_taint:
                        fo4_state._CAPPED_TAINT.update(_sv_taint)
                    if fo4_state._TAINT_STACK:
                        _tf_sv = fo4_state._TAINT_STACK[-1]
                        if _sv_taint:
                            _tf_sv[0] |= _sv_taint
                        if _sv_tested:
                            if delay_memo._W27_AGREE_ON:
                                delay_memo._w27_merge(_tf_sv, _sv_tested)
                            else:
                                _tf_sv[1] |= _sv_tested
                        if _depth + _sv_span > _tf_sv[3]:
                            _tf_sv[3] = _depth + _sv_span
                    if delay_memo._W30_BOOKL[0] and _depth + _sv_span > delay_memo._W30_HW[0]:
                        delay_memo._W30_HW[0] = _depth + _sv_span
                    if delay_memo._M3_ON and delay_memo._M3_STACK and _sv_m3 is not None:
                        delay_memo._M3_STACK[-1][0] |= _sv_m3[0]
                        delay_memo._M3_STACK[-1][5] |= _sv_m3[1]
                    return (_sv_d, delay_width._with_signal(_sv_st, name))
                _sv_k = None
                if ("<agg-self>", name) in current_path:
                    _sv_k = name
                elif norm_name != name and ("<agg-self>", norm_name) in current_path:
                    _sv_k = norm_name
                if _sv_k is not None:
                    _sv = ctx.agg_self_vals.get(_sv_k)
                    if _sv is not None and _sv[0] in current_path and ("<agg-self-re>", _sv_k) not in current_path:
                        _, _sv_d, _sv_st, _sv_taint, _sv_tested, _sv_m3, _sv_span, _sv_ws, _sv_reeval = _sv
                        if not any(w in current_path for w in _sv_ws if w != _sv_k):
                            if _depth + _sv_span > fo4_state._DELAY_MAX_DEPTH:
                                fo4_state._DEPTH_LIMIT_HITS[0] += 1
                                if fo4_state._TAINT_STACK:
                                    fo4_state._TAINT_STACK[-1][2] = True
                                return (0.0, [_make_stage(0.0, "DEPTH_LIMIT",
                                                          signal=f"recursion_limit_hit (>{fo4_state._DELAY_MAX_DEPTH})")])
                            if _sv_taint:
                                fo4_state._CAPPED_TAINT.update(_sv_taint)
                            if fo4_state._TAINT_STACK:
                                _tf_sv = fo4_state._TAINT_STACK[-1]
                                if _sv_taint:
                                    _tf_sv[0] |= _sv_taint
                                if _sv_tested:
                                    if delay_memo._W27_AGREE_ON:
                                        delay_memo._w27_merge(_tf_sv, _sv_tested)
                                    else:
                                        _tf_sv[1] |= _sv_tested
                                if _depth + _sv_span > _tf_sv[3]:
                                    _tf_sv[3] = _depth + _sv_span
                            if delay_memo._W30_BOOKL[0] and _depth + _sv_span > delay_memo._W30_HW[0]:
                                delay_memo._W30_HW[0] = _depth + _sv_span
                            if delay_memo._M3_ON and delay_memo._M3_STACK and _sv_m3 is not None:
                                delay_memo._M3_STACK[-1][0] |= _sv_m3[0]
                                delay_memo._M3_STACK[-1][5] |= _sv_m3[1]
                            return (_sv_d, delay_width._with_signal(_sv_st, name))
                        if (_sv_reeval and ctx.scc_step is None and _sv_k in global_signal_map
                                and ("<agg-self-re-active>",) not in current_path):
                            _re_tok = ("<agg-self-re>", _sv_k)
                            _ra_tok = ("<agg-self-re-active>",)
                            current_path.add(_re_tok)
                            current_path.add(_ra_tok)
                            try:
                                _rd, _rst = _w4_walk_signal(_sv_k, global_signal_map[_sv_k], ctx, _depth + 1)
                            finally:
                                current_path.discard(_ra_tok)
                                current_path.discard(_re_tok)
                            return (_rd, delay_width._with_signal(_rst, name))
                if ctx.scc_step is None and name.count('[') >= 2 and ("<agg-self-re-active>",) not in current_path:
                    _fb_key_any = (
                        name if name in global_signal_map
                        else (norm_name if norm_name != name and norm_name in global_signal_map else None)
                    )
                    _fb_key = None
                    if name in global_signal_map and ("<w4-lhs-2d>", name) in current_path:
                        _fb_key = name
                    elif norm_name != name and norm_name in global_signal_map and ("<w4-lhs-2d>", norm_name) in current_path:
                        _fb_key = norm_name
                    if _fb_key is not None and ("<agg-self-any>",) in current_path:
                        _st_tok = ctx.agg_self_state_tok
                        if _st_tok is not None and _st_tok in current_path:
                            _best_sv = None
                            for _sk_v, _sv_e in ctx.agg_self_vals.items():
                                if _sk_v == _fb_key or _sv_e[0] not in current_path:
                                    continue
                                if fo4_state.sym_key_may_alias(_fb_key, _sk_v, ext_part_sel=True):
                                    if not any(w in current_path for w in _sv_e[7] if w != _sk_v):
                                        if _best_sv is None or _sv_e[1] > _best_sv[1]:
                                            _best_sv = _sv_e
                            if _best_sv is not None:
                                _, _sv_d, _sv_st, _sv_taint, _sv_tested, _sv_m3, _sv_span, _, _ = _best_sv
                                if _depth + _sv_span > fo4_state._DELAY_MAX_DEPTH:
                                    fo4_state._DEPTH_LIMIT_HITS[0] += 1
                                    if fo4_state._TAINT_STACK:
                                        fo4_state._TAINT_STACK[-1][2] = True
                                    return (0.0, [_make_stage(0.0, "DEPTH_LIMIT",
                                                              signal=f"recursion_limit_hit (>{fo4_state._DELAY_MAX_DEPTH})")])
                                if _sv_taint:
                                    fo4_state._CAPPED_TAINT.update(_sv_taint)
                                if fo4_state._TAINT_STACK:
                                    _tf_sv = fo4_state._TAINT_STACK[-1]
                                    if _sv_taint:
                                        _tf_sv[0] |= _sv_taint
                                    if _sv_tested:
                                        if delay_memo._W27_AGREE_ON:
                                            delay_memo._w27_merge(_tf_sv, _sv_tested)
                                        else:
                                            _tf_sv[1] |= _sv_tested
                                    if _depth + _sv_span > _tf_sv[3]:
                                        _tf_sv[3] = _depth + _sv_span
                                if delay_memo._W30_BOOKL[0] and _depth + _sv_span > delay_memo._W30_HW[0]:
                                    delay_memo._W30_HW[0] = _depth + _sv_span
                                if delay_memo._M3_ON and delay_memo._M3_STACK and _sv_m3 is not None:
                                    delay_memo._M3_STACK[-1][0] |= _sv_m3[0]
                                    delay_memo._M3_STACK[-1][5] |= _sv_m3[1]
                                return (_sv_d, delay_width._with_signal(_sv_st, name))
                    _fb_allow = False
                    if _fb_key is not None:
                        _fb_allow = True
                    elif _fb_key_any is not None:
                        _ab_pfx = _fb_key_any[:_fb_key_any.find('[') + 1]
                        _ab_base = _ab_pfx[:-1]
                        _ab_keys = fo4_state._ARRAY_BASE_INDEX.get(_ab_pfx, ())
                        if (len(_ab_keys) <= 32
                                and _ab_base not in current_path
                                and not any(_ak != _fb_key_any and _ak in current_path for _ak in _ab_keys)):
                            _fb_allow = True
                    if _fb_allow and ("<slice-self-fb>",) not in current_path:
                        _fb_tok = ("<slice-self-fb>",)
                        _fb_tgt = _fb_key if _fb_key is not None else _fb_key_any
                        current_path.add(_fb_tok)
                        try:
                            _fd, _fst = _walk_partial_agg_enclosing(
                                _fb_tgt, ctx, _depth, 0.0, [], skip_key=_fb_tgt,
                                include_deeper=False, include_ancestors=(_fb_key is not None),
                                same_elem_only=(_fb_key is None),
                            )
                        finally:
                            current_path.discard(_fb_tok)
                        if _fd > 0.0 and _fst:
                            return (_fd, delay_width._with_signal(_fst, name))
                fo4_state._DIAG_LOOPBRK_MADE[0] += 1
                return (0.0, [_make_stage(0.0, "LoopBreak", signal=name,
                                          stop={"cls": "LOOPBRK", "raw": name,
                                                "line": "identifier-revisit"})])
            # W24-B (ledger 46.1b): _memo_lookup is the validity-checked
            # replacement for the old unconditional `name in memo` hit (a
            # hit used to be served regardless of whether the writer's
            # stack context still applies -- see the design note on
            # fo4_state._TAINT_STACK). It restores taint (_CAPPED_TAINT +
            # the current frame) and merges E/N into the current frame's
            # TESTED slot internally; a rejected/absent entry counts
            # fo4_state._W22["o1_invalid_hits"] and falls through to a
            # fresh walk below, exactly like a cold miss.
            _hit = delay_memo._memo_lookup(memo, name, current_path, _depth)
            if _hit is not None:
                if delay_memo._W30_BOOKL[0]: delay_w31._w30x_hit(name, _depth)
                if delay_w31._W31_DSM_REC: delay_w31._w31_dsm_ident(node, _hit[1])
                if "@hits" in memo: memo["@hits"] += 1
                if (
                    '[' in name
                    and len(_hit[1]) == 1
                    and _hit[1][0].get("operator") == "Startpoint"
                    and (_hit[1][0].get("_stop") or {}).get("cls") != "QPIN"
                ):
                    _disp_name = name if _plain_lit_sel else (get_node_name(node, use_orig=True) or name)
                    _st0 = _hit[1][0]
                    if _disp_name != _st0.get("signal"):
                        _re = {**_st0, "signal": _disp_name}
                        if isinstance(_st0.get("_stop"), dict):
                            _re["_stop"] = {**_st0["_stop"], "raw": _disp_name}
                        return (_hit[0], [_re])
                return _hit
            if norm_name != name:
                _hit = delay_memo._memo_lookup(memo, norm_name, current_path, _depth)
                if _hit is not None:
                    if delay_memo._W30_BOOKL[0]: delay_w31._w30x_hit(norm_name, _depth)
                    if delay_w31._W31_DSM_REC: delay_w31._w31_dsm_ident(node, _hit[1])
                    if "@hits" in memo: memo["@hits"] += 1
                    # Re-tag the last stage with the caller's original name
                    # form so the report shows the reader's bracket spelling.
                    if (
                        '[' in name
                        and len(_hit[1]) == 1
                        and _hit[1][0].get("operator") == "Startpoint"
                        and (_hit[1][0].get("_stop") or {}).get("cls") != "QPIN"
                    ):
                        _disp_name = name if _plain_lit_sel else (get_node_name(node, use_orig=True) or name)
                        _st0 = _hit[1][0]
                        _re = {**_st0, "signal": _disp_name}
                        if isinstance(_st0.get("_stop"), dict):
                            _re["_stop"] = {**_st0["_stop"], "raw": _disp_name}
                        return (_hit[0], [_re])
                    return (_hit[0], delay_width._with_signal(_hit[1], name))
            if "@misses" in memo: memo["@misses"] += 1

        lookup_name = name if name in global_signal_map else norm_name
        # Lazy-splice hook: a miss on a name underneath a deferred generate-
        # nested site composes that site NOW (same build_hybrid_hierarchy call
        # eager composition would have made), then the lookup is retried. This
        # fires on the FIRST touch of any key under the site -- before any memo
        # write for that key below -- so no stale Startpoint can be cached.
        if (lookup_name not in global_signal_map and fo4_state._LAZY_SITES
                and name and not fo4_state._LAZY_FROZEN[0]):
            _spliced = _svcs.lazy_splice_for(name)
            if not _spliced and norm_name != name:
                _spliced = _svcs.lazy_splice_for(norm_name)
            if _spliced:
                lookup_name = name if name in global_signal_map else norm_name
        if lookup_name in global_signal_map:
            # Whole-vector read folded to the always_comb init placeholder
            # (Bug-2): the key exists only as `'0` / `'{default:'0}`, but the
            # real writes live under name[*]. Resolving to the init would fold
            # the read to Const. Aggregate the per-element max instead (same
            # helper as the Bug-1 partial-slice fix), overriding the init.
            # Gated hard, both required: (1) entry IS a const init, AND (2)
            # deeper name[*] entries exist with delay > 0 (a scalar const-init
            # signal has no deeper entries -> not aggregated). MUTUALLY
            # EXCLUSIVE with the Bug-1 block: this runs only when the name IS a
            # map key and carries no `[`; Bug-1 runs only when it is NOT a key
            # and carries a `[`. No single signal takes both paths.
            if '[' not in name and delay_scc_prep._is_const_init_entry(global_signal_map[lookup_name]):
                agg = _aggregate_elem_max(name, ctx, _depth)
                if agg is not None and agg[0] > 0.0:
                    result = (agg[0], delay_width._with_signal(agg[1], name))
                    delay_memo._w31_store(memo, name, result, current_path, _depth)
                    if norm_name != name: delay_memo._w31_store(memo, norm_name, result, current_path, _depth)
                    return result
            current_path.add(name); current_path.add(norm_name)
            try:
                sub_d, sub_st = _w4_walk_signal(lookup_name, global_signal_map[lookup_name], ctx, _depth + 1)
                # W28-M3: A keeps the walk kid; B weighs it against every kid of
                # this frame (a failed Bug-2 aggregate's kids included).
                _base_kid = delay_memo._m3_kid() if delay_memo._M3_ON else None
                if delay_memo._M3_ON: delay_memo._m3_keep(_base_kid); delay_memo._m3_keepB_from(range(_base_kid + 1), _base_kid)
                _lk_smap = delay_scc_prep._opt_dense_scc_info(ctx)[0]
                if (not name.endswith("_dpin") and '[' not in name
                        and fo4_state._ARRAY_BASE_INDEX.get(name + "[", ())
                        and isinstance(global_signal_map[lookup_name], synth_ir.AST_NODE_TYPES)
                        and global_signal_map[lookup_name].get("kind") != "ArtificialMux"):
                    agg = _aggregate_elem_max(name, ctx, _depth)
                    if agg is not None and agg[0] > sub_d:
                        sub_d, sub_st = agg
                    elif delay_memo._M3_ON:
                        delay_memo._m3_keep(_base_kid)
                elif (not lookup_name.endswith("_dpin") and '[' in lookup_name
                        and lookup_name not in _lk_smap
                        and isinstance(global_signal_map[lookup_name], synth_ir.AST_NODE_TYPES)
                        and global_signal_map[lookup_name].get("kind") != "ArtificialMux"):
                    _lk_pfx = lookup_name[:lookup_name.find('[') + 1]
                    _lk_idx = fo4_state._ARRAY_BASE_INDEX.get(_lk_pfx, ())
                    if _lk_idx and delay_scc_prep._opt_deeper_map(ctx, _lk_pfx, _lk_idx).get(lookup_name + "[", ()):
                        agg = _aggregate_elem_max(lookup_name, ctx, _depth)
                        if agg is not None and agg[0] > sub_d:
                            sub_d, sub_st = agg
                        elif delay_memo._M3_ON:
                            delay_memo._m3_keep(_base_kid)
                if lookup_name not in _lk_smap:
                    if '[' in lookup_name and not lookup_name.endswith("_dpin"):
                        def _snap_sv():
                            if (lookup_name.count('[') >= 2
                                    and fo4_state._TAINT_STACK
                                    and not fo4_state._TAINT_STACK[-1][2]):
                                _anc_c = lookup_name
                                while _anc_c.endswith(']'):
                                    _anc_n = delay_width._strip_trailing_bracket_group(_anc_c)
                                    if not _anc_n:
                                        break
                                    _anc_c = _anc_n
                                    if _anc_c in global_signal_map and _anc_c in current_path:
                                        return None
                                _anc_b = lookup_name.split('[', 1)[0]
                                if _anc_b and _anc_b != _anc_c and _anc_b in global_signal_map and _anc_b in current_path:
                                    return None
                                _anc_d = _anc_b
                                while '.' in _anc_d:
                                    _anc_d = _anc_d.rsplit('.', 1)[0]
                                    if _anc_d in global_signal_map and _anc_d in current_path:
                                        return None
                                _tf_s = fo4_state._TAINT_STACK[-1]
                                _sv_m3 = (
                                    (frozenset(delay_memo._M3_STACK[-1][0]), frozenset(delay_memo._M3_STACK[-1][5]))
                                    if (delay_memo._M3_ON and delay_memo._M3_STACK) else None
                                )
                                _sv_span = max(0, _tf_s[3] - _depth)
                                return (
                                    sub_d, sub_st,
                                    frozenset(_tf_s[0]), frozenset(_tf_s[1]), _sv_m3, _sv_span,
                                    delay_width._extract_stage_sigs(sub_st, skip_cp=current_path),
                                )
                            return None
                        sub_d, sub_st = _walk_sym_aliases(
                            lookup_name, ctx, _depth, sub_d, sub_st, _base_kid,
                            include_dyn_sym=(lookup_name.count('[') >= 2),
                            self_val=_snap_sv(),
                        )
                        if delay_scc_prep._is_folded_select_read(lookup_name):
                            sub_d, sub_st = _walk_deeper_partial_children(lookup_name, ctx, _depth, sub_d, sub_st, _base_kid)
                        elif lookup_name.count('[') >= 2:
                            sub_d, sub_st = _walk_partial_agg_enclosing(
                                lookup_name, ctx, _depth, sub_d, sub_st,
                                base_kid=_base_kid, skip_key=lookup_name,
                                include_deeper=False, include_ancestors=False,
                                self_val=_snap_sv(),
                            )
                    if lookup_name in fo4_state._OPTIONAL_WRITE_KEYS and not lookup_name.endswith("_dpin"):
                        sub_d, sub_st = _walk_optional_write_fallback(lookup_name, ctx, _depth, sub_d, sub_st)
            finally:
                current_path.discard(name); current_path.discard(norm_name)
            result = (sub_d, delay_width._with_signal(sub_st, name))
            delay_memo._memo_store_x(memo, name, result, current_path, _depth)
            if norm_name != name: delay_memo._memo_store_x(memo, norm_name, result, current_path, _depth)
            return result

        # Parameter / Localparam / EnumValue / Genvar -> compile-time constant, 0 delay.
        # Also catch slices/bit-selects of params/genvars (e.g. i[ADDR_W-1:0]) by
        # stripping brackets when the full name fails to resolve.
        if name:
            check_names = [name]
            if '[' in name:
                check_names.append(name.split('[')[0])
            for cn in check_names:
                if _svcs.is_parameter_name(cn, elaborator_inst_map):
                    result = (0.0, [_make_stage(0.0, "Const/Param", signal=name)])
                    delay_memo._memo_store_x(memo, name, result, current_path, _depth)
                    return result

        if name:
            parts = name.split('.')
            for i in range(len(parts)-1, 0, -1):
                prefix = '.'.join(parts[:i])
                if prefix in global_signal_map:
                    # W22 A1 (log-only instrument), FIXED W24-B
                    # (ledger 46.1b item 1): the memo write used to sit at
                    # `if name not in current_path: _memo_put(name, result)`
                    # INSIDE the try, i.e. BEFORE the finally's discard --
                    # `name` is always still on current_path at that point,
                    # so the guard was always false and this route never
                    # memoized (pre-existing, documented finding); every
                    # prefix-resolved field read re-walked the prefix's
                    # whole RHS on every visit. The write now happens AFTER
                    # the finally (current_path back to the caller's own
                    # stack), unconditionally, through _memo_store -- so a
                    # REPEAT read of this exact field spelling hits at the
                    # `name in memo` check above and never reaches this
                    # branch at all (prefix_rewalks stops growing for it).
                    fo4_state._W22["prefix_rewalks"] += 1
                    suffix = '.'.join(parts[i:])
                    target_node = global_signal_map[prefix]
                    base_name = ""
                    if target_node.get("kind") == "PortCrossing":
                        base_name = extract_single_name(target_node.get("expr", {}))
                    elif target_node.get("kind") in ["IdentifierName", "IdentifierSelectName", "MemberAccessExpression", "ElementSelectExpression", "ScopedName"]:
                        base_name = extract_single_name(target_node)

                    # Track BOTH the original name and the resolution prefix in current_path
                    # so fallback resolution can detect cycles too.
                    current_path.add(name); current_path.add(prefix)
                    if norm_name != name:
                        current_path.add(norm_name)
                    try:
                        if base_name:
                            new_name = f"{base_name}.{suffix}"
                            new_node = {"kind": "IdentifierName", "identifier": {"text": new_name}}
                            d, st = calculate_tree_delay(new_node, ctx, _depth + 1)
                        else:
                            d, st = _w4_walk_signal(prefix, target_node, ctx, _depth + 1)
                        _p_kid = delay_memo._m3_kid() if delay_memo._M3_ON else None
                        if '[' in norm_name:
                            _is_sub_b = (
                                ('[' in prefix and (norm_name.endswith(']') or '.' in norm_name[len(prefix):]))
                                or (norm_name.endswith(']') and ':' in norm_name)
                            )
                            d, st = _walk_sym_aliases(
                                norm_name, ctx, _depth, d, st, _p_kid,
                                include_dyn_sym=_is_sub_b,
                            )
                            if delay_scc_prep._is_folded_select_read(norm_name):
                                d, st = _walk_deeper_partial_children(norm_name, ctx, _depth, d, st, _p_kid)
                            elif _is_sub_b:
                                d, st = _walk_partial_agg_enclosing(
                                    norm_name, ctx, _depth, d, st,
                                    base_kid=_p_kid, skip_key=prefix,
                                    include_deeper=False, include_ancestors=False,
                                )
                        if (prefix in fo4_state._OPTIONAL_WRITE_KEYS and not prefix.endswith("_dpin")
                                and prefix not in delay_scc_prep._opt_dense_scc_info(ctx)[0]):
                            d, st = _walk_optional_write_fallback(prefix, ctx, _depth, d, st, base_kid=_p_kid)
                    finally:
                        current_path.discard(name); current_path.discard(prefix)
                        if norm_name != name:
                            current_path.discard(norm_name)
                    result = (d, delay_width._with_signal(st, name))
                    delay_memo._memo_store_x(memo, name, result, current_path, _depth)
                    return result

        # Partial-slice read of a per-element-written array. Pattern:
        #   for (i) for (j)  sig[i][j] = <chain>;     // per-bit indexed writes
        #   for (i)          x = sig[i];               // packed-slice read
        # The slice read `sig[i]` is not itself a map key (only `sig[i][j]`
        # are), and the full-strip fallback below would resolve it to the array
        # base `sig` -- which is typically the always_comb init (`'0` -> Const),
        # silently dropping the real write chain (the P0 hazard-propagation
        # bug). When deeper per-element entries `sig[i][...]` exist, aggregate
        # their WORST (max) delay instead: a slice is a wiring fan-in, so no mux
        # delay is added, and this overrides the init const. struct/hier paths
        # are preserved -- we only match deeper ARRAY-index entries (`name[`).
        if name and '[' in name and name not in global_signal_map:
            agg = _aggregate_elem_max(name, ctx, _depth)
            if agg is not None:
                current_path.add(name)
                if norm_name != name:
                    current_path.add(norm_name)
                try:
                    ad, ast_ = _walk_sym_aliases(norm_name, ctx, _depth, agg[0], agg[1], base_kid=None)
                    ad, ast_ = _walk_partial_agg_enclosing(
                        norm_name, ctx, _depth, ad, ast_,
                        base_kid=None, include_deeper=False, include_ancestors=True,
                    )
                finally:
                    current_path.discard(name)
                    if norm_name != name:
                        current_path.discard(norm_name)
                result = (ad, delay_width._with_signal(ast_, name))
                if name not in current_path: delay_memo._w31_store(memo, name, result, current_path, _depth)
                return result

        # Genvar / Array Slice Stripping Fallback
        if name and '[' in name:
            base_arr_name = None
            _cand = name
            while _cand.endswith(']'):
                _next = delay_width._strip_trailing_bracket_group(_cand)
                if not _next:
                    break
                _cand = _next
                if _cand in global_signal_map:
                    base_arr_name = _cand
                    break
            if base_arr_name is None:
                _fallback = name.split('[', 1)[0]
                if _fallback in global_signal_map:
                    base_arr_name = _fallback
            if base_arr_name is not None:
                if base_arr_name in current_path:
                    fo4_state._DIAG_LOOPBRK_MADE[0] += 1
                    return (0.0, [_make_stage(0.0, "LoopBreak", signal=base_arr_name,
                                              stop={"cls": "LOOPBRK",
                                                    "raw": base_arr_name,
                                                    "line": "array-base-revisit"})])
                target_node = global_signal_map[base_arr_name]
                # W24-B (ledger 46.1b item 1 analogue): the store used to
                # sit INSIDE this try, i.e. while `name` (and base_arr_name)
                # were still on current_path -- since `name` is always in
                # its OWN TESTED set (the identifier-revisit self-check
                # above), that made `name` a spurious member of E, so the
                # entry was (soundly, but needlessly) reusable almost never.
                # Moved after the finally, like the prefix-route fix.
                current_path.add(name)
                if norm_name != name:
                    current_path.add(norm_name)
                try:
                    current_path.add(base_arr_name)
                    try:
                        d, st = _w4_walk_signal(base_arr_name, target_node, ctx, _depth + 1)
                    finally:
                        current_path.discard(base_arr_name)
                    _base_d0 = d
                    _a_kid = delay_memo._m3_kid() if delay_memo._M3_ON else None
                    _is_sub_c = ('[' in base_arr_name or ':' in norm_name or norm_name.count('[') >= 2)
                    d, st = _walk_sym_aliases(
                        norm_name, ctx, _depth, d, st, _a_kid,
                        include_dyn_sym=_is_sub_c,
                    )
                    if delay_scc_prep._is_folded_select_read(norm_name):
                        d, st = _walk_partial_agg_enclosing(
                            norm_name, ctx, _depth, d, st,
                            base_kid=_a_kid, skip_key=base_arr_name,
                            include_deeper=True, include_ancestors=False,
                        )
                    elif _is_sub_c:
                        d, st = _walk_partial_agg_enclosing(
                            norm_name, ctx, _depth, d, st,
                            base_kid=_a_kid, skip_key=base_arr_name,
                            include_deeper=False, include_ancestors=False,
                        )
                    if (base_arr_name in fo4_state._OPTIONAL_WRITE_KEYS and not base_arr_name.endswith("_dpin")
                            and base_arr_name not in delay_scc_prep._opt_dense_scc_info(ctx)[0]):
                        current_path.add(base_arr_name)
                        try:
                            d, st = _walk_optional_write_fallback(base_arr_name, ctx, _depth, d, st, base_kid=_a_kid)
                        finally:
                            current_path.discard(base_arr_name)
                finally:
                    current_path.discard(name)
                    if norm_name != name:
                        current_path.discard(norm_name)
                result = (d, delay_width._with_signal(st, name))
                if _W31_PS_ON and '[' not in base_arr_name and d <= _base_d0:      # W31 item (4): a port slice read
                    result = _w31_ps_slice(name, base_arr_name, node, result, ctx, _depth)
                delay_memo._memo_store_x(memo, name, result, current_path, _depth)
                return result

        # W31(c) D-SLICEKEY2D: a read of an eligible 2-D base resolved to
        # its covering writes (_w31b_rung / _w31b_resolve).
        if delay_w31._W31B and name:
            result = _w31b_rung(node, name, norm_name, ctx, _depth)
            if result is not None:
                return result

        # Bug 3b: enumerated-entry fallback. After Bug 3a, base names of
        # generate-for/per-element fanouts are NOT in global_signal_map; only
        # `name[0]`, `name[1]`, ... live there. When a reader references the
        # base (whole-array) or an indexed form we can't resolve directly, fall
        # back to the worst enumerated entry's delay. EXCLUDE `_dpin` entries
        # -- those are FF inputs, not data outputs (mem_q[i]_dpin has the
        # combinational chain that drives the FF, which we shouldn't traverse
        # when reading the FF's Q output).
        if name:
            search_base = name.split('[')[0] if '[' in name else name
            prefix = search_base + "["
            # O(1) precomputed lookup. The list stored in fo4_state._ARRAY_BASE_INDEX
            # already excludes `_dpin` entries; we filter cycle members per call.
            indexed = fo4_state._ARRAY_BASE_INDEX.get(prefix, ())
            if indexed:
                if delay_memo._M23_ON:
                    delay_memo._m23_reroute_test(6)
                enum_keys = [k for k in indexed if k not in current_path]
                if delay_w31._W31B and enum_keys and prefix in delay_w31._W31B:
                    enum_keys = delay_w31._w31b_unmarked(enum_keys, current_path)
                if enum_keys and ctx.scc_step is not None:
                    _b3_comp, _b3_ready = ctx.scc_step[1], ctx.scc_step[3]
                    enum_keys = [k for k in enum_keys if k not in _b3_comp or _scc_is_ready(k, current_path, _b3_ready, ctx.scc_step[11], ctx.scc_step[12])]
                # W28-M1 reroute site S6 (ledger 49.2; 2569 at 8979260): the
                # stack emptied the sibling filter, so this read falls through
                # to the later resolution rungs -- different keys.
                if delay_memo._W27_AGREE_ON and not enum_keys:
                    fo4_state._W27_REROUTE[0] += 1
                    if delay_memo._M3_ON:
                        delay_memo._m3_fire()
            else:
                enum_keys = []
            if enum_keys:
                worst_d, worst_st = -1.0, []
                # W15 sizing instrument (LOG-ONLY, off unless LDE_AGG_DIAG):
                # which sibling actually WINS this aggregate, and is it one
                # the read can touch? Zero cost when unarmed.
                _agg_on = fo4_state._AGG_DIAG is not None
                _agg_win, _agg_best_in, _agg_inside = None, -1.0, False
                if delay_memo._M3_ON: _m3w = None; _m3ix = []
                if _agg_on:
                    delay_scc_prep._agg_selftest()
                if len(enum_keys) > 32 and not delay_w31._w31_uncap(len(indexed)):
                    # P-1 (ledger 50.36): the cap below drops elements --
                    # counted per signal for the [PORT-CAP32] summary.
                    _pc = fo4_state._DIAG_PORTCAP32
                    if "port-agg:" + search_base not in _pc:
                        _pc["port-agg:" + search_base] = len(enum_keys)
                # Block other array siblings (and the originally-requested
                # name) while walking each element's RHS. When
                # `pend_cnt_nx[g_id]` (symbolic) and `pend_cnt_nx[0]`
                # (literal) both exist in the signal map, walking one's RHS
                # can re-enter via an identifier reference to the other,
                # producing a duplicate Compound+Mux layer per accumulator
                # level. Treating those cross-references as in-path collapses
                # them to LoopBreak. W31(a) hoist (ledger 50.41, byte-
                # identical): the blocked set -- every element off the
                # caller's stack, plus the read name -- is the same for every
                # element walked, so it is pushed ONCE per visit, not once
                # per element (O(N) instead of O(N^2) pushes; the same names
                # tested, so TESTED and the memo are unchanged). W31(a):
                # every element, unless the structural guard keeps today's
                # cap (keyed on the map, len(indexed)); a select read walks
                # today's 32 plus the elements its range can touch.
                if fo4_state._ARRAY_SYM_INDEX.get(prefix):
                    extra_blocks = [s for s in indexed if s not in current_path]
                    if name not in current_path:
                        extra_blocks.append(name)
                    _block_per_elem = False
                else:
                    extra_blocks = [name] if name not in current_path else []
                    _block_per_elem = True
                (worst_d, worst_st, _m3w, _agg_win, _agg_best_in,
                 _agg_inside) = _w31_portagg_walk(
                    name, search_base, indexed, enum_keys, extra_blocks, ctx,
                    _depth, _m3ix if delay_memo._M3_ON else None, _agg_on, _agg_win,
                    _agg_best_in, _agg_inside, node,
                    block_per_elem=_block_per_elem)
                if worst_st:
                    if _agg_on and _agg_win is not None:
                        delay_scc_prep._agg_note("bug3b", name, _agg_win, max(0.0, worst_d),
                                  max(0.0, _agg_best_in),
                                  delay_scc_prep._agg_relation(name, _agg_win), _agg_inside)
                    result = (max(0.0, worst_d), delay_width._with_signal(worst_st, name))
                    if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
                    delay_memo._w31_store(memo, name, result, current_path, _depth)
                    return result

        # M4-P1b (kappa follow-up): whole-struct read of a struct whose MEMBER
        # is an array. Its children are `X.member[i]` (dotted+indexed), which
        # the `X[` enum-fallback above base-mismatches, so the whole read of X
        # would truncate to Startpoint (ldst_rsp_pkt residue: UNDER-count).
        # Resolve X to worst(child cones) -- a whole packed-struct read is a
        # pure wiring fan-in (no added delay), conservative. Miss-path only:
        # this never mutates the map, so readers that resolve X's children
        # through real logic (e.g. an or-tree) are untouched -- only a genuine
        # whole-X read that had nothing else to resolve reaches here.
        if name and not (name.endswith("_dpin")):
            _smc = (fo4_state._STRUCT_MEMBER_CHILDREN.get(name)
                    or (fo4_state._STRUCT_MEMBER_CHILDREN.get(norm_name)
                        if norm_name != name else None))
            if _smc:
                _worst_d, _worst_st = -1.0, []
                if delay_memo._M3_ON: _m3w = None; _m3ix = []
                _blocks = [c for c in _smc if c not in current_path]
                # W31(a): every child, unless the structural guard keeps
                # today's cap (keyed on the map, len(_smc)), the blocked set
                # pushed once per visit, not once per child (the hoist); the
                # S11 reroute-site hook and its DepSet test run in the helper.
                _worst_d, _worst_st, _m3w = _w31_smc_walk(
                    name, _smc, _blocks, ctx, _depth, _m3ix if delay_memo._M3_ON else None)
                if _worst_st:
                    fo4_state._DIAG_STRUCT_MEMBER_HITS[0] += 1
                    result = (max(0.0, _worst_d), delay_width._with_signal(_worst_st, name))
                    if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
                    delay_memo._w31_store(memo, name, result, current_path, _depth)
                    if norm_name != name:
                        delay_memo._w31_store(memo, norm_name, result, current_path, _depth)
                    return result
                # W28-M1 reroute site S11 (ledger 49.2; 2636 at 8979260): every
                # child skipped at `if _c in current_path` (the stack is back
                # to its pre-loop state here), so this read falls through to
                # the later rungs -- different keys. set.__contains__, never
                # the DepSet test, so TESTED is untouched.
                if delay_memo._W27_AGREE_ON and all(set.__contains__(current_path, _c)
                                         for _c in _smc[:32]):
                    fo4_state._W27_REROUTE[0] += 1
                    if delay_memo._M3_ON:
                        delay_memo._m3_fire()

        # FF Q-output recovery. A signal whose only registered driver lives at
        # `name + "_dpin"` (recorded by always_ff non-blocking assigns) is the
        # Q output of a flip-flop -- a real runtime signal, not a constant.
        # Recognise it here so the const fallback below doesn't silently fold
        # internally-named flops (e.g. `flopped_sdb_fi_q`) to Const/Param just
        # because no segment of their hierarchical path happens to be a port.
        if name:
            # W6a-C1: the walk's OWN two name forms (raw + bracket-normalized,
            # both already used for the map lookup above). The billing ladder's
            # extra rungs (field-strip, _DPIN_ARRAY_BASES sibling) are NOT
            # adopted here -- deferred, ruled numeric item.
            _fk = None
            if (name + "_dpin") in global_signal_map:
                _fk = name + "_dpin"
            elif norm_name != name and (norm_name + "_dpin") in global_signal_map:
                _fk = norm_name + "_dpin"
            elif '[' in name and (name.split('[')[0] + "_dpin") in global_signal_map:
                # bracket-base form: a slice/element read of a whole-registered
                # flop (cmd_cnt_de1[7:1] over cmd_cnt_de1_dpin). Walk-native --
                # the array fallbacks above use the same split('[') base.
                _fk = name.split('[')[0] + "_dpin"
            elif name.split('[')[0] in fo4_state._DPIN_ARRAY_BASES:
                # whole/element read of a PER-ELEMENT registered flop array
                # (mem_q over mem_q[e]_dpin keys). Walk-native: the enum
                # fallback above already special-cases exactly these bases
                # (dpin-excluded index) -- such a read IS a flop-array Q read.
                # The ONLY still-deferred legacy-ladder rung is field-strip.
                _fk = name.split('[')[0] + "[*]_dpin"
            if _fk:
                delay_memo._diag_record_miss("QPIN", name, name, global_signal_map)  # flop Q read (benign)
                # ITEM-2 (a): the LEGITIMATE sequential boundary -- a real
                # <name>_dpin key exists, so stopping the comb walk here is
                # correct and cli bills the 2.0 FF launch. Kept separate
                # from the truncation class forever.
                delay_w31._diag_record_outcome("qpin-boundary", name)
                delay_memo._diag_record_migration("QPIN", "QPIN")  # raw probe: old==new by definition
                result = (0.0, [_make_stage(0.0, "Startpoint", signal=name,
                                            stop={"cls": "QPIN", "flop_key": _fk,
                                                  "raw": name})])
                delay_memo._memo_store_x(memo, name, result, current_path, _depth)
                return result

        # Genvar / unreachable-localparam fallback. By this point the name is:
        #   - NOT in global_signal_map (no combinational driver wrote to it),
        #   - NOT recognized by _is_parameter_name (no Parameter symbol found),
        #   - NOT an FF Q output (handled above),
        #   - NOT resolvable via any registered prefix.
        # If NONE of the path segments match a port name anywhere in the design
        # AND the leaf is actually present in the global param-leaf set, this is
        # very likely an escaped genvar / localparam / enum value (e.g. genvar
        # inside a GenerateBlockArray scope that _find_in_elab_recursive failed
        # to traverse). The leaf-set guard is critical: without it, internal
        # signals like flopped FF outputs whose path has no port-named segment
        # got mis-folded to Const/Param.
        if name and fo4_state._GLOBAL_PARAM_LEAVES_BUILT[0]:
            _bracket_idx = name.find('[')
            _name_no_idx = name[:_bracket_idx] if _bracket_idx >= 0 else name
            leaf = _name_no_idx.rsplit('.', 1)[-1]
            if leaf in fo4_state._GLOBAL_PARAM_LEAVES:
                _parts = _name_no_idx.split('.')
                if _parts and not any(p in fo4_state._KNOWN_PORTS for p in _parts):
                    result = (0.0, [_make_stage(0.0, "Const/Param", signal=name)])
                    delay_memo._memo_store_x(memo, name, result, current_path, _depth)
                    return result

        # W12 (ruled): two DECIDABLE truncation families, rescued here --
        # after every existing resolution has failed, so this rung can only
        # ADD cone (direction UP by construction) and can never change a
        # site that already resolved. W13 ITEM-1 adds the NAME-FORM rung in
        # front of them (same placement, same UP-only property).
        _foldst = ""
        if name:
            # ITEM-1 (ruled 2026-08-11): NAME-FORM misses on COMPOSED
            # instances. u_sdb_req_clken_aligner IS elaborated (RTL
            # unconditional; prune_instance_substrings is [] without a
            # --config) -- only the SPELLING failed to match: the design
            # registers `tgt_sel[0][0]`, the reader's text is
            # `tgt_sel[0][1-1:0]`. Fold the all-literal arithmetic, collapse
            # the single-bit part-select, and accept ONLY an exact hit.
            _nfk, _foldst = delay_width._miss_rescue_nameform(name, global_signal_map)
            if delay_memo._M2_ON and _nfk:
                delay_memo._m2_site(12)
            if _nfk and _nfk not in current_path:
                delay_width._note_rescue("nameform_fold", name, _nfk,
                             global_signal_map)
                current_path.add(name)
                try:
                    _fd, _fst = _w4_walk_signal(
                        _nfk, global_signal_map[_nfk], ctx, _depth + 1)
                finally:
                    current_path.discard(name)
                result = (_fd, delay_width._with_signal(_fst, name))
                delay_memo._memo_store_x(memo, name, result, current_path, _depth)
                return result
            if _nfk:
                # The folded key is already ON the walk path. MEASURED (sec
                # 34): this is the branch the real family actually takes --
                # the Bug-3b enum fallback blocks every sibling of the array
                # while it aggregates them, so the folded key is in
                # current_path and the correct verdict is the SAME loop cut
                # the registered spelling already gets at the identifier
                # guard (fixture w13_nameform vs w13_nameform_ctl). 0.0
                # either way: the gain is that the site stops being booked
                # as an unresolved truncation. Counted SEPARATELY from the
                # cone-adding branch so attribution stays exact.
                delay_width._note_rescue("nameform_loopbrk", name, _nfk,
                             global_signal_map)
                fo4_state._DIAG_LOOPBRK_MADE[0] += 1
                return (0.0, [_make_stage(
                    0.0, "LoopBreak", signal=name,
                    stop={"cls": "LOOPBRK", "raw": name,
                          "line": "nameform-fold-loop"})])
            if _foldst in ("arrayrow", "nohit", "ambiguous"):
                fo4_state._DIAG_FOLD_RESIDUAL[_foldst] = \
                    fo4_state._DIAG_FOLD_RESIDUAL.get(_foldst, 0) + 1
            # B (precise): a struct flop's Q side has no key of its own,
            # only <base>_nx.<field>. That key EXISTING proves this is a
            # flop-Q boundary, so stop correctly and let cli bill the FF
            # launch -- exactly what the `_dpin` rung does with its suffix.
            _nxk = (delay_width._miss_rescue_nx(name, global_signal_map)
                    or (delay_width._miss_rescue_nx(norm_name, global_signal_map)
                        if norm_name and norm_name != name else None))
            if _nxk:
                delay_width._note_rescue("nx_qpin", name, _nxk, global_signal_map)
                delay_w31._diag_record_outcome("qpin-boundary", name)
                result = (0.0, [_make_stage(0.0, "Startpoint", signal=name,
                                            stop={"cls": "QPIN",
                                                  "flop_key": _nxk,
                                                  "raw": name})])
                delay_memo._memo_store_x(memo, name, result, current_path, _depth)
                return result
            # A (conservative): a loop body reads x[n-1] while the array's
            # registration carries the UNDECREMENTED SYMBOLIC x[n]. Strip
            # the arithmetic to the leading identifier and accept ONLY an
            # exact existing key; then WALK it, so the loop-carried cone is
            # billed instead of cut.
            _symk = delay_width._miss_rescue_symbolic(norm_name if norm_name else name,
                                          global_signal_map)
            if _symk:
                if delay_memo._M2_ON:
                    delay_memo._m2_site(13)
                if _symk in current_path:
                    # The symbolic key IS the signal being walked: this is
                    # a LOOP-CARRIED self-reference (`acc[w] = acc[w-1] +
                    # ...`), which is a loop cut, not an unresolved name.
                    # Same 0.0 billing as the truncation it replaces -- the
                    # gain is that it stops being counted as a suspect
                    # unresolved site and reads as what it is.
                    delay_width._note_rescue("symbolic_loopbrk", name, _symk,
                                 global_signal_map)
                    fo4_state._DIAG_LOOPBRK_MADE[0] += 1
                    return (0.0, [_make_stage(
                        0.0, "LoopBreak", signal=name,
                        stop={"cls": "LOOPBRK", "raw": name,
                              "line": "symbolic-index-loop"})])
                delay_width._note_rescue("symbolic_index", name, _symk,
                             global_signal_map)
                current_path.add(name)
                try:
                    _sd, _sst = _w4_walk_signal(
                        _symk, global_signal_map[_symk], ctx, _depth + 1)
                finally:
                    current_path.discard(name)
                result = (_sd, delay_width._with_signal(_sst, name))
                delay_memo._memo_store_x(memo, name, result, current_path, _depth)
                return result

        # [DIAG] EPSILON refined lookup-miss classifier (A3; log-only -- the
        # Startpoint truncation below is unchanged). Raw QPIN was handled above;
        # here the refined probes classify bracket/struct-field flop-Q reads as
        # QPIN and input reads as STARTPOINT ahead of NAMEFORM (fixture ground
        # truth: tests/rtl/f1_nameform_q.sv). The delta-baseline class is kept
        # per-miss in the migration table for real-design comparability.
        _disp_name = name if _plain_lit_sel else ((get_node_name(node, use_orig=True) or name) if (name and '[' in name) else name)
        _cls = None
        if name:
            try:
                _old = delay_memo._classify_miss_old(_disp_name)
                _cls = delay_width._classify_miss_new(name, global_signal_map)
                delay_memo._diag_record_migration(_old, _cls)
                delay_memo._diag_record_miss(_cls, _disp_name, _disp_name, global_signal_map)
            except Exception as _e:  # diagnostics must never kill the run
                fo4_state._DIAG_EMIT_ERRORS[0] += 1
                if not fo4_state._DIAG_EMIT_ERR_FIRST:
                    fo4_state._DIAG_EMIT_ERR_FIRST.append(
                        f"classify({_disp_name!r}): {_e!r}")

        safe_name = _disp_name if _disp_name else "[unnamed]"
        # W6a-C1 stop_class: STARTPOINT-classified misses are TOP INPUT reads
        # (setup-only, correct today); everything else is a TRUNCATION. The
        # refined ladder verdict rides along as ladder_cls for DIAG exposure
        # (a ladder_cls of QPIN here = the deferred :QPIN-ladder numeric item).
        _sc = "INPUT_PORT" if _cls == "STARTPOINT" else "TRUNCATION"
        # ITEM-2 (a)/(b): record what the walk DID, not what the ladder
        # guessed. TRUNCATION cuts the cone above this leaf, so the
        # endpoint's total is UNDER-reported -- that class gets a named
        # roster (full name / scope / endpoint) and a LOUD line.
        delay_w31._diag_record_outcome(
            "input-port" if _sc == "INPUT_PORT" else "truncation",
            safe_name, _cls, global_signal_map, _foldst)
        result = (0.0, [_make_stage(0.0, "Startpoint", signal=safe_name,
                                    stop={"cls": _sc, "raw": safe_name,
                                          "ladder_cls": _cls})])
        if name: delay_memo._memo_store_x(memo, name, result, current_path, _depth)
        return result

    if kind == "ConditionalExpression":
        def _self_q(_arm):
            return delay_width._is_self_q_expr(_arm, ctx.current_path)

        _sh = analyze_root_self_hold(node, _self_q)
        if _depth == 0 and _sh is not None and _sh["kind"] == "sync_clear_hold":
            _saved_icg = ctx.in_icg_en
            _saved_memo = ctx.memo
            _saved_wmemo = ctx.wmemo
            ctx.in_icg_en = True
            ctx.memo = {}
            ctx.wmemo = {}
            try:
                clr_d, clr_st = calculate_tree_delay(_sh["clear"], ctx, _depth + 1)
                en_d, en_st = calculate_tree_delay(_sh["enable"], ctx, _depth + 1)
            finally:
                ctx.in_icg_en = _saved_icg
                ctx.memo = _saved_memo
                ctx.wmemo = _saved_wmemo
            d_d, d_st = calculate_tree_delay(_sh["data"], ctx, _depth + 1)
            if delay_memo._is_const_only(clr_st) and delay_memo._is_const_only(en_st) and delay_memo._is_const_only(d_st):
                return (0.0, [_make_stage(0.0, "Const/Param", signal="[const-?:]")])
            clr_d = max(0.0, clr_d)
            en_d = max(0.0, en_d)
            d_d = max(0.0, d_d)
            _en_inv = bool(_sh.get("enable_inverted", False))
            if _en_inv:
                en_d = en_d + 0.5
                en_st = list(en_st) + [_make_stage(0.5, "Unary LogNot", signal="!en")]
            fo4_state._ENPIN_EVENT[0] += 1
            if (clr_d > d_d
                    or (clr_d == d_d and delay_memo._is_const_only(d_st) and not delay_memo._is_const_only(clr_st))):
                data_base_d, data_base_st = clr_d, clr_st
            else:
                data_base_d, data_base_st = d_d, d_st
            data_total = data_base_d + fo4_state.MUX_DELAY
            data_out = list(data_base_st)
            data_out.append(_make_stage(fo4_state.MUX_DELAY, "Mux2:1 (sync-clr)",
                                        signal=LazySignal(delay_width._sig_ternary, node)))
            if (clr_d > en_d
                    or (clr_d == en_d and delay_memo._is_const_only(en_st) and not delay_memo._is_const_only(clr_st))):
                en_base_d, en_base_st = clr_d, clr_st
            else:
                en_base_d, en_base_st = en_d, en_st
            en_total = en_base_d + 1.0
            _clr_lbl = "clr" if _sh.get("clear_on_true", True) else "!clr"
            _en_lbl = "!en" if _en_inv else "en"
            en_out = list(en_base_st)
            en_out.append(_make_stage(1.0, "Or (icg-en)", signal=f"{_clr_lbl} || {_en_lbl}"))
            if data_total >= en_total:
                return (data_total, data_out)
            return (en_total, en_out)

        if _sh is None or (_sh["kind"] == "sync_clear_hold" and _depth > 0):
            _tchain = delay_scc_prep._flatten_priority_ternary(node, _self_q) if _sh is None else None
            if _tchain is not None:
                _sel_nodes, _data_nodes = _tchain
                _n_arms = len(_data_nodes)
                _c_ssa_m = ctx.signed_ssa_memo.setdefault(ctx.ssa_frame_ids[-1], {}) if ctx.ssa_frame_ids else None
                _c_sgn_lu = delay_width._make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo, ssa_memo=_c_ssa_m)
                _tchain_sgn = _eff_ctx_signed and all(
                    infer_signedness(_d, signed_lookup=_c_sgn_lu) is Signedness.SIGNED
                    for _d in _data_nodes
                )
                _sel_chains = [calculate_tree_delay(s, ctx, _depth + 1) for s in _sel_nodes]
                _data_chains = [calculate_tree_delay(d, ctx, _depth + 1, _ctx_signed=_tchain_sgn) for d in _data_nodes]
                if (all(delay_memo._is_const_only(st) for _, st in _sel_chains)
                        and all(delay_memo._is_const_only(st) for _, st in _data_chains)):
                    return (0.0, [_make_stage(0.0, "Const/Param", signal="[const-?:]")])

                _strict_width_fn = delay_width._make_strict_width_fn(global_signal_map, elaborator_inst_map)

                if (not any(delay_width._has_incomplete_stop(_st) for _, _st in _sel_chains + _data_chains)
                        and prove_mutually_exclusive_predicates(
                            _sel_nodes, _ast_equal,
                            const_map=delay_width._safe_param_map(),
                            width_fn=_strict_width_fn,
                            signed_fn=lambda _e, _lu=_c_sgn_lu: infer_signedness(_e, signed_lookup=_lu))):
                    _cands = [(max(0.0, d), 1, i, st) for i, (d, st) in enumerate(_data_chains)]
                    _cands.extend((max(0.0, d), 0, i, st) for i, (d, st) in enumerate(_sel_chains))
                    _wd, _is_d, _wi, _wst = max(
                        _cands,
                        key=lambda t: (t[0], 0 if delay_memo._is_const_only(t[3]) else 1, t[1], -t[2]),
                    )
                    _md = max(1, _log2_ceil(_n_arms)) * fo4_state.MUX_DELAY
                    out = list(_wst)
                    out.append(_make_stage(_md, f"Mux {_n_arms}:1 (decoded)",
                                           signal=LazySignal(delay_width._sig_ternary, node)))
                    return (_wd + _md, out)

                _sel_ds = [max(0.0, d) for d, _ in _sel_chains]
                _data_ds = [max(0.0, d) for d, _ in _data_chains]
                _tot_d, _mode, _widx, _wis = priority_mux_envelope(
                    _sel_ds, _data_ds, mux_delay=fo4_state.MUX_DELAY, gate_delay=1.0
                )
                _bd, _bst = _sel_chains[_widx] if _wis else _data_chains[_widx]
                if delay_memo._is_const_only(_bst):
                    _env_g_pen = 0.0
                    _env_d_pen = {}
                    if _mode == "priority-env":
                        _gl = max(1, (max(2, len(_sel_ds)) - 1).bit_length())
                        _ml = max(1, (_n_arms - 1).bit_length())
                        _env_g_pen = _gl * 1.0 + _ml * fo4_state.MUX_DELAY
                        _ord = sorted(((d, -k, k) for k, d in enumerate(_data_ds)), reverse=True)
                        for _rk, (_dv, _nk, _ok) in enumerate(_ord):
                            _env_d_pen[_ok] = min(_rk + 1, _n_arms - 1) * fo4_state.MUX_DELAY
                    _nc_cands = []
                    for _i, (_cd, _cst) in enumerate(_sel_chains):
                        if not delay_memo._is_const_only(_cst):
                            _cd0 = max(0.0, _cd)
                            _pen = (
                                ((_i + 1) * fo4_state.MUX_DELAY)
                                if _mode == "priority"
                                else max(_env_g_pen, (_i + 1) * fo4_state.MUX_DELAY)
                            )
                            _hit = 1 if abs((_cd0 + _pen) - _tot_d) <= 1e-9 else 0
                            _nc_cands.append((_hit, 1, _cd0 + _pen, _cd0, -_i, _cst))
                    for _i, (_cd, _cst) in enumerate(_data_chains):
                        if not delay_memo._is_const_only(_cst):
                            _cd0 = max(0.0, _cd)
                            _pen = (min(_i + 1, _n_arms - 1) * fo4_state.MUX_DELAY) if _mode == "priority" else _env_d_pen.get(_i, 0.0)
                            _hit = 1 if abs((_cd0 + _pen) - _tot_d) <= 1e-9 else 0
                            _nc_cands.append((_hit, 0, _cd0 + _pen, _cd0, -_i, _cst))
                    if _nc_cands:
                        _pick = max(_nc_cands)
                        _bd, _bst = _pick[3], _pick[5]
                _bd = max(0.0, _bd)
                _sd = round(max(0.0, _tot_d - _bd), 6)
                out = list(_bst)
                out.append(_make_stage(_sd, f"Mux {_n_arms}:1 ({_mode})",
                                       signal=LazySignal(delay_width._sig_ternary, node)))
                return (_bd + _sd, out)

        _t_ssa_m = ctx.signed_ssa_memo.setdefault(ctx.ssa_frame_ids[-1], {}) if ctx.ssa_frame_ids else None
        _t_sgn_lu = delay_width._make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo, ssa_memo=_t_ssa_m)
        _t_sgn = _eff_ctx_signed and (
            infer_signedness(node.get("left"), signed_lookup=_t_sgn_lu) is Signedness.SIGNED
            and infer_signedness(node.get("right"), signed_lookup=_t_sgn_lu) is Signedness.SIGNED
        )
        l_d, l_st = calculate_tree_delay(node.get("left"), ctx, _depth + 1, _ctx_signed=_t_sgn)
        _m3l = delay_memo._m3_kid() if delay_memo._M3_ON else None
        r_d, r_st = calculate_tree_delay(node.get("right"), ctx, _depth + 1, _ctx_signed=_t_sgn)
        _m3r = delay_memo._m3_kid() if delay_memo._M3_ON else None
        if delay_memo._M3_ON: _m3w = None; _m3ix = [_m3l, _m3r]

        cond_d, cond_st = -1.0, []
        _direct_icg = (_sh is not None and _sh["kind"] == "direct")
        if _direct_icg:
            _saved_icg = ctx.in_icg_en
            _saved_memo = ctx.memo
            _saved_wmemo = ctx.wmemo
            ctx.in_icg_en = True
            ctx.memo = {}
            ctx.wmemo = {}
        try:
            for k, v in node.items():
                if k in ("left", "right", "kind", "operator", "operatorToken"): continue
                if isinstance(v, synth_ir.AST_NODE_TYPES):
                    d, st = calculate_tree_delay(v, ctx, _depth + 1)
                    if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
                    if d > cond_d:
                        cond_d, cond_st = d, st
                        if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()
                elif isinstance(v, list):
                    for item in v:
                        if isinstance(item, synth_ir.AST_NODE_TYPES):
                            d, st = calculate_tree_delay(item, ctx, _depth + 1)
                            if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
                            if d > cond_d:
                                cond_d, cond_st = d, st
                                if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()
        finally:
            if _direct_icg:
                ctx.in_icg_en = _saved_icg
                ctx.memo = _saved_memo
                ctx.wmemo = _saved_wmemo

        cond_d = max(0.0, cond_d)
        # All-const ternary -> compile-time constant.
        if delay_memo._is_const_only(cond_st) and delay_memo._is_const_only(l_st) and delay_memo._is_const_only(r_st):
            return (0.0, [_make_stage(0.0, "Const/Param", signal="[const-?:]")])
        op_delay = fo4_state.MUX_DELAY
        _mux_label = "Mux2:1"
        # C1 (step-10): EN-pin canonical. A recirculating ENABLE mux
        # `en ? d : q` / `en ? q : d` whose non-selected arm is the register's
        # OWN Q is a flop enable (synth -> FF enable pin, 0 combinational mux
        # delay), NOT a data mux -- same as an `if(en) q<=d` skeleton. Detect:
        # an arm reads name X and X's `_dpin` is the endpoint being computed.
        # current_path is SEEDED with the root endpoint (cli sets it to
        # {signal_name}) and a Q read never descends into a `_dpin` (the FF
        # boundary stops at a Startpoint), so `X_dpin in current_path` holds
        # IFF X is THIS root's own register -> zero false-positive on genuine
        # data muxes (arm != self) and cross-flop muxes (a DIFFERENT flop's Q,
        # whose _dpin is not in current_path). Billing a genuine data mux 0
        # would UNDER-count (dangerous), so the gate is deliberately strict.
        # W24-B (ledger 46.1b): the `in ctx.current_path` test below is
        # itself one of the DFS-stack membership tests DepSet records into
        # TESTED, so it now doubles as the dependency memo's own M1 guard
        # (see the identifier branch's docstring) -- _ENPIN_EVENT is kept
        # as a diagnostic counter only (fo4_state._DIAG_M1_SKIP no longer
        # gates any memo write on it).
        for _arm in (node.get("left"), node.get("right")):
            _an = _arm
            for _ in range(6):
                if isinstance(_an, synth_ir.AST_NODE_TYPES) and _an.get("kind") == "ParenthesizedExpression":
                    _an = _an.get("expression") or _an.get("expr") or {}
                else:
                    break
            if isinstance(_an, synth_ir.AST_NODE_TYPES) and _an.get("kind") in (
                    "IdentifierName", "IdentifierSelectName",
                    "MemberAccessExpression", "ScopedName"):
                _xn = extract_single_name(_an)
                if delay_memo._M2_ON and _xn:
                    delay_memo._m2_site(14)
                if _xn and (_xn + "_dpin") in ctx.current_path:
                    op_delay = 0.0
                    _mux_label = "Mux2:1 (en-pin)"
                    fo4_state._ENPIN_EVENT[0] += 1   # M1: context-dependent billing fired
                    break
        candidates = [(cond_d, cond_st), (l_d, l_st), (r_d, r_st)]
        max_d, max_st = max(candidates, key=lambda x: x[0])
        _raw_t_d = max_d + op_delay
        if (_mux_label == "Mux2:1"
                and not delay_width._has_incomplete_stop(cond_st)
                and not delay_width._has_incomplete_stop(l_st)
                and not delay_width._has_incomplete_stop(r_st)):
            _t_sgn_fn = delay_width._make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo)
            _t_sw = delay_width._make_strict_width_fn(global_signal_map, elaborator_inst_map)
            _abs_pair = match_unsigned_abs_diff(
                node, _ast_equal,
                signed_fn=lambda _n: infer_signedness(_n, signed_lookup=_t_sgn_fn),
            )
            if _abs_pair is not None:
                _xa, _xb = _abs_pair
                _wa, _wb = _t_sw(_xa), _t_sw(_xb)
                if isinstance(_wa, int) and isinstance(_wb, int) and _wa > 0 and _wb > 0:
                    _aw = max(_wa, _wb)
                    _ad, _ast = calculate_tree_delay(_xa, ctx, _depth + 1)
                    _bd, _bst = calculate_tree_delay(_xb, ctx, _depth + 1)
                    _ad, _bd = max(0.0, _ad), max(0.0, _bd)
                    _base_d, _base_st = (_ad, _ast) if _ad >= _bd else (_bd, _bst)
                    _step_d = max(delay_memo.op_fo4("-", _aw), delay_memo.op_fo4("<", _aw)) + fo4_state.MUX_DELAY
                    if _base_d + _step_d < _raw_t_d:
                        _out = list(_base_st)
                        _out.append(_make_stage(_step_d, "AbsDiff (unsigned)", bit_width=_aw,
                                                signal=LazySignal(delay_width._sig_ternary, node)))
                        return (_base_d + _step_d, _out)
            _fac = match_factored_add_mux(node, _ast_equal)
            if _fac is not None:
                _fop, _fsel, _fbase, _fa, _fb = _fac
                _fw = _t_sw(node)
                if _fw is None:
                    _fws = [_t_sw(_x) for _x in (_fbase, _fa, _fb)]
                    _fws = [x for x in _fws if isinstance(x, int) and x > 0]
                    _fw = max(_fws) if _fws else None
                if isinstance(_fw, int) and _fw > 0:
                    _bsd, _bsst = calculate_tree_delay(_fbase, ctx, _depth + 1)
                    _sd, _sst = calculate_tree_delay(_fsel, ctx, _depth + 1)
                    _fad, _fast = calculate_tree_delay(_fa, ctx, _depth + 1)
                    _fbd, _fbst = calculate_tree_delay(_fb, ctx, _depth + 1)
                    _bsd, _sd = max(0.0, _bsd), max(0.0, _sd)
                    _fad, _fbd = max(0.0, _fad), max(0.0, _fbd)
                    _mc_d, _mc_st = max((_sd, _sst), (_fad, _fast), (_fbd, _fbst), key=lambda t: t[0])
                    _mux_tot_d = _mc_d + fo4_state.MUX_DELAY
                    _op_d = delay_memo.op_fo4(_fop, _fw)
                    _fac_tot = max(_bsd, _mux_tot_d) + _op_d
                    if _fac_tot < _raw_t_d:
                        if _bsd >= _mux_tot_d:
                            _out = list(_bsst)
                            _out.append(_make_stage(_op_d, f"AddMuxFactor ({_fop})", bit_width=_fw,
                                                    signal=LazySignal(delay_width._sig_ternary, node)))
                        else:
                            _out = list(_mc_st)
                            _out.append(_make_stage(fo4_state.MUX_DELAY, "Mux2:1 (factored)",
                                                    signal=LazySignal(delay_width._sig_ternary, node)))
                            _out.append(_make_stage(_op_d, f"AddMuxFactor ({_fop})", bit_width=_fw,
                                                    signal=LazySignal(delay_width._sig_ternary, node)))
                        return (_fac_tot, _out)
        if delay_memo._M3_ON: delay_memo._m3_mark_ternary(candidates, (_m3w, _m3l, _m3r), _m3ix)
        # Predicate/branch snippet, deferred (C1a): _sig_ternary locates the
        # predicate via the standard 'predicate' field and unwraps a
        # ConditionalPredicate to its first expr, exactly as this site used to.
        sig = LazySignal(delay_width._sig_ternary, node)
        out = list(max_st)
        out.append(_make_stage(op_delay, _mux_label, signal=sig))
        return (_raw_t_d, out)

    if kind == "ArtificialPopcount":
        # Synth from walker for accumulator-style for-loop popcount patterns.
        # Delay = Dadda 3:2 CSA + CPA (upper-bounded by layered log2(N)*add(W))
        # where W is the accumulator's bit-width (resolved via elaborator).
        # W23-LOOPFORM round-3: "module:var" site id if a capped popcount
        # unroll fed this node (ast_extract's popcount unroller stamps
        # `__capped` on this exact synthetic dict, same convention as
        # ArtificialMux's __capped, V2a) -- tagged onto the minted Popcount
        # Tree stage below so the printed row carries ` [UNROLL-CAP]` even
        # though there is no ArtificialMux container to stamp.
        _capped_site = node.get("__capped")
        ops = node.get("operands", []) or []
        n = len(ops)
        lhs_ref = node.get("lhs_ref", {})
        lhs_name = extract_single_name(lhs_ref) if isinstance(lhs_ref, synth_ir.AST_NODE_TYPES) else ""
        width = _svcs.get_bit_width_from_elaborator(elaborator_inst_map, lhs_name) if lhs_name else 1
        if width <= 1:
            # W-2 (ruled): the accumulator's DECLARED width via the R3
            # fallback (funnel site "acc") -- for(i) sum += x[i] performs
            # every add at sum's declared width. The count-capacity floor
            # is kept inside a max() so the wave stays UP-only even where
            # a declaration is NARROWER than the capacity bound.
            cap = max(1, _log2_ceil(n + 1) or 1)
            _fbw = None
            if lhs_name:
                _fbw, _fbk = delay_width._r3_width_fallback(lhs_name, "acc")
            if _fbw:
                width = max(_fbw, cap)
                _r3d = fo4_state._DIAG_R3
                _r3d["acc_fixed"] += 1
                if _fbk == "bare-unique":
                    _r3d["bare_fixed"] += 1
                elif _fbk == "member-unique":
                    _r3d["member_fixed"] += 1
                if len(_r3d["samples"]) < 8:
                    _r3d["samples"].append(("popcount-acc", lhs_name, width))
            else:
                # Fallback: at least enough bits to count up to N.
                width = cap
        worst_d, worst_st = -1.0, []
        pop_chains = []
        if delay_memo._M3_ON: _m3w = None; _m3ix = []
        for op in ops:
            d, st = calculate_tree_delay(op, ctx, _depth + 1)
            pop_chains.append((d, st))
            if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
            if (d > worst_d
                    or (d == worst_d and delay_memo._is_const_only(worst_st) and not delay_memo._is_const_only(st))):
                worst_d, worst_st = d, st
                if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()
        for _gc in (node.get("guard_conds") or ()):
            if isinstance(_gc, synth_ir.AST_NODE_TYPES):
                _gd, _gst = calculate_tree_delay(_gc, ctx, _depth + 1)
                if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
                if (_gd > worst_d
                        or (_gd == worst_d and delay_memo._is_const_only(worst_st) and not delay_memo._is_const_only(_gst))):
                    worst_d, worst_st = _gd, _gst
                    if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()
        worst_d = max(0.0, worst_d)
        if not worst_st:
            worst_st = [_make_stage(0.0, "Empty", signal="[empty popcount]")]
        acc_op = node.get("acc_op", "+")
        if acc_op == "+" and n >= 1:
            _pop_sgn = delay_width._make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo)
            _all_1b = True
            for _pop_op in ops:
                if infer_signedness(_pop_op, signed_lookup=_pop_sgn) is not Signedness.UNSIGNED:
                    _all_1b = False
                    break
                if delay_width._is_proven_1b(_pop_op, elaborator_inst_map):
                    continue
                _pw = delay_width._node_width(_pop_op, global_signal_map, elaborator_inst_map)
                if _pw != 1 or fo4_state._LAST_NODE_WIDTH_DEFAULTED[0]:
                    _all_1b = False
                    break
            if _all_1b:
                _cap_w = max(1, n.bit_length())
                if width > _cap_w:
                    width = _cap_w
        per_layer = delay_memo.op_fo4(acc_op, width)
        _used_csa = False
        _csa_lv = 0
        if acc_op in ("+", "-") and n >= 2 and not node.get("no_csa"):
            _arrs = [max(0.0, d) for d, _ in pop_chains]
            _csa_tot, _csa_lv, _used_csa = dadda_csa_cpa_delay(_arrs, width, delay_memo.op_fo4("+", width))
        if _used_csa:
            layer_delay = round(max(0.0, _csa_tot - worst_d), 6)
            if acc_op == "+":
                _pl = f"Popcount CSA({_csa_lv})+CPA {n}-op"
                _ps = f"popcount({lhs_name})"
            else:
                _pl = f"Accum CSA({_csa_lv})+CPA {n}-op (-)"
                _ps = f"accum({lhs_name})"
        else:
            if node.get("serial_acc") and n >= 2:
                layers = n - 1
            else:
                layers = max(1, _log2_ceil(n)) if n >= 2 else 1
            layer_delay = layers * per_layer
            if acc_op == "+":
                _pl = f"Popcount Tree {n}-op"
                _ps = f"popcount({lhs_name})"
            elif acc_op == "-":
                _pl = f"Accum Tree {n}-op (-)"
                _ps = f"accum({lhs_name})"
            else:
                _pl = f"Product Tree {n}-op"
                _ps = f"accum({lhs_name})"
        out = list(worst_st)
        out.append(_make_stage(layer_delay, _pl,
                               bit_width=width, signal=_ps, capped=_capped_site))
        if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
        return (worst_d + layer_delay, out)

    if kind == "ArtificialMux":
        branches = node.get("branches")
        selects = node.get("selects", [])
        if branches is None:
            branches = node.get("operands", [])
            selects = []
        # W23-LOOPFORM: "module:var" site id if a capped unroll loop fed this
        # container's branches (ast_extract.register_assignment stamps
        # `__capped` on the ArtificialMux at the cap-hit site); None
        # otherwise. Consumed at the priority/decoded/case label sites below
        # (stamped onto the STAGE as an underscore key, never into the
        # `operator` label string itself).
        _capped_site = node.get("__capped")

        # W8 LDE_MUX_TRACE (opt-in, env-gated; zero effect when unset):
        # complete per-emission record, uncapped, undeduped. Matches on the
        # registration-stamped key/module or on ANY branch identifier; every
        # exit of this dispatcher reports its verdict through _mt().
        _mt = None
        if fo4_state._MUX_TRACE:
            _pat = fo4_state._MUX_TRACE
            _tkey = node.get("__trace_key") or ""
            _tmod = node.get("__trace_mod") or ""
            _bidents = [mux_trace_idents(_b) for _b in branches]
            if (_pat in _tkey or _pat in _tmod
                    or any(_pat in _i for _bi in _bidents for _i in _bi)):
                import sys as _ts
                _torig = node.get("branch_origins") or []

                def _mt(verdict, levels=None, layer_delay=None):
                    print("[MUX-TRACE][EMIT] module=%r key=%r psig=%s "
                          "branches=%d selects=%d select_kinds=%r "
                          "compound_op=%r is_case=%s case_q=%r verdict=%s "
                          "levels=%s layer_delay=%s"
                          % (_tmod, _tkey, node.get("__trace_psig"),
                             len(branches), len(selects),
                             [(_sl.get("kind") if isinstance(_sl, synth_ir.AST_NODE_TYPES)
                               else "?") for _sl in selects],
                             node.get("compound_op"),
                             bool(node.get("is_case")),
                             node.get("case_qualifier"), verdict,
                             levels, layer_delay), file=_ts.stderr)
                    for _bi2, _b2 in enumerate(branches):
                        print("[MUX-TRACE][EMIT]   br[%d] origin=%s kind=%s "
                              "idents=%s"
                              % (_bi2,
                                 (_torig[_bi2] if _bi2 < len(_torig)
                                  else "?"),
                                 (_b2.get("kind") if isinstance(_b2, synth_ir.AST_NODE_TYPES)
                                  else "?"),
                                 _bidents[_bi2]), file=_ts.stderr)

        # Fix B: identical-branch collapse. If every branch resolves to the
        # same driver, there is no real multiplexing -- it is one source
        # showing up N times due to generate-for unrolling. Return the single
        # branch's delay with no mux overhead.
        # Uniqueness key: (kind, name | const_value | snippet) -- pure name
        # alone is too coarse for literal branches, where every literal has
        # empty name. We add the const value (or operand snippet) so '1'b0
        # and '1'b1 don't collapse together.
        def _branch_key(b):
            if not isinstance(b, synth_ir.AST_NODE_TYPES): return ("", str(b))
            k = b.get("kind", "")
            nm = extract_single_name(b)
            # Structural key (was the first-leaf `nm`): N accumulator branches
            # `prev | (mask & data[i])` all share first leaf `prev` and were
            # wrongly collapsed; their _canonical_ast differs in `data[i]` so
            # they no longer collapse, while genuinely identical generate-unroll
            # branches still serialize identically and still collapse. Literal
            # branches (nm == "") keep their existing const / _keying paths
            # untouched.
            if nm: return (k, _canonical_ast(b, _memo=fo4_state._NODE_CANON_CACHE))
            cv = _eval_const_int(b)
            if cv is not None: return (k, f"#{cv}")
            # _keying=True: skip compound rendering so this uniqueness key (which
            # drives the identical-branch mux collapse) is provably unaffected by
            # the display-only compound-snippet change.
            return (k, delay_width._operand_snippet(b, _keying=True))
        _opt_hold_on = bool(node.get("__opt_implicit_hold"))
        if _opt_hold_on:
            _hold_par = node.get("__opt_hold_parent")
            if _hold_par and (delay_w31._HOLD_PAR_ACTIVE + _hold_par) in current_path:
                _opt_hold_on = False
        _hp_tok = None
        _is_hp = node.get("__opt_is_hold_parent")
        if isinstance(_is_hp, str) and _is_hp:
            _cand_hp = delay_w31._HOLD_PAR_ACTIVE + _is_hp
            if not set.__contains__(current_path, _cand_hp):
                _hp_tok = _cand_hp

        def _calc_hp(_expr, _d_next, _cs=None):
            if _hp_tok is not None:
                current_path.add(_hp_tok)
                try:
                    return (calculate_tree_delay(_expr, ctx, _d_next) if _cs is None
                            else calculate_tree_delay(_expr, ctx, _d_next, _ctx_signed=_cs))
                finally:
                    current_path.discard(_hp_tok)
            return (calculate_tree_delay(_expr, ctx, _d_next) if _cs is None
                    else calculate_tree_delay(_expr, ctx, _d_next, _ctx_signed=_cs))

        if len(branches) > 1 and not _opt_hold_on:
            _bk0 = _branch_key(branches[0])
            if all(_branch_key(b) == _bk0 for b in branches[1:]):
                if _mt: _mt("identical-branch-collapse")
                _cd, _cst = _calc_hp(branches[0], _depth + 1, _eff_ctx_signed)
                # W23-LOOPFORM verifier fix V2a: a capped loop whose minted
                # arms are STRUCTURALLY identical (e.g. `x = c ? a : x` with
                # no lane index inside the ternary) collapses here with NO
                # mux stage at all -- the `_capped` tag normally carried by
                # the priority/decoded stage (below) never gets a chance to
                # fire, so the in-report scan (cli.py) would silently miss
                # it. Stamp the FIRST stage of the collapsed chain instead;
                # an empty chain (nothing to tag) is fine -- V2b's name-
                # based fallback in cli.py still reaches the site.
                if _capped_site and _cst:
                    _cst = [dict(_cst[0], _capped=_capped_site)] + list(_cst[1:])
                return (_cd, _cst)

        all_chains = []  # [(d, st), ...] across branches+selects
        worst_d, worst_st = -1.0, []
        if delay_memo._M3_ON: _m3w = None; _m3ix = []
        _tstack_top = fo4_state._TAINT_STACK[-1] if fo4_state._TAINT_STACK else None
        _seq_ne = node.get("__seq_non_else")
        _seq_lhs = fo4_state._W4_LHS[0]
        _do_seq_chain = (
            bool(_seq_ne)
            and ctx.scc_step is None
            and len(branches) <= 16
            and not node.get("is_case")
            and not node.get("compound_op")
            and bool(_seq_lhs)
            and ('[' in _seq_lhs or '.' in _seq_lhs)
            and node is fo4_state._W4_RHS_ROOT[0]
            and _seq_lhs in current_path
        )
        _pre_br_tested = set(_tstack_top[1]) if _tstack_top is not None else None
        _seq_ne_set = set(_seq_ne) if _do_seq_chain else ()
        _seq_lhs_norm = (
            _normalize_brackets(_seq_lhs) if (_do_seq_chain and '[' in _seq_lhs) else _seq_lhs
        )
        _run_sv = None
        for _bi, op in enumerate(list(branches)):
            _seq_prev = None
            _seq_tok = None
            if (_do_seq_chain and _run_sv is not None and _bi in _seq_ne_set
                    and delay_scc_prep._ast_mentions_signal(op, _seq_lhs, _seq_lhs_norm, ctx.seq_self_ref_memo)):
                ctx.agg_self_seq += 1
                _seq_tok = ("<seq-self-v>", _seq_lhs, ctx.agg_self_seq)
                _seq_prev = ctx.seq_self_active
                if _seq_prev is not None:
                    current_path.discard(_seq_prev[1])
                ctx.seq_self_active = (_seq_lhs_norm, _seq_tok, _run_sv)
                current_path.add(_seq_tok)
            try:
                d, st = _calc_hp(op, _depth + 1, _eff_ctx_signed)
            finally:
                if _seq_tok is not None:
                    current_path.discard(_seq_tok)
                    ctx.seq_self_active = _seq_prev
                    if _seq_prev is not None:
                        current_path.add(_seq_prev[1])
            all_chains.append((d, st))
            if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
            if d > worst_d:
                worst_d, worst_st = d, st
                if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()
            if (_do_seq_chain and _tstack_top is not None and not _tstack_top[2]
                    and (_run_sv is None or d > _run_sv[0])):
                if delay_memo._M3_ON and delay_memo._M3_STACK:
                    _fr_m3 = delay_memo._M3_STACK[-1]
                    _k_m3 = _fr_m3[1][_m3ix[-1]] if _m3ix else None
                    _r_m3 = (
                        frozenset(_fr_m3[0] | (_k_m3[0] if _k_m3 is not None else ())),
                        frozenset(_fr_m3[5] | (_k_m3[1] if _k_m3 is not None else ())),
                    )
                else:
                    _r_m3 = None
                _run_sv = (
                    d, st, frozenset(_tstack_top[0]), frozenset(_tstack_top[1]),
                    _r_m3, max(0, _tstack_top[3] - _depth),
                    delay_width._extract_stage_sigs(st, skip_cp=current_path),
                )
        _branch_hit_cp = False
        if _pre_br_tested is not None:
            _br_new = _tstack_top[1] - _pre_br_tested
            if _br_new:
                _branch_hit_cp = any(set.__contains__(current_path, _t) for _t in _br_new)
        for op in list(selects):
            d, st = _calc_hp(op, _depth + 1, False)
            all_chains.append((d, st))
            if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
            if d > worst_d:
                worst_d, worst_st = d, st
                if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()
        _seen_sel_ids = {id(op) for op in selects}
        for op in (node.get("__loop_jump_conds") or ()):
            if not isinstance(op, synth_ir.AST_NODE_TYPES) or id(op) in _seen_sel_ids:
                continue
            _seen_sel_ids.add(id(op))
            d, st = _calc_hp(op, _depth + 1, False)
            all_chains.append((d, st))
            if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
            if (d > worst_d
                    or (d == worst_d and delay_memo._is_const_only(worst_st) and not delay_memo._is_const_only(st))):
                worst_d, worst_st = d, st
                if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()
        worst_d = max(0.0, worst_d)
        if not worst_st:
            worst_st = [_make_stage(0.0, "Empty", signal="[empty mux]")]

        # All-constant mux folds to a constant (no mux logic at runtime).
        if all_chains and all(delay_memo._is_const_only(st) for _, st in all_chains):
            if _mt: _mt("all-const-fold")
            return (0.0, [_make_stage(0.0, "Const/Param", signal="[const-mux]")])

        # P0.2: a 1-branch (or 0-branch) ArtificialMux has no actual mux structure,
        # except when it represents a conditional range-slice write over an existing parent value.
        if len(branches) <= 1:
            if (len(branches) == 1 and selects
                    and _opt_hold_on
                    and not node.get("compound_op")
                    and not node.get("is_case")):
                layer_delay = fo4_state.MUX_DELAY
                label = "Mux 2:1 (priority)"
                out = list(worst_st)
                _sig = LazySignal(delay_width._mux_signal, selects, branches, label)
                out.append(_make_stage(layer_delay, label, signal=_sig, capped=_capped_site))
                if _mt: _mt("priority:" + label, 1, layer_delay)
                if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
                return (worst_d + layer_delay, out)
            if _mt: _mt("single-branch")
            if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
            return (worst_d, list(worst_st))

        # OR-reduction: all branches are constants of two values, minority count == 1.
        if len(branches) >= 3:
            consts = [_eval_const_int(b) for b in branches]
            if all(c is not None for c in consts):
                counts = {}
                for c in consts: counts[c] = counts.get(c, 0) + 1
                if len(counts) == 2:
                    ordered = sorted(counts.items(), key=lambda x: x[1])
                    if ordered[0][1] == 1 and ordered[1][1] >= 2 and len(selects) >= 2:
                        n_inputs = len(selects)
                        layers = max(1, _log2_ceil(n_inputs))
                        layer_delay = layers * 1.5
                        out = list(worst_st)
                        out.append(_make_stage(layer_delay, f"OR-reduce {n_inputs}in"))
                        if _mt: _mt("or-reduce", layers, layer_delay)
                        if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
                        return (worst_d + layer_delay, out)

        # The snippet describing what the mux selects on (so the report's
        # signal column isn't blank for intermediate Mux stages) is rendered
        # by the module-level `_mux_signal`; stage sites park it in a
        # LazySignal, the samplers and the census call it directly.

        # Mux structure dispatch:
        #   * `priority case` keyword       -> N-level priority chain.
        #   * `unique` / `unique0` case     -> decoded log2(N) parallel mux.
        #   * plain `case`                  -> decoded (one-hot-encoded by synth).
        #   * for-loop one-hot pattern      -> decoded (selects are sel[0..N-1]
        #                                      AND every non-init branch was
        #                                      registered from inside a for-loop
        #                                      body -- distinguishes synth'd
        #                                      one-hot from a hand-written
        #                                      if/else-if chain whose conditions
        #                                      happen to share the same shape).
        #   * generate-for fanout decoded chain (sels = base[k] literal,
        #                                       all branches loop-origin) -> decoded.
        # Anything else (plain if/else-if chain) stays priority.
        case_q = node.get("case_qualifier")  # 'unique' | 'priority' | None
        origins = node.get("branch_origins", []) or []
        loop_branches = (
            len(branches) >= 2
            and len(origins) == len(branches)
            # Skip the init branch (origin == "stmt"); every remaining
            # branch must come from a loop iteration. A single "stmt"
            # branch past the init (= a hand-written if-else step) flips
            # the whole structure to priority.
            and all(o == "loop" for o in origins[1:])
        )

        # AOI / parallel OR-tree: `for (i) lhs |= mask_i & data_i` (or
        # the AND-tree dual via `&=`). Synth implements as N parallel
        # AND gates feeding a balanced log2(N) OR/AND tree, NOT a
        # priority chain. The compound-assign rewrite tags each branch's
        # synthetic RHS with __compound_op which register_assignment
        # promotes to ArtificialMux.compound_op. Route here BEFORE the
        # decoded/priority dispatch since the AOI structure dominates.
        compound_op = node.get("compound_op")  # '|' / '&' / '^' (or None)
        # Explicit self-ref accumulate `lhs = lhs OP term` (slang doesn't tag it
        # like `|=`/`&=`) -> infer the OP so it takes the SAME AOI path. Gated on
        # loop_branches (>=2 loop-origin); the `|=` path already has compound_op
        # set, so `is None` keeps that path byte-identical.
        if compound_op is None and loop_branches:
            compound_op = delay_scc_prep._selfref_accumulate_op(branches, own_key=node.get("__key") or "")
        if compound_op in ("|", "&", "^") and len(branches) >= 2:
            # W5-C2 (ruled, sec 7.4): '^' joins the whitelist -- a parity fold
            # (`out ^= in[i]` / `out = out ^ in[i]`) is a balanced XOR tree,
            # ceil(log2 N) levels x 1.6 (the op_fo4 XOR2 per-level cost;
            # NumIn=6: 3 x 1.6 = 4.8 -- was Xor 1.6 + priority 8.5 = 11.8).
            # '^' has no AOI/opposite-polarity analog: terms are walked as
            # leaves and the AOI fallback below stays |/&-only.
            # Each non-init branch is the synthetic `lhs OP term_i` from
            # the compound-assign rewrite (kind=BinaryExpression with
            # operatorToken.text == compound_op). Pyslang real-RTL `&`
            # appears as BinaryAndExpression / BinaryOrExpression, so
            # we normalise via operator text rather than node kind.
            #   * every term contains no opposite-polarity binop
            #     -> pure REDUCTION: N+1-input balanced tree.
            #     delay = ceil(log2(N_terms)) * 1.0 FO4
            #     (constant-identity init is excluded from the count).
            #   * some term contains an opposite-polarity binop
            #     (e.g. `sel & data` inside an `|=` chain)
            #     -> AOI parallel: per-input gate + log2(N) tree.
            def _binop_op_text(n):
                if not isinstance(n, synth_ir.AST_NODE_TYPES): return ""
                k = n.get("kind", "")
                if k == "BinaryAndExpression": return "&"
                if k == "BinaryOrExpression":  return "|"
                if k == "BinaryXorExpression": return "^"
                if k == "BinaryExpression":
                    tok = n.get("operatorToken", {})
                    return tok.get("text", "") if isinstance(tok, dict) else ""
                return ""

            opp_text = ("" if compound_op == "^"
                        else ("|" if compound_op == "&" else "&"))

            def _has_opposite_binop(n):
                if not opp_text: return False   # '^': no opposite polarity
                if not isinstance(n, synth_ir.AST_NODE_TYPES): return False
                if _binop_op_text(n) == opp_text: return True
                for v in n.values():
                    if isinstance(v, synth_ir.AST_NODE_TYPES) and _has_opposite_binop(v): return True
                    if isinstance(v, list):
                        for it in v:
                            if isinstance(it, synth_ir.AST_NODE_TYPES) and _has_opposite_binop(it): return True
                return False

            _own_raw = node.get("__key") or ""
            _own_has_brk = "[" in _own_raw
            _own_red = _own_raw
            while "[" in _own_red:
                _lb = _own_red.find("[")
                _rb = _own_red.find("]", _lb)
                if _rb < 0:
                    break
                _own_red = _own_red[:_lb] + _own_red[_rb + 1:]

            def _is_bare_self_red(n_):
                u_ = delay_width._unwrap_parens_shallow(n_)
                if not isinstance(u_, synth_ir.AST_NODE_TYPES) or not _own_red:
                    return False
                uk_ = u_.get("kind")
                if _own_has_brk:
                    if uk_ not in ("IdentifierSelectName", "IdentifierName", "MemberAccessExpression", "ScopedName"):
                        return False
                    nm_ = get_node_name(u_)
                    return bool(nm_ and (nm_ == _own_raw or nm_.endswith("." + _own_raw) or _own_raw.endswith("." + nm_)))
                if uk_ not in ("IdentifierName", "MemberAccessExpression", "ScopedName"):
                    return False
                nm_ = get_node_name(u_)
                return bool(nm_ and (nm_ == _own_red or nm_.endswith("." + _own_red) or _own_red.endswith("." + nm_)))

            def _mentions_own_red(n_):
                if not _own_red or not isinstance(n_, synth_ir.AST_NODE_TYPES):
                    return False
                for _idt in mux_trace_idents(n_):
                    if _idt == "<ident-walk-cap>":
                        return True
                    _ib = _idt
                    while "[" in _ib:
                        _lb = _ib.find("[")
                        _rb = _ib.find("]", _lb)
                        if _rb < 0:
                            break
                        _ib = _ib[:_lb] + _ib[_rb + 1:]
                    if _ib == _own_red or _ib.endswith("." + _own_red) or _own_red.endswith("." + _ib):
                        return True
                return False

            terms = []
            reduction_ok = True
            for b in branches[1:]:
                if not isinstance(b, synth_ir.AST_NODE_TYPES):
                    reduction_ok = False; break
                if _binop_op_text(b) != compound_op:
                    reduction_ok = False; break
                b_terms = []
                cur_b = b
                while isinstance(cur_b, synth_ir.AST_NODE_TYPES) and _binop_op_text(cur_b) == compound_op:
                    b_terms.append(cur_b.get("right", {}))
                    cur_b = delay_width._unwrap_parens_shallow(cur_b.get("left"))
                b_terms.reverse()
                _found_self = _is_bare_self_red(cur_b)
                if not _found_self:
                    _self_hits = [
                        _ti for _ti, _tv in enumerate(b_terms)
                        if _is_bare_self_red(_tv)
                    ]
                    if len(_self_hits) == 1:
                        b_terms[_self_hits[0]] = cur_b
                        _found_self = True
                if not _found_self:
                    reduction_ok = False; break
                for term in b_terms:
                    if _has_opposite_binop(term):
                        reduction_ok = False; break
                    if compound_op == "^" and _mentions_own_red(term):
                        reduction_ok = False; break
                if not reduction_ok:
                    break
                terms.extend(b_terms)

            if reduction_ok and terms:
                # Identity-element init (1'b1 for AND, 1'b0 for OR) is the
                # OP identity -- synth drops it from the input count.
                identity = 1 if compound_op == "&" else 0
                init_const = _eval_const_int(branches[0]) if branches else None
                if init_const is None or init_const != identity:
                    _unwrap_init = False
                    _b0 = branches[0]
                    _mux_key = node.get("__key") or ""
                    _b0_left = extract_single_name(_b0.get("left")) if isinstance(_b0, synth_ir.AST_NODE_TYPES) else ""
                    if (isinstance(_b0, synth_ir.AST_NODE_TYPES)
                            and _binop_op_text(_b0) == compound_op
                            and not _has_opposite_binop(_b0.get("right"))
                            and _mux_key
                            and _b0_left
                            and '[' in _b0_left
                            and "[?]" not in _b0_left
                            and (_b0_left == _mux_key or _b0_left.endswith("." + _mux_key))
                            and global_signal_map.get(_b0_left) is node):
                        _mux_base = _b0_left.split('[', 1)[0]
                        _base_drv = global_signal_map.get(_mux_base)
                        if isinstance(_base_drv, synth_ir.AST_NODE_TYPES):
                            _base_val = _eval_const_int(_base_drv)
                            _is_lit_zero = (
                                _base_drv.get("kind") == "UnbasedUnsizedLiteralExpression"
                                and isinstance(_base_drv.get("literal"), dict)
                                and _base_drv["literal"].get("text", "").strip() == "'0"
                            )
                            if _base_val == identity or (identity == 0 and _is_lit_zero):
                                _unwrap_init = True
                    if _unwrap_init:
                        terms = [_b0.get("right")] + terms
                    else:
                        terms = [_b0] + terms

                n_inputs = len(terms)
                if n_inputs <= 1:
                    # Single real term -- no tree, no per-input gate.
                    # The term's own chain stands in.
                    d, st = _calc_hp(terms[0], _depth + 1)
                    if delay_memo._M3_ON: delay_memo._m3_keep(delay_memo._m3_kid()); delay_memo._m3_keepB_from(_m3ix + [delay_memo._m3_kid()], delay_memo._m3_kid())
                    return (max(0.0, d), st or list(worst_st))

                # Recompute worst chain over the LEAVES only -- worst_d
                # above includes the per-branch `lhs OP term` walk which
                # double-counts the tree's own AND/OR layer.
                red_worst_d, red_worst_st = -1.0, []
                _live_terms = []
                _live_exprs = []
                if delay_memo._M3_ON: _m3w = None
                for t in terms:
                    d, st = _calc_hp(t, _depth + 1)
                    if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
                    if compound_op in ("^", "|") and delay_width._is_proven_const_zero(t, st, global_signal_map):
                        continue
                    _live_terms.append((d, st))
                    _live_exprs.append(t)
                    if (d > red_worst_d
                            or (d == red_worst_d and delay_memo._is_const_only(red_worst_st) and not delay_memo._is_const_only(st))):
                        red_worst_d, red_worst_st = d, st
                        if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()
                _red_guards = node.get("__loop_jump_conds") or ()
                for _gc in _red_guards:
                    if isinstance(_gc, synth_ir.AST_NODE_TYPES):
                        _gd, _gst = _calc_hp(_gc, _depth + 1)
                        if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
                        if (_gd > red_worst_d
                                or (_gd == red_worst_d and delay_memo._is_const_only(red_worst_st) and not delay_memo._is_const_only(_gst))):
                            red_worst_d, red_worst_st = _gd, _gst
                            if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()
                if compound_op in ("^", "|"):
                    if not _live_terms and not _red_guards:
                        return (0.0, [_make_stage(0.0, "Const/Param", signal=f"[const-{compound_op}-0]")])
                    if len(_live_terms) == 1 and not _red_guards:
                        _ld, _lst = _live_terms[0]
                        return (max(0.0, _ld), list(_lst))
                    if _live_exprs:
                        terms = _live_exprs
                        n_inputs = len(_live_terms)
                red_worst_d = max(0.0, red_worst_d)
                if not red_worst_st:
                    red_worst_st = [_make_stage(0.0, "Empty", signal="[empty reduction]")]

                layers = _log2_ceil(n_inputs)
                layer_delay = layers * (1.6 if compound_op == "^" else 1.0)
                label_op = {"&": "And", "|": "Or", "^": "Xor"}[compound_op]
                label = f"Tree {label_op} {n_inputs}-op"
                _raw_red_d = red_worst_d + layer_delay
                if compound_op == "^" and not _red_guards:
                    _gf2_res = flatten_gf2_xor_terms(
                        terms, const_map=delay_width._safe_param_map(), max_nodes=256,
                        _canon_memo=fo4_state._NODE_CANON_CACHE,
                        nocancel_pred=lambda _lf: delay_scc_prep._leaf_mentions_multi_write(_lf, global_signal_map),
                    )
                    _gf2_hit = _try_gf2_xor(
                        _gf2_res, _raw_red_d, ctx, _depth,
                        LazySignal(delay_width._mux_signal, [], terms, label), 1,
                    )
                    if _gf2_hit is not None:
                        return _gf2_hit
                elif compound_op == "|":
                    _oh_hit = _try_onehot_decode_or(
                        terms, _raw_red_d, ctx, _depth,
                        LazySignal(delay_width._mux_signal, [], terms, label),
                    )
                    if _oh_hit is not None:
                        return _oh_hit
                if compound_op == "^":
                    # W5-C2 DIAG [XORTREE]: every reclassified parity fold.
                    fo4_state._DIAG_XORTREE["count"] += 1
                    if len(fo4_state._DIAG_XORTREE["samples"]) < 8:
                        fo4_state._DIAG_XORTREE["samples"].append(
                            (delay_width._snippet_cap(delay_width._mux_signal([], terms, label)),
                             n_inputs, round(layer_delay, 2)))
                out = list(red_worst_st)
                out.append(_make_stage(layer_delay, label, bit_width=1,
                                       signal=LazySignal(delay_width._mux_signal, [], terms, label)))
                if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
                return (_raw_red_d, out)

            # AOI parallel: at least one term carries an opposite-polarity
            # inner binop, so each iteration contributes a per-input gate
            # on top of the OR/AND tree. Requires loop-origin branches
            # (a hand-written `if/else-if` chain with the same shape
            # would not synthesise as parallel structure).
            if loop_branches and compound_op in ("|", "&"):
                # `init OP rhs_1 OP rhs_2 OP ... OP rhs_N`. Per-input gate:
                # 1.0 FO4 (AND/OR). Tree depth on N inputs: log2(N) * 1.0.
                n_inputs = len(branches) - 1   # exclude init
                if n_inputs <= 1:
                    # Degenerate: single AND/OR-ed term -- worst chain
                    # already covers it. Emitting a 1:1 stage would
                    # double-count.
                    if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
                    return (worst_d, list(worst_st))
                gate_delay  = 1.0
                tree_layers = _log2_ceil(n_inputs)
                tree_delay  = tree_layers * 1.0
                layer_delay = gate_delay + tree_delay
                out = list(worst_st)
                label_op = "OR" if compound_op == "|" else "AND"
                label = f"AOI Mux {n_inputs}:1 ({label_op}-tree)"
                out.append(_make_stage(layer_delay, label, bit_width=1,
                                       signal=LazySignal(delay_width._mux_signal, selects, branches, label)))
                if _mt: _mt("aoi-tree:" + label, None, layer_delay)
                if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
                return (worst_d + layer_delay, out)

        # W8-(f) SYSTEMIC INVARIANT (ruled): an ArtificialMux with NO
        # selectors is not a mux at all -- nothing selects between the
        # branches. Emitting `Mux N:1 (priority)` for one is how the
        # popcount accumulator came to cost 61.20 (docs/WIDTH_PROVENANCE_
        # DIAG.md sec 13). The invariant is enforced as LOUD accounting
        # first: hard-failing today would reject legitimate corpus RTL,
        # because the census shows the selector-free shape covers THREE
        # distinct defects (accumulate / last-write-wins / multi-driver)
        # and only the first has an agreed model. Promotion to a hard
        # failure happens when those land -- same staging the W-1
        # exit-status decision used.
        if not selects and len(branches) >= 2:
            _ns = fo4_state._DIAG_NOSEL_MUX
            if compound_op:
                _nscls = "accumulate"
            elif origins and all(o == "stmt" for o in origins):
                _nscls = "last_write"
            else:
                _nscls = "multi_driver"
            _ns[{"accumulate": "accumulate", "last_write": "last_write",
                 "multi_driver": "multi_driver"}[_nscls]] += 1
            if len(_ns["samples"]) < 5:
                _ns["samples"].append(
                    (_nscls, len(branches), compound_op,
                     delay_width._mux_signal(selects, branches, "nosel")[:60]))
            # W8-M(a1): per-class site naming. Deliberately a LOCAL walk --
            # _mux_signal/_operand_snippet sit under the hotspot six-label
            # pin and extra calls would move the pinned counts.
            _ck = _ns["class_keys"][_nscls]
            if len(_ck) < 8:
                _idents, _stk3 = [], [branches[0]]
                while _stk3 and len(_idents) < 2:
                    _n3 = _stk3.pop()
                    if isinstance(_n3, synth_ir.AST_NODE_TYPES):
                        _id3 = _n3.get("identifier")
                        if isinstance(_id3, dict) and _id3.get("text"):
                            _idents.append(_id3["text"][:40])
                        for _v3 in _n3.values():
                            if isinstance(_v3, synth_ir.AST_CONTAINER_TYPES):
                                _stk3.append(_v3)
                    elif isinstance(_n3, list):
                        _stk3.extend(_x for _x in _n3
                                     if isinstance(_x, synth_ir.AST_CONTAINER_TYPES))
                _row = (len(branches),
                        tuple((origins or [])[:3]), tuple(_idents))
                # dedup: without this, one revisited site's emissions fill
                # the cap and the OTHER sites stay invisible -- the same
                # crowding defect the per-class split exists to fix.
                if _row not in _ck:
                    _ck.append(_row)
            else:
                _row = None

            # W8-M MERGE RULE (ruled 2026-07-30, trace-settled): a
            # selector-free, non-accumulate, non-self-referential mux is a
            # PER-BIT MERGE, not a mux -- priority among unconditional
            # writes is resolved at COMPILE TIME (statement order /
            # disjoint slots), so the site costs max-of-branches with ZERO
            # mux levels. Keyed on the EMISSION record only (branches /
            # select_kinds / self-reference), never on registration module.
            # Exclusions (stay at the current conservative OVER cost):
            #   compound tag  -- any non-whitelist compound accumulate
            #                    ('+','-','*','<<',... ; the |&^ whitelist
            #                    already returned via the AOI tree above);
            #   LoopBreak     -- a branch chain containing a LoopBreak cut
            #                    means the RHS references its own LHS (the
            #                    explicit `x = x + t` accumulate the
            #                    compound tag misses -- dec's 37-branch
            #                    popcount); ruling B on its model is HELD;
            #   is_case       -- defensive: a case construct with an empty
            #                    select list is not a verified member of
            #                    the merge population.
            # Direction safety: for every verified member class the true
            # cost is one branch's cone (multi-driver: its slot's driver;
            # last-write: the LAST branch; dead arm: the SELECTED arm), and
            # max-of-branches >= each of those -- OVER-safe everywhere.
            _mg = fo4_state._DIAG_MERGE
            _own = node.get("__key") or ""
            while "[" in _own:
                _lb = _own.find("["); _rb = _own.find("]", _lb)
                if _rb < 0: break
                _own = _own[:_lb] + _own[_rb + 1:]
            _excl = None                    # which exclusion fired (if any)
            if _nscls == "accumulate":
                _mg["excluded_compound"] += 1
                _excl = "compound"
            elif node.get("is_case"):
                _mg["excluded_case"] += 1
            else:
                # STRUCTURAL self-reference: any branch identifier whose
                # bracket-stripped base equals the site's own key base.
                # Catches the stmt-origin `x = x | t1; x = x | t2` form
                # that produces NO LoopBreak (the selfref_notloop gate);
                # conservative on same-vector sibling reads (stays OVER).
                _sr_k = (0, id(node), _own)
                _sr_ent = ctx.mux_nosel_memo.get(_sr_k)
                if _sr_ent is not None and _sr_ent[0] is node:
                    _is_selfref = _sr_ent[1]
                else:
                    _is_selfref = False
                    if _own:
                        for _b3 in branches:
                            for _idt in mux_trace_idents(_b3):
                                _ib = _idt
                                while "[" in _ib:
                                    _lb = _ib.find("["); _rb = _ib.find("]", _lb)
                                    if _rb < 0: break
                                    _ib = _ib[:_lb] + _ib[_rb + 1:]
                                # Namespace-tolerant match: the stamp is the
                                # REGISTRATION-time name (often unprefixed)
                                # while walked identifiers are composed/
                                # prefixed. Dot-boundary suffix match, both
                                # directions; a false positive only widens the
                                # exclusion (stays OVER -- safe direction).
                                if (_ib == _own
                                        or _ib.endswith("." + _own)
                                        or _own.endswith("." + _ib)):
                                    _is_selfref = True
                                    break
                            if _is_selfref: break
                    ctx.mux_nosel_memo[_sr_k] = (node, _is_selfref)
                _has_lb = _branch_hit_cp or any(
                    isinstance(_s0, dict) and _s0.get("operator") == "LoopBreak"
                    for _d0, _st0 in all_chains for _s0 in _st0)
                if _is_selfref:
                    _mg["excluded_selfref"] += 1
                    _excl = "selfref"
                    if _row is not None and _row not in _mg["excluded_sites"]                             and len(_mg["excluded_sites"]) < 10:
                        _mg["excluded_sites"].append(_row)
                elif _has_lb:
                    _mg["excluded_loopbrk"] += 1
                    _excl = "loopbrk"
                    if _row is not None and _row not in _mg["excluded_sites"]                             and len(_mg["excluded_sites"]) < 10:
                        _mg["excluded_sites"].append(_row)
                elif not node.get("__loop_jump_conds"):
                    _mg["fired"] += 1
                    if _row is not None and _row not in _mg["fired_sites"]                             and len(_mg["fired_sites"]) < 10:
                        _mg["fired_sites"].append(_row)
                    label = f"Merge {len(branches)}-write"
                    out = list(worst_st)
                    out.append(_make_stage(
                        0.0, label,
                        signal=LazySignal(delay_width._mux_signal, selects, branches, label)))
                    if _mt: _mt("merge:" + label, 0, 0.0)
                    if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w, union=True)
                    return (worst_d, out)

            # W8 (f)+B ACCUMULATE REMODEL (ruled release): the merge rule's
            # EXCLUDED population -- compound-tagged and self-referential
            # (structural/LoopBreak) accumulates -- is remodelled as the
            # tree the hardware builds, by ROUTING through the existing
            # ArtificialPopcount handler (ruling B: ONE model, no new
            # constant). Detection above is untouched; the remodel hangs
            # off its outcome. Scope (each branch `X op term` with X = the
            # site's own key, at most one init branch):
            #   op '+','-'  -> adder tree  ceil(log2 N) x op_fo4(op, W)
            #   op '*'      -> product tree ceil(log2 N) x op_fo4('*', W)
            #   op '|&^'    -> NOT here: the compound/loop-origin forms
            #                  already take the AOI tree above; the
            #                  stmt-origin form stays priority (the
            #                  selfref_notloop guard pins that).
            #   shifts      -> held for W-4 (fold, not tree); '/','%'
            #                  unruled. Both stay at the conservative
            #                  priority cost, counted as unmodeled.
            if _excl is not None:
                _rm_k = (1, id(node), _own, _excl, compound_op)
                _rm_ent = ctx.mux_nosel_memo.get(_rm_k)
                if _rm_ent is not None and _rm_ent[0] is node:
                    _, _shape_ok, _acc_op, _terms_t, _inits, _full_lhs, _carried_dep = _rm_ent
                    _terms = list(_terms_t)
                else:
                    _acc_op = compound_op if _excl == "compound" else None
                    _terms, _shape_ok, _inits = [], True, 0
                    _full_lhs = ""
                    _carried_dep = False
                    for _b4 in branches:
                        if isinstance(_b4, synth_ir.AST_NODE_TYPES) and _b4.get("__concat_lhs"):
                            _carried_dep = True
                        if not isinstance(_b4, synth_ir.AST_NODE_TYPES) or (
                                _b4.get("left") is None or _b4.get("right") is None):
                            _inits += 1
                            continue
                        _bop = ((_b4.get("operatorToken") or {}).get("text", "")
                                or _b4.get("operator", "") or "").strip()
                        if _acc_op is None:
                            _acc_op = _bop
                        if _bop != _acc_op:
                            _shape_ok = False
                            break
                        # exactly one side must be the bare self reference
                        _side_term = None
                        for _sd, _ot in (("left", "right"), ("right", "left")):
                            _sn = _b4.get(_sd)
                            _ids = mux_trace_idents(_sn) if isinstance(_sn, synth_ir.AST_NODE_TYPES) else []
                            if len(_ids) == 1:
                                _ib4 = _ids[0]
                                while "[" in _ib4:
                                    _lb = _ib4.find("["); _rb = _ib4.find("]", _lb)
                                    if _rb < 0: break
                                    _ib4 = _ib4[:_lb] + _ib4[_rb + 1:]
                                if _own and (_ib4 == _own
                                             or _ib4.endswith("." + _own)
                                             or _own.endswith("." + _ib4)):
                                    _sn_u = delay_width._unwrap_parens_shallow(_sn)
                                    if (not isinstance(_sn_u, synth_ir.AST_NODE_TYPES)
                                            or _sn_u.get("kind") not in ("IdentifierName", "MemberAccessExpression", "ScopedName")):
                                        _carried_dep = True
                                    if not _full_lhs or ("." in _ib4 and len(_ib4) > len(_full_lhs)):
                                        _full_lhs = _ib4
                                    _side_term = _b4.get(_ot)
                                    break
                        if _side_term is None:
                            _inits += 1
                            continue
                        if _own and isinstance(_side_term, synth_ir.AST_NODE_TYPES):
                            for _st_id in mux_trace_idents(_side_term):
                                _stb = _st_id
                                while "[" in _stb:
                                    _lb = _stb.find("["); _rb = _stb.find("]", _lb)
                                    if _rb < 0: break
                                    _stb = _stb[:_lb] + _stb[_rb + 1:]
                                if _stb == _own or _stb.endswith("." + _own) or _own.endswith("." + _stb):
                                    _carried_dep = True
                                    break
                        _terms.append(_side_term)
                    ctx.mux_nosel_memo[_rm_k] = (
                        node, _shape_ok, _acc_op, tuple(_terms), _inits, _full_lhs, _carried_dep
                    )
                if (_shape_ok and _acc_op in ("+", "-", "*")
                        and len(_terms) >= 2 and _inits <= 1):
                    _mg["remodeled"] += 1
                    if _row is not None and _row not in _mg["remodel_sites"]                             and len(_mg["remodel_sites"]) < 10:
                        _mg["remodel_sites"].append(_row)
                    _synth = synth_ir.ArtificialPopcount(
                        provenance=synth_ir.Provenance.ACC_REMODEL,
                        operands=_terms,
                        acc_op=_acc_op,
                        lhs_ref={"kind": "IdentifierName",
                                 "identifier": {"text": _full_lhs or _own}},
                    )
                    if node.get("__no_csa") or _carried_dep:
                        _synth.no_csa = True
                    if node.get("__serial_acc"):
                        _synth.serial_acc = True
                    if node.get("__loop_jump_conds"):
                        _synth.guard_conds = list(node["__loop_jump_conds"])
                    if _mt: _mt("accum-tree:" + _acc_op, None, None)
                    if delay_memo._M3_ON:
                        return delay_memo._m3_new_kid_union(_calc_hp(_synth, _depth + 1))
                    return _calc_hp(_synth, _depth + 1)
                _mg["unmodeled"] += 1
        # W8-M(a) [ARMRES] probe (numeric-neutral): an arm condition built
        # only from parameters, genvars and constants is settled at
        # ELABORATION -- it is not a selector, and the losing arms should not
        # exist. Before moving any number, measure how many sites could
        # actually be resolved: a condition is CONFIDENTLY evaluable only if
        # _eval_const_int returns a value AND no name in it came from the M4
        # collision default. Sites that are const-shaped but unevaluable
        # (parameter ARRAY elements are the known case: _GLOBAL_PARAM_VALUES
        # holds scalars only) are counted separately -- they are exactly the
        # population a resolution fix would have to reach.
        if selects:
            _ar = fo4_state._DIAG_ARMRES
            _cls_site = "evaluable"
            for _sel in selects:
                if not isinstance(_sel, synth_ir.AST_NODE_TYPES):
                    _cls_site = "runtime"
                    break
                # NB: deliberately NOT extract_signals -- that helper is one
                # of the six pinned hotspot labels and a probe must not
                # perturb the pin (the hotspot gate caught exactly that).
                _tainted = False
                _stk = [_sel]
                while _stk and not _tainted:
                    _n0 = _stk.pop()
                    if isinstance(_n0, synth_ir.AST_NODE_TYPES):
                        _id = _n0.get("identifier")
                        if isinstance(_id, dict):
                            _t = _id.get("text", "")
                            if _t and (_t in fo4_state._PARAM_COLLISION_DEFAULTED
                                       or _t.rsplit(".", 1)[-1]
                                       in fo4_state._PARAM_COLLISION_DEFAULTED):
                                _tainted = True
                        for _v0 in _n0.values():
                            if isinstance(_v0, synth_ir.AST_CONTAINER_TYPES): _stk.append(_v0)
                    elif isinstance(_n0, list):
                        _stk.extend(_x for _x in _n0 if isinstance(_x, synth_ir.AST_CONTAINER_TYPES))
                if _tainted:
                    _cls_site = "collision_tainted"
                    break
                if _eval_const_int(_sel, fo4_state._GLOBAL_PARAM_VALUES) is not None:
                    continue
                # const-SHAPE test without touching a pinned hotspot helper:
                # every identifier leaf must be a known parameter/genvar/enum
                # leaf (the same positive set _is_parameter_name consults).
                _shape_const, _stk2 = True, [_sel]
                while _stk2 and _shape_const:
                    _n1 = _stk2.pop()
                    if isinstance(_n1, synth_ir.AST_NODE_TYPES):
                        _id1 = _n1.get("identifier")
                        if isinstance(_id1, dict):
                            _t1 = (_id1.get("text", "") or "").split("[")[0]
                            _leaf1 = _t1.rsplit(".", 1)[-1]
                            if _leaf1 and _leaf1 not in fo4_state._GLOBAL_PARAM_LEAVES:
                                _shape_const = False
                        for _v1 in _n1.values():
                            if isinstance(_v1, synth_ir.AST_CONTAINER_TYPES): _stk2.append(_v1)
                    elif isinstance(_n1, list):
                        _stk2.extend(_x for _x in _n1 if isinstance(_x, synth_ir.AST_CONTAINER_TYPES))
                _cls_site = "const_unevaluable" if _shape_const else "runtime"
                break
            _ar[_cls_site] += 1
            if _cls_site not in ("runtime",) and len(_ar["samples"]) < 6:
                _ar["samples"].append(
                    (_cls_site, len(branches), len(selects),
                     (selects[0].get("kind") if isinstance(selects[0], synth_ir.AST_NODE_TYPES) else "?")))

        _has_loopbreak = any(
            isinstance(_s0, dict) and _s0.get("operator") == "LoopBreak"
            for _d0, _st0 in all_chains for _s0 in _st0
        )
        _mux_own = node.get("__key") or ""
        decoded = (
            (node.get("is_case") and case_q != "priority")
            or (
                loop_branches
                and not node.get("__reassigned_select")
                and not node.get("__serial_acc")
                and not _has_loopbreak
                and delay_scc_prep._is_decoded_select_chain(selects)
                and not delay_scc_prep._mux_branches_selfref(branches, _mux_own)
            )
        )
        if (not decoded
                and case_q != "priority"
                and not node.get("__reassigned_select")
                and not node.get("__serial_acc")
                and len(selects) >= 2
                and len(selects) in (len(branches) - 1, len(branches))
                and not _has_loopbreak
                and not delay_scc_prep._mux_branches_selfref(branches, _mux_own)):
            _mux_strict_w = delay_width._make_strict_width_fn(global_signal_map, elaborator_inst_map)
            _mux_sgn_lu = delay_width._make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo)
            if prove_mutually_exclusive_predicates(
                    selects, _ast_equal,
                    const_map=delay_width._safe_param_map(),
                    width_fn=_mux_strict_w,
                    signed_fn=lambda _e, _lu=_mux_sgn_lu: infer_signedness(_e, signed_lookup=_lu)):
                decoded = True

        # [MUX-DIAG] capture the FIRST 5 muxes where the dispatcher chose
        # `priority` AND the branches came from a for-loop body. These are
        # the candidates for Pattern 2 / Pattern-1-with-missed-detection.
        # Log fields name WHY decoded didn't fire so the operator can
        # tell at a glance if it's missing branch_origins / failing the
        # select-chain shape / etc.
        if not decoded and loop_branches and fo4_state._MUX_DIAG["hits"] < 5:
            sel_kinds = [s.get("kind") if isinstance(s, synth_ir.AST_NODE_TYPES) else "?"
                         for s in selects[:3]]
            sel_shape = []
            for s in selects[:3]:
                if isinstance(s, synth_ir.AST_NODE_TYPES):
                    inner = s.get("selectors") or []
                    if inner and isinstance(inner[0], synth_ir.AST_NODE_TYPES):
                        sel_shape.append({
                            "wrap": inner[0].get("kind"),
                            "inner": (inner[0].get("selector") or {}).get("kind")
                                     if isinstance(inner[0].get("selector"), synth_ir.AST_NODE_TYPES) else None,
                        })
            fo4_state._MUX_DIAG["samples"].append({
                "branches": len(branches),
                "origins": origins[:4],
                "select_kinds": sel_kinds,
                "select_shape": sel_shape,
                "decoded_chain_matched": delay_scc_prep._is_decoded_select_chain(selects),
                "case_qualifier": case_q,
                "is_case": bool(node.get("is_case")),
            })
            fo4_state._MUX_DIAG["hits"] += 1

        if decoded:
            levels = max(1, _log2_ceil(len(branches)))
            layer_delay = levels * fo4_state.MUX_DELAY
            out = list(worst_st)
            if node.get("is_case"):
                # Surface the qualifier in the label so the report
                # distinguishes `unique case` from a plain case.
                qual = f" ({case_q})" if case_q else ""
                label = f"Case Mux {len(branches)}-way{qual}"
            else:
                label = f"Mux {len(branches)}:1 (decoded)"
            _sig = LazySignal(delay_width._mux_signal, selects, branches, label)
            out.append(_make_stage(layer_delay, label, signal=_sig, capped=_capped_site))
            delay_scc_prep._big_mux_census(node, branches, label, _capped_site, _sig)
            if _mt: _mt("decoded:" + label, levels, layer_delay)
            if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w, union=(not selects and len(branches) >= 2))
            return (worst_d + layer_delay, out)

        levels = len(branches) - 1
        layer_delay = levels * fo4_state.MUX_DELAY
        out = list(worst_st)
        # `priority case` keeps the priority structure but advertises the
        # qualifier; bare if/else chains stay on the plain priority label.
        if node.get("is_case") and case_q == "priority":
            label = f"Case Mux {len(branches)}-way (priority)"
        else:
            label = f"Mux {len(branches)}:1 (priority)"
        _sig = LazySignal(delay_width._mux_signal, selects, branches, label)
        out.append(_make_stage(layer_delay, label, signal=_sig, capped=_capped_site))
        delay_scc_prep._big_mux_census(node, branches, label, _capped_site, _sig)
        if _mt: _mt("priority:" + label, levels, layer_delay)
        if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w, union=(not selects and len(branches) >= 2))
        return (worst_d + layer_delay, out)

    if node.get("left") and node.get("right"):
        op_tok = node.get("operatorToken", {})
        op = get_text_safe(op_tok) if op_tok else (node.get("operator", "") or text)
        # W30-PREFIX (ledger 50.35): the RHS root of a 1-bit literal-index
        # prefix chain element B[k] = B[k-1] OP x[k] is billed as a log-depth
        # tree when that beats the ripple; None = today's code, unchanged.
        # Inline pre-checks, cheapest first, each necessary for a non-None
        # result: `node` is the RHS root itself or the inner node the
        # Parenthesized handler marked for a parenthesised root (_W30_PI;
        # the exact parentheses-off identity is re-checked before the call),
        # and the LHS can match _W30_KEY_RE (`$` also matches before "\n").
        if delay_w31._W30_RR[0] is node or delay_w31._W30_PI[0] is node:
            if (op in ("&", "|", "^") and not _W30_OFF
                    and delay_w31._W30_LHS[0].endswith(("]", "]\n"))
                    and delay_w31._w30_unparen(delay_w31._W30_RR[0]) is node):
                _w30 = _w30_prefix(node, op, ctx, _depth)
                if _w30 is not None:
                    return _w30

        _cur_ssa_fid = ctx.ssa_frame_ids[-1] if ctx.ssa_frame_ids else 0
        if op == "^" and not delay_memo._M3_ON and (id(node), _cur_ssa_fid) not in ctx.gf2_skip_ids:
            _lu = delay_width._unwrap_parens_shallow(_unwrap_prop_seq_expr(node.get("left")))
            _ru = delay_width._unwrap_parens_shallow(_unwrap_prop_seq_expr(node.get("right")))
            _l_xor = isinstance(_lu, synth_ir.AST_NODE_TYPES) and delay_width._node_binop_text(_lu) == "^" and isinstance(_lu.get("left"), synth_ir.AST_NODE_TYPES) and isinstance(_lu.get("right"), synth_ir.AST_NODE_TYPES)
            _r_xor = isinstance(_ru, synth_ir.AST_NODE_TYPES) and delay_width._node_binop_text(_ru) == "^" and isinstance(_ru.get("left"), synth_ir.AST_NODE_TYPES) and isinstance(_ru.get("right"), synth_ir.AST_NODE_TYPES)
            if _l_xor or _r_xor:
                _td_gf2 = _flatten_gf2_cached(node, ctx)
                if (_td_gf2 is not None and not _td_gf2.get("had_raw")
                        and (_td_gf2["had_cancellation"] or len(_td_gf2["surviving"]) >= 3)):
                    _td_surv = _td_gf2["surviving"]
                    _td_canc = _td_gf2["cancelled"]
                    _td_hc = _td_gf2["had_cancellation"]
                    _td_abort = False
                    _td_leaf_info = {}
                    _td_all_const = True
                    for _cl in _td_canc:
                        _cd, _cst = calculate_tree_delay(_cl, ctx, _depth + 1)
                        if delay_width._has_incomplete_stop(_cst):
                            _td_abort = True
                            break
                        _cc = delay_memo._is_const_only(_cst)
                        if not _cc:
                            _td_all_const = False
                        _td_leaf_info[id(_cl)] = (
                            max(0.0, _cd),
                            _cc,
                            delay_width._is_proven_const_zero(_cl, _cst, global_signal_map) if _cc else delay_width._is_lit_zero_node(_cl),
                        )
                    if not _td_abort:
                        _td_arrs = []
                        _td_wd, _td_wst, _td_wst_const = -1.0, [], True
                        for _sl in _td_surv:
                            _sd, _sst = calculate_tree_delay(_sl, ctx, _depth + 1)
                            if delay_width._has_loopbreak_or_trunc(_sst):
                                _td_abort = True
                                break
                            _sc = delay_memo._is_const_only(_sst)
                            if not _sc:
                                _td_all_const = False
                            _sd0 = max(0.0, _sd)
                            _td_leaf_info[id(_sl)] = (
                                _sd0,
                                _sc,
                                delay_width._is_proven_const_zero(_sl, _sst, global_signal_map) if _sc else delay_width._is_lit_zero_node(_sl),
                            )
                            _td_arrs.append(_sd0)
                            if _sd0 > _td_wd or (_sd0 == _td_wd and _td_wst_const and not _sc):
                                _td_wd, _td_wst, _td_wst_const = _sd0, _sst, _sc
                    if not _td_abort:
                        _td_sig = LazySignal(delay_width._sig_binary, node.get("left"), node.get("right"), op)
                        if _td_all_const:
                            return (0.0, [_make_stage(0.0, "Const/Param", signal=_td_sig)])
                        if not _td_surv:
                            return (0.0, [_make_stage(0.0, "Const/Param", signal="[gf2-xor-0]")])
                        if len(_td_surv) == 1:
                            _out = list(_td_wst)
                            _out.append(_make_stage(0.0, "GF2-Xor (cancel)", bit_width=None, signal=_td_sig))
                            return (max(0.0, _td_wd), _out)
                        _xor_step = delay_memo.op_fo4("^", 1)
                        _td_gf2_d = huffman_xor_tree_delay(_td_arrs, xor_delay=_xor_step)
                        _canon_info = {}
                        _internal_xors = []
                        _x_stk = [(0, node)]
                        _x_vals = []
                        while _x_stk:
                            _xst, _xn = _x_stk.pop()
                            if _xst == 0:
                                _xu = delay_width._unwrap_parens_shallow(_unwrap_prop_seq_expr(_xn))
                                if (isinstance(_xu, synth_ir.AST_NODE_TYPES) and delay_width._node_binop_text(_xu) == "^"
                                        and isinstance(_xu.get("left"), synth_ir.AST_NODE_TYPES) and isinstance(_xu.get("right"), synth_ir.AST_NODE_TYPES)):
                                    _internal_xors.append(id(_xu))
                                    _x_stk.append((1, None))
                                    _x_stk.append((0, _xu.get("right")))
                                    _x_stk.append((0, _xu.get("left")))
                                else:
                                    _xid = id(_xu)
                                    _info = _td_leaf_info.get(_xid)
                                    if _info is None:
                                        _ck = _canonical_ast(_xu, _memo=fo4_state._NODE_CANON_CACHE)
                                        _info = _canon_info.get(_ck)
                                        if _info is None:
                                            _ld_fb, _lst_fb = calculate_tree_delay(_xu, ctx, _depth + 1)
                                            _info = (max(0.0, _ld_fb), delay_memo._is_const_only(_lst_fb), delay_width._is_proven_const_zero(_xu, _lst_fb, global_signal_map))
                                            _canon_info[_ck] = _info
                                    _x_vals.append(_info)
                            else:
                                _rv = _x_vals.pop()
                                _lv = _x_vals.pop()
                                if _lv[1] and _rv[1]:
                                    _x_vals.append((0.0, True, False))
                                elif _lv[2]:
                                    _x_vals.append(_rv)
                                elif _rv[2]:
                                    _x_vals.append(_lv)
                                else:
                                    _x_vals.append((max(_lv[0], _rv[0]) + _xor_step, False, False))
                        _td_raw_d = _x_vals[-1][0] if _x_vals else 0.0
                        if _td_gf2_d <= _td_raw_d and (_td_hc or _td_gf2_d < _td_raw_d):
                            _td_wd0 = max(0.0, _td_wd)
                            _td_step = round(max(0.0, _td_gf2_d - _td_wd0), 6)
                            _out = list(_td_wst)
                            _out.append(_make_stage(_td_step, f"GF2-Xor {len(_td_surv)}-op", bit_width=None, signal=_td_sig))
                            return (_td_wd0 + _td_step, _out)
                        if not _td_hc:
                            ctx.gf2_skip_ids.update((_xid, _cur_ssa_fid) for _xid in _internal_xors)

        if op in ("&&", "||", "&", "|", "+", "-"):
            def flatten_same(n, opt):
                out = []
                seen = set()
                stack = [n]
                while stack:
                    cur = stack.pop()
                    if not isinstance(cur, synth_ir.AST_NODE_TYPES):
                        out.append(cur)
                        continue
                    oid = id(cur)
                    if oid in seen:
                        continue
                    seen.add(oid)
                    c_op = get_text_safe(cur.get("operatorToken", {})) or cur.get("operator", "")
                    if c_op == opt:
                        stack.append(cur.get("right"))
                        stack.append(cur.get("left"))
                    else:
                        out.append(cur)
                return out

            def flatten_add_sub(n):
                _FLAT_ADD_CAP = 2048
                def _is_add_sub(cur):
                    if not isinstance(cur, synth_ir.AST_NODE_TYPES):
                        return False
                    c_op = get_text_safe(cur.get("operatorToken", {})) or cur.get("operator", "")
                    return c_op in ("+", "-") and bool(cur.get("left")) and bool(cur.get("right"))

                out = []
                stack = [n]
                overflow = False
                while stack:
                    cur = stack.pop()
                    if _is_add_sub(cur):
                        if len(out) + len(stack) + 2 > _FLAT_ADD_CAP:
                            overflow = True
                            break
                        stack.append(cur.get("right"))
                        stack.append(cur.get("left"))
                    else:
                        out.append(cur)
                if not overflow:
                    return out
                wave = [n]
                while True:
                    nxt = []
                    expanded = False
                    for cur in wave:
                        if _is_add_sub(cur):
                            nxt.append(cur.get("left"))
                            nxt.append(cur.get("right"))
                            expanded = True
                        else:
                            nxt.append(cur)
                        if len(nxt) > _FLAT_ADD_CAP:
                            return wave
                    if not expanded:
                        return nxt
                    wave = nxt

            _bo_abs_cached = None
            if op in ("&&", "||", "&", "|"):
                _bo_wsig = fo4_state._SSA_WIDTH_SIG[-1] if fo4_state._SSA_WIDTH_SIG else 0
                _bo_key = (id(node), op, fo4_state._W1_GENERATION[0], fo4_state._R3_SCOPE[0], _bo_wsig)
                _bo_hit = ctx.bool_opt_memo.get(_bo_key)
                if _bo_hit is not None and _bo_hit[0] is node:
                    _, _bo_kind, _bo_pay = _bo_hit
                    if _bo_kind == "single":
                        return calculate_tree_delay(
                            _bo_pay, ctx, _depth + 1,
                            _ctx_signed=(_eff_ctx_signed if op in ("|", "&", "^", "~^", "^~") else False),
                        )
                    if _bo_kind == "taut1":
                        return (0.0, [_make_stage(0.0, "Const/Param",
                                signal="[1b ==-tautology -> 1]")])
                    operands = list(_bo_pay[0])
                    _bo_abs_cached = _bo_pay[1]
                else:
                    # Same-operator chain (`a & b & c`, `x | y | z`, or the logical
                    # `&&`/`||` duals). Flatten so a deep nested BinaryAnd/Or tree
                    # collapses to ONE balanced log2(N) layer -- synth builds a
                    # balanced tree, not the serial chain pyslang's left/right
                    # nesting implies. Only same-operator nodes flatten:
                    # `a & (b | c)` keeps the inner `|` as a single operand.
                    operands = flatten_same(node, op)
                    # Idempotent collapse: |, ||, &, && satisfy x OP x == x, so a
                    # repeated operand adds NO logic in synthesis. Dedup
                    # STRUCTURALLY-identical operands (x|x->x, a||b||a->a||b) via
                    # _ast_equal (strict, name-agnostic -- never collapses different
                    # bits/slices/instances). `^`/`+`/`-` never reach here (not
                    # idempotent). If all operands dedup to one, the op vanishes ->
                    # return that operand's chain with no added delay.
                    if len(operands) > 1:
                        deduped = []
                        if len(operands) > 8:
                            _buckets = {}
                            for _o in operands:
                                _ck = _canonical_ast(_o, _memo=fo4_state._NODE_CANON_CACHE)
                                _b = _buckets.get(_ck)
                                if _b is None:
                                    _buckets[_ck] = [_o]
                                    deduped.append(_o)
                                elif not any(_ast_equal(_o, _d) for _d in _b):
                                    _b.append(_o)
                                    deduped.append(_o)
                        else:
                            for _o in operands:
                                if not any(_ast_equal(_o, _d) for _d in deduped):
                                    deduped.append(_o)
                        operands = deduped
                        if len(operands) == 1:
                            if len(ctx.bool_opt_memo) > 32768:
                                ctx.bool_opt_memo.clear()
                            ctx.bool_opt_memo[_bo_key] = (node, "single", operands[0])
                            return calculate_tree_delay(
                                operands[0], ctx, _depth + 1,
                                _ctx_signed=(_eff_ctx_signed if op in ("|", "&", "^", "~^", "^~") else False),
                            )
                    # 1-bit complementary-== tautology: `(sig==0) || (sig==1)` over a
                    # 1-bit `sig` covers BOTH values -> always 1 -> synth folds to
                    # const (0 delay). For OR, any such pair makes the whole OR
                    # const 1. STRICT gate (all required): same-source sig
                    # (_ast_equal), sig width == 1, and the two consts == {0,1}.
                    # IRON RULE: fold to CONST, never to `sig` (a||!a is 1, not a;
                    # collapsing to sig would be under-count AND wrong logic).
                    if op in ("||", "|") and len(operands) >= 2:
                        eqs = [delay_width._eq_const_operand(o) for o in operands]
                        found = False
                        for _i in range(len(operands)):
                            if eqs[_i] is None: continue
                            for _j in range(_i + 1, len(operands)):
                                if eqs[_j] is None: continue
                                si, ci = eqs[_i]; sj, cj = eqs[_j]
                                if {ci, cj} == {0, 1} and _ast_equal(si, sj) \
                                   and delay_width._node_width(si, global_signal_map, elaborator_inst_map) == 1:
                                    found = True; break
                            if found: break
                        if found:
                            if len(ctx.bool_opt_memo) > 32768:
                                ctx.bool_opt_memo.clear()
                            ctx.bool_opt_memo[_bo_key] = (node, "taut1", None)
                            return (0.0, [_make_stage(0.0, "Const/Param",
                                    signal="[1b ==-tautology -> 1]")])
                    _bo_abs_cached = (
                        frozenset(find_absorbed_indices(op, operands, _ast_equal))
                        if len(operands) >= 2 else frozenset()
                    )
                    if len(ctx.bool_opt_memo) > 32768:
                        ctx.bool_opt_memo.clear()
                    ctx.bool_opt_memo[_bo_key] = (node, "ops", (tuple(operands), _bo_abs_cached))
            else:
                # Compound +/- adder: flatten across BOTH ops so that
                # `(cnt + incr) - decr` becomes one N-input adder, not a
                # serial Add->Sub chain. Synthesis turns this into one
                # compound adder; treating it as a single layer matches that.
                operands = flatten_add_sub(node)
                _raw_operands = list(operands)
                operands = [o for o in operands if _eval_const_int(o, _memo=ctx.const_int_memo) not in (0,)]
                if not operands: operands = [node.get("left"), node.get("right")]

            _nary_sgn = False
            if op in ("+", "-", "&", "|", "^", "~^", "^~"):
                _ssa_m = ctx.signed_ssa_memo.setdefault(ctx.ssa_frame_ids[-1], {}) if ctx.ssa_frame_ids else None
                _eff_sgn_memo = _ssa_m if _ssa_m is not None else ctx.signed_memo
                _n_sgn_lu = delay_width._make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo, ssa_memo=_ssa_m)
                _sgn_ops = _raw_operands if op in ("+", "-") else operands
                if ctx.signed_gen != fo4_state._W1_GENERATION[0]:
                    ctx.signed_memo.clear()
                    ctx.signed_path_memo.clear()
                    ctx.signed_ssa_memo.clear()
                    ctx.bool_opt_memo.clear()
                    ctx.signed_gen = fo4_state._W1_GENERATION[0]
                    _ssa_m = ctx.signed_ssa_memo.setdefault(ctx.ssa_frame_ids[-1], {}) if ctx.ssa_frame_ids else None
                    _eff_sgn_memo = _ssa_m if _ssa_m is not None else ctx.signed_memo
                    _n_sgn_lu = delay_width._make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo, ssa_memo=_ssa_m)
                _nary_sgn = _eff_ctx_signed and all(
                    infer_signedness(
                        _o,
                        signed_lookup=_n_sgn_lu,
                        _memo=_eff_sgn_memo,
                    ) is Signedness.SIGNED
                    for _o in _sgn_ops
                )
            op_chains = []
            worst_d, worst_st = -1.0, []
            if delay_memo._M3_ON: _m3w = None; _m3ix = []
            for o in operands:
                d, st = calculate_tree_delay(o, ctx, _depth + 1, _ctx_signed=_nary_sgn)
                op_chains.append((d, st))
                if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
                if d > worst_d:
                    worst_d, worst_st = d, st
                    if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()

            # Diagnostic: log per-operand const status so a failing all-const
            # collapse on a real design can be pinned to a specific operand.
            # Tag is `[CFOLD]` (greppable, not confused with `||` etc.).
            # For non-const operands we dump the FULL stage chain so the user
            # can identify exactly which sub-expression broke the fold.
            _dbg = logging.getLogger(__name__)
            if _dbg.isEnabledFor(logging.DEBUG):
                for i, (d, st) in enumerate(op_chains):
                    # C1a: this log quotes the stage text, so it is an EAGER
                    # consumer -- materialise the chains it is about to dump.
                    _materialize_stages(st)
                    is_c = delay_memo._is_const_only(st)
                    last_op = st[-1].get("operator") if st else "(none)"
                    last_sig = st[-1].get("signal") if st else "(none)"
                    snip = delay_width._operand_snippet(operands[i]) if i < len(operands) else "?"
                    _dbg.debug("[CFOLD] op=%r operand[%d]: d=%.2f, const=%s, "
                               "last_stage=(op=%r, sig=%r), snippet=%r",
                               op, i, d, is_c, last_op, last_sig, snip)
                    if not is_c:
                        for j, _stg in enumerate(st):
                            _dbg.debug("[CFOLD]   stage[%d]: op=%r delay=%.2f sig=%r",
                                       j, _stg.get("operator"),
                                       float(_stg.get("delay", 0.0)),
                                       _stg.get("signal", ""))

            if op_chains and all(delay_memo._is_const_only(st) for _, st in op_chains):
                return (0.0, [_make_stage(0.0, "Const/Param", signal=f"[const-{op}-tree]")])

            if op in ("&&", "||", "&", "|") and len(operands) >= 2:
                _abs_idxs = _bo_abs_cached if _bo_abs_cached is not None else find_absorbed_indices(op, operands, _ast_equal)
                if _abs_idxs:
                    _keep_pairs = [
                        (o, ch) for _idx, (o, ch) in enumerate(zip(operands, op_chains))
                        if _idx not in _abs_idxs or delay_width._has_incomplete_stop(ch[1])
                    ]
                    if _keep_pairs and len(_keep_pairs) < len(operands):
                        operands = [o for o, _ in _keep_pairs]
                        op_chains = [ch for _, ch in _keep_pairs]
                        worst_d, worst_st = -1.0, []
                        for _ad, _ast in op_chains:
                            if (_ad > worst_d
                                    or (_ad == worst_d and delay_memo._is_const_only(worst_st) and not delay_memo._is_const_only(_ast))):
                                worst_d, worst_st = _ad, _ast
                        if len(operands) == 1:
                            return (max(0.0, worst_d), list(worst_st))

            # Drop const operands from && / || trees so a genvar/parameter
            # operand (e.g. `expr && g_uop`) doesn't show up in the snippet
            # as a runtime input and doesn't inflate the layer count. The
            # synthesised AND/OR collapses around the constant value:
            # `expr && const_truthy -> expr`, `expr && 0 -> 0` -- in both
            # cases the runtime delay contribution comes only from `expr`.
            # Compound +/- stays as-is so adder width / fanin estimates are
            # not affected.
            if op in ("&&", "||"):
                real_pairs = [(o, ch) for o, ch in zip(operands, op_chains) if not delay_memo._is_const_only(ch[1])]
                if real_pairs and len(real_pairs) < len(operands):
                    if delay_memo._M3_ON: _m3w = delay_memo._m3_first_max_real(_m3ix, op_chains)
                    operands = [o for o, _ in real_pairs]
                    op_chains = [ch for _, ch in real_pairs]
                    worst_d, worst_st = -1.0, []
                    for d, st in op_chains:
                        if d > worst_d: worst_d, worst_st = d, st
                    # Single surviving operand collapses to its own chain;
                    # no AND/OR gate remains after const folding.
                    if len(operands) == 1:
                        if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
                        return (max(0.0, worst_d), list(worst_st))
            elif op == "&":
                if any(delay_width._is_proven_const_zero(o, ch[1], global_signal_map)
                       for o, ch in zip(operands, op_chains)):
                    return (0.0, [_make_stage(0.0, "Const/Param", signal="[bitwise-&-0]")])
            elif op == "|":
                live_pairs = [
                    (o, ch) for o, ch in zip(operands, op_chains)
                    if not delay_width._is_proven_const_zero(o, ch[1], global_signal_map)
                ]
                if not live_pairs:
                    return (0.0, [_make_stage(0.0, "Const/Param", signal="[bitwise-|-0]")])
                if len(live_pairs) < len(operands):
                    operands = [o for o, _ in live_pairs]
                    op_chains = [ch for _, ch in live_pairs]
                    worst_d, worst_st = -1.0, []
                    for d, st in op_chains:
                        if (d > worst_d
                                or (d == worst_d and delay_memo._is_const_only(worst_st) and not delay_memo._is_const_only(st))):
                            worst_d, worst_st = d, st
                    if len(operands) == 1:
                        return (max(0.0, worst_d), list(worst_st))

            worst_d = max(0.0, worst_d)
            if op in ("&&", "||"):
                layers = max(1, _log2_ceil(len(operands)))
                # All-1-bit operand optimisation. `a && b` and `a || b` on
                # 1-bit signals collapse to a single AND/OR gate in synth
                # (no reduction-OR-per-operand step needed since each side
                # is already a single bit). Drop from the pessimistic 1.5
                # FO4/layer logical model to the bitwise 1.0 FO4/layer and
                # relabel as `Tree And/Or N-op (1b)` so the report makes
                # the bitwise mapping obvious. Mixed-width / wide operands
                # stay on the logical model since `&&` of an N-bit signal
                # implies an OR-reduction first.
                op_widths = [
                    delay_width._node_width(o, global_signal_map, elaborator_inst_map)
                    for o in operands
                ]
                # 2-operand && / || is just one gate -- no tree structure --
                # so drop the "Tree" prefix and "N-op" suffix to match the
                # plain binary AND/OR labels (`And (1b)`, `LogAnd`). The
                # tree label only adds clarity once we're amortising
                # multiple operands across log2(N) layers.
                _is_tree = len(operands) > 2
                if op_widths and all(w == 1 for w in op_widths):
                    bw_op = "&" if op == "&&" else "|"
                    per_layer = delay_memo.op_fo4(bw_op, 1)
                    width = 1
                    label = (
                        f"Tree {delay_width._op_label(bw_op)} {len(operands)}-op"
                        if _is_tree else delay_width._op_label(bw_op)
                    )
                else:
                    per_layer = 1.5
                    width = None
                    label = (
                        f"Tree {delay_width._op_label(op)} {len(operands)}-op"
                        if _is_tree else delay_width._op_label(op)
                    )
            elif op in ("&", "|"):
                # Bitwise AND/OR over N flattened operands. Synth balances the
                # operands into a log2(N)-deep tree of 1.0-FO4 gates rather than
                # the (N-1)-deep serial chain pyslang's nested BinaryAnd/Or
                # implies. 2 operands == one plain gate (`And (Nb)` / `Or (Nb)`);
                # 3+ amortise across the tree (`Tree And N-op (Nb)`). Width is
                # the result width (for the label); per-layer delay is 1.0
                # regardless of width.
                layers = max(1, _log2_ceil(len(operands)))
                width = delay_width._node_width(node, global_signal_map, elaborator_inst_map)
                per_layer = delay_memo.op_fo4(op, width)  # 1.0 for bitwise &/|
                _is_tree = len(operands) > 2
                label = (
                    f"Tree {delay_width._op_label(op)} {len(operands)}-op"
                    if _is_tree else delay_width._op_label(op)
                )
            else:
                # 2-op compound adder stays one CPA layer; 3+ ops use Dadda 3:2 CSA+CPA.
                width = delay_width._node_width(node, global_signal_map, elaborator_inst_map)
                per_layer = delay_memo.op_fo4("+", width)
                if len(operands) >= 3:
                    _arrs = [max(0.0, d) for d, _ in op_chains]
                    _csa_tot, _csa_lv, _used_csa = dadda_csa_cpa_delay(_arrs, width, per_layer)
                    if _used_csa:
                        layer_delay = round(max(0.0, _csa_tot - worst_d), 6)
                        label = f"CSA({_csa_lv})+CPA {len(operands)}-op"
                    else:
                        layers = 1
                        layer_delay = per_layer
                        label = f"Compound +/- {len(operands)}-op"
                else:
                    layers = 1
                    layer_delay = per_layer
                    label = f"Compound +/- {len(operands)}-op"
                sig = LazySignal(delay_width._sig_tree, operands, op)
                out = list(worst_st) if worst_st else [_make_stage(0.0, "Empty", signal="[empty tree]")]
                out.append(_make_stage(layer_delay, label, bit_width=width, signal=sig))
                if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
                return (worst_d + layer_delay, out)
            layer_delay = layers * per_layer
            _raw_fl_d = worst_d + layer_delay
            sig = LazySignal(delay_width._sig_tree, operands, op)
            if op in ("||", "|") and len(operands) >= 2:
                if not any(delay_width._has_incomplete_stop(_ch[1]) for _ch in op_chains):
                    _qm_sgn = delay_width._make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo)
                    _qm_sw = delay_width._make_strict_width_fn(global_signal_map, elaborator_inst_map)
                    _qm = simplify_const_eq_disjunction(
                        operands, _ast_equal,
                        const_map=delay_width._safe_param_map(),
                        signed_fn=lambda _n: infer_signedness(_n, signed_lookup=_qm_sgn),
                        width_fn=_qm_sw,
                        max_width=6,
                    )
                    if _qm is not None:
                        if _qm[0] == "const":
                            return (0.0, [_make_stage(0.0, "Const/Param", signal=f"[qm-sop -> {_qm[1]}]")])
                        _qx, _n_imp, _max_lit, _has_inv, _qw = _qm[1], _qm[3], _qm[4], _qm[5], _qm[6]
                        _qxd, _qxst = calculate_tree_delay(_qx, ctx, _depth + 1)
                        _sop_d = qm_sop_delay(_n_imp, _max_lit, bool(_has_inv))
                        if max(0.0, _qxd) + _sop_d < _raw_fl_d:
                            _out = list(_qxst)
                            _out.append(_make_stage(_sop_d, f"QM-SOP ({_n_imp}pi/{_qw}b)",
                                                    bit_width=_qw, signal=sig))
                            return (max(0.0, _qxd) + _sop_d, _out)
                _oh_hit = _try_onehot_decode_or(operands, _raw_fl_d, ctx, _depth, sig)
                if _oh_hit is not None:
                    return _oh_hit
            out = list(worst_st) if worst_st else [_make_stage(0.0, "Empty", signal="[empty tree]")]
            out.append(_make_stage(layer_delay, label, bit_width=width, signal=sig))
            if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
            return (_raw_fl_d, out)

        _b_l_sgn = False
        _b_r_sgn = False
        if op in ("+", "-", "*", "/", "%", "&", "|", "^", "~^", "^~"):
            if _eff_ctx_signed:
                if ctx.signed_gen != fo4_state._W1_GENERATION[0]:
                    ctx.signed_memo.clear()
                    ctx.signed_path_memo.clear()
                    ctx.signed_ssa_memo.clear()
                    ctx.signed_gen = fo4_state._W1_GENERATION[0]
                _b_ssa_m = ctx.signed_ssa_memo.setdefault(ctx.ssa_frame_ids[-1], {}) if ctx.ssa_frame_ids else None
                _b_eff_memo = _b_ssa_m if _b_ssa_m is not None else ctx.signed_memo
                _b_sgn_lu = delay_width._make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo, ssa_memo=_b_ssa_m)
                _b_l_sgn = (
                    infer_signedness(
                        node.get("left"),
                        signed_lookup=_b_sgn_lu,
                        _memo=_b_eff_memo,
                    ) is Signedness.SIGNED
                    and infer_signedness(
                        node.get("right"),
                        signed_lookup=_b_sgn_lu,
                        _memo=_b_eff_memo,
                    ) is Signedness.SIGNED
                )
            _b_r_sgn = _b_l_sgn
        elif op in ("==", "!=", "===", "!==", "==?", "!=?", "<", "<=", ">", ">="):
            if ctx.signed_gen != fo4_state._W1_GENERATION[0]:
                ctx.signed_memo.clear()
                ctx.signed_path_memo.clear()
                ctx.signed_ssa_memo.clear()
                ctx.signed_gen = fo4_state._W1_GENERATION[0]
            _b_ssa_m = ctx.signed_ssa_memo.setdefault(ctx.ssa_frame_ids[-1], {}) if ctx.ssa_frame_ids else None
            _b_eff_memo = _b_ssa_m if _b_ssa_m is not None else ctx.signed_memo
            _b_sgn_lu = delay_width._make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo, ssa_memo=_b_ssa_m)
            _b_l_sgn = (
                infer_signedness(
                    node.get("left"),
                    signed_lookup=_b_sgn_lu,
                    _memo=_b_eff_memo,
                ) is Signedness.SIGNED
                and infer_signedness(
                    node.get("right"),
                    signed_lookup=_b_sgn_lu,
                    _memo=_b_eff_memo,
                ) is Signedness.SIGNED
            )
            _b_r_sgn = _b_l_sgn
        elif op in ("<<", ">>", "<<<", ">>>"):
            _b_l_sgn = _eff_ctx_signed
        l_d, l_st = calculate_tree_delay(node.get("left"), ctx, _depth + 1, _ctx_signed=_b_l_sgn)
        _m3l = delay_memo._m3_kid() if delay_memo._M3_ON else None
        r_d, r_st = calculate_tree_delay(node.get("right"), ctx, _depth + 1, _ctx_signed=_b_r_sgn)
        _m3r = delay_memo._m3_kid() if delay_memo._M3_ON else None

        sig = LazySignal(delay_width._sig_binary, node.get("left"), node.get("right"), op)

        # All-const binary op -> compile-time constant.
        if delay_memo._is_const_only(l_st) and delay_memo._is_const_only(r_st):
            return (0.0, [_make_stage(0.0, "Const/Param", signal=sig)])

        if op in ("==", "!="):
            _meq = simplify_masked_eq(
                op, node.get("left"), node.get("right"),
                const_map=delay_width._safe_param_map(),
            )
            if _meq is not None:
                _mk, _mv, _mx, _mc = _meq
                if _mk == "const":
                    return (0.0, [_make_stage(0.0, "Const/Param",
                                              signal=f"[masked-eq -> {_mv}]")])
                _xd, _xst = calculate_tree_delay(_mx, ctx, _depth + 1)
                _out = list(_xst)
                if _mk == "bit":
                    _lbl = "MaskedEq (1b-inv)" if _mv > 0.0 else "MaskedEq (1b)"
                    _out.append(_make_stage(_mv, _lbl, bit_width=1, signal=sig))
                    return (max(0.0, _xd) + _mv, _out)
                _meq_d = delay_memo.op_fo4(op, _mc)
                _out.append(_make_stage(_meq_d, f"{delay_width._op_label(op)} (masked)",
                                        bit_width=_mc, signal=sig))
                return (max(0.0, _xd) + _meq_d, _out)

        if op in ("<", "<=", ">", ">=", "==", "!="):
            _ac_cmap = delay_width._safe_param_map()
            _ac_hit = delay_width._match_add_const_cmp(op, node.get("left"), node.get("right"), _ac_cmap)
            if _ac_hit is not None and not delay_width._has_incomplete_stop(l_st) and not delay_width._has_incomplete_stop(r_st):
                _add_n, _ac_x, _c1_n, _c1, _c2_n, _c2, _eff_op = _ac_hit
                _ac_sgn = delay_width._make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo)
                _ac_sw = delay_width._make_strict_width_fn(global_signal_map, elaborator_inst_map)
                _s_add = infer_signedness(_add_n, signed_lookup=_ac_sgn)
                _s_x = infer_signedness(_ac_x, signed_lookup=_ac_sgn)
                if _s_add is Signedness.UNSIGNED and _s_x is Signedness.UNSIGNED:
                    _wx = delay_width._expr_exact_width(_ac_x, _ac_sw)
                    _wc1 = delay_width._expr_exact_width(_c1_n, _ac_sw)
                    _wc2 = delay_width._expr_exact_width(_c2_n, _ac_sw)
                    if (isinstance(_wx, int) and _wx > 0
                            and isinstance(_wc1, int) and _wc1 > 0
                            and isinstance(_wc2, int) and _wc2 > 0):
                        _w_cmp = max(_wx, _wc1, _wc2)
                        _iv_x = eval_interval(
                            _ac_x,
                            width_lookup=_ac_sw,
                            signed_lookup=lambda _n: infer_signedness(_n, signed_lookup=_ac_sgn),
                            const_map=_ac_cmap,
                        )
                        _folded = fold_unsigned_add_cmp(_iv_x, _c1, _c2, _w_cmp, _eff_op)
                        if _folded is not None:
                            if _folded[0] == "const":
                                return (0.0, [_make_stage(0.0, "Const/Param",
                                                          signal=f"[add-cmp -> {int(_folded[1])}]")])
                            _xd, _xst = calculate_tree_delay(_ac_x, ctx, _depth + 1)
                            _cmp_d = delay_memo.op_fo4(_eff_op, _w_cmp)
                            _opt_d = max(0.0, _xd) + _cmp_d
                            _raw_d = max(l_d, r_d) + delay_memo.op_fo4(op, _w_cmp)
                            if _opt_d < _raw_d:
                                _out = list(_xst)
                                _out.append(_make_stage(_cmp_d, f"{delay_width._op_label(_eff_op)} (add-cmp)",
                                                        bit_width=_w_cmp, signal=sig))
                                return (_opt_d, _out)

        if op == "^":
            if delay_width._is_proven_const_zero(node.get("left"), l_st, global_signal_map):
                _out = list(r_st)
                _out.append(_make_stage(0.0, "Xor (const-0)", signal=sig))
                if delay_memo._M3_ON: delay_memo._m3_keep(_m3r); delay_memo._m3_keepB_from([_m3l, _m3r], _m3r)
                return (max(0.0, r_d), _out)
            if delay_width._is_proven_const_zero(node.get("right"), r_st, global_signal_map):
                _out = list(l_st)
                _out.append(_make_stage(0.0, "Xor (const-0)", signal=sig))
                if delay_memo._M3_ON: delay_memo._m3_keep(_m3l); delay_memo._m3_keepB_from([_m3l, _m3r], _m3l)
                return (max(0.0, l_d), _out)
            if (id(node), _cur_ssa_fid) not in ctx.gf2_skip_ids:
                _gf2_res = _flatten_gf2_cached(node, ctx)
                _gf2_raw = max(0.0, max(l_d, r_d)) + delay_memo.op_fo4("^", 1)
                _gf2_hit = _try_gf2_xor(_gf2_res, _gf2_raw, ctx, _depth, sig, None)
                if _gf2_hit is not None:
                    return _gf2_hit

        # Constant-by shift = wire reroute (0 delay): propagate left side.
        # Trigger on either a literal right operand OR a right-operand chain
        # that resolved entirely to Const/Param (e.g. shifting by a parameter
        # like NEnt or a genvar -- still compile-time).
        if op in ("<<", ">>", "<<<", ">>>") and (
            _eval_const_int(node.get("right"), _memo=ctx.const_int_memo) is not None or delay_memo._is_const_only(r_st)
        ):
            out = list(l_st)
            out.append(_make_stage(0.0, f"{delay_width._op_label(op)} (const)", signal=sig))
            if delay_memo._M3_ON: delay_memo._m3_keep(_m3l); delay_memo._m3_keepB_from([_m3l, _m3r], _m3l)
            return (l_d, out)

        # P0.4: prefer the non-const operand's width. SV widens unsized `int`
        # parameters to 32b, which inflates delay; the synthesised logic only
        # needs the signal operand's width.
        # W19 item 3: scoped/imported enum members classify as const here
        # too (the bare form already did, via the param-leaf index).
        l_const = delay_memo._is_const_only(l_st) or delay_width._w19_is_enum_const(node.get("left"))
        r_const = delay_memo._is_const_only(r_st) or delay_width._w19_is_enum_const(node.get("right"))
        l_w = delay_width._node_width(node.get("left"), global_signal_map, elaborator_inst_map) if not l_const else 0
        # W-4: capture the LEFT probe's defaulted flag BEFORE the right
        # call overwrites it (a defaulted 1 is not a measurement).
        _l_wdef = (fo4_state._LAST_NODE_WIDTH_DEFAULTED[0]
                   if not l_const else False)
        r_w = delay_width._node_width(node.get("right"), global_signal_map, elaborator_inst_map) if not r_const else 0
        _r_wdef = (fo4_state._LAST_NODE_WIDTH_DEFAULTED[0]
                   if not r_const else False)
        if l_w > 0 and r_w > 0:
            width = max(l_w, r_w)
        elif l_w > 0:
            width = l_w
        elif r_w > 0:
            width = r_w
        else:
            width = delay_width._node_width(node, global_signal_map, elaborator_inst_map)
        # W-4 (T4, ruled): a LIVE shift bills at the DATA operand's
        # width -- the generic max(l,r) let the AMOUNT's width feed the
        # barrel model (`33'd1 << idx` billed at the promoted amount
        # width). UNRESOLVED keeps the pre-W-4 `width` verbatim, counted.
        if op in ("<<", ">>", "<<<", ">>>"):
            _dw, _dk = delay_width._w4_shift_data_width(node, l_w, l_const, _l_wdef)
            _w4 = fo4_state._DIAG_W4
            if _dw is not None and _dk == "data_const_literal" \
                    and _dw < width:
                # Review finding 1: a lexically NARROW literal (1'd1 in a
                # 33b context) must never LOWER the billing -- context
                # widening makes the lexical size a lower bound only.
                _dw, _dk = None, "literal-not-above-old"
            if _dw is not None and _dk == "data_lhs_context" \
                    and _dw <= width:
                # W-4b: same UP-only discipline for the context rung --
                # a narrower assignment target does not LOWER a live
                # shift in this wave (that direction is a separate
                # ruling; the reason is named, not silent).
                _dw, _dk = None, "lhs-not-above-old"
            if _dw is not None:
                _w4[_dk] += 1
                if _dw != width and len(_w4["samples"]) < 8:
                    # C1a: EAGER consumer (sample list capped at 8).
                    _w4["samples"].append((op, sig.render()[:60], width, _dw))
                width = _dw
            else:
                _w4["unresolved"] += 1
                _rk = _dk or "no-rung"
                _w4["reasons"][_rk] = _w4["reasons"].get(_rk, 0) + 1
                if len(_w4["samples"]) < 8:
                    # C1a: EAGER consumer (sample list capped at 8).
                    _w4["samples"].append((op, sig.render()[:60], width, None))
        # W8-W1 [WIDTH-UNRESOLVED]: a width-SENSITIVE operator that ended up
        # at 1 while at least one operand name's probe DEFAULTED is a
        # candidate under-charge (docs/WIDTH_PROVENANCE_DIAG.md M1/M2). Pure
        # accounting -- `width` is not modified here.
        if width <= 1 and op in delay_width._WIDTH_SENSITIVE_OPS:
            _wu_names = []
            for _side in ("left", "right"):
                _sn = node.get(_side)
                if isinstance(_sn, synth_ir.AST_NODE_TYPES):
                    for _nm in extract_signals(_sn):
                        _wu_names.append(_nm)
                        break
            if (any(_n in fo4_state._WIDTH_DEFAULTED_NAMES for _n in _wu_names)
                    or fo4_state._LAST_NODE_WIDTH_DEFAULTED[0]):
                _wu = fo4_state._DIAG_WIDTH_UNRES
                _wu["sensitive"] += 1
                if len(_wu["samples"]) < 5:
                    _wu["samples"].append((op, [_n[:44] for _n in _wu_names]))
                # W8-W R3 (NUMERIC): declaration-width fallback over the
                # defaulted operand names; first resolvable width bills.
                # W-4 (review finding 4): SHIFTS are excluded -- this
                # loop iterates BOTH operand names including the AMOUNT,
                # and W-4 owns shift width (its UNRESOLVED verdict must
                # not be overridden by an amount-side declaration).
                for _n in (_wu_names
                           if op not in ("<<", ">>", "<<<", ">>>")
                           else ()):
                    _fbw, _fbk = delay_width._r3_width_fallback(_n, "op")
                    if _fbw:
                        width = _fbw
                        _r3d = fo4_state._DIAG_R3
                        _r3d["op_fixed"] += 1
                        if _fbk == "bare-unique":
                            _r3d["bare_fixed"] += 1
                        elif _fbk == "member-unique":
                            _r3d["member_fixed"] += 1
                        if len(_r3d["samples"]) < 8:
                            _r3d["samples"].append((op, _n, _fbw))
                        break
                # W-2 (ruled): sized-literal backstop -- fires ONLY after
                # every declaration route failed (the W-3 roster with a
                # sized literal on the other side of the operator).
                # W-4 (review finding 4): shifts excluded here too -- a
                # sized AMOUNT literal (x << 3'd4) must not set the width.
                if width <= 1 and op not in ("<<", ">>", "<<<", ">>>"):
                    _lw = delay_width._w2_sized_literal_width(node)
                    if _lw:
                        width = _lw
                        _r3d = fo4_state._DIAG_R3
                        _r3d["lit_fixed"] += 1
                        _kd = _r3d["kinds"]
                        _kd["sized-literal"] = _kd.get("sized-literal",
                                                       0) + 1
                        if len(_r3d["samples"]) < 8:
                            _r3d["samples"].append(
                                (op, "<sized-literal>", _lw))
                # W19 item 3 (ruled): enum-const width floor -- the W-2
                # analogue. Fires only after every declaration route AND
                # the sized-literal backstop failed; direction UP from
                # the width-1 default, exact per SV max-of-operands
                # (an enum member's self-determined width is its enum's
                # base width). Heals scoped enum constants
                # directly and Eq comparisons against them via crossover-max
                # (the Eq gets a healthy side even while the variable
                # side stays defaulted).
                if width <= 1 and op not in ("<<", ">>", "<<<", ">>>"):
                    _ew = max(
                        delay_width._w19_enum_const_width(node.get("left")) or 0,
                        delay_width._w19_enum_const_width(node.get("right")) or 0)
                    if _ew > 1:
                        width = _ew
                        _r3d = fo4_state._DIAG_R3
                        _kd = _r3d["kinds"]
                        _kd["enum-const"] = _kd.get("enum-const", 0) + 1
                        if len(_r3d["samples"]) < 8:
                            _r3d["samples"].append(
                                (op, "<enum-const>", _ew))
                # W8-W R2 dump (opt-in; reuses _wu_names -- NO extra call
                # into any pinned helper). op_fo4 is not a pinned label.
                if fo4_state._WIDTH_DUMP is not None:
                    _dn = [_n for _n in _wu_names
                           if _n in fo4_state._WIDTH_DEFAULTED_NAMES] or _wu_names
                    for _n in _dn:
                        _nn, _nb, _ns2 = delay_width._r2_norm_operand(_n)
                        fo4_state._WDUMP_RECORDS.append({
                            # W18c legibility rule (ruled 2026-08-24): the
                            # class is stamped when THIS OPERAND's probe
                            # defaulted, but billed_width is the op's FINAL
                            # width after the other operand / R3 / W-2
                            # rescues. Reading "defaulted" off a record
                            # whose op billed >1 is the two-ways trap --
                            # split the class so each name means one thing.
                            "class": ("width-sensitive-defaulted"
                                      if int(width) <= 1
                                      else "probe-defaulted-op-resolved"),
                            "op": op,
                            "operand": _nn,
                            "operand_base": _nb,
                            "select": _ns2,
                            "scope": _nb.rsplit(".", 1)[0] if "." in _nb else "",
                            "leaf": _nb.rsplit(".", 1)[-1],
                            "lhs": fo4_state._WDUMP_ENDPOINT[0],
                            "endpoint": fo4_state._WDUMP_ENDPOINT[0],
                            "billed_width": int(width),
                            "billed_cost": round(delay_memo.op_fo4(op, width), 4),
                            "via": ("node-width-default"
                                    if fo4_state._LAST_NODE_WIDTH_DEFAULTED[0]
                                    and _n not in fo4_state._WIDTH_DEFAULTED_NAMES
                                    else "probe-default"),
                        })
        # [WIDTH-DIAG] capture the FIRST 5 binary-op widths > 64b. These
        # are candidates for a struct-level escape -- get_bit_width_from_
        # elaborator returning the whole struct width when only a small
        # field should have been measured. Dump the operand kinds and
        # the extracted signal names so the operator can pinpoint the
        # AST shape that escapes the field drill.
        if width > 64 and fo4_state._WIDTH_DIAG["hits"] < 5:
            def _probe_shape(n):
                if not isinstance(n, synth_ir.AST_NODE_TYPES): return None
                names = extract_signals(n) if 'extract_signals' in globals() else []
                return {
                    "kind": n.get("kind"),
                    "left_kind": (n.get("left") or {}).get("kind") if isinstance(n.get("left"), synth_ir.AST_NODE_TYPES) else None,
                    "right_kind": (n.get("right") or {}).get("kind") if isinstance(n.get("right"), synth_ir.AST_NODE_TYPES) else None,
                    "names": names[:2],
                }
            fo4_state._WIDTH_DIAG["samples"].append({
                "op": op,
                "width": width,
                "l_w": l_w, "r_w": r_w,
                "left":  _probe_shape(node.get("left")),
                "right": _probe_shape(node.get("right")),
                # C1a: EAGER consumer (capped at 5 hits, width > 64 only).
                "sig": sig.render()[:80],
            })
            fo4_state._WIDTH_DIAG["hits"] += 1
        if op == "**":
            return delay_scc_prep._bill_power_op(node.get("left"), l_d, l_st, r_d, r_st, width, sig)
        if op == "*":
            _l_cv = delay_width._safe_const_int(node.get("left"))
            _r_cv = delay_width._safe_const_int(node.get("right"))
            if _l_cv == 0 or _r_cv == 0:
                return (0.0, [_make_stage(0.0, "Const/Param", signal="[mul-0]")])
            _c_side = None
            _bd, _bst = 0.0, []
            if _l_cv is not None and _r_cv is None:
                _c_side, _bd, _bst = _l_cv, max(0.0, r_d), r_st
            elif _r_cv is not None and _l_cv is None:
                _c_side, _bd, _bst = _r_cv, max(0.0, l_d), l_st
            if _c_side is not None and _c_side > 0 and (_c_side & (_c_side - 1)) == 0:
                _out = list(_bst)
                _out.append(_make_stage(0.0, "MulPow2 (const)", bit_width=width, signal=sig))
                return (_bd, _out)
            _m_ssa_m = ctx.signed_ssa_memo.setdefault(ctx.ssa_frame_ids[-1], {}) if ctx.ssa_frame_ids else None
            _sgn_fn = delay_width._make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo, ssa_memo=_m_ssa_m)
            _is_u1_l = (not l_const and ((l_w == 1 and not _l_wdef) or delay_width._is_proven_1b(node.get("left"), elaborator_inst_map))
                        and infer_signedness(node.get("left"), signed_lookup=_sgn_fn) is Signedness.UNSIGNED)
            _is_u1_r = (not r_const and ((r_w == 1 and not _r_wdef) or delay_width._is_proven_1b(node.get("right"), elaborator_inst_map))
                        and infer_signedness(node.get("right"), signed_lookup=_sgn_fn) is Signedness.UNSIGNED)
            if width > 1 and (_is_u1_l or _is_u1_r):
                _out = list(l_st if l_d >= r_d else r_st)
                _out.append(_make_stage(1.0, "Mul1bAnd", bit_width=width, signal=sig))
                return (max(l_d, r_d) + 1.0, _out)
            if _c_side is not None and _c_side > 0:
                _k_naf = naf_nonzero_count(_c_side)
                if 2 <= _k_naf <= 6:
                    _naf_tot, _naf_lv, _ = dadda_csa_cpa_delay(
                        [_bd] * _k_naf, width, delay_memo.op_fo4("+", width)
                    )
                    _fin_d = min(_naf_tot, _bd + delay_memo.op_fo4("*", width))
                    _sd = round(max(0.0, _fin_d - _bd), 6)
                    _out = list(_bst)
                    _out.append(_make_stage(_sd, f"MulConst NAF-{_k_naf}", bit_width=width, signal=sig))
                    return (_bd + _sd, _out)
        if op in ("/", "%"):
            _r_cv = delay_width._safe_const_int(node.get("right"))
            if _r_cv is not None and _r_cv > 0:
                _d_ssa_m = ctx.signed_ssa_memo.setdefault(ctx.ssa_frame_ids[-1], {}) if ctx.ssa_frame_ids else None
                _sgn_fn = delay_width._make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo, ssa_memo=_d_ssa_m)
                if infer_signedness(node, signed_lookup=_sgn_fn) is Signedness.UNSIGNED:
                    if (_r_cv & (_r_cv - 1)) == 0:
                        _bd = max(0.0, l_d)
                        _out = list(l_st)
                        _out.append(_make_stage(0.0, f"{delay_width._op_label(op)}Pow2 (const)", bit_width=width, signal=sig))
                        return (_bd, _out)
                    if (_r_cv >= 3
                            and not delay_width._has_incomplete_stop(l_st)
                            and not delay_width._has_incomplete_stop(r_st)
                            and infer_signedness(node.get("left"), signed_lookup=_sgn_fn) is Signedness.UNSIGNED):
                        _dm_sw = delay_width._make_strict_width_fn(global_signal_map, elaborator_inst_map)
                        _dm_iv = eval_interval(
                            node.get("left"),
                            width_lookup=_dm_sw,
                            signed_lookup=lambda _n: infer_signedness(_n, signed_lookup=_sgn_fn),
                            const_map=delay_width._safe_param_map(),
                        )
                        if can_simplify_unsigned_div_mod(_dm_iv, _r_cv):
                            _bd = max(0.0, l_d)
                            if op == "/":
                                _opt_d = min(delay_memo.op_fo4(">=", width), delay_memo.op_fo4("/", width))
                                _lbl = "Div (cmp<2C)"
                            else:
                                _opt_d = min(
                                    max(delay_memo.op_fo4(">=", width), delay_memo.op_fo4("-", width)) + fo4_state.MUX_DELAY,
                                    delay_memo.op_fo4("%", width),
                                )
                                _lbl = "Mod (sub<2C)"
                            _out = list(l_st)
                            _out.append(_make_stage(_opt_d, _lbl, bit_width=width, signal=sig))
                            return (_bd + _opt_d, _out)
        if op in ("<<", ">>", "<<<", ">>>"):
            _s_ssa_m = ctx.signed_ssa_memo.setdefault(ctx.ssa_frame_ids[-1], {}) if ctx.ssa_frame_ids else None
            _sgn_fn = delay_width._make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo, ssa_memo=_s_ssa_m)
            _data_sgn = infer_signedness(node.get("left"), signed_lookup=_sgn_fn)
            _bs_dw = 1 if (not l_const and delay_width._is_proven_1b(node.get("left"), elaborator_inst_map)) else width
            _eff_sgn = _data_sgn if (_eff_ctx_signed or (_bs_dw is not None and _bs_dw > 1)) else Signedness.UNSIGNED
            _shift_w = r_w if (not r_const and r_w > 0 and not _r_wdef) else None
            _bs = barrel_shift_delay(
                op, _bs_dw, _shift_w, l_d, r_d, _eff_sgn, mux_delay=fo4_state.MUX_DELAY
            )
            if _bs is not None:
                _bs_tot, _bs_sd, _bs_mode, _bs_pick_r = _bs
                if _bs_pick_r:
                    _bd, _bst = max(0.0, r_d), r_st
                    if delay_memo._M3_ON: delay_memo._m3_keep(_m3r); delay_memo._m3_keepB_from([_m3l, _m3r], _m3r)
                else:
                    _bd, _bst = max(0.0, l_d), l_st
                    if delay_memo._M3_ON: delay_memo._m3_keep(_m3l); delay_memo._m3_keepB_from([_m3l, _m3r], _m3l)
                _sd = round(max(0.0, _bs_tot - _bd), 6)
                _sfx = (
                    " (wire)" if _bs_mode == "wire"
                    else (" (fill)" if _bs_mode == "barrel-fill"
                          else (" (gate)" if _bs_mode == "shift1b-gate" else ""))
                )
                _out = list(_bst)
                _out.append(_make_stage(_sd, f"{delay_width._op_label(op)}{_sfx}", bit_width=_bs_dw, signal=sig))
                return (_bd + _sd, _out)
        op_delay = delay_memo.op_fo4(op, width)
        if l_d >= r_d:
            out = list(l_st)
            if delay_memo._M3_ON: delay_memo._m3_keep(_m3l); delay_memo._m3_keepB_from([_m3l, _m3r], _m3l)
        else:
            out = list(r_st)
            if delay_memo._M3_ON: delay_memo._m3_keep(_m3r); delay_memo._m3_keepB_from([_m3l, _m3r], _m3r)
        out.append(_make_stage(op_delay, delay_width._op_label(op), bit_width=width, signal=sig))
        return (max(l_d, r_d) + op_delay, out)

    if node.get("operand"):
        op_tok = node.get("operatorToken", {})
        op = get_text_safe(op_tok) if op_tok else (node.get("operator", "") or text)
        operand_expr = node.get("operand", {})
        _uw = operand_expr
        while isinstance(_uw, synth_ir.AST_NODE_TYPES) and _uw.get("kind") == "ParenthesizedExpression":
            _nxt = _uw.get("expression") or _uw.get("expr")
            if not isinstance(_nxt, synth_ir.AST_NODE_TYPES):
                break
            _uw = _nxt
        _is_art_op = (
            isinstance(_uw, synth_ir.AST_NODE_TYPES)
            and _uw.get("kind") in (
                "ArtificialExprSelect", "ArtificialExprMember",
                "InlinedStructReturn", "ArtificialSeqGraph",
                "ArtificialSsaSlot", "ArtificialCoverMax",
            )
        )
        operand_name = "" if _is_art_op else extract_single_name(operand_expr)

        if op in ("|", "&", "^", "~|", "~&", "~^"):
            width = (
                delay_width._node_width(_uw, global_signal_map, elaborator_inst_map)
                if _is_art_op
                else _svcs.get_bit_width_from_elaborator(elaborator_inst_map, operand_name)
            )
            _wu_defaulted = fo4_state._LAST_WIDTH_DEFAULTED[0] if not _is_art_op else fo4_state._LAST_NODE_WIDTH_DEFAULTED[0]
            if width <= 1 and not _is_art_op:
                width = delay_width._node_width(operand_expr, global_signal_map, elaborator_inst_map)
                # W18 Family-D collateral (measured on w8r3_probe_prn): when
                # the slice bounds are SYMBOLIC, _node_width falls back to
                # the whole-base conservative upper bound, which used to
                # PREEMPT the R3 funnel's exact per-scope select arithmetic
                # -- red_o billed base 10 (6.0) where [WPrnId-1:5] = 5b
                # (4.5) is the R3b-validated truth. The exact leg died with
                # the D fix because substituted operands stopped carrying
                # the FunctionPort formal name the leg was keyed on. Give
                # the funnel its chance first; the conservative bound
                # stands only where the funnel also dies (never-guess
                # skips stay skips). NAMED LATENT RISK (review leg 1,
                # 2026-08-22, unproven-unreachable through this gate):
                # _r3_apply's trailing-RANGE rule returns the range's
                # ELEMENT COUNT, ignoring inner packed dims; reaching it
                # here needs the direct probe to default on a base whose
                # element width > 1, which the reviewer could not
                # construct. Guard candidate queued (docs sec 42.9).
                if (width > 1 and isinstance(operand_expr, synth_ir.AST_NODE_TYPES)
                        and delay_width._part_select_width(operand_expr) == 0
                        and delay_width._has_part_select(operand_expr)):
                    _fbw, _fbk = delay_width._r3_width_fallback(operand_name, "red")
                    if _fbw:
                        width = _fbw
                        _r3d = fo4_state._DIAG_R3
                        _r3d["red_fixed"] += 1
                        if len(_r3d["samples"]) < 8:
                            _r3d["samples"].append(
                                ("reduction-slice", operand_name, _fbw))
            # W8-W R3 (NUMERIC): the declaration-width fallback fires only
            # where both existing lookups defaulted -- exactly the
            # SUSPECT/UNVERIFIED wire population W-1/W-1b marked. Direction
            # UP by construction (a wire 0.0 becomes a real reduction).
            if width <= 1:
                _fbw, _fbk = delay_width._r3_width_fallback(operand_name, "red")
                if _fbw:
                    width = _fbw
                    _r3d = fo4_state._DIAG_R3
                    _r3d["red_fixed"] += 1
                    if _fbk == "bare-unique":
                        _r3d["bare_fixed"] += 1
                    elif _fbk == "member-unique":
                        _r3d["member_fixed"] += 1
                    if len(_r3d["samples"]) < 8:
                        _r3d["samples"].append(
                            ("reduction", operand_name, _fbw))
            # 1-bit operand: `|x[0]`, `&x[0]`, `^x[0]` all degenerate to
            # `x[0]` itself (or its negation for the ~variants). Synth
            # tools peephole this to a wire / inverter, so the reduction
            # gate vanishes. Don't apply the `max(1, ...)`-style floor
            # that used to charge one full 1.5 FO4 level on 1-bit input.
            if width <= 1:
                # (W2-C2 m4/m5 note: the ruled 1-bit floor was NOT applied to
                # reductions -- |x[0] IS a wire, adjudicated at ETA and pinned
                # by the eta_y_* / f1nf_* gates. The DIAG counter sizes the
                # exposure on the real run instead.)
                fo4_state._DIAG_M4M5["reduction_1b_wire"] += 1
                # W8-W1 [WIDTH-UNRESOLVED] (W0, ruled blocking question):
                # reduction cost IS width-dependent, so a DEFAULTED probe
                # here charges 0.0 where log2(w)*1.5 is correct. Classify
                # every wire event by WHY it is 1-bit so a defaulted one
                # cannot hide among the legitimately-1-bit ones. Accounting
                # only -- the ETA-adjudicated wire value is unchanged.
                _psw = delay_width._part_select_width(_uw) if isinstance(_uw, synth_ir.AST_NODE_TYPES) else 0
                _obare = bool(operand_name) and ("." not in operand_name.split("[")[0])
                # W8-R1 (ruled): classify by the EVIDENCE that the operand
                # is 1 bit, not by name shape. Before R1 an indexed name was
                # certified "indexed-element" merely for having a bracket,
                # while its width had actually come from _node_width's
                # unflagged default -- a classifier resting on the machinery
                # under suspicion. Only a resolved part-select range or a
                # measured type width now counts as evidence.
                _nw_defaulted = fo4_state._LAST_NODE_WIDTH_DEFAULTED[0]
                if _psw == 1:
                    _rcls = "measured-partsel-1b"
                elif _obare:
                    _rcls = "SUSPECT-bare-name"
                elif _wu_defaulted:
                    _rcls = "SUSPECT-probe-defaulted"
                elif _nw_defaulted:
                    _rcls = "UNVERIFIED-nodewidth-default"
                elif "[" in (operand_name or ""):
                    _rcls = "measured-indexed-element"
                else:
                    _rcls = "measured-declared-1b"
                _wu = fo4_state._DIAG_WIDTH_UNRES
                _wu["red_classes"][_rcls] = _wu["red_classes"].get(_rcls, 0) + 1
                # W8-W R2 dump (opt-in): every defaulted-class reduction
                # event, uncapped, using the ALREADY-computed operand_name.
                if (fo4_state._WIDTH_DUMP is not None
                        and _rcls.startswith(("SUSPECT", "UNVERIFIED"))):
                    _rn = operand_name or ""
                    _rnn, _rnb, _rns = delay_width._r2_norm_operand(_rn)
                    fo4_state._WDUMP_RECORDS.append({
                        "class": _rcls,
                        "op": op,
                        "operand": _rnn,
                        "operand_base": _rnb,
                        "select": _rns,
                        "scope": _rnb.rsplit(".", 1)[0] if "." in _rnb else "",
                        "leaf": _rnb.rsplit(".", 1)[-1],
                        "lhs": fo4_state._WDUMP_ENDPOINT[0],
                        "endpoint": fo4_state._WDUMP_ENDPOINT[0],
                        "billed_width": 1,
                        "billed_cost": 0.0,
                        "via": "reduction-wire",
                    })
                if (_rcls.startswith(("SUSPECT", "UNVERIFIED"))
                        and len(_wu["red_samples"]) < 8):
                    _wu["red_samples"].append((_rcls, op, (operand_name or "")[:90]))
                op_delay = 0.0
                label = "Wire"
                width = 1
            else:
                layers = _log2_ceil(width)
                op_delay = layers * 1.5
                label = f"Reduction {delay_width._op_label(op)}"
        elif op == "!":
            # M2 (W2-C2, ruled): !wide is ~(|wide) -- bill the OR-reduction
            # tree (the final inversion folds into the last NOR row). Only
            # w>1 triggers; 1-bit ! keeps its old costing.
            if _is_art_op:
                width = delay_width._node_width(_uw, global_signal_map, elaborator_inst_map)
            else:
                width = _svcs.get_bit_width_from_elaborator(elaborator_inst_map, operand_name)
                if width <= 1:
                    width = delay_width._node_width(operand_expr, global_signal_map, elaborator_inst_map)
            if width > 1:
                fo4_state._DIAG_M2[0] += 1
                layers = _log2_ceil(width)
                op_delay = layers * 1.5
                label = f"Reduction {delay_width._op_label(op)}"
            else:
                op_delay = delay_memo.op_fo4(op, 1)
                width = None
                label = f"Unary {delay_width._op_label(op)}"
        else:
            op_delay = delay_memo.op_fo4(op, 1)
            width = None
            label = f"Unary {delay_width._op_label(op)}"

        d, st = calculate_tree_delay(
            operand_expr, ctx, _depth + 1,
            _ctx_signed=(_eff_ctx_signed if op in ("~", "+", "-") else False),
        )
        sig = LazySignal(delay_width._sig_unary, op, operand_expr)
        if delay_memo._is_const_only(st):
            return (0.0, [_make_stage(0.0, "Const/Param", signal=sig)])
        out = list(st)
        out.append(_make_stage(op_delay, label, bit_width=width, signal=sig))
        return (d + op_delay, out)

    _gk = node.get("kind", "")
    if isinstance(_gk, str) and _gk.endswith("Expression"):
        # m8 (log-once per kind): an *Expression kind reached the GENERIC
        # children-walk -- its OWN logic (e.g. `inside`, streaming concat) is
        # billed 0.0 while only its operands are walked (under-count risk).
        if _gk not in fo4_state._GENERIC_EXPR_KINDS_SEEN:
            fo4_state._GENERIC_EXPR_KINDS_SEEN.add(_gk)
            logging.getLogger(__name__).warning(
                "[GENERIC-WALK] unhandled expression kind %r bills 0.0 for its "
                "own logic (operands still walked)", _gk)

    worst_d, worst_st = -1.0, []
    # Keys that hold delimiter / punctuation tokens. Walking them
    # produces a Passthrough fallback whose `signal` shows the bare
    # `{`, `(`, `,`, `;`, etc. -- which then wins the worst_st slot
    # against real-operand Startpoints (also delay=0), polluting the
    # path display with garbage. Skip them; they carry no semantic
    # information for the delay model.
    _SKIP_TOKEN_KEYS = (
        "left", "right", "operand", "kind", "operator", "operatorToken",
        "openBrace", "closeBrace", "openParen", "closeParen",
        "openBracket", "closeBracket", "semicolon", "comma", "colon",
        "endcase", "endmodule", "endfunction", "keyword", "caseKeyword",
        "endCaseKeyword", "uniqueOrPriority", "attributes", "trivia",
    )
    if delay_memo._M3_ON: _m3w = None; _m3ix = []
    for key, val in node.items():
        if key in _SKIP_TOKEN_KEYS: continue
        if isinstance(val, synth_ir.AST_NODE_TYPES):
            d, st = calculate_tree_delay(val, ctx, _depth + 1)
            if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
            if d > worst_d:
                worst_d, worst_st = d, st
                if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()
        elif isinstance(val, list):
            for item in val:
                if isinstance(item, synth_ir.AST_NODE_TYPES) and item.get("kind") not in ("Comma", "Token"):
                    d, st = calculate_tree_delay(item, ctx, _depth + 1)
                    if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
                    if d > worst_d:
                        worst_d, worst_st = d, st
                        if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()
    if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)

    if not worst_st:
        # Defensive: a Passthrough whose signal text looks like a real
        # hierarchical name (`mod.sig` or similar) almost certainly means
        # the walker bottomed out on an unrecognised but identifier-like
        # node. Render as a Startpoint so the path remains semantically
        # interpretable; the bare-token text path is gone now that the
        # token-skip list above catches the common offenders.
        signal_text = text or "[unwalked]"
        op_label = "Startpoint" if signal_text and not any(
            c in signal_text for c in "{}(),:;") else "Passthrough"
        worst_st = [_make_stage(0.0, op_label, signal=signal_text)]
    return (max(0.0, worst_d), worst_st)


def _aggregate_elem_max(base, ctx, _depth):
    """Worst (max) delay over the per-element entries `base[...]` of an array.
    Shared by the partial-slice read (`sig[i]`, Bug-1) and the whole-vector
    read (`sig`, Bug-2) overrides. A slice / whole-vector fan-in is wiring, so
    NO mux delay is added. Returns (delay, stages) or None when no deeper
    per-element entries exist (-> caller keeps its normal resolution)."""
    current_path = ctx.current_path
    deeper_prefix = base + "["
    if '[' not in base:
        deeper_cands = fo4_state._ARRAY_BASE_INDEX.get(deeper_prefix, ())
    else:
        pfx0 = base[:base.find('[') + 1]
        cand0 = fo4_state._ARRAY_BASE_INDEX.get(pfx0, ())
        deeper_cands = delay_scc_prep._opt_deeper_map(ctx, pfx0, cand0).get(deeper_prefix, ()) if cand0 else ()
    _has_deeper = bool(deeper_cands)
    if delay_memo._M23_ON and _has_deeper:
        delay_memo._m23_reroute_test(15)
    _agg_scc_step = ctx.scc_step
    if _agg_scc_step is not None and _has_deeper:
        _a_comp, _a_ready = _agg_scc_step[1], _agg_scc_step[3]
        deeper = [
            k for k in deeper_cands
            if (k not in _a_comp or _scc_is_ready(k, current_path, _a_ready, _agg_scc_step[11], _agg_scc_step[12])) and k not in current_path
        ]
    else:
        deeper = [k for k in deeper_cands if k not in current_path]
    if not deeper:
        # W28-M1 reroute site S15 (ledger 49.2; 5368 at 8979260): deeper
        # entries exist but the stack emptied the filter, so the caller
        # falls back to its normal resolution -- different keys. No DepSet
        # test here (startswith only), so TESTED is untouched.
        if delay_memo._W27_AGREE_ON and _has_deeper:
            fo4_state._W27_REROUTE[0] += 1
            if delay_memo._M3_ON:
                delay_memo._m3_fire()
        return None
    worst_d, worst_st = -1.0, []
    # W15 sizing instrument, SECOND SITE. Counted separately from bug3b and
    # never summed with it: sizing only the other resolver could close
    # residual (a) on a false negative while the bulk sat here.
    _agg_on = fo4_state._AGG_DIAG is not None
    _agg_win, _agg_best_in, _agg_inside = None, -1.0, False
    if _agg_on:
        delay_scc_prep._agg_selftest()
    if delay_memo._M3_ON: _m3w = None; _m3ix = []
    # W31(a): every element, unless the structural guard keeps today's cap
    # (keyed on the map: the elements under `base[` before stack filtering).
    (worst_d, worst_st, _m3w, _agg_win, _agg_best_in,
     _agg_inside) = _w31_agg_walk(base, deeper_prefix, deeper_cands, deeper, ctx, _depth,
                                  _m3ix if delay_memo._M3_ON else None, _agg_on, _agg_win,
                                  _agg_best_in, _agg_inside)
    if not worst_st:
        return None
    if _agg_on and _agg_win is not None:
        delay_scc_prep._agg_note("aggmax", base, _agg_win, max(0.0, worst_d),
                  max(0.0, _agg_best_in), delay_scc_prep._agg_relation(base, _agg_win),
                  _agg_inside)
    if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
    return (max(0.0, worst_d), worst_st)


def _eval_safe_anc_cached(anc, safe, ctx, depth, s_tag, s_ext_ancs, s_ext_cache, s_outer_blocked, wrap_anc=False):
    """Evaluate a safe non-SCC ancestor node with per-solve caching when context-safe."""
    use_cache = (
        not (delay_memo._M3_ON or delay_memo._W27_AGREE_ON)
        and s_ext_cache is not None
        and ("<scc-in-ext>", s_tag) not in ctx.current_path
        and not any(
            k in s_ext_ancs and k != anc and k not in s_outer_blocked
            for k in set.__iter__(ctx.current_path)
        )
    )
    if use_cache:
        ek = (anc, safe[0])
        ec = s_ext_cache.get(ek)
        if ec is not None:
            cd, cst, cspan = ec
            if fo4_state._TAINT_STACK and depth + cspan > fo4_state._TAINT_STACK[-1][3]:
                fo4_state._TAINT_STACK[-1][3] = depth + cspan
            return (cd, cst)
        tf0 = fo4_state._TAINT_STACK[-1] if fo4_state._TAINT_STACK else None
        prev_trunc = tf0[2] if tf0 is not None else False
        prev_maxd = tf0[3] if tf0 is not None else depth
        if tf0 is not None:
            tf0[2] = False
            tf0[3] = depth
        if wrap_anc:
            ctx.current_path.add(anc)
        try:
            cd, cst = calculate_tree_delay(safe[1], ctx, depth, _ctx_signed=True)
        finally:
            if wrap_anc:
                ctx.current_path.discard(anc)
        if tf0 is not None:
            sub_trunc = tf0[2]
            sub_maxd = tf0[3]
            cspan = max(0, sub_maxd - depth)
            tf0[2] = prev_trunc or sub_trunc
            tf0[3] = max(prev_maxd, sub_maxd)
        else:
            sub_trunc = False
            cspan = 0
        if not sub_trunc:
            s_ext_cache[ek] = (cd, cst, cspan)
        return (cd, cst)
    if wrap_anc:
        ctx.current_path.add(anc)
    try:
        return calculate_tree_delay(safe[1], ctx, depth, _ctx_signed=True)
    finally:
        if wrap_anc:
            ctx.current_path.discard(anc)


def _scc_is_ready(k, current_path, s_ready, s_ready_ext=None, s_track_toks=()):
    """Test whether SCC member `k` is ready while recording the dependency on `current_path`."""
    if s_track_toks:
        active_hubs = [w for w in s_track_toks if w in current_path]
        if active_hubs:
            for w in active_hubs:
                if ("<scc-r-no>", k, w) not in current_path:
                    return False
            return k in s_ready
        return ("<scc-ready>", k) in current_path and k in s_ready
    if not (("<scc-ready>", k) in current_path and k in s_ready):
        return False
    if s_ready_ext is not None:
        exts = s_ready_ext.get(k)
        if exts:
            for w in exts:
                if w in current_path:
                    return False
    return True


def _eval_future_scc_prewrite(name, ctx, depth, s_tag, s_comp, s_ready, s_cbt, s_sc, s_wctx, s_ext_ancs, s_ext_cache=None, s_outer_blocked=frozenset(), s_ready_ext=None, s_track_toks=()):
    """Evaluate pre-write value for a future dense-SCC member using ready siblings and safe ancestors."""
    gmap = ctx.signal_map
    current_path = ctx.current_path
    best_d, best_st = -1.0, []

    def _merge(fd, fst):
        nonlocal best_d, best_st
        if fd > best_d or (fd == best_d and delay_memo._is_const_only(best_st) and not delay_memo._is_const_only(fst)):
            best_d, best_st = fd, fst

    anc_cands = []
    seen = set()
    if '[' in name:
        pfx = name[:name.find('[') + 1]
        indexed = fo4_state._ARRAY_BASE_INDEX.get(pfx, ())
        if indexed:
            for sib in delay_scc_prep._opt_overlapping_siblings_cached(ctx, name, indexed):
                if _scc_is_ready(sib, current_path, s_ready, s_ready_ext, s_track_toks):
                    rv = s_ready[sib]
                    _merge(rv[0], rv[1])
                elif sib in s_ext_ancs and sib not in seen:
                    seen.add(sib)
                    anc_cands.append(sib)
    if '.' in name:
        parts = name.split('.')
        for i in range(len(parts) - 1, 0, -1):
            p = '.'.join(parts[:i])
            if p not in seen:
                seen.add(p)
                anc_cands.append(p)
    if '[' in name:
        cand = name
        while cand.endswith(']'):
            nxt = delay_width._strip_trailing_bracket_group(cand)
            if not nxt:
                break
            cand = nxt
            if cand not in seen:
                seen.add(cand)
                anc_cands.append(cand)
        base0 = name.split('[', 1)[0]
        if base0 and base0 not in seen:
            seen.add(base0)
            anc_cands.append(base0)
    for anc in anc_cands:
        if anc not in gmap or anc in s_comp or anc in current_path:
            continue
        safe = delay_scc_prep._safe_anc_default_node(ctx, anc, s_tag, s_cbt, s_sc, wire_ctx=s_wctx)
        if safe is None:
            continue
        fd, fst = _eval_safe_anc_cached(
            anc, safe, ctx, depth + 1, s_tag, s_ext_ancs, s_ext_cache, s_outer_blocked, wrap_anc=True,
        )
        _merge(fd, fst)
    if isinstance(gmap.get(name), synth_ir.AST_NODE_TYPES) and gmap[name].get("kind") == "ArtificialMux" and name not in current_path:
        safe = delay_scc_prep._safe_anc_default_node(ctx, name, s_tag, s_cbt, s_sc, wire_ctx=s_wctx)
        if safe is not None:
            fd, fst = _eval_safe_anc_cached(
                name, safe, ctx, depth + 1, s_tag, s_ext_ancs, s_ext_cache, s_outer_blocked, wrap_anc=True,
            )
            _merge(fd, fst)
    if not best_st:
        fo4_state._DIAG_LOOPBRK_MADE[0] += 1
        return (0.0, [_make_stage(0.0, "LoopBreak", signal=name,
                                  stop={"cls": "LOOPBRK", "raw": name,
                                        "line": "dense-scc-future"})])
    return (max(0.0, best_d), best_st)


def _solve_dense_scc(ctx, tag, outer_blocked, start_depth=1):
    """Solve dense SCC `tag` via canonical direct-dep condensation, cyclic 2-BFS+DFS passes, and C4 group-max."""
    smap, _, comp_by_tag, safe_cache, wire_ctx = delay_scc_prep._opt_dense_scc_info(ctx)
    comp, _ = comp_by_tag[tag]
    gmap = ctx.signal_map
    ext_ancs = delay_scc_prep._scc_ext_ancestors(tag, comp, gmap, safe_cache)
    ext_ancs_set = frozenset(ext_ancs)
    comp_ordered = tuple(sorted(comp, key=delay_scc_prep._natural_sig_sort_key))
    rev_ordered = tuple(reversed(comp_ordered))
    interleaved_ordered = delay_scc_prep._interleaved_scc_order(comp_ordered)
    interleaved_rev = tuple(reversed(interleaved_ordered))
    rank_fwd = {u: i for i, u in enumerate(comp_ordered)}
    active_tok = ("<scc-active>", tag)
    in_ext_tok = ("<scc-in-ext>", tag)
    ext_val_cache = {}

    saved_taint = fo4_state._TAINT_STACK[:]
    fo4_state._TAINT_STACK.clear()
    col_frame = [set(), set(), False, 0]
    fo4_state._TAINT_STACK.append(col_frame)
    saved_lhs = fo4_state._W4_LHS[0]
    saved_root = fo4_state._W4_RHS_ROOT[0]
    saved_wide = delay_memo._W31_WIDE[0]
    _dt = fo4_state._DYN_TRACKER[0]
    if _dt is not None:
        _dt.push_frame()
    if delay_memo._M3_ON:
        delay_memo._m3_push()
    if delay_memo._M2_ON:
        delay_memo._M2_STACK.append([0, 0, 0])
    scc_taint = frozenset()
    scc_tested = frozenset()
    scc_dyn = None
    scc_m3 = None
    scc_trunc = False
    scc_span = 0
    e_scc = frozenset()
    n_scc = frozenset()
    excl = comp | {in_ext_tok, active_tok, ("<scc-hub-local>", tag, 1), ("<scc-hub-local>", tag, 2)}
    try:
        track_ext = safe_cache.get(("_hub_wires", tag), frozenset()) - ext_ancs_set
        track_ext_toks = tuple(sorted(track_ext)) if 0 < len(track_ext) <= 16 else ()

        def _eval_pass(order, initial_ready=None, shared_memos=None):
            ready = dict(initial_ready) if initial_ready is not None else {}
            ready_ext = {u: delay_width._extract_scc_ext_wires(v[1], track_ext) for u, v in ready.items()}
            ready_toks = {("<scc-ready>", u) for u in ready}
            if track_ext_toks:
                for _ru in ready:
                    _re = ready_ext[_ru]
                    for _hw in track_ext_toks:
                        if _hw not in _re:
                            ready_toks.add(("<scc-r-no>", _ru, _hw))
            _share_pass = (
                shared_memos is None
                and len(order) > 1
                and fo4_state._O1_MEMO_ON[0]
                and not (
                    delay_memo._M3_ON or delay_memo._W27_AGREE_ON or delay_memo._M23_ON or delay_memo._M2_ON
                    or delay_memo._W30_IN[0] or delay_memo._PERF2B_CHECK or fo4_state._DYN_TRACKER[0] is not None
                )
            )
            _pass_memo = {} if _share_pass else None
            _pass_wmemo = {} if _share_pass else None
            _pass_dag = {} if _share_pass else None
            _pass_ssa_seq = 0
            _pass_w1_gen = fo4_state._W1_GENERATION[0]
            for cur_v in order:
                if shared_memos is not None:
                    _sub_memo, _sub_wmemo = shared_memos
                elif _share_pass:
                    _sub_memo = _pass_memo
                    _sub_wmemo = _pass_wmemo
                else:
                    _sub_memo = {}
                    _sub_wmemo = {}
                _cp_cls = delay_memo.M3DepSet if delay_memo._M3_ON else delay_memo.DepSet
                _base_cp = outer_blocked | ready_toks | {cur_v, ("<scc-cur>", cur_v), active_tok}
                sub_ctx = delay_memo.RunCtx(
                    gmap, _sub_memo, _cp_cls(_base_cp),
                    ctx.rhs_deps, ctx.inst_map, wmemo=_sub_wmemo, in_icg_en=ctx.in_icg_en,
                    services=ctx.services,
                )
                if _pass_dag is not None:
                    if len(_pass_dag) > 65536 or fo4_state._W1_GENERATION[0] != _pass_w1_gen:
                        _pass_dag.clear()
                        if fo4_state._W1_GENERATION[0] != _pass_w1_gen:
                            ctx.bool_opt_memo.clear()
                        _pass_w1_gen = fo4_state._W1_GENERATION[0]
                    sub_ctx.dag_memo = _pass_dag
                    sub_ctx.ssa_frame_seq = _pass_ssa_seq
                sub_ctx.opt_sib_memo = ctx.opt_sib_memo
                sub_ctx.opt_bucket_memo = ctx.opt_bucket_memo
                sub_ctx.opt_deeper_memo = ctx.opt_deeper_memo
                sub_ctx.opt_scc_map = ctx.opt_scc_map
                sub_ctx.opt_scc_vals = ctx.opt_scc_vals
                sub_ctx.mux_nosel_memo = ctx.mux_nosel_memo
                sub_ctx.signed_path_memo = ctx.signed_path_memo
                sub_ctx.signed_memo = ctx.signed_memo
                sub_ctx.signed_gen = ctx.signed_gen
                sub_ctx.canon_memo = ctx.canon_memo
                sub_ctx.const_int_memo = ctx.const_int_memo
                sub_ctx.sg_target_memo = ctx.sg_target_memo
                sub_ctx.ast_has_sg_memo = ctx.ast_has_sg_memo
                sub_ctx.gf2_flatten_memo = ctx.gf2_flatten_memo
                sub_ctx.bool_opt_memo = ctx.bool_opt_memo
                sub_ctx.seq_self_ref_memo = ctx.seq_self_ref_memo
                sub_ctx.scc_step = (
                    tag, comp, cur_v, ready, comp_by_tag, safe_cache,
                    wire_ctx, smap, ext_ancs_set, ext_val_cache, outer_blocked, ready_ext,
                    track_ext_toks,
                )
                fo4_state._W4_LHS[0] = cur_v
                fo4_state._W4_RHS_ROOT[0] = gmap[cur_v]
                try:
                    d, st = calculate_tree_delay(gmap[cur_v], sub_ctx, start_depth, _ctx_signed=True)
                    if not cur_v.endswith("_dpin"):
                        if '[' in cur_v:
                            d, st = _walk_sym_aliases(
                                cur_v, sub_ctx, start_depth, d, st, include_dyn_sym=(cur_v.count('[') >= 2),
                            )
                            if delay_scc_prep._is_folded_select_read(cur_v):
                                d, st = _walk_deeper_partial_children(cur_v, sub_ctx, start_depth, d, st)
                            elif cur_v.count('[') >= 2 or ':' in cur_v:
                                d, st = _walk_partial_agg_enclosing(
                                    cur_v, sub_ctx, start_depth, d, st,
                                    skip_key=cur_v, include_deeper=False, include_ancestors=False,
                                )
                        if cur_v in fo4_state._OPTIONAL_WRITE_KEYS:
                            d, st = _walk_optional_write_fallback(cur_v, sub_ctx, start_depth, d, st)
                    _cur_re = delay_width._extract_scc_ext_wires(st, track_ext)
                    ready_ext[cur_v] = _cur_re
                    ready[cur_v] = (d, delay_width._with_signal(st, cur_v))
                    ready_toks.add(("<scc-ready>", cur_v))
                    if track_ext_toks:
                        for _hw in track_ext_toks:
                            if _hw not in _cur_re:
                                ready_toks.add(("<scc-r-no>", cur_v, _hw))
                finally:
                    if _pass_dag is not None:
                        _pass_ssa_seq = sub_ctx.ssa_frame_seq
                    if delay_memo._M23_ON and shared_memos is None:
                        _sub_memo.clear()
                        _sub_wmemo.clear()
                        ctx.opt_scc_vals.setdefault("_m23_pin", []).extend((_sub_memo, _sub_wmemo))
            return ready

        def _merge_pass(dst, pass_vals):
            for v, (dn, stn) in pass_vals.items():
                if v not in dst:
                    dst[v] = (dn, stn)
                    continue
                dc, stc = dst[v]
                if dn > dc or (dn == dc and delay_memo._is_const_only(stc) and not delay_memo._is_const_only(stn)):
                    dst[v] = (dn, stn)

        def _promote_c4_group(dst, group):
            best_d, best_st = -1.0, []
            for u in group:
                du, stu = dst[u]
                if du > best_d or (du == best_d and delay_memo._is_const_only(best_st) and not delay_memo._is_const_only(stu)):
                    best_d, best_st = du, stu
            if best_d < 0.0:
                return
            for u in group:
                du, stu = dst[u]
                if best_d > du or (best_d == du and delay_memo._is_const_only(stu) and not delay_memo._is_const_only(best_st)):
                    dst[u] = (best_d, delay_width._with_signal(best_st, u))

        _ext_entry_cands = set()
        dir_preds, dir_succs, _has_dynsel = delay_scc_prep._scc_direct_dep_graph(
            ctx, comp, comp_ordered, ext_ancs_set, gmap,
            scc_tag=tag, comp_by_tag=comp_by_tag, safe_cache=safe_cache, wire_ctx=wire_ctx,
            outer_blocked=outer_blocked, tested_out=col_frame[1], ext_cands_out=_ext_entry_cands,
        )
        combined = {}
        ran_orders = set()
        has_dir_edges = any(dir_preds.values())
        if not has_dir_edges:
            _merge_pass(combined, _eval_pass(interleaved_ordered))
            _merge_pass(combined, _eval_pass(interleaved_rev))
            _promote_c4_group(combined, comp_ordered)
        else:
            # Iterative Tarjan following dir_preds emits sub-SCCs in topological dataflow order.
            d_cnt = 0
            d_idx = {}
            d_low = {}
            d_stk = []
            d_on = set()
            dir_sccs = []
            for root in comp_ordered:
                if root in d_idx:
                    continue
                d_cs = [(root, iter(sorted(dir_preds[root], key=lambda u: rank_fwd[u])))]
                d_idx[root] = d_low[root] = d_cnt
                d_cnt += 1
                d_stk.append(root)
                d_on.add(root)
                while d_cs:
                    dv, dit = d_cs[-1]
                    try:
                        dw = next(dit)
                        if dw not in d_idx:
                            d_idx[dw] = d_low[dw] = d_cnt
                            d_cnt += 1
                            d_stk.append(dw)
                            d_on.add(dw)
                            d_cs.append((dw, iter(sorted(dir_preds[dw], key=lambda u: rank_fwd[u]))))
                        elif dw in d_on:
                            if d_idx[dw] < d_low[dv]:
                                d_low[dv] = d_idx[dw]
                    except StopIteration:
                        d_cs.pop()
                        if d_cs:
                            dpar = d_cs[-1][0]
                            if d_low[dv] < d_low[dpar]:
                                d_low[dpar] = d_low[dv]
                        if d_low[dv] == d_idx[dv]:
                            sc = []
                            while True:
                                dw = d_stk.pop()
                                d_on.discard(dw)
                                sc.append(dw)
                                if dw == dv:
                                    break
                            sc.sort(key=lambda u: rank_fwd[u])
                            dir_sccs.append(tuple(sc))

            cyclic_sub_sccs = [sc for sc in dir_sccs if len(sc) >= 2]
            if not cyclic_sub_sccs:
                _merge_pass(combined, _eval_pass(interleaved_ordered))
                _merge_pass(combined, _eval_pass(interleaved_rev))
                ran_orders.add(interleaved_ordered)
                ran_orders.add(interleaved_rev)
                topo_fwd, _ = delay_scc_prep._scc_kahn_order(comp_ordered, dir_preds, dir_succs, rank_fwd)
                if topo_fwd not in ran_orders:
                    ran_orders.add(topo_fwd)
                    _merge_pass(combined, _eval_pass(topo_fwd))
            else:
                def _cyclic_sc_orders(sc, entry_weights=None):
                    sc_set = set(sc)
                    d_succ = {
                        u: sorted((v for v in dir_succs[u] if v in sc_set and v != u), key=lambda x: rank_fwd[x])
                        for u in sc
                    }
                    d_pred = {
                        u: sorted((p for p in dir_preds[u] if p in sc_set and p != u), key=lambda x: rank_fwd[x])
                        for u in sc
                    }
                    u_adj = {u: set(d_succ[u]) | set(d_pred[u]) for u in sc}
                    u_adj_sorted = {
                        u: sorted(nbs, key=lambda x: (len(u_adj[x]), rank_fwd[x]))
                        for u, nbs in u_adj.items()
                    }

                    def _bfs_far(src):
                        bq = deque([(src, 0)])
                        bseen = {src}
                        far = src
                        best_dist = -1
                        while bq:
                            cur_u, dist_u = bq.popleft()
                            if dist_u > best_dist or (dist_u == best_dist and rank_fwd[cur_u] < rank_fwd[far]):
                                best_dist = dist_u
                                far = cur_u
                            for nb in u_adj_sorted[cur_u]:
                                if nb not in bseen:
                                    bseen.add(nb)
                                    bq.append((nb, dist_u + 1))
                        return far

                    start0 = min(sc, key=lambda u: (len(d_pred[u]), len(u_adj[u]), rank_fwd[u]))
                    end_a = _bfs_far(start0)
                    end_b = _bfs_far(end_a)

                    def _undir_dfs(seed):
                        visited_order = []
                        dfs_seen = set()
                        dfs_stk = [seed]
                        while dfs_stk:
                            cur_u = dfs_stk.pop()
                            if cur_u in dfs_seen:
                                continue
                            dfs_seen.add(cur_u)
                            visited_order.append(cur_u)
                            for nb in reversed(u_adj_sorted[cur_u]):
                                if nb not in dfs_seen:
                                    dfs_stk.append(nb)
                        for u in sc:
                            if u not in dfs_seen:
                                visited_order.append(u)
                        return tuple(visited_order)

                    def _dir_walk(seed, adj, rev_adj, rev_tie=False):
                        out = []
                        seen = set()
                        unvis_out = {u: len(adj[u]) for u in sc}
                        placed_in = {u: 0 for u in sc}
                        unvis_list = list(sc)
                        cur = seed
                        while len(out) < len(sc):
                            if cur is None or cur in seen:
                                unvis_list = [u for u in unvis_list if u not in seen]
                                cur = min(
                                    unvis_list,
                                    key=lambda u: (-placed_in[u], len(rev_adj[u]), -rank_fwd[u] if rev_tie else rank_fwd[u]),
                                )
                            seen.add(cur)
                            out.append(cur)
                            for p in rev_adj[cur]:
                                unvis_out[p] -= 1
                            for v in adj[cur]:
                                placed_in[v] += 1
                            nxt = None
                            nxt_k = None
                            for v in adj[cur]:
                                if v in seen:
                                    continue
                                uo = unvis_out[v]
                                rk = -rank_fwd[v] if rev_tie else rank_fwd[v]
                                k = (1 if uo == 0 else 0, uo, len(adj[v]), rk)
                                if nxt is None or k < nxt_k:
                                    nxt = v
                                    nxt_k = k
                            cur = nxt
                        return tuple(out)

                    hot_entries = []
                    if entry_weights:
                        hot_entries = [
                            u for u, w in sorted(entry_weights.items(), key=lambda kv: (-kv[1], rank_fwd[kv[0]]))
                            if w >= 0.0
                        ][:2]
                    max_in = max(sc, key=lambda u: (len(d_pred[u]), -len(d_succ[u]), -rank_fwd[u]))
                    hub_seed = [max_in] if len(d_pred[max_in]) > 1 else []
                    junc_seeds = []
                    if len(sc) <= 128 and sum(len(d_succ[u]) for u in sc) <= 4 * len(sc):
                        juncs = sorted(
                            (u for u in sc if len(d_succ[u]) >= 2 or len(d_pred[u]) >= 2),
                            key=lambda u: (-(len(d_succ[u]) + len(d_pred[u])), rank_fwd[u]),
                        )[:8]
                        for ju in juncs:
                            junc_seeds.extend(d_succ[ju][:4])
                            junc_seeds.extend(d_pred[ju][:4])
                        raw_seeds = (
                            [end_a, end_b, start0]
                            + list(u_adj_sorted[end_a][:3])
                            + list(u_adj_sorted[end_b][:3])
                            + [min(sc, key=lambda u: (len(d_succ[u]), len(u_adj[u]), rank_fwd[u]))]
                            + hub_seed
                            + junc_seeds
                            + hot_entries
                        )
                    else:
                        raw_seeds = [end_a, end_b] + hub_seed + hot_entries
                    seeds = []
                    for s in raw_seeds:
                        if s not in seeds:
                            seeds.append(s)

                    cands = []
                    seen_ord = set()

                    def _add_ord(ord_t):
                        if ord_t not in seen_ord:
                            seen_ord.add(ord_t)
                            cands.append(ord_t)

                    u_a = _undir_dfs(end_a)
                    _add_ord(u_a)
                    _add_ord(tuple(reversed(u_a)))
                    nat_sc = tuple(sc)
                    _add_ord(nat_sc)
                    _add_ord(tuple(reversed(nat_sc)))
                    _do_rev_tie = bool(junc_seeds) and len(sc) <= 64
                    for s in seeds:
                        _add_ord(_dir_walk(s, d_succ, d_pred))
                        _add_ord(tuple(reversed(_dir_walk(s, d_pred, d_succ))))
                        if _do_rev_tie:
                            _add_ord(_dir_walk(s, d_succ, d_pred, rev_tie=True))
                            _add_ord(tuple(reversed(_dir_walk(s, d_pred, d_succ, rev_tie=True))))

                    def _score_ord(ord_t):
                        dp = {}
                        edges_ok = 0
                        for u in ord_t:
                            best_p = 0
                            for p in d_pred[u]:
                                pv = dp.get(p)
                                if pv is not None:
                                    edges_ok += 1
                                    if pv > best_p:
                                        best_p = pv
                            dp[u] = best_p + 1
                        return (max(dp.values(), default=0), sum(dp.values()), edges_ok)

                    scored = sorted(
                        ((_score_ord(o), i, o) for i, o in enumerate(cands)),
                        key=lambda x: (x[0], -x[1]),
                        reverse=True,
                    )
                    best1 = scored[0][2]
                    if (len(sc) >= 4
                            and best1[-1] in d_pred[best1[0]]
                            and all(len(d_pred[u]) == 1 and len(d_succ[u]) == 1 for u in sc)):
                        _half = len(sc) // 2
                        best2 = best1[_half:] + best1[:_half]
                    else:
                        best2 = None
                        for _, _, o in scored[1:]:
                            if o[0] != best1[0] and o[-1] != best1[-1]:
                                best2 = o
                                break
                        if best2 is None:
                            best2 = tuple(reversed(best1))
                    extras = []
                    for e_hot in hot_entries:
                        if (e_hot != best1[0] and e_hot != best2[0]
                                and all(e_hot != ex[0] for ex in extras)):
                            e_cands = [o for _, _, o in scored if o[0] == e_hot]
                            extras.append(e_cands[0] if e_cands else _dir_walk(e_hot, d_succ, d_pred))
                    if (len(d_pred[max_in]) >= 3
                            and len(d_succ[max_in]) == 1
                            and max_in in _ext_entry_cands
                            and max_in != best1[0]
                            and max_in != best2[0]
                            and all(max_in != ex[0] for ex in extras)):
                        h_cands = [o for _, _, o in scored if o[0] == max_in]
                        extras.append(h_cands[0] if h_cands else _dir_walk(max_in, d_succ, d_pred))
                    return (best1, best2, extras)

                def _probe_ext_weights(sc, seed_in):
                    w_map = {
                        u: max((seed_in[p][0] for p in dir_preds[u] if p in seed_in), default=-1.0)
                        for u in sc
                    }
                    if _has_dynsel and len(sc) > 16:
                        return w_map
                    probe_us = list(sc) if len(sc) <= 64 else [u for u in sc if u in _ext_entry_cands]
                    if len(probe_us) > 64:
                        probe_us = sorted(probe_us, key=lambda u: (-len(dir_preds[u]), rank_fwd[u]))[:64]
                    _pmemos = (
                        ({}, {})
                        if (fo4_state._O1_MEMO_ON[0]
                            and not (delay_memo._M3_ON or delay_memo._W27_AGREE_ON or delay_memo._M23_ON or delay_memo._M2_ON
                                     or delay_memo._W30_IN[0] or delay_memo._PERF2B_CHECK or fo4_state._DYN_TRACKER[0] is not None))
                        else None
                    )
                    for u in probe_us:
                        res_u = _eval_pass((u,), initial_ready=seed_in, shared_memos=_pmemos)
                        du = res_u[u][0]
                        if du > w_map[u]:
                            w_map[u] = du
                    return w_map

                def _is_dense_clique_sc(sc):
                    n_sc = len(sc)
                    if n_sc < 32:
                        return False
                    sc_set = set(sc)
                    in_degs = [sum(1 for p in dir_preds[u] if p in sc_set and p != u) for u in sc]
                    edges_in = sum(in_degs)
                    if edges_in >= n_sc * min(16, n_sc // 2):
                        return True
                    return sum(1 for d in in_degs if d >= 16) >= 8

                def _dense_clique_orders(sc):
                    sc_set = set(sc)
                    in_deg = {u: sum(1 for p in dir_preds[u] if p in sc_set and p != u) for u in sc}
                    out_deg = {u: sum(1 for v in dir_succs[u] if v in sc_set and v != u) for u in sc}
                    max_in = max(in_deg.values(), default=0)
                    hi_thr = max(8, max_in // 2)
                    hi_nodes = [u for u in sc if in_deg[u] >= hi_thr]
                    lo_nodes = [u for u in sc if in_deg[u] < hi_thr]
                    if hi_nodes and lo_nodes:
                        def _grp_key(u):
                            b0 = u.find('[')
                            b1 = u.find(']', b0) if b0 >= 0 else -1
                            if b0 >= 0 and b1 > b0 and u[b0 + 1:b1].isdigit():
                                return (0, int(u[b0 + 1:b1]))
                            return (1, rank_fwd[u])
                        lo_by_g = {}
                        for u in lo_nodes:
                            lo_by_g.setdefault(_grp_key(u), []).append(u)
                        gkeys = sorted(lo_by_g)
                        hi_fwd = sorted(hi_nodes, key=lambda u: (-in_deg[u], -out_deg[u], rank_fwd[u]))
                        hi_rev = sorted(hi_nodes, key=lambda u: (-in_deg[u], -out_deg[u], -rank_fwd[u]))
                        g0 = sorted(lo_by_g[gkeys[0]], key=lambda u: (in_deg[u], -out_deg[u], rank_fwd[u]))
                        rest_f = [u for gk in gkeys[1:] for u in lo_by_g[gk]]
                        rest_f.sort(key=lambda u: (in_deg[u], -out_deg[u], rank_fwd[u]))
                        p_fwd = tuple(g0 + hi_fwd[1:] + rest_f + hi_fwd[:1])
                        gl = sorted(lo_by_g[gkeys[-1]], key=lambda u: (in_deg[u], -out_deg[u], -rank_fwd[u]))
                        rest_r = [u for gk in gkeys[:-1] for u in lo_by_g[gk]]
                        rest_r.sort(key=lambda u: (in_deg[u], -out_deg[u], -rank_fwd[u]))
                        p_rev = tuple(gl + hi_rev[1:] + rest_r + hi_rev[:1])
                        return [p_fwd] if p_rev == p_fwd else [p_fwd, p_rev]
                    rev_sc = tuple(reversed(sc))
                    return [sc] if rev_sc == sc else [sc, rev_sc]

                if len(dir_sccs) == 1:
                    sc = dir_sccs[0]
                    if _is_dense_clique_sc(sc):
                        for sc_ord in _dense_clique_orders(sc):
                            if sc_ord not in ran_orders:
                                ran_orders.add(sc_ord)
                                _merge_pass(combined, _eval_pass(sc_ord))
                    else:
                        _merge_pass(combined, _eval_pass(interleaved_ordered))
                        _merge_pass(combined, _eval_pass(interleaved_rev))
                        ran_orders.add(interleaved_ordered)
                        ran_orders.add(interleaved_rev)
                        entry_w = _probe_ext_weights(sc, {})
                        ca, cb, extras = _cyclic_sc_orders(sc, entry_weights=entry_w)
                        sc_orders = [ca] if cb == ca else [ca, cb]
                        for ex in extras:
                            if ex not in sc_orders:
                                sc_orders.append(ex)
                        for sc_ord in sc_orders:
                            if sc_ord not in ran_orders:
                                ran_orders.add(sc_ord)
                                _merge_pass(combined, _eval_pass(sc_ord))
                    _promote_c4_group(combined, sc)
                else:
                    _skip_pre_passes = (
                        any(_is_dense_clique_sc(sc) for sc in cyclic_sub_sccs)
                    )
                    if not _skip_pre_passes:
                        _merge_pass(combined, _eval_pass(interleaved_ordered))
                        _merge_pass(combined, _eval_pass(interleaved_rev))
                        ran_orders.add(interleaved_ordered)
                        ran_orders.add(interleaved_rev)
                    topo_vals = {}
                    sing_batch = []
                    for sc in dir_sccs:
                        if len(sc) == 1:
                            sing_batch.append(sc[0])
                            continue
                        if sing_batch:
                            _merge_pass(topo_vals, _eval_pass(tuple(sing_batch), initial_ready=topo_vals))
                            sing_batch = []
                        if _is_dense_clique_sc(sc):
                            seed_in = dict(topo_vals)
                            for sc_ord in _dense_clique_orders(sc):
                                _merge_pass(topo_vals, _eval_pass(sc_ord, initial_ready=seed_in))
                            _promote_c4_group(topo_vals, sc)
                        else:
                            seed_in = dict(topo_vals)
                            entry_w = _probe_ext_weights(sc, seed_in)
                            ca, cb, extras = _cyclic_sc_orders(sc, entry_weights=entry_w)
                            sc_orders = [ca] if cb == ca else [ca, cb]
                            for ex in extras:
                                if ex not in sc_orders:
                                    sc_orders.append(ex)
                            for sc_ord in sc_orders:
                                _merge_pass(topo_vals, _eval_pass(sc_ord, initial_ready=seed_in))
                            _promote_c4_group(topo_vals, sc)
                    if sing_batch:
                        _merge_pass(topo_vals, _eval_pass(tuple(sing_batch), initial_ready=topo_vals))
                    _merge_pass(combined, topo_vals)
                    for sc in cyclic_sub_sccs:
                        _promote_c4_group(combined, sc)
        scc_taint = frozenset(col_frame[0])
        scc_tested = frozenset(
            k for k in (col_frame[1] - excl) if not delay_scc_prep._in_comp_or_field_alias(k, comp, gmap, ctx)
        )
        scc_trunc = bool(col_frame[2])
        scc_span = max(0, col_frame[3] - start_depth)
        e_scc = scc_tested & outer_blocked
        n_scc = scc_tested - outer_blocked
    finally:
        if delay_memo._M2_ON:
            delay_memo._M2_STACK.pop()
        if delay_memo._M3_ON:
            m3_fr = delay_memo._m3_final(delay_memo._M3_STACK.pop())
            scc_m3 = (
                frozenset(k for k in (m3_fr[0] - excl) if not delay_scc_prep._in_comp_or_field_alias(k, comp, gmap, ctx)),
                frozenset(k for k in (m3_fr[5] - excl) if not delay_scc_prep._in_comp_or_field_alias(k, comp, gmap, ctx)),
            )
        dfr = _dt.pop_frame() if _dt is not None else None
        if dfr is not None:
            scc_dyn = (frozenset(dfr[0]), frozenset(dfr[1]))
        fo4_state._TAINT_STACK[:] = saved_taint
        fo4_state._W4_LHS[0] = saved_lhs
        fo4_state._W4_RHS_ROOT[0] = saved_root
        delay_memo._W31_WIDE[0] = saved_wide
    res = (combined, scc_taint, scc_tested, scc_dyn, scc_m3, scc_trunc, scc_span)
    if not scc_trunc:
        entries = ctx.opt_scc_vals.setdefault(tag, [])
        if len(entries) >= 64:
            entries.pop(0)
        entries.append((e_scc, n_scc, res))
    return res


def _w4_scc_dispatch(name, node, ctx, depth):
    """Intercept dense-SCC member and ancestor lookups inside _w4_walk_signal."""
    if depth > fo4_state._DELAY_MAX_DEPTH:
        return None
    gmap = ctx.signal_map
    scc_step = ctx.scc_step

    def _run_scc(tgt_tag, tgt_comp):
        active_tok = ("<scc-active>", tgt_tag)
        if active_tok in ctx.current_path:
            fo4_state._DIAG_LOOPBRK_MADE[0] += 1
            if delay_memo._M3_ON and delay_memo._M3_STACK:
                delay_memo._M3_STACK[-1][0].add(active_tok)
                delay_memo._M3_STACK[-1][5].add(active_tok)
            return (0.0, [_make_stage(0.0, "LoopBreak", signal=name,
                                      stop={"cls": "LOOPBRK", "raw": name,
                                            "line": "dense-scc-cross"})])
        outer_blocked = frozenset(
            k for k in set.__iter__(ctx.current_path) if not delay_scc_prep._in_comp_or_field_alias(k, tgt_comp, gmap, ctx)
        )
        res = None
        entries = ctx.opt_scc_vals.get(tgt_tag)
        if entries:
            for e_scc, n_scc, cand_res in entries:
                if e_scc <= outer_blocked and n_scc.isdisjoint(outer_blocked):
                    if depth + cand_res[6] > fo4_state._DELAY_MAX_DEPTH:
                        fo4_state._W22["o1_depth_span_rejects"] += 1
                        continue
                    res = cand_res
                    break
        if res is None:
            res = _solve_dense_scc(ctx, tgt_tag, outer_blocked, start_depth=max(1, depth))
        combined, scc_taint, scc_tested, scc_dyn, scc_m3, scc_trunc, scc_span = res
        if scc_taint:
            fo4_state._CAPPED_TAINT.update(scc_taint)
            if fo4_state._TAINT_STACK:
                fo4_state._TAINT_STACK[-1][0] |= scc_taint
        if fo4_state._TAINT_STACK:
            _tf = fo4_state._TAINT_STACK[-1]
            if scc_tested:
                if delay_memo._W27_AGREE_ON:
                    delay_memo._w27_merge(_tf, scc_tested)
                else:
                    _tf[1] |= scc_tested
            if scc_trunc:
                _tf[2] = True
            _eff_d = depth + scc_span
            if _eff_d > _tf[3]:
                _tf[3] = _eff_d
        _dt = fo4_state._DYN_TRACKER[0]
        if _dt is not None and scc_dyn is not None:
            _dt._hits |= scc_dyn[0]
            _dt._misses |= scc_dyn[1]
            if _dt._stack:
                _dt._stack[-1][0] |= scc_dyn[0]
                _dt._stack[-1][1] |= scc_dyn[1]
        if delay_memo._M3_ON and delay_memo._M3_STACK and scc_m3 is not None:
            delay_memo._M3_STACK[-1][0] |= scc_m3[0]
            delay_memo._M3_STACK[-1][5] |= scc_m3[1]
        return combined.get(name)

    if scc_step is None:
        smap, _, comp_by_tag, _, _ = delay_scc_prep._opt_dense_scc_info(ctx)
        if not smap:
            return None
        tag = smap.get(name)
        if tag is None or node is not gmap.get(name):
            return None
        return _run_scc(tag, comp_by_tag[tag][0])
    s_tag, s_comp, s_cur_v, s_ready, s_cbt, s_sc, s_wctx, s_smap, s_ext_ancs, s_ext_cache, s_outer_blocked, s_ready_ext, s_track_toks = scc_step
    if name in s_comp:
        if _scc_is_ready(name, ctx.current_path, s_ready, s_ready_ext, s_track_toks):
            return s_ready[name]
        if ("<scc-cur>", name) in ctx.current_path and name == s_cur_v:
            fo4_state._DIAG_LOOPBRK_MADE[0] += 1
            return (0.0, [_make_stage(0.0, "LoopBreak", signal=name,
                                      stop={"cls": "LOOPBRK", "raw": name,
                                            "line": "dense-scc-self"})])
        pre_d, pre_st = _eval_future_scc_prewrite(
            name, ctx, depth, s_tag, s_comp, s_ready, s_cbt, s_sc, s_wctx, s_ext_ancs,
            s_ext_cache=s_ext_cache, s_outer_blocked=s_outer_blocked, s_ready_ext=s_ready_ext,
            s_track_toks=s_track_toks,
        )
        _hl1_tok = ("<scc-hub-local>", s_tag, 1)
        _hl2_tok = ("<scc-hub-local>", s_tag, 2)
        _hl_next = (
            _hl1_tok if _hl1_tok not in ctx.current_path
            else (_hl2_tok if _hl2_tok not in ctx.current_path else None)
        )
        if (_hl_next is not None and node is gmap.get(name)
                and s_track_toks and any(w in ctx.current_path for w in s_track_toks)
                and isinstance(node, synth_ir.AST_NODE_TYPES) and node.get("kind") == "ArtificialMux"
                and node.get("selects")):
            _hl_hk = ("_hl_info", s_tag, name)
            _hl_info = s_sc.get(_hl_hk)
            if _hl_info is None:
                _tset = set(s_track_toks)
                _const_kinds = ("IntegerVectorExpression", "IntegerLiteral", "UnbasedUnsizedLiteralExpression")
                _brs = node.get("branches") or ()
                _all_const_br = all(isinstance(b, synth_ir.AST_NODE_TYPES) and b.get("kind") in _const_kinds for b in _brs)
                _sel_hubs = any(
                    bool(_tset.intersection(extract_signals(s)))
                    for s in (node.get("selects") or ())
                )
                _br_has_hub = any(bool(_tset.intersection(extract_signals(b))) for b in _brs) if not _all_const_br else False
                _ok_br = _all_const_br or (_sel_hubs and not _br_has_hub)
                _node_hubs = tuple(sorted(_tset.intersection(extract_signals(node))))
                _hl_info = (_ok_br, _node_hubs)
                s_sc[_hl_hk] = _hl_info
            _ok_br, _node_hubs = _hl_info
            if _ok_br and all(w in ctx.current_path for w in _node_hubs):
                _hl_had_name = set.__contains__(ctx.current_path, name)
                ctx.current_path.add(_hl_next)
                if not _hl_had_name:
                    ctx.current_path.add(name)
                try:
                    loc_d, loc_st = calculate_tree_delay(node, ctx, depth, _ctx_signed=True)
                finally:
                    if not _hl_had_name:
                        ctx.current_path.discard(name)
                    ctx.current_path.discard(_hl_next)
                if loc_d > pre_d or (loc_d == pre_d and delay_memo._is_const_only(pre_st) and not delay_memo._is_const_only(loc_st)):
                    return (loc_d, loc_st)
        return (pre_d, pre_st)
    if name in s_ext_ancs:
        in_ext_tok = ("<scc-in-ext>", s_tag)
        safe = delay_scc_prep._safe_anc_default_node(ctx, name, s_tag, s_cbt, s_sc, wire_ctx=s_wctx)
        if safe is not None and (safe[0] == "full" or in_ext_tok in ctx.current_path):
            return _eval_safe_anc_cached(
                name, safe, ctx, depth, s_tag, s_ext_ancs, s_ext_cache, s_outer_blocked, wrap_anc=False,
            )
        if in_ext_tok not in ctx.current_path and node is gmap.get(name):
            ctx.current_path.add(in_ext_tok)
            try:
                return calculate_tree_delay(node, ctx, depth, _ctx_signed=True)
            finally:
                ctx.current_path.discard(in_ext_tok)
        if safe is None:
            fo4_state._DIAG_LOOPBRK_MADE[0] += 1
            return (0.0, [_make_stage(0.0, "LoopBreak", signal=name,
                                      stop={"cls": "LOOPBRK", "raw": name,
                                            "line": "dense-scc-anc"})])
        return _eval_safe_anc_cached(
            name, safe, ctx, depth, s_tag, s_ext_ancs, s_ext_cache, s_outer_blocked, wrap_anc=False,
        )
    if s_smap:
        tag2 = s_smap.get(name)
        if tag2 is not None and tag2 != s_tag and node is gmap.get(name):
            return _run_scc(tag2, s_cbt[tag2][0])
    return None


def _walk_optional_write_fallback_m3(lookup_name, ctx, _depth, cur_d, cur_st, win_kid, all_kids=None):
    """Also walk ancestor defaults and deeper children for optional covering-loop writes."""
    if not lookup_name or lookup_name not in fo4_state._OPTIONAL_WRITE_KEYS or lookup_name.endswith("_dpin"):
        return (cur_d, cur_st, win_kid)
    global_signal_map = ctx.signal_map
    current_path = ctx.current_path
    if '[' in lookup_name and lookup_name.endswith(']') and lookup_name.count('[') == 1:
        _bpos = lookup_name.find('[')
        _base0 = lookup_name[:_bpos]
        _pfx0 = lookup_name[:_bpos + 1]
        if _base0 and '.' in _base0:
            _ps0 = _base0.split('.')
            _has_dot_p = any('.'.join(_ps0[:_i0]) in global_signal_map for _i0 in range(len(_ps0) - 1, 0, -1))
        else:
            _has_dot_p = False
        if (not _has_dot_p
                and not fo4_state._STRUCT_MEMBER_CHILDREN.get(lookup_name)
                and (_base0 not in global_signal_map or _base0 in current_path)):
            _indexed0 = fo4_state._ARRAY_BASE_INDEX.get(_pfx0, ())
            _pb0, _has_nested0, _dot_map0 = delay_scc_prep._opt_bucket_info(ctx, _pfx0, _indexed0)
            _inner0 = lookup_name[_bpos + 1:-1]
            if (not _has_nested0
                    and not _dot_map0.get(lookup_name)
                    and (not _pb0
                         or (not _pb0[11] and _inner0 and _inner0.isascii() and _inner0.isdigit())
                         or not delay_scc_prep._opt_overlapping_siblings_cached(ctx, lookup_name, _indexed0))):
                return (cur_d, cur_st, win_kid)
    smap, agg_smap, comp_by_tag, safe_cache, wire_ctx = delay_scc_prep._opt_dense_scc_info(ctx)
    _scc_step = ctx.scc_step
    best_d, best_st = cur_d, cur_st
    visited = {lookup_name}
    full_visited = {lookup_name}
    synth_visited = set()
    seen_dot_alias = set()
    worklist = [(lookup_name, False, False)]
    wi = 0

    def _merge(fd, fst, kid=None):
        nonlocal best_d, best_st, win_kid
        if fd > best_d or (fd == best_d and delay_memo._is_const_only(best_st) and not delay_memo._is_const_only(fst)):
            best_d, best_st = fd, fst
            if delay_memo._M3_ON and kid is not None:
                win_kid = kid

    def _walk_anc_guarded(anc, anc_node, _scc_mk, from_sib):
        _force_safe_scc = _scc_step is not None and anc in _scc_step[8]
        if not _force_safe_scc and (_scc_mk is None or _scc_mk not in current_path):
            visited.add(anc)
            if not from_sib:
                full_visited.add(anc)
            _k0 = len(delay_memo._M3_STACK[-1][1]) if (delay_memo._M3_ON and delay_memo._M3_STACK) else 0
            if _scc_mk is not None:
                current_path.add(_scc_mk)
            current_path.add(anc)
            try:
                fd, fst = _w4_walk_signal(anc, anc_node, ctx, _depth + 1)
                sub_win = delay_memo._m3_kid() if (delay_memo._M3_ON and delay_memo._M3_STACK and len(delay_memo._M3_STACK[-1][1]) > _k0) else None
                if all_kids is not None and delay_memo._M3_ON and delay_memo._M3_STACK:
                    all_kids.extend(range(_k0, len(delay_memo._M3_STACK[-1][1])))
            finally:
                current_path.discard(anc)
                if _scc_mk is not None:
                    current_path.discard(_scc_mk)
            _merge(fd, fst, sub_win)
            if anc in fo4_state._OPTIONAL_WRITE_KEYS:
                worklist.append((anc, from_sib, False))
        else:
            # Inside a dense SCC, preserve non-SCC ancestor defaults without poisoning wmemo.
            _eff_mk = _scc_step[0] if _force_safe_scc else _scc_mk
            _eff_cbt = _scc_step[4] if _force_safe_scc else comp_by_tag
            _eff_sc = _scc_step[5] if _force_safe_scc else safe_cache
            _eff_wctx = _scc_step[6] if _force_safe_scc else wire_ctx
            safe = delay_scc_prep._safe_anc_default_node(ctx, anc, _eff_mk, _eff_cbt, _eff_sc, wire_ctx=_eff_wctx)
            if safe is not None:
                kind_s, snode = safe
                if kind_s == "synth":
                    svk = (anc, _eff_mk)
                    if svk in synth_visited:
                        return
                    synth_visited.add(svk)
                else:
                    visited.add(anc)
                    if not from_sib:
                        full_visited.add(anc)
                _k0 = len(delay_memo._M3_STACK[-1][1]) if (delay_memo._M3_ON and delay_memo._M3_STACK) else 0
                if _force_safe_scc and not (delay_memo._M3_ON or delay_memo._W27_AGREE_ON):
                    fd, fst = _eval_safe_anc_cached(
                        anc, safe, ctx, _depth + 1, _scc_step[0], _scc_step[8],
                        _scc_step[9], _scc_step[10], wrap_anc=True,
                    )
                    sub_win = None
                else:
                    current_path.add(anc)
                    try:
                        if kind_s == "full":
                            fd, fst = _w4_walk_signal(anc, snode, ctx, _depth + 1)
                        else:
                            fd, fst = calculate_tree_delay(snode, ctx, _depth + 1)
                        sub_win = delay_memo._m3_kid() if (delay_memo._M3_ON and delay_memo._M3_STACK and len(delay_memo._M3_STACK[-1][1]) > _k0) else None
                        if all_kids is not None and delay_memo._M3_ON and delay_memo._M3_STACK:
                            all_kids.extend(range(_k0, len(delay_memo._M3_STACK[-1][1])))
                    finally:
                        current_path.discard(anc)
                _merge(fd, fst, sub_win)
                if not _force_safe_scc and kind_s == "full" and anc in fo4_state._OPTIONAL_WRITE_KEYS:
                    worklist.append((anc, from_sib, False))

    while wi < len(worklist):
        cur_k, from_sib, rewalk_full = worklist[wi]
        wi += 1
        local_ancs = set()
        _scc_mk = smap.get(cur_k)

        # 1. Dot-prefix fallback (also populates local_ancs and propagates full_visited on rewalk_full).
        if '.' in cur_k:
            parts = cur_k.split('.')
            for i in range(len(parts) - 1, 0, -1):
                prefix = '.'.join(parts[:i])
                if prefix not in global_signal_map:
                    continue
                local_ancs.add(prefix)
                target_node = global_signal_map[prefix]
                base_name = ""
                if isinstance(target_node, synth_ir.AST_NODE_TYPES):
                    if target_node.get("kind") == "PortCrossing":
                        base_name = extract_single_name(target_node.get("expr", {}))
                    elif target_node.get("kind") in delay_scc_prep._OPT_REF_KS:
                        base_name = extract_single_name(target_node)
                if base_name:
                    if not rewalk_full:
                        suffix = '.'.join(parts[i:])
                        dk = (prefix, f"{base_name}.{suffix}")
                        if dk not in seen_dot_alias and prefix not in current_path:
                            seen_dot_alias.add(dk)
                            _k0 = len(delay_memo._M3_STACK[-1][1]) if (delay_memo._M3_ON and delay_memo._M3_STACK) else 0
                            current_path.add(prefix)
                            try:
                                new_node = {"kind": "IdentifierName", "identifier": {"text": f"{base_name}.{suffix}"}}
                                fd, fst = calculate_tree_delay(new_node, ctx, _depth + 1)
                                sub_win = delay_memo._m3_kid() if (delay_memo._M3_ON and delay_memo._M3_STACK and len(delay_memo._M3_STACK[-1][1]) > _k0) else None
                                if all_kids is not None and delay_memo._M3_ON and delay_memo._M3_STACK:
                                    all_kids.extend(range(_k0, len(delay_memo._M3_STACK[-1][1])))
                            finally:
                                current_path.discard(prefix)
                            _merge(fd, fst, sub_win)
                elif prefix not in current_path:
                    if prefix in visited:
                        if not from_sib and prefix not in full_visited and prefix in fo4_state._OPTIONAL_WRITE_KEYS:
                            full_visited.add(prefix)
                            worklist.append((prefix, False, True))
                    elif not rewalk_full:
                        _walk_anc_guarded(prefix, target_node, _scc_mk, from_sib)
                break

        # 2a. Bracket-strip and base-array fallback (mirrors Site C).
        if '[' in cur_k:
            anc_cands = []
            cand = cur_k
            while cand.endswith(']'):
                nxt = delay_width._strip_trailing_bracket_group(cand)
                if not nxt:
                    break
                cand = nxt
                anc_cands.append(cand)
            base0 = cur_k.split('[', 1)[0]
            if base0:
                anc_cands.append(base0)
            for anc in anc_cands:
                if anc in local_ancs or anc not in global_signal_map or anc in current_path:
                    continue
                if anc in visited:
                    if not from_sib and anc not in full_visited and anc in fo4_state._OPTIONAL_WRITE_KEYS:
                        full_visited.add(anc)
                        worklist.append((anc, False, True))
                    continue
                if not rewalk_full:
                    _walk_anc_guarded(anc, global_signal_map[anc], _scc_mk, from_sib)

        # 2b. Overlapping siblings (under scc_step, skip future members and read ready ones in O(1)).
        if '[' in cur_k and not from_sib:
            _pfx = cur_k[:cur_k.find('[') + 1]
            _indexed = fo4_state._ARRAY_BASE_INDEX.get(_pfx, ())
            sibs = delay_scc_prep._opt_overlapping_siblings_cached(ctx, cur_k, _indexed)
            if sibs:
                for sib in sibs:
                    if sib in visited or sib in local_ancs or sib not in global_signal_map or sib in current_path:
                        continue
                    if _scc_step is not None:
                        if sib in _scc_step[1] and not _scc_is_ready(sib, current_path, _scc_step[3], _scc_step[11], _scc_step[12]):
                            continue
                        if sib in _scc_step[8]:
                            _walk_anc_guarded(sib, global_signal_map[sib], _scc_mk, True)
                            continue
                    visited.add(sib)
                    _k0 = len(delay_memo._M3_STACK[-1][1]) if (delay_memo._M3_ON and delay_memo._M3_STACK) else 0
                    current_path.add(sib)
                    try:
                        fd, fst = _w4_walk_signal(sib, global_signal_map[sib], ctx, _depth + 1)
                        sub_win = delay_memo._m3_kid() if (delay_memo._M3_ON and delay_memo._M3_STACK and len(delay_memo._M3_STACK[-1][1]) > _k0) else None
                        if all_kids is not None and delay_memo._M3_ON and delay_memo._M3_STACK:
                            all_kids.extend(range(_k0, len(delay_memo._M3_STACK[-1][1])))
                    finally:
                        current_path.discard(sib)
                    _merge(fd, fst, sub_win)
                    if (sib in fo4_state._OPTIONAL_WRITE_KEYS
                            and not (_scc_step is not None and _scc_is_ready(sib, current_path, _scc_step[3], _scc_step[11], _scc_step[12]))):
                        worklist.append((sib, True, False))

        # 3a. Deeper array-element children (O(1) deeper_map lookup).
        if not rewalk_full:
            _has_brk = '[' in cur_k
            _pfx3 = (cur_k[:cur_k.find('[') + 1] if _has_brk else cur_k + "[")
            _indexed3 = fo4_state._ARRAY_BASE_INDEX.get(_pfx3, ())
            if _indexed3:
                _need_agg = (
                    not _has_brk
                    or bool(delay_scc_prep._opt_deeper_map(ctx, _pfx3, _indexed3).get(cur_k + "[", ()))
                )
                if _need_agg:
                    _k_before = len(delay_memo._M3_STACK[-1][1]) if (delay_memo._M3_ON and delay_memo._M3_STACK) else 0
                    _added_cur = not set.__contains__(current_path, cur_k)
                    if _added_cur:
                        current_path.add(cur_k)
                    try:
                        agg = _aggregate_elem_max(cur_k, ctx, _depth)
                    finally:
                        if _added_cur:
                            current_path.discard(cur_k)
                    if agg is not None:
                        _agg_win = None
                        if delay_memo._M3_ON and delay_memo._M3_STACK:
                            if all_kids is not None:
                                all_kids.extend(range(_k_before, len(delay_memo._M3_STACK[-1][1])))
                            _agg_win = delay_memo._M3_STACK[-1][3][0] if delay_memo._M3_STACK[-1][3] else None
                        _merge(agg[0], agg[1], _agg_win)

        # 3b. Struct-member children (also propagates transitive full_visited on rewalk_full).
        _st_kids = list(fo4_state._STRUCT_MEMBER_CHILDREN.get(cur_k, ()))
        if '[' in cur_k:
            _pfx4 = cur_k[:cur_k.find('[') + 1]
            _indexed4 = fo4_state._ARRAY_BASE_INDEX.get(_pfx4, ())
            if _indexed4:
                _, _, _dot_map = delay_scc_prep._opt_bucket_info(ctx, _pfx4, _indexed4)
                _extra = _dot_map.get(cur_k)
                if _extra:
                    _st_seen = set(_st_kids)
                    for _k in _extra:
                        if _k not in _st_seen:
                            _st_seen.add(_k)
                            _st_kids.append(_k)
        for ck in _st_kids:
            if ck in local_ancs or ck in current_path or ck not in global_signal_map:
                continue
            if _scc_step is not None and ck in _scc_step[1] and not _scc_is_ready(ck, current_path, _scc_step[3], _scc_step[11], _scc_step[12]):
                continue
            if ck in visited:
                if not from_sib and ck not in full_visited and ck in fo4_state._OPTIONAL_WRITE_KEYS:
                    full_visited.add(ck)
                    worklist.append((ck, False, True))
                continue
            if not rewalk_full:
                visited.add(ck)
                if not from_sib:
                    full_visited.add(ck)
                _k0 = len(delay_memo._M3_STACK[-1][1]) if (delay_memo._M3_ON and delay_memo._M3_STACK) else 0
                current_path.add(ck)
                try:
                    fd, fst = _w4_walk_signal(ck, global_signal_map[ck], ctx, _depth + 1)
                    ck_win = delay_memo._m3_kid() if (delay_memo._M3_ON and delay_memo._M3_STACK and len(delay_memo._M3_STACK[-1][1]) > _k0) else None
                    if all_kids is not None and delay_memo._M3_ON and delay_memo._M3_STACK:
                        all_kids.extend(range(_k0, len(delay_memo._M3_STACK[-1][1])))
                finally:
                    current_path.discard(ck)
                _merge(fd, fst, ck_win)
                if ck in fo4_state._OPTIONAL_WRITE_KEYS:
                    worklist.append((ck, from_sib, False))

    return (best_d, best_st, win_kid)


def _walk_optional_write_fallback(lookup_name, ctx, _depth, cur_d, cur_st, base_kid=None):
    """Also walk ancestor defaults and deeper children for optional covering-loop writes."""
    if not lookup_name or lookup_name not in fo4_state._OPTIONAL_WRITE_KEYS or lookup_name.endswith("_dpin"):
        return (cur_d, cur_st)
    if delay_memo._M3_ON and delay_memo._M3_STACK:
        win_kid = (
            delay_memo._M3_STACK[-1][3][0] if delay_memo._M3_STACK[-1][3]
            else (base_kid if base_kid is not None else (delay_memo._m3_kid() if delay_memo._M3_STACK[-1][1] else None))
        )
        all_kids = list(range(len(delay_memo._M3_STACK[-1][1])))
    else:
        win_kid = None
        all_kids = None
    best_d, best_st, win_kid = _walk_optional_write_fallback_m3(
        lookup_name, ctx, _depth, cur_d, cur_st, win_kid, all_kids=all_kids
    )
    if delay_memo._M3_ON and delay_memo._M3_STACK:
        delay_memo._m3_keep(win_kid)
        delay_memo._m3_keepB_from(all_kids, win_kid)
    return (best_d, best_st)


def _walk_deeper_partial_children(lookup_name, ctx, _depth, cur_d, cur_st, base_kid=None):
    """Walk deeper partial/member writes and overlapping siblings for a folded whole-element read."""
    if not lookup_name or '[' not in lookup_name or lookup_name.endswith("_dpin"):
        return (cur_d, cur_st)
    global_signal_map = ctx.signal_map
    current_path = ctx.current_path
    _scc_step = ctx.scc_step
    _pfx = lookup_name[:lookup_name.find('[') + 1]
    _indexed = fo4_state._ARRAY_BASE_INDEX.get(_pfx, ())
    _p_brk = lookup_name + "["
    cands = []
    seen = set()
    if _indexed:
        for k in delay_scc_prep._opt_deeper_map(ctx, _pfx, _indexed).get(_p_brk, ()):
            if k not in seen:
                seen.add(k)
                cands.append(k)
        _, _, _dot_map = delay_scc_prep._opt_bucket_info(ctx, _pfx, _indexed)
        for k in _dot_map.get(lookup_name, ()):
            if k not in seen:
                seen.add(k)
                cands.append(k)
        for sib in delay_scc_prep._opt_overlapping_siblings_cached(ctx, lookup_name, _indexed):
            if sib not in seen:
                seen.add(sib)
                cands.append(sib)
    for ck in fo4_state._STRUCT_MEMBER_CHILDREN.get(lookup_name, ()):
        if ck not in seen:
            seen.add(ck)
            cands.append(ck)
    if _scc_step is not None:
        _sc_comp, _sc_ready = _scc_step[1], _scc_step[3]
        active = [
            ck for ck in cands
            if ck != lookup_name and ck in global_signal_map and ck not in current_path
            and (ck not in _sc_comp or _scc_is_ready(ck, current_path, _sc_ready, _scc_step[11], _scc_step[12]))
        ]
    else:
        active = [ck for ck in cands if ck != lookup_name and ck in global_signal_map and ck not in current_path]
    if not active:
        return (cur_d, cur_st)
    if delay_memo._M3_ON and delay_memo._M3_STACK:
        win_kid = (
            delay_memo._M3_STACK[-1][3][0] if delay_memo._M3_STACK[-1][3]
            else (base_kid if base_kid is not None else (delay_memo._m3_kid() if delay_memo._M3_STACK[-1][1] else None))
        )
        all_kids = list(range(len(delay_memo._M3_STACK[-1][1])))
    else:
        win_kid = None
        all_kids = None
    best_d, best_st = cur_d, cur_st
    for ck in active:
        _k0 = len(delay_memo._M3_STACK[-1][1]) if (delay_memo._M3_ON and delay_memo._M3_STACK) else 0
        current_path.add(ck)
        try:
            fd, fst = _w4_walk_signal(ck, global_signal_map[ck], ctx, _depth + 1)
            sub_win = delay_memo._m3_kid() if (delay_memo._M3_ON and delay_memo._M3_STACK and len(delay_memo._M3_STACK[-1][1]) > _k0) else None
            if all_kids is not None and delay_memo._M3_ON and delay_memo._M3_STACK:
                all_kids.extend(range(_k0, len(delay_memo._M3_STACK[-1][1])))
            if (ck in fo4_state._OPTIONAL_WRITE_KEYS
                    and not (_scc_step is not None and _scc_is_ready(ck, current_path, _scc_step[3], _scc_step[11], _scc_step[12]))):
                fd, fst, sub_win = _walk_optional_write_fallback_m3(
                    ck, ctx, _depth, fd, fst, sub_win, all_kids=all_kids
                )
        finally:
            current_path.discard(ck)
        if fd > best_d or (fd == best_d and delay_memo._is_const_only(best_st) and not delay_memo._is_const_only(fst)):
            best_d, best_st = fd, fst
            if delay_memo._M3_ON and sub_win is not None:
                win_kid = sub_win
    if delay_memo._M3_ON and delay_memo._M3_STACK:
        delay_memo._m3_keep(win_kid)
        delay_memo._m3_keepB_from(all_kids, win_kid)
    return (best_d, best_st)


def _walk_partial_agg_enclosing(read_key, ctx, _depth, cur_d, cur_st,
                                base_kid=None, skip_key=None,
                                include_deeper=False, include_ancestors=True,
                                self_val=None, same_elem_only=False):
    """Walk enclosing ancestors and overlapping siblings for partial-agg / folded slice reads."""
    if not read_key or '[' not in read_key or read_key.endswith("_dpin"):
        return (cur_d, cur_st)
    global_signal_map = ctx.signal_map
    current_path = ctx.current_path
    _scc_step = ctx.scc_step
    cands = []
    seen = set()
    if include_ancestors:
        cand = read_key
        while cand.endswith(']'):
            nxt = delay_width._strip_trailing_bracket_group(cand)
            if not nxt:
                break
            cand = nxt
            if cand not in seen:
                seen.add(cand)
                cands.append(cand)
        base0 = read_key.split('[', 1)[0]
        if base0 and base0 not in seen:
            seen.add(base0)
            cands.append(base0)
    _pfx = read_key[:read_key.find('[') + 1]
    _indexed = fo4_state._ARRAY_BASE_INDEX.get(_pfx, ())
    _r_brk = read_key + "["
    if _indexed:
        if include_deeper:
            for k in delay_scc_prep._opt_deeper_map(ctx, _pfx, _indexed).get(_r_brk, ()):
                if k not in seen:
                    seen.add(k)
                    cands.append(k)
            _, _, _dot_map = delay_scc_prep._opt_bucket_info(ctx, _pfx, _indexed)
            for k in _dot_map.get(read_key, ()):
                if k not in seen:
                    seen.add(k)
                    cands.append(k)
        for sib in delay_scc_prep._opt_overlapping_siblings_cached(ctx, read_key, _indexed):
            if not include_deeper and sib.startswith(_r_brk):
                continue
            if sib not in seen:
                seen.add(sib)
                cands.append(sib)
    for ck in fo4_state._STRUCT_MEMBER_CHILDREN.get(read_key, ()):
        if ck not in seen:
            seen.add(ck)
            cands.append(ck)
    if _scc_step is not None:
        _sc_comp, _sc_ready, _sc_ext_ancs = _scc_step[1], _scc_step[3], _scc_step[8]
        active = [
            ck for ck in cands
            if ck != read_key and ck != skip_key and ck in global_signal_map and ck not in current_path
            and (ck not in _sc_comp or _scc_is_ready(ck, current_path, _sc_ready, _scc_step[11], _scc_step[12]))
        ]
    else:
        _sc_ext_ancs = ()
        if same_elem_only:
            _se_pfx = read_key[:read_key.rfind('[') + 1]
            active = [
                ck for ck in cands
                if ck != read_key and ck != skip_key and ck in global_signal_map and ck not in current_path
                and not delay_scc_prep._has_nonlit_opt_bracket(ck) and ck[:ck.rfind('[') + 1] == _se_pfx
            ]
        else:
            active = [
                ck for ck in cands
                if ck != read_key and ck != skip_key and ck in global_signal_map and ck not in current_path
            ]
    if not active:
        return (cur_d, cur_st)
    if delay_memo._M3_ON and delay_memo._M3_STACK:
        win_kid = (
            delay_memo._M3_STACK[-1][3][0] if delay_memo._M3_STACK[-1][3]
            else (base_kid if base_kid is not None else (delay_memo._m3_kid() if delay_memo._M3_STACK[-1][1] else None))
        )
        all_kids = list(range(len(delay_memo._M3_STACK[-1][1])))
    else:
        win_kid = None
        all_kids = None
    best_d, best_st = cur_d, cur_st
    for ck in active:
        if _scc_step is not None and ck in _sc_ext_ancs:
            safe = delay_scc_prep._safe_anc_default_node(
                ctx, ck, _scc_step[0], _scc_step[4], _scc_step[5], wire_ctx=_scc_step[6],
            )
            if safe is None:
                continue
            kind_s, snode = safe
            _k0 = len(delay_memo._M3_STACK[-1][1]) if (delay_memo._M3_ON and delay_memo._M3_STACK) else 0
            current_path.add(ck)
            try:
                if kind_s == "full":
                    fd, fst = _w4_walk_signal(ck, snode, ctx, _depth + 1)
                else:
                    fd, fst = calculate_tree_delay(snode, ctx, _depth + 1, _ctx_signed=True)
                sub_win = delay_memo._m3_kid() if (delay_memo._M3_ON and delay_memo._M3_STACK and len(delay_memo._M3_STACK[-1][1]) > _k0) else None
                if all_kids is not None and delay_memo._M3_ON and delay_memo._M3_STACK:
                    all_kids.extend(range(_k0, len(delay_memo._M3_STACK[-1][1])))
            finally:
                current_path.discard(ck)
        else:
            _k0 = len(delay_memo._M3_STACK[-1][1]) if (delay_memo._M3_ON and delay_memo._M3_STACK) else 0
            _use_sv = (
                self_val is not None
                and _scc_step is None
                and not read_key.startswith(ck + "[")
                and not read_key.startswith(ck + ".")
            )
            _sv_fr = delay_width._push_agg_self(ctx, read_key, self_val, allow_reeval=True) if _use_sv else None
            current_path.add(ck)
            try:
                try:
                    fd, fst = _w4_walk_signal(ck, global_signal_map[ck], ctx, _depth + 1)
                    sub_win = delay_memo._m3_kid() if (delay_memo._M3_ON and delay_memo._M3_STACK and len(delay_memo._M3_STACK[-1][1]) > _k0) else None
                    if all_kids is not None and delay_memo._M3_ON and delay_memo._M3_STACK:
                        all_kids.extend(range(_k0, len(delay_memo._M3_STACK[-1][1])))
                finally:
                    if _sv_fr is not None:
                        delay_width._pop_agg_self(ctx, _sv_fr)
                if (ck in fo4_state._OPTIONAL_WRITE_KEYS
                        and not (_scc_step is not None and _scc_is_ready(ck, current_path, _scc_step[3], _scc_step[11], _scc_step[12]))):
                    fd, fst, sub_win = _walk_optional_write_fallback_m3(
                        ck, ctx, _depth, fd, fst, sub_win, all_kids=all_kids
                    )
            finally:
                current_path.discard(ck)
        if fd > best_d or (fd == best_d and delay_memo._is_const_only(best_st) and not delay_memo._is_const_only(fst)):
            best_d, best_st = fd, fst
            if delay_memo._M3_ON and sub_win is not None:
                win_kid = sub_win
    if delay_memo._M3_ON and delay_memo._M3_STACK:
        delay_memo._m3_keep(win_kid)
        delay_memo._m3_keepB_from(all_kids, win_kid)
    return (best_d, best_st)


def _walk_sym_aliases(read_key, ctx, _depth, cur_d, cur_st, base_kid=None, include_dyn_sym=False, self_val=None):
    """Merge worst delay across stripped-param symbolic/literal sibling writes aliasing `read_key`."""
    cands, pool_len = delay_scc_prep._get_sym_alias_keys(read_key, ctx.signal_map, include_dyn_sym=include_dyn_sym)
    if not cands:
        return (cur_d, cur_st)
    current_path = ctx.current_path
    _scc_step = ctx.scc_step
    if _scc_step is not None:
        _sc_comp, _sc_ready = _scc_step[1], _scc_step[3]
        active = [sk for sk in cands if sk not in current_path and (sk not in _sc_comp or _scc_is_ready(sk, current_path, _sc_ready, _scc_step[11], _scc_step[12]))]
    else:
        active = [sk for sk in cands if sk not in current_path]
    if not active:
        if delay_memo._W27_AGREE_ON:
            fo4_state._W27_REROUTE[0] += 1
            if delay_memo._M3_ON:
                delay_memo._m3_fire()
        return (cur_d, cur_st)
    if len(active) > 32 and not delay_w31._w31_uncap(pool_len):
        _sbase = read_key[:read_key.find('[')]
        _pc = fo4_state._DIAG_PORTCAP32
        if "sym-alias:" + _sbase not in _pc:
            _pc["sym-alias:" + _sbase] = len(active)
        delay_w31._w31_still_capped("sym-alias", _sbase, len(active))
        active = active[:32]
    best_d, best_st = cur_d, cur_st
    if delay_memo._M3_ON:
        if base_kid is None:
            win_kid = delay_memo._M3_STACK[-1][3][0] if (delay_memo._M3_STACK and delay_memo._M3_STACK[-1][3]) else None
            all_kids = list(range(len(delay_memo._M3_STACK[-1][1]))) if delay_memo._M3_STACK else []
        else:
            win_kid = base_kid
            all_kids = [base_kid]
    else:
        win_kid = None
        all_kids = []
    for sk in active:
        _use_sv = (
            self_val is not None
            and _scc_step is None
            and sk not in self_val[3]
            and not read_key.startswith(sk + "[")
            and not read_key.startswith(sk + ".")
        )
        _sv_fr = delay_width._push_agg_self(ctx, read_key, self_val, allow_reeval=False) if _use_sv else None
        current_path.add(sk)
        try:
            sd, sst = _w4_walk_signal(sk, ctx.signal_map[sk], ctx, _depth + 1)
        finally:
            current_path.discard(sk)
            if _sv_fr is not None:
                delay_width._pop_agg_self(ctx, _sv_fr)
        if delay_memo._M3_ON:
            sk_kid = delay_memo._m3_kid()
            all_kids.append(sk_kid)
        if sd > best_d or (sd == best_d and delay_memo._is_const_only(best_st) and not delay_memo._is_const_only(sst)):
            best_d, best_st = sd, sst
            if delay_memo._M3_ON:
                win_kid = sk_kid
    if delay_memo._M3_ON:
        delay_memo._m3_keep(win_kid)
        delay_memo._m3_keepB_from(all_kids, win_kid)
    return (best_d, best_st)


_AEQ_TRIVIA = frozenset(("trivia",))   # PERF-3 item AEQ (_ast_equal below)


def _ast_equal(a, b, _memo=None):
    """Structural AST equality for idempotent-operand dedup (x|x -> x).
    Recursively compares kind / identifier text / selectors, skipping `trivia`
    (whitespace/formatting) at every level. Deliberately STRICT and
    name-agnostic: it never normalises names, so different bits, slices, or
    instances (`v[1]` vs `v[2]`, `a.x` vs `b.x`) are NOT equal -- guarding
    against an under-count collapse. (Do NOT use extract_single_name here: it
    renders both `v[1]` and `v[2]` as `v[?]`.)"""
    # PERF-3 item AEQ: exact-type fast paths, same verdict and same recursion
    # (one all(genexpr) frame per dict level over a's keys minus "trivia", in
    # a's order, first mismatch stops). Two exact str leaves are compared by
    # the `a == b` the tests below would reach (a str is never a dict/list).
    # Two exact dicts have equal trivia-less key sets iff their key views are
    # equal or equal once "trivia" is removed -- the ka/kb lists and sets are
    # not built. Subclasses and every other type take the original tests.
    # Gate: scripts/perf_3_tests.py.
    if a is b and not isinstance(a, float):
        return True
    _ta = type(a)
    if _ta is str:
        if type(b) is str:
            return a == b
    if isinstance(a, synth_ir.AST_NODE_TYPES) and isinstance(b, synth_ir.AST_NODE_TYPES):
        if _memo is None:
            _memo = {}
        _pair = (id(a), id(b))
        _cached = _memo.get(_pair)
        if _cached is not None:
            return True if _cached is delay_width._AEQ_IN_PROG else _cached
        _memo[_pair] = delay_width._AEQ_IN_PROG
        if _ta is dict and type(b) is dict:
            if (a.keys() != b.keys()
                    and a.keys() - _AEQ_TRIVIA != b.keys() - _AEQ_TRIVIA):
                _memo[_pair] = False
                return False
            _res = all(_ast_equal(a[k], b[k], _memo) for k in a if k != "trivia")
            _memo[_pair] = _res
            return _res
        ka = [k for k in a if k != "trivia"]
        kb = [k for k in b if k != "trivia"]
        if len(ka) != len(kb) or set(ka) != set(kb):
            _memo[_pair] = False
            return False
        _res = all(_ast_equal(a[k], b[k], _memo) for k in ka)
        _memo[_pair] = _res
        return _res
    if isinstance(a, list) and isinstance(b, list):
        if len(a) != len(b):
            return False
        if _memo is None:
            _memo = {}
        _pair = (id(a), id(b))
        _cached = _memo.get(_pair)
        if _cached is not None:
            return True if _cached is delay_width._AEQ_IN_PROG else _cached
        _memo[_pair] = delay_width._AEQ_IN_PROG
        _res = all(_ast_equal(x, y, _memo) for x, y in zip(a, b))
        _memo[_pair] = _res
        return _res
    if isinstance(a, synth_ir.AST_CONTAINER_TYPES) or isinstance(b, synth_ir.AST_CONTAINER_TYPES):
        return False
    return a == b


# ---------------------------------------------------------------------------
# W30-PREFIX (ledger docs/WIDTH_PROVENANCE_DIAG.md 50.35). A 1-bit literal-
# index prefix chain B[k] = B[k-1] OP x[k] (OP in & | ^) is walked as written
# -- one 2-operand gate per element, through each element's own assign -- so
# a W-element chain bills W-1 gates where synthesis builds a log-depth
# network. At the RHS root of an element (the hook in the binary-op block of
# _calculate_tree_delay_impl) the chain below it is recognised and billed in
# ONE bottom-up pass over its elements j, from the seed up to this root:
#   best[j] = min(tree[j], step[j])
#   tree[j] = max leaf arrival over the seed..x[j] + ceil(log2 N[j]) x
#             per-level (1.0 for & |, 1.6 for ^: the existing Tree rule and
#             the scalar accumulator's), only for N[j] >= 3 and a 1-bit
#             element; a constant identity seed (0 for | ^, 1 for &, the
#             accumulator's rule) is dropped from N and from the max;
#   step[j] = today's 2-operand gate for element j applied to best[j-1] and
#             x[j], built EXACTLY as today's walk builds it (the & | flatten
#             path / the ^ generic path: operand order, worst-operand rule,
#             width, label, signal, the all-const fold, the retag of the
#             element read and every `__capped` stamp of its nodes).
# The tree wins only when strictly cheaper (R2); best[j] is never above the
# ripple (today's value), and a chain where no element picks the tree is
# billed with today's stages byte for byte. This is the per-root
# composition (each root takes its own min over the root below it) without
# re-entering today's route: after the walking starts the hook always
# returns a result; only pass 1 / the first element may return None, and
# then before anything is walked.
# Pass 1 is structural only -- no current_path test, no hotspot-wrapped
# helper before the cheap identifier-text / literal-index check -- and
# cached per map key. Pass 2 reproduces the identifier route's bookkeeping
# for every chain element it passes: the FEAT-AB --from launch, `in
# current_path` through the DepSet, push/pop in today's order, today's
# recursion depth EXACTLY (2 levels per element plus 1 per parenthesis
# layer on its RHS; a cut where today's identifier or RHS would hit the
# depth guard is left to today's route, as is an element today's universal
# const-subtree fold would bill), the `__capped` taint of every bypassed
# node, and a TESTED/taint frame per element. It walks the seed, then each
# element's leaf bottom-up, so every leaf sees today's stack and depth.
# Each element passed as an intermediate stores its aggregate (leaf count,
# worst leaf, best[j], capped site) in fo4_state._W30_AGG_MEMOS with the
# E/N/span/taint validity rule of ctx.memo (_w30_agg_get/_w30_agg_put, a
# private copy of _memo_lookup/_memo_store's knob-off rule that feeds no
# W22/W27/M2/M3 counter), so a chain read by every bit costs O(W); it is on
# in every mode (knob-off, armed, LDE_O1_MEMO=0). LDE_W30_AGG_OFF=1 (debug,
# read once) disables it -- every root then does its own full descent, the
# ground truth the gate holds the memo to. Like ctx.memo's, the rule does not
# carry a hit's depth span into the enclosing frame (D-DEPTHMEMO, ledger
# 50.36), so near the depth guard a hit -- an aggregate's, or a ctx.memo hit
# on an entry whose span W30's different store stream left lower -- can
# serve logic a fresh walk would truncate, on any later terminal. Ledger
# 50.36 condition 1 is kept by construction, never by guessing the
# mechanism: pass 2 sets the run-level flag fo4_state._W30_ACTIVE, every
# memo hit raises the terminal's high-water mark to the hit depth plus the
# served value's extent bound (aggregates keep their own; ctx.memo / wmemo
# keys keep theirs in _W30_XSPAN_CACHE, through _memo_store_x / _w30x_hit),
# and cli.py names every terminal walked once W30 is active whose walk
# touched the guard (a DEPTH_LIMIT truncation, or a hit whose bound crosses
# it), whether or not its own cone has a chain: census healed=, the ERROR
# [W30-HEALED] line, the report-header flag. A superset, billed never
# hidden. One known interaction of that class: the ascent walks every
# element's leaf bottom-up, while today's walk visits a leaf-first link's
# (x[k] OP B[k-1]) leaves top-down, so the ctx.memo store order differs and
# can move values on endpoints truncated on BOTH sides (all named; walking
# those leaves in today's order is a possible later refinement, which moves
# such values toward LDE_W30_OFF=1's). LDE_W30_OFF=1 (read once) restores
# today's billing byte for byte. Census: [DIAG] [W30-PREFIX] (cli).
# Gate: scripts/w30_prefix_tests.py.
# ---------------------------------------------------------------------------
_W30_OFF = _env_flag01("LDE_W30_OFF", "W30-PREFIX", "W30 on")


_W30_AGG_OFF = _env_flag01("LDE_W30_AGG_OFF", "W30-PREFIX", "aggregate memo on")


def _w30_prefix(node, op, ctx, _depth):
    """The W30-PREFIX hook (see the block comment above; the caller has
    checked that `node` is the RHS root with parentheses off and that the
    LHS ends in "]"). Returns (delay, stages) for this root, or None -- only
    from pass 1 or the first element, before anything is walked -- and the
    caller then bills `node` with today's code."""
    key = delay_w31._W30_LHS[0]
    m = delay_w31._W30_KEY_RE.match(key)
    if m is None:
        return None
    gmap = ctx.signal_map
    if delay_w31._w30_unparen(gmap.get(key)) is not node:
        return None
    top = delay_w31._w30_link_at(key, op, gmap)
    if top is None:
        return None
    if not isinstance(top, list):
        return delay_w31._w30_bail(top)
    nl, dupfree, ident, _cn = delay_w31._w30_summary(key, op, gmap)
    label, per, _idn = delay_w31._W30_OPS[op]
    if nl < 2 or nl + (0 if ident else 1) < 3:
        return delay_w31._w30_bail("short")
    if not dupfree:
        return delay_w31._w30_bail("dup")
    inst_map = ctx.inst_map
    if delay_width._node_width(node, gmap, inst_map) != 1:
        return delay_w31._w30_bail("width")
    # ---- pass 2 ----------------------------------------------------------
    cp = ctx.current_path
    ab = fo4_state._FEATAB_FROM[0]
    maxd = fo4_state._DELAY_MAX_DEPTH
    agg_on = not _W30_AGG_OFF
    lhs0, root0 = delay_w31._W30_LHS[0], delay_w31._W30_RR[0]
    levels = []     # elements passed: [key, link, name, norm, depth, frame]
    pend = None     # the descent's frame while not yet in `levels`
    _m3ix, _m3w = [], None
    lk, d = top, _depth + 1
    _w30in = False
    _w30_seq_susp = None
    _w30_lhs_fr = None
    try:
        # Descend: lk reads element jkey, whose identifier today's walk
        # enters at depth d. Stop where today's route would not recurse
        # through jkey's own assign at this depth: the identifier or its
        # RHS cut by the depth guard, --from launch, LoopBreak, a name the
        # route would resolve elsewhere, the natural seed, an element the
        # universal const-subtree fold bills -- each left to today's route
        # by walking the operand -- or a valid aggregate. Nothing is walked
        # here; a stop at the first element returns None.
        while True:
            jkey, sn = lk[2], lk[0]
            pend = [set(), set(), False, d]
            fo4_state._TAINT_STACK.append(pend)
            got = None
            natural = False
            walk = d > maxd
            if not walk:
                name, norm = delay_w31._w30_names(lk)
                if ab and (name == ab or norm == ab):
                    walk = True
                elif name in cp or norm in cp:
                    walk = True
                elif (name if name in gmap else norm) != jkey:
                    walk = True
                else:
                    jl = delay_w31._w30_link_at(jkey, op, gmap)
                    if not isinstance(jl, list):
                        walk = natural = True
                    elif d + 1 + jl[5] > maxd:
                        walk = True
                    else:
                        if lk[7] is not None:
                            fo4_state._CAPPED_TAINT.add(lk[7])
                            pend[0].add(lk[7])
                        if agg_on:
                            got = delay_w31._w30_agg_get(jkey, cp, d)
                        if got is None and delay_width._node_is_const_subtree(jl[8], inst_map):
                            walk = True
            if walk or got is not None:
                if not levels and got is None:
                    # A stop at the first element: today's route re-runs
                    # exactly these tests in its own frame, so this frame is
                    # dropped, not merged (the caller's frame stays as today
                    # leaves it, incl. its PERF-2b alias decision).
                    fo4_state._TAINT_STACK.pop()
                    pend = None
                    return delay_w31._w30_bail("stop")
                delay_w31._w30_pop(pend)
                pend = None
                break
            cp.add(name)
            cp.add(norm)
            for _t in jl[6]:
                fo4_state._CAPPED_TAINT.add(_t)
                pend[0].add(_t)
            levels.append([jkey, jl, name, norm, d, pend])
            pend = None
            lk, d = jl, d + 2 + jl[5]
        # W30 walks from here on: the run-level census predicate (ledger
        # 50.36 condition 1) cli.py reads.
        fo4_state._W30_ACTIVE[0] = True
        if delay_w31._W31_LP_KEYS and (key in delay_w31._W31_LP_KEYS
                             or any(lv[0] in delay_w31._W31_LP_KEYS for lv in levels)):
            delay_w31._w31_lp_read(key)
        if _W31_E_ON:
            # W31 (e): provenance from here on (see _W30_MARK).
            delay_w31._w31_tag(delay_memo._W30_MARK)
            delay_memo._W30_IN[0] += 1
            _w30in = True
            if not delay_memo._W30_BOOKL[0]:
                delay_w31._w30_book_late()
        # The base: the operand read by lk -- an aggregate (an element's RHS
        # result, then the read's retag and stamp) or today's route.
        _w30_seq_susp = delay_width._suspend_seq_self(ctx)
        _w30_lhs_fr = delay_scc_prep._swap_w4_lhs_tok(ctx, None, None)
        if got is not None:
            n, m_d, m_st, cons, b_d, b_st, b_c, csite, anytree = got[0]
            o = (b_d, delay_w31._w30_opnd(b_st, name, lk[7]), b_c)
            if delay_memo._M3_ON and delay_memo._M3_STACK:
                # The hit's shadow pseudo-kid, as _m3_hit's no-signature
                # branch builds it for a ctx.memo hit.
                delay_memo._M3_STACK[-1][1].append((got[1] | got[2], got[1] | got[2],
                                         m_d, False))
                _m3ix.append(delay_memo._m3_kid())
                if n:
                    _m3w = delay_memo._m3_kid()
        else:
            if levels:
                fo4_state._W4_LHS[0] = levels[-1][0]
                fo4_state._W4_RHS_ROOT[0] = gmap[levels[-1][0]]
            s_d, s_st = calculate_tree_delay(sn, ctx, d)
            if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
            o = (s_d, s_st, delay_memo._is_const_only(s_st))
            csite, anytree = None, False
            if natural and ident:
                n, m_d, m_st, cons = 0, -1.0, [], None
            else:
                n, m_d, m_st, cons = 1, s_d, s_st, (sn, None)
                if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()
        # Ascend: each element's leaf with that element on the stack (the
        # one below already popped); best = min(tree, today's step); an
        # intermediate's aggregate is stored, its frame popped, and its
        # result handed up as the element above reads it.
        while True:
            if levels:
                lv = levels[-1]
                elk = lv[1]
                fo4_state._W4_LHS[0] = lv[0]
                fo4_state._W4_RHS_ROOT[0] = gmap[lv[0]]
                enode, leaf, ld = elk[8], elk[1], lv[4] + 2 + elk[5]
            else:
                elk = top
                fo4_state._W4_LHS[0] = lhs0
                fo4_state._W4_RHS_ROOT[0] = root0
                enode, leaf, ld = node, top[1], _depth + 1
            x_d, x_st = calculate_tree_delay(leaf, ctx, ld)
            if delay_memo._M3_ON: _m3ix.append(delay_memo._m3_kid())
            n += 1
            if x_d > m_d:
                m_d, m_st = x_d, x_st
                if delay_memo._M3_ON: _m3w = delay_memo._m3_kid()
            cons = (leaf, cons)
            if csite is None:
                csite = elk[7] or (elk[6][0] if elk[6] else None)
            b_d, b_st, b_c, s_w = delay_w31._w30_step(op, enode, elk[0], o, (x_d, x_st),
                                            gmap, inst_map)
            if levels:
                for _t in elk[6]:
                    b_st = delay_w31._w30_stamp(b_st, _t)
            tree = False
            if n >= 3 and s_w == 1:
                layer = _log2_ceil(n) * per
                t_d = max(0.0, m_d) + layer
                # R2: strictly cheaper. The two sides sum the same per-level
                # costs in different orders (1.6 is inexact in binary), so a
                # mathematical tie can differ by a few ulps; it keeps today's
                # gate.
                if t_d < b_d - 1e-9:
                    tree = anytree = True
                    b_st = list(m_st) if m_st else [_make_stage(0.0, "Empty", signal="[empty tree]")]
                    b_st = delay_w31._w30_stamp(b_st, csite)
                    b_st.append(_make_stage(layer, "Prefix %s %d-op" % (label, n),
                                            bit_width=1,
                                            signal=LazySignal(delay_w31._w30_sig, cons, op)))
                    b_d, b_c = t_d, False
            if not levels:
                break
            cp.discard(lv[2])
            cp.discard(lv[3])
            if agg_on:
                delay_w31._w30_agg_put(lv[0], (n, m_d, m_st, cons, b_d, b_st, b_c, csite,
                                     anytree),
                             cp, lv[4], lv[5])
            delay_w31._w30_pop(lv[5])
            levels.pop()
            upper = levels[-1][1] if levels else top
            o = (b_d, delay_w31._w30_opnd(b_st, lv[2], upper[7]), b_c)
    finally:
        if _w30_lhs_fr is not None:
            delay_width._restore_w4_lhs_tok(ctx, _w30_lhs_fr)
        delay_width._resume_seq_self(ctx, _w30_seq_susp)
        if _w30in:
            delay_memo._W30_IN[0] -= 1
        if pend is not None:
            delay_w31._w30_pop(pend)
        for lv in reversed(levels):
            cp.discard(lv[2])
            cp.discard(lv[3])
            delay_w31._w30_pop(lv[5])
        fo4_state._W4_LHS[0] = lhs0
        fo4_state._W4_RHS_ROOT[0] = root0
    _dg = fo4_state._DIAG_W30
    if tree:
        _dg["fired"] += 1
        _dg["n_seen"].add(n)
    elif anytree:
        _dg["composed"] += 1
    else:
        _dg["ripple"] += 1
    if agg_on and not (fo4_state._CUR_ROOT[0] == key and _depth == top[5]):
        # The root's own aggregate, where today's identifier route stores
        # this element in ctx.memo (every walk but cli's root walk): the
        # current frame holds this RHS evaluation's TESTED/taint/depth;
        # span from the identifier's depth, the RHS nodes' capped sites in
        # the taint (their wrapper frames are outer ones).
        _fr = fo4_state._TAINT_STACK[-1]
        _did = _depth - 1 - top[5]
        delay_w31._w30_agg_put(key, (n, m_d, m_st, cons, b_d, b_st, b_c, csite, anytree),
                     cp, _did, [_fr[0].union(top[6]), _fr[1], _fr[2], _fr[3]],
                     own=key)
    if delay_memo._M3_ON: delay_memo._m3_keep(_m3w); delay_memo._m3_keepB_from(_m3ix, _m3w)
    return (b_d, b_st)
