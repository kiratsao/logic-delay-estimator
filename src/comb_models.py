"""Layer 2 (rank 0): Pure, stateless combinational delay and self-hold models.

Implements the first-principles models from docs/BLUEPRINT.md sec 3 & 4.2:
- Dadda 3:2 CSA + CPA compression with min-heap arrival amortization
- Canonical Signed Digit / Non-Adjacent Form (NAF) non-zero digit counter
- Continuous, monotone non-decreasing priority-mux envelope model
- Mutually-exclusive predicate proof (distinct constants, 1-bit cubes,
  disjoint closed integer intervals) using whole-expression equality
- Barrel-shifter delay with oversized-shift zero/sign-fill protection
- Masked equality `(x & M) == P` simplification with mandatory `(P & ~M) != 0`
- Root-position self-hold and sync-clear-wrapping-hold (`EN = clr || en`)
"""

import heapq
import math
import synth_ir

from const_eval import (
    _eval_const_int,
    _unwrap_prop_seq_expr,
    contains_unsized_fill_one,
    eval_safe_unsigned_leaf_int,
)
from type_algebra import Signedness
from utils import get_text_safe


def _unparen(node, limit=8):
    """Unwrap ParenthesizedExpression and property/sequence wrappers."""
    cur = node
    for _ in range(limit):
        cur = _unwrap_prop_seq_expr(cur)
        if not isinstance(cur, synth_ir.AST_NODE_TYPES):
            return cur
        if cur.get("kind") == "ParenthesizedExpression":
            inner = cur.get("expression") or cur.get("expr")
            if isinstance(inner, synth_ir.AST_NODE_TYPES):
                cur = inner
                continue
        break
    return cur


_contains_unsized_fill_one = contains_unsized_fill_one


def _eval_safe_const_int(node, const_map=None, allow_signed=True):
    """Evaluate non-negative unsigned leaf const int (delegates to const_eval)."""
    return eval_safe_unsigned_leaf_int(node, const_map)


def _bin_op_text(node):
    """Return normalized binary operator text for a pyslang expression node."""
    if not isinstance(node, synth_ir.AST_NODE_TYPES):
        return ""
    k = node.get("kind", "")
    tok = node.get("operatorToken")
    op = get_text_safe(tok) if isinstance(tok, dict) else ""
    if op:
        return op.strip()
    if k == "BinaryAndExpression":
        return "&"
    if k == "LogicalAndExpression":
        return "&&"
    if k == "BinaryOrExpression":
        return "|"
    if k == "LogicalOrExpression":
        return "||"
    if k == "BinaryXorExpression":
        return "^"
    if k == "EqualityExpression":
        return "=="
    if k == "InequalityExpression":
        return "!="
    return (node.get("operator") or "").strip()


def _unary_op_text(node):
    """Return normalized prefix unary operator text, or empty string."""
    if not isinstance(node, synth_ir.AST_NODE_TYPES):
        return ""
    if not isinstance(node.get("operand"), synth_ir.AST_NODE_TYPES):
        return ""
    if node.get("left") is not None or node.get("right") is not None:
        return ""
    tok = node.get("operatorToken")
    op = get_text_safe(tok) if isinstance(tok, dict) else ""
    if op:
        return op.strip()
    return (node.get("operator") or "").strip()


def _is_const_literal_node(node):
    """True for plain numeric or unsized fill ('0/'1) literals."""
    n = _unparen(node)
    if not isinstance(n, synth_ir.AST_NODE_TYPES):
        return False
    if n.get("kind") == "UnbasedUnsizedLiteralExpression":
        lit = n.get("literal", {})
        txt = (lit.get("text", "") if isinstance(lit, dict) else "").strip()
        return txt in ("'0", "'1")
    return _eval_const_int(n) is not None


def dadda_levels(n):
    """Minimum Dadda reduction stage count j such that d_j >= n (d_0=2)."""
    n = int(n)
    if n <= 2:
        return 0
    d = 2
    lv = 0
    while d < n:
        d = (d * 3) // 2
        lv += 1
    return lv


def dadda_csa_cpa_delay(arrivals, width, cpa_delay, fa_delay=2.0):
    """Compute monotone Dadda 3:2 CSA + single CPA delay upper-bounded by layered.

    Returns (total_delay, csa_stage_count, used_csa).
    width is retained for signature consistency across callers.
    """
    _ = width
    if not arrivals:
        return (0.0, 0, False)
    arrs = [max(0.0, float(a)) for a in arrivals]
    n = len(arrs)
    if n == 1:
        return (arrs[0], 0, False)
    cpa_d = max(0.0, float(cpa_delay))
    if n == 2:
        return (max(arrs[0], arrs[1]) + cpa_d, 0, False)
    max_in = max(arrs)
    fa_d = max(0.0, float(fa_delay))
    heap = list(arrs)
    heapq.heapify(heap)
    while len(heap) > 2:
        a = heapq.heappop(heap)
        b = heapq.heappop(heap)
        c = heapq.heappop(heap)
        out = max(a, b, c) + fa_d
        heapq.heappush(heap, out)
        heapq.heappush(heap, out)
    csa_total = max(heap) + cpa_d
    layered_total = max_in + math.ceil(math.log2(n)) * cpa_d
    used_csa = csa_total <= layered_total
    return (csa_total if used_csa else layered_total, dadda_levels(n), used_csa)


def naf_nonzero_count(n):
    """Count non-zero digits in the Non-Adjacent Form (CSD) of positive int n."""
    val = int(n)
    if val <= 0:
        return 0
    cnt = 0
    while val > 0:
        if val & 1:
            z = 2 - (val & 3)
            val -= z
            cnt += 1
        val >>= 1
    return cnt


def priority_mux_envelope(sel_arrivals, data_arrivals, mux_delay=1.7, gate_delay=1.0):
    """Continuous monotone non-decreasing envelope for an N-way priority mux.

    Takes min(linear_priority_model, arrival_sorted_proxy_model) with a
    priority-depth floor on both select and data arms.
    Returns (total_delay, mode, winner_idx, winner_is_sel).
    """
    mux_d = max(0.0, float(mux_delay))
    gate_d = max(0.0, float(gate_delay))
    s_arrs = [max(0.0, float(s)) for s in sel_arrivals]
    d_arrs = [max(0.0, float(d)) for d in data_arrivals]
    n = len(d_arrs)
    m = len(s_arrs)
    if n == 0:
        return (0.0, "wire", 0, False)
    if n == 1:
        return (d_arrs[0], "wire", 0, False)

    def _pick_max(terms):
        # Deterministic tie-break: data over select, lower index first.
        return max(terms, key=lambda t: (t[0], 0 if t[1] else 1, -t[2]))

    if n == 2:
        terms = [(d, False, k) for k, d in enumerate(d_arrs)]
        terms.extend((s, True, k) for k, s in enumerate(s_arrs))
        win = _pick_max(terms)
        return (win[0] + mux_d, "priority", win[2], win[1])

    # Linear priority chain: sel_k sees (k + 1) mux levels; data_k sees min(k + 1, N - 1).
    lin_terms = [(s + (k + 1) * mux_d, True, k) for k, s in enumerate(s_arrs)]
    lin_terms.extend((d + min(k + 1, n - 1) * mux_d, False, k) for k, d in enumerate(d_arrs))
    lin_win = _pick_max(lin_terms)

    # Arrival-sorted proxy (monotone order-statistic upper bound on promoted late arms).
    ordered = sorted(((d, -k, k) for k, d in enumerate(d_arrs)), reverse=True)
    proxy_terms = [
        (d_val + max(min(rank + 1, n - 1), min(orig_k + 1, n - 1)) * mux_d, False, orig_k)
        for rank, (d_val, _nk, orig_k) in enumerate(ordered)
    ]
    g_levels = max(1, (max(2, m) - 1).bit_length())
    m_levels = max(1, (n - 1).bit_length())
    grant_pen = g_levels * gate_d + m_levels * mux_d
    proxy_terms.extend((s + max(grant_pen, (j + 1) * mux_d), True, j) for j, s in enumerate(s_arrs))
    proxy_win = _pick_max(proxy_terms)

    if lin_win[0] <= proxy_win[0]:
        return (lin_win[0], "priority", lin_win[2], lin_win[1])
    return (proxy_win[0], "priority-env", proxy_win[2], proxy_win[1])


def _unwrap_pred_node(pred):
    """Unwrap ConditionalPredicate (single non-pattern condition only) and parens."""
    cur = _unparen(pred)
    if isinstance(cur, synth_ir.AST_NODE_TYPES) and cur.get("kind") == "ConditionalPredicate":
        conds = cur.get("conditions") or []
        if len(conds) != 1 or not isinstance(conds[0], synth_ir.AST_NODE_TYPES):
            return None
        if conds[0].get("matchesClause") is not None:
            return None
        cur = _unparen(conds[0].get("expr"))
    return cur if isinstance(cur, synth_ir.AST_NODE_TYPES) else None


def _flatten_and(node, via_bw_and=False):
    """Flatten conjunctions (`&` / `&&`), tagging conjuncts inside bitwise `&`."""
    cur = _unparen(node)
    if isinstance(cur, synth_ir.AST_NODE_TYPES):
        bop = _bin_op_text(cur)
        if bop in ("&", "&&"):
            left = cur.get("left")
            right = cur.get("right")
            if isinstance(left, synth_ir.AST_NODE_TYPES) and isinstance(right, synth_ir.AST_NODE_TYPES):
                child_bw = True if bop == "&" else via_bw_and
                return _flatten_and(left, child_bw) + _flatten_and(right, child_bw)
    return [(cur, via_bw_and)] if isinstance(cur, synth_ir.AST_NODE_TYPES) else []


def _extract_eq_target_const(node, const_map):
    """Extract (target_node, non_neg_int_const) from whole `target == C` or `C == target`."""
    cur = _unparen(node)
    if not isinstance(cur, synth_ir.AST_NODE_TYPES) or _bin_op_text(cur) not in ("==", "==="):
        return None
    left = _unparen(cur.get("left"))
    right = _unparen(cur.get("right"))
    if not isinstance(left, synth_ir.AST_NODE_TYPES) or not isinstance(right, synth_ir.AST_NODE_TYPES):
        return None
    rv = _eval_safe_const_int(right, const_map, allow_signed=False)
    if rv is not None and _eval_const_int(left, const_map) is None:
        return (left, rv)
    lv = _eval_safe_const_int(left, const_map, allow_signed=False)
    if lv is not None and _eval_const_int(right, const_map) is None:
        return (right, lv)
    return None


def _extract_rel_constraint(node, const_map):
    """Extract (target_node, op, non_neg_int_const) for <, <=, >, >=, == constraints."""
    cur = _unparen(node)
    if not isinstance(cur, synth_ir.AST_NODE_TYPES):
        return None
    op = _bin_op_text(cur)
    if op not in ("<", "<=", ">", ">=", "==", "==="):
        return None
    if op == "===":
        op = "=="
    left = _unparen(cur.get("left"))
    right = _unparen(cur.get("right"))
    if not isinstance(left, synth_ir.AST_NODE_TYPES) or not isinstance(right, synth_ir.AST_NODE_TYPES):
        return None
    rv = _eval_safe_const_int(right, const_map, allow_signed=False)
    if rv is not None and _eval_const_int(left, const_map) is None:
        return (left, op, rv)
    lv = _eval_safe_const_int(left, const_map, allow_signed=False)
    if lv is not None and _eval_const_int(right, const_map) is None:
        flip = {"<": ">", "<=": ">=", ">": "<", ">=": "<=", "==": "=="}
        return (right, flip[op], lv)
    return None


def _is_boolean_expr(node):
    """True if node is inherently a 1-bit boolean comparison or logical expression."""
    if not isinstance(node, synth_ir.AST_NODE_TYPES):
        return False
    op = _bin_op_text(node)
    if op in ("==", "!=", "===", "!==", "<", "<=", ">", ">=", "&&", "||"):
        return True
    uop = _unary_op_text(node)
    return uop in ("!", "|", "&", "^", "~|", "~&", "~^", "^~")


def _extract_bool_literal(node, width_fn, allow_tilde=True):
    """Extract (atom_node, polarity) for a 1-bit boolean literal, else None."""
    cur = _unparen(node)
    if not isinstance(cur, synth_ir.AST_NODE_TYPES):
        return None
    uop = _unary_op_text(cur)
    if uop == "!":
        inner = _unparen(cur.get("operand"))
        if isinstance(inner, synth_ir.AST_NODE_TYPES) and (_is_boolean_expr(inner) or (width_fn and width_fn(inner) == 1)):
            return (inner, False)
        return None
    if uop == "~":
        # Inside bitwise &, ~ is context-width-determined and may zero-extend 1b to truthy.
        if not allow_tilde:
            return None
        inner = _unparen(cur.get("operand"))
        if isinstance(inner, synth_ir.AST_NODE_TYPES) and width_fn and width_fn(inner) == 1:
            return (inner, False)
        return None
    if _is_boolean_expr(cur) or (width_fn and width_fn(cur) == 1):
        return (cur, True)
    return None


def _is_self_determined_ref(node):
    """True only for plain identifier / select / scoped references (no arithmetic width shift)."""
    cur = _unparen(node)
    if not isinstance(cur, synth_ir.AST_NODE_TYPES):
        return False
    k = cur.get("kind", "")
    if k in ("IdentifierName", "IdentifierSelectName", "ScopedName"):
        return True
    if k == "ElementSelectExpression":
        return _is_self_determined_ref(cur.get("value"))
    return False


def _is_safe_unsigned_target(tgt, width_fn, signed_fn):
    if not _is_self_determined_ref(tgt):
        return False
    if width_fn is None or signed_fn is None:
        return False
    tw = width_fn(tgt)
    if not (isinstance(tw, int) and not isinstance(tw, bool) and tw > 0):
        return False
    return signed_fn(tgt) is Signedness.UNSIGNED


def prove_mutually_exclusive_predicates(
    preds, ast_equal_fn, const_map=None, width_fn=None, signed_fn=None
):
    """Prove pairwise mutual exclusion across >=2 predicates.

    Uses three sound rules with whole-expression equality:
    1. Distinct non-negative unsigned constant equalities against the same
       self-determined unsigned target with known positive width.
    2. Orthogonal 1-bit boolean conjunction cubes (disallowing ~ inside bitwise &).
    3. Disjoint closed integer intervals from non-negative unsigned bounds on
       self-determined unsigned targets with known positive width.
    """
    if not preds or len(preds) < 2:
        return False
    norm_preds = []
    for p in preds:
        up = _unwrap_pred_node(p)
        if up is None:
            return False
        norm_preds.append(up)

    # Rule 1: same-target distinct constant equalities.
    eq_items = [_extract_eq_target_const(p, const_map) for p in norm_preds]
    if all(it is not None for it in eq_items):
        ref_tgt = eq_items[0][0]
        if (
            _is_safe_unsigned_target(ref_tgt, width_fn, signed_fn)
            and all(ast_equal_fn(tgt, ref_tgt) for tgt, _ in eq_items[1:])
        ):
            consts = [c for _, c in eq_items]
            if len(set(consts)) == len(consts):
                return True

    # Rule 2: 1-bit boolean conjunction-cube orthogonality.
    cubes = []
    for p in norm_preds:
        lits = []
        for conj, in_bw_and in _flatten_and(p):
            lit = _extract_bool_literal(conj, width_fn, allow_tilde=not in_bw_and)
            if lit is not None:
                lits.append(lit)
        cubes.append(lits)
    if all(cubes):
        all_orth = True
        for i in range(len(cubes)):
            for j in range(i + 1, len(cubes)):
                found_pair = False
                for a1, pol1 in cubes[i]:
                    for a2, pol2 in cubes[j]:
                        if pol1 != pol2 and ast_equal_fn(a1, a2):
                            found_pair = True
                            break
                    if found_pair:
                        break
                if not found_pair:
                    all_orth = False
                    break
            if not all_orth:
                break
        if all_orth:
            return True

    # Rule 3: disjoint closed integer intervals on a shared self-determined unsigned target.
    targets = []

    def _target_id(tgt):
        for idx, existing in enumerate(targets):
            if ast_equal_fn(tgt, existing):
                return idx
        targets.append(tgt)
        return len(targets) - 1

    intervals = []
    for p in norm_preds:
        iv_map = {}
        for conj, _in_bw_and in _flatten_and(p):
            rc = _extract_rel_constraint(conj, const_map)
            if rc is None:
                continue
            tgt, op, cval = rc
            if not _is_safe_unsigned_target(tgt, width_fn, signed_fn):
                continue
            tid = _target_id(tgt)
            lo, hi = iv_map.get(tid, (None, None))
            if op == "==":
                nlo, nhi = cval, cval
            elif op == "<":
                nlo, nhi = None, cval - 1
            elif op == "<=":
                nlo, nhi = None, cval
            elif op == ">":
                nlo, nhi = cval + 1, None
            else:
                nlo, nhi = cval, None
            if nlo is not None:
                lo = nlo if lo is None else max(lo, nlo)
            if nhi is not None:
                hi = nhi if hi is None else min(hi, nhi)
            iv_map[tid] = (lo, hi)
        intervals.append(iv_map)

    if all(intervals):
        all_disjoint = True
        for i in range(len(intervals)):
            for j in range(i + 1, len(intervals)):
                pair_disj = False
                for tid, (lo_i, hi_i) in intervals[i].items():
                    if lo_i is not None and hi_i is not None and lo_i > hi_i:
                        pair_disj = True
                        break
                    if tid not in intervals[j]:
                        continue
                    lo_j, hi_j = intervals[j][tid]
                    if lo_j is not None and hi_j is not None and lo_j > hi_j:
                        pair_disj = True
                        break
                    if hi_i is not None and lo_j is not None and hi_i < lo_j:
                        pair_disj = True
                        break
                    if hi_j is not None and lo_i is not None and hi_j < lo_i:
                        pair_disj = True
                        break
                if not pair_disj:
                    all_disjoint = False
                    break
            if not all_disjoint:
                break
        if all_disjoint:
            return True

    return False


def barrel_shift_delay(
    op,
    data_w,
    shift_w,
    l_d,
    r_d,
    data_signedness,
    shift_max_const=None,
    mux_delay=1.7,
):
    """Compute barrel-shifter delay including oversized-shift zero/sign fill.

    Returns (total_d, stage_d, mode, pick_right) or None on unknown/invalid width.
    """
    if data_w is None or data_w <= 0:
        return None
    ld = max(0.0, float(l_d))
    rd = max(0.0, float(r_d))
    mux_d = max(0.0, float(mux_delay))
    if data_w == 1:
        if op == ">>>" and data_signedness is Signedness.SIGNED:
            return (ld, 0.0, "wire", False)
        or_d = ((int(shift_w) - 1).bit_length() * 1.0) if (shift_w is not None and shift_w >= 2) else 0.0
        gate_d = 1.0
        total = max(ld, rd + or_d) + gate_d
        pick_r = rd > ld
        base = rd if pick_r else ld
        return (total, total - base, "shift1b-gate", pick_r)

    k = (int(data_w) - 1).bit_length()
    barrel_d = k * mux_d
    needs_fill = (
        shift_w is not None
        and shift_w > k
        and not (shift_max_const is not None and shift_max_const < data_w)
    )
    if not needs_fill:
        pick_r = rd > ld
        total = max(ld, rd) + barrel_d
        return (total, barrel_d, "barrel", pick_r)

    n_hi = int(shift_w) - k
    hi_or_d = ((n_hi - 1).bit_length() * 1.0) if n_hi >= 2 else 0.0
    fill_gate = mux_d if (op == ">>>" and data_signedness is Signedness.SIGNED) else 1.0
    r_eff = rd + max(barrel_d, hi_or_d)
    l_eff = ld + barrel_d
    total = max(l_eff, r_eff) + fill_gate
    pick_r = r_eff > l_eff
    base = rd if pick_r else ld
    return (total, total - base, "barrel-fill", pick_r)


def _extract_masked_operand(node, const_map):
    """Extract (x_node, mask_int) from `(x & M)` or `(M & x)` with safe M >= 0."""
    cur = _unparen(node)
    if not isinstance(cur, synth_ir.AST_NODE_TYPES) or _bin_op_text(cur) != "&":
        return None
    left = _unparen(cur.get("left"))
    right = _unparen(cur.get("right"))
    if not isinstance(left, synth_ir.AST_NODE_TYPES) or not isinstance(right, synth_ir.AST_NODE_TYPES):
        return None
    mv = _eval_safe_const_int(right, const_map, allow_signed=True)
    if mv is not None and mv >= 0 and _eval_const_int(left, const_map) is None:
        return (left, mv)
    mv = _eval_safe_const_int(left, const_map, allow_signed=True)
    if mv is not None and mv >= 0 and _eval_const_int(right, const_map) is None:
        return (right, mv)
    return None


def simplify_masked_eq(op, left, right, const_map=None):
    """Simplify `(x & M) == P` / `!= P` checking `(P & ~M) != 0` first.

    Returns:
      ("const", 0|1, None, 0)
      ("bit", 0.0|0.5, x_node, 1)
      ("eq", None, x_node, care_bits)
      None if not applicable.
    """
    if op not in ("==", "!="):
        return None
    l_m = _extract_masked_operand(left, const_map)
    r_p = _eval_safe_const_int(right, const_map, allow_signed=True)
    if l_m is not None and r_p is not None and r_p >= 0:
        x_node, mask_v, pat_v = l_m[0], l_m[1], r_p
    else:
        r_m = _extract_masked_operand(right, const_map)
        l_p = _eval_safe_const_int(left, const_map, allow_signed=True)
        if r_m is not None and l_p is not None and l_p >= 0:
            x_node, mask_v, pat_v = r_m[0], r_m[1], l_p
        else:
            return None

    # Mandatory prior check: bits set in pattern outside mask make == impossible.
    if (pat_v & ~mask_v) != 0:
        return ("const", 0 if op == "==" else 1, None, 0)
    care = mask_v.bit_count()
    if care == 0:
        return ("const", 1 if op == "==" else 0, None, 0)
    if care == 1:
        is_inv = (pat_v == 0) if op == "==" else (pat_v != 0)
        return ("bit", 0.5 if is_inv else 0.0, x_node, 1)
    return ("eq", None, x_node, care)


def _unwrap_transparent_cast(node, limit=6):
    cur = node
    for _ in range(limit):
        cur = _unwrap_prop_seq_expr(cur)
        if not isinstance(cur, synth_ir.AST_NODE_TYPES):
            return cur
        k = cur.get("kind", "")
        if k in ("ParenthesizedExpression", "CastExpression"):
            inner = cur.get("expression") or cur.get("expr") or cur.get("right")
            if isinstance(inner, synth_ir.AST_NODE_TYPES):
                cur = inner
                continue
        break
    return cur


def _match_direct_hold(node, is_self_q_fn):
    n = _unwrap_transparent_cast(node)
    if not isinstance(n, synth_ir.AST_NODE_TYPES) or n.get("kind") != "ConditionalExpression":
        return None
    pred = n.get("predicate")
    left = n.get("left")
    right = n.get("right")
    if pred is None or not isinstance(left, synth_ir.AST_NODE_TYPES) or not isinstance(right, synth_ir.AST_NODE_TYPES):
        return None
    if is_self_q_fn(right):
        return (pred, left, False)
    if is_self_q_fn(left):
        return (pred, right, True)
    return None


def analyze_root_self_hold(node, is_self_q_fn):
    """Detect direct self-hold (`en ? d : q`) or sync-clear wrapping hold (`clr ? '0 : (en ? d : q)`).

    For sync-clear wrapping hold, effective ICG enable MUST be `EN = clr || en`
    (or `clr || !en` when inner hold is inverted), and data cone is `D = clr ? const : d`.
    """
    n = _unwrap_transparent_cast(node)
    if not isinstance(n, synth_ir.AST_NODE_TYPES) or n.get("kind") != "ConditionalExpression":
        return None
    direct = _match_direct_hold(n, is_self_q_fn)
    if direct is not None:
        pred, data_arm, inv = direct
        return {"kind": "direct", "enable": pred, "data": data_arm, "inverted": inv}

    pred = n.get("predicate")
    left = n.get("left")
    right = n.get("right")
    if pred is None or not isinstance(left, synth_ir.AST_NODE_TYPES) or not isinstance(right, synth_ir.AST_NODE_TYPES):
        return None
    if _is_const_literal_node(left):
        inner = _match_direct_hold(right, is_self_q_fn)
        if inner is not None:
            en_expr, data_arm, inv = inner
            return {
                "kind": "sync_clear_hold",
                "clear": pred,
                "enable": en_expr,
                "data": data_arm,
                "const_val": left,
                "clear_on_true": True,
                "enable_inverted": bool(inv),
            }
    if _is_const_literal_node(right):
        inner = _match_direct_hold(left, is_self_q_fn)
        if inner is not None:
            en_expr, data_arm, inv = inner
            return {
                "kind": "sync_clear_hold",
                "clear": pred,
                "enable": en_expr,
                "data": data_arm,
                "const_val": right,
                "clear_on_true": False,
                "enable_inverted": bool(inv),
            }
    return None


def match_onehot_shift_decoder(node, const_map=None, signed_fn=None, width_fn=None, en_ok_fn=None):
    """Match `en ? (1 << addr) : 0` (or reversed polarity) with strict safety checks.

    Requires exact integer 1 (not '1 or 1'sb1), exact 0, unsigned addr with
    1 <= width <= 8, non-pattern predicate, and en_ok_fn(en) if supplied.
    """
    if signed_fn is None or width_fn is None:
        return None
    n = _unwrap_transparent_cast(node)
    if not isinstance(n, synth_ir.AST_NODE_TYPES) or n.get("kind") != "ConditionalExpression":
        return None
    pred = _unwrap_pred_node(n.get("predicate"))
    if pred is None:
        return None
    if en_ok_fn is not None and not en_ok_fn(pred):
        return None
    left = _unparen(n.get("left"))
    right = _unparen(n.get("right"))
    if not isinstance(left, synth_ir.AST_NODE_TYPES) or not isinstance(right, synth_ir.AST_NODE_TYPES):
        return None

    l_is_zero = (
        (left.get("kind") == "UnbasedUnsizedLiteralExpression"
         and isinstance(left.get("literal"), dict)
         and (left["literal"].get("text") or "").strip() == "'0")
        or _eval_safe_const_int(left, const_map, allow_signed=False) == 0
    )
    r_is_zero = (
        (right.get("kind") == "UnbasedUnsizedLiteralExpression"
         and isinstance(right.get("literal"), dict)
         and (right["literal"].get("text") or "").strip() == "'0")
        or _eval_safe_const_int(right, const_map, allow_signed=False) == 0
    )
    if l_is_zero == r_is_zero:
        return None
    en_inverted = bool(l_is_zero)
    shift_node = right if en_inverted else left
    if _bin_op_text(shift_node) not in ("<<", "<<<"):
        return None
    s_base = shift_node.get("left")
    s_addr = _unparen(shift_node.get("right"))
    if not isinstance(s_base, synth_ir.AST_NODE_TYPES) or not isinstance(s_addr, synth_ir.AST_NODE_TYPES):
        return None
    if _eval_safe_const_int(s_base, const_map, allow_signed=False) != 1:
        return None
    if signed_fn(s_addr) is not Signedness.UNSIGNED:
        return None
    w_addr = width_fn(s_addr)
    if not isinstance(w_addr, int) or isinstance(w_addr, bool) or w_addr < 1 or w_addr > 8:
        return None
    return {
        "en": pred,
        "addr": s_addr,
        "addr_width": w_addr,
        "en_inverted": en_inverted,
    }


def analyze_onehot_decode_or_bit(
    terms, resolve_bit_select_fn, const_map=None, signed_fn=None, width_fn=None, en_ok_fn=None
):
    """Match OR of P >= 2 independent one-hot shift-decoder bit-selects.

    Preserves mandatory en_p gating: OR_p (en_p && (unsigned_addr_p == bit_idx)).
    """
    if not terms or len(terms) < 2 or resolve_bit_select_fn is None:
        return None
    matched = []
    for term in terms:
        resolved = resolve_bit_select_fn(term)
        if resolved is None:
            return None
        drv, bit_idx, dec_w = resolved
        if (
            drv is None
            or not isinstance(bit_idx, int)
            or isinstance(bit_idx, bool)
            or not isinstance(dec_w, int)
            or isinstance(dec_w, bool)
            or bit_idx < 0
            or bit_idx >= dec_w
        ):
            return None
        dec = match_onehot_shift_decoder(
            drv,
            const_map=const_map,
            signed_fn=signed_fn,
            width_fn=width_fn,
            en_ok_fn=en_ok_fn,
        )
        if dec is None:
            return None
        if bit_idx >= (1 << dec["addr_width"]):
            return None
        entry = dict(dec)
        entry["bit_idx"] = bit_idx
        matched.append(entry)
    return matched


def match_factored_add_mux(node, ast_equal_fn):
    """Match `sel ? (base + A) : (base + B)` (commutative +) or matching `-`."""
    n = _unwrap_transparent_cast(node)
    if not isinstance(n, synth_ir.AST_NODE_TYPES) or n.get("kind") != "ConditionalExpression":
        return None
    pred = _unwrap_pred_node(n.get("predicate"))
    if pred is None:
        return None
    left = _unparen(n.get("left"))
    right = _unparen(n.get("right"))
    if not isinstance(left, synth_ir.AST_NODE_TYPES) or not isinstance(right, synth_ir.AST_NODE_TYPES):
        return None
    lop = _bin_op_text(left)
    rop = _bin_op_text(right)
    if lop not in ("+", "-") or lop != rop:
        return None
    ll, lr = left.get("left"), left.get("right")
    rl, rr = right.get("left"), right.get("right")
    if not all(isinstance(x, synth_ir.AST_NODE_TYPES) for x in (ll, lr, rl, rr)):
        return None
    if lop == "+":
        for base_l, other_l in ((ll, lr), (lr, ll)):
            for base_r, other_r in ((rl, rr), (rr, rl)):
                if ast_equal_fn(base_l, base_r):
                    return ("+", pred, base_l, other_l, other_r)
        return None
    # Subtraction is non-commutative: only base - A vs base - B, or A - base vs B - base.
    if ast_equal_fn(ll, rl):
        return ("-", pred, ll, lr, rr)
    if ast_equal_fn(lr, rr):
        return ("-", pred, lr, ll, rl)
    return None


def match_unsigned_abs_diff(node, ast_equal_fn, signed_fn=None):
    """Match unsigned `|x - y|` written as `(x >= y) ? (x - y) : (y - x)` (any polarity)."""
    if signed_fn is None:
        return None
    n = _unwrap_transparent_cast(node)
    if not isinstance(n, synth_ir.AST_NODE_TYPES) or n.get("kind") != "ConditionalExpression":
        return None
    pred = _unwrap_pred_node(n.get("predicate"))
    left = _unparen(n.get("left"))
    right = _unparen(n.get("right"))
    if pred is None or not isinstance(left, synth_ir.AST_NODE_TYPES) or not isinstance(right, synth_ir.AST_NODE_TYPES):
        return None
    if _bin_op_text(left) != "-" or _bin_op_text(right) != "-":
        return None
    ll, lr = left.get("left"), left.get("right")
    rl, rr = right.get("left"), right.get("right")
    if not all(isinstance(x, synth_ir.AST_NODE_TYPES) for x in (ll, lr, rl, rr)):
        return None
    if not (ast_equal_fn(ll, rr) and ast_equal_fn(lr, rl)):
        return None
    x_node, y_node = _unparen(ll), _unparen(lr)
    pop = _bin_op_text(pred)
    if pop not in ("<", "<=", ">", ">="):
        return None
    pl, pr = pred.get("left"), pred.get("right")
    if not isinstance(pl, synth_ir.AST_NODE_TYPES) or not isinstance(pr, synth_ir.AST_NODE_TYPES):
        return None
    if ast_equal_fn(pl, x_node) and ast_equal_fn(pr, y_node):
        if pop not in (">=", ">"):
            return None
    elif ast_equal_fn(pl, y_node) and ast_equal_fn(pr, x_node):
        if pop not in ("<=", "<"):
            return None
    else:
        return None
    if signed_fn(x_node) is not Signedness.UNSIGNED or signed_fn(y_node) is not Signedness.UNSIGNED:
        return None
    return (x_node, y_node)


__all__ = [
    "_contains_unsized_fill_one",
    "dadda_levels",
    "dadda_csa_cpa_delay",
    "naf_nonzero_count",
    "priority_mux_envelope",
    "prove_mutually_exclusive_predicates",
    "barrel_shift_delay",
    "simplify_masked_eq",
    "analyze_root_self_hold",
    "match_onehot_shift_decoder",
    "analyze_onehot_decode_or_bit",
    "match_factored_add_mux",
    "match_unsigned_abs_diff",
]
