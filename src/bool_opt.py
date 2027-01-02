"""Layer 2 (rank 0): Pure, stateless Boolean simplification models.

Implements the first-principles models from docs/BLUEPRINT.md sec 3.4:
- Symbolic GF(2) / XOR flattening with hard node budget and arrival-aware
  Huffman balanced XOR tree pricing (calibrated xor_delay=1.6 FO4)
- Bounded exact Quine-McCluskey (QM) 2-level SOP minimization (<= 6 vars)
  for unsigned 2-state constant-equality disjunctions
- Exact single-step dual-pair Boolean absorption (never mixing &/| with &&/||)
"""

import heapq
import math
from types import MappingProxyType

import synth_ir
from const_eval import (
    _unwrap_prop_seq_expr,
    eval_safe_unsigned_leaf_int,
    is_safe_zero_leaf,
)
from type_algebra import Signedness
from utils import _canonical_ast, get_text_safe

_AST_NODE_TYPES = synth_ir.AST_NODE_TYPES

_DUAL_OP = MappingProxyType({
    "&": "|",
    "|": "&",
    "&&": "||",
    "||": "&&",
})


def _unparen(node, limit=8):
    """Unwrap ParenthesizedExpression and property/sequence wrappers."""
    cur = node
    for _ in range(limit):
        cur = _unwrap_prop_seq_expr(cur)
        if type(cur) is not dict and not isinstance(cur, dict):
            return cur
        if cur.get("kind") == "ParenthesizedExpression":
            inner = cur.get("expression") or cur.get("expr")
            if type(inner) is dict or isinstance(inner, _AST_NODE_TYPES):
                cur = inner
                continue
        break
    return cur


def _bin_op_text(node):
    """Return normalized binary operator text for a pyslang expression node."""
    if type(node) is not dict and not isinstance(node, dict):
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


def _is_clean_zero(node, const_map=None):
    """True iff node is literal '0 or a safe unsigned leaf const equal to 0."""
    return is_safe_zero_leaf(node, const_map)


def _eval_safe_unsigned_const(node, const_map=None):
    """Evaluate non-negative unsigned leaf const int (delegates to const_eval)."""
    return eval_safe_unsigned_leaf_int(node, const_map)


def _canonical_leaf_key(node, _canon_memo=None):
    """Deterministic structural key for a leaf AST expression."""
    try:
        return _canonical_ast(_unparen(node), _memo=_canon_memo)
    except Exception:
        return None


def flatten_gf2_xor(node, const_map=None, max_nodes=256, _canon_memo=None, nocancel_pred=None):
    """Flatten a pure XOR tree and cancel even-multiplicity identical leaves.

    Does NOT expand ~x into x ^ 1 (avoids width-extension traps); (~x) ^ (~x)
    still cancels structurally. Returns None on budget overflow or < 2 raw inputs.
    """
    if node is None or not isinstance(max_nodes, int) or max_nodes < 1:
        return None
    raw_leaves = []
    nodes_seen = [0]
    aborted = [False]

    def _walk(cur):
        if aborted[0]:
            return
        nodes_seen[0] += 1
        if nodes_seen[0] > max_nodes:
            aborted[0] = True
            return
        n = _unparen(cur)
        if (type(n) is dict or isinstance(n, dict)) and _bin_op_text(n) == "^":
            left = n.get("left")
            right = n.get("right")
            if ((type(left) is dict or isinstance(left, _AST_NODE_TYPES))
                    and (type(right) is dict or isinstance(right, _AST_NODE_TYPES))):
                _walk(left)
                _walk(right)
                return
        raw_leaves.append(n)

    _walk(node)
    if aborted[0] or len(raw_leaves) < 2:
        return None
    return _cancel_gf2_leaves(raw_leaves, const_map=const_map, _canon_memo=_canon_memo, nocancel_pred=nocancel_pred)


def flatten_gf2_xor_terms(terms, const_map=None, max_nodes=256, _canon_memo=None, nocancel_pred=None):
    """Flatten a list of XOR terms (e.g. Tree Xor) and cancel even multiplicities."""
    if not terms or not isinstance(max_nodes, int) or max_nodes < 1:
        return None
    raw_leaves = []
    nodes_seen = [0]
    aborted = [False]

    def _walk(cur):
        if aborted[0]:
            return
        nodes_seen[0] += 1
        if nodes_seen[0] > max_nodes:
            aborted[0] = True
            return
        n = _unparen(cur)
        if (type(n) is dict or isinstance(n, dict)) and _bin_op_text(n) == "^":
            left = n.get("left")
            right = n.get("right")
            if ((type(left) is dict or isinstance(left, _AST_NODE_TYPES))
                    and (type(right) is dict or isinstance(right, _AST_NODE_TYPES))):
                _walk(left)
                _walk(right)
                return
        raw_leaves.append(n)

    for term in terms:
        _walk(term)
        if aborted[0]:
            return None
    if len(raw_leaves) < 2:
        return None
    return _cancel_gf2_leaves(raw_leaves, const_map=const_map, _canon_memo=_canon_memo, nocancel_pred=nocancel_pred)


def _shallow_leaf_sig(leaf):
    """Cheap shallow signature guaranteed equal for any two structurally identical leaves."""
    n = _unparen(leaf)
    if not isinstance(n, synth_ir.AST_NODE_TYPES):
        return ("__other__", str(n))
    k = n.get("kind", "")
    if k == "IdentifierName":
        ident = n.get("identifier")
        return (k, ident.get("text", "") if isinstance(ident, dict) else "")
    if k == "IdentifierSelectName":
        ident = n.get("identifier")
        nm = ident.get("text", "") if isinstance(ident, dict) else ""
        sels = n.get("selectors")
        if isinstance(sels, list):
            if len(sels) == 1 and isinstance(sels[0], synth_ir.AST_NODE_TYPES):
                sel = sels[0].get("selector")
                ex = _unparen(sel.get("expr") if isinstance(sel, synth_ir.AST_NODE_TYPES) else sels[0].get("expr"))
                if isinstance(ex, dict) and ex.get("kind") == "IntegerLiteralExpression":
                    lit = ex.get("literal")
                    if isinstance(lit, dict):
                        return (k, nm, 1, lit.get("text", ""))
            return (k, nm, len(sels))
        return (k, nm)
    if k in ("IntegerLiteralExpression", "UnbasedUnsizedLiteralExpression", "RealLiteralExpression"):
        lit = n.get("literal")
        return (k, lit.get("text", "") if isinstance(lit, dict) else "")
    if k == "IntegerVectorExpression":
        sz = n.get("size")
        val = n.get("value")
        return (
            k,
            sz.get("text", "") if isinstance(sz, dict) else "",
            val.get("text", "") if isinstance(val, dict) else "",
        )
    return (k,)


def _cancel_gf2_leaves(raw_leaves, const_map=None, _canon_memo=None, nocancel_pred=None):
    """Apply mod-2 leaf cancellation and const-0 elimination in appearance order."""
    if _canon_memo is None:
        _canon_memo = {}
    items = []
    buckets = {}
    cancelled = []
    dropped_zero = False
    had_raw = False
    for idx, leaf in enumerate(raw_leaves):
        if nocancel_pred is not None and nocancel_pred(leaf):
            had_raw = True
            items.append(("raw", leaf, None))
            continue
        if _is_clean_zero(leaf, const_map):
            cancelled.append(leaf)
            dropped_zero = True
            continue
        sig = _shallow_leaf_sig(leaf)
        buckets.setdefault(sig, []).append(idx)
        items.append(("cand", leaf, sig))

    entries = {}
    order = []
    for idx, (ikind, leaf, sig) in enumerate(items):
        if ikind == "raw":
            order.append(("raw", leaf))
            continue
        if ikind != "cand":
            continue
        if len(buckets[sig]) == 1:
            key = ("__solo__", idx)
            entries[key] = [leaf, 1]
            order.append(("key", key))
            continue
        key = _canonical_leaf_key(leaf, _canon_memo=_canon_memo)
        if key is None:
            return None
        if key not in entries:
            entries[key] = [leaf, 1]
            order.append(("key", key))
        else:
            entries[key][1] += 1

    surviving = []
    had_cancel = dropped_zero
    for kind, item in order:
        if kind == "raw":
            surviving.append(item)
            continue
        leaf, cnt = entries[item]
        if cnt >= 2:
            had_cancel = True
            cancelled.append(leaf)
        if cnt % 2 == 1:
            surviving.append(leaf)
    return {
        "surviving": surviving,
        "cancelled": cancelled,
        "had_cancellation": had_cancel,
        "had_raw": had_raw,
    }


def huffman_xor_tree_delay(arrivals, xor_delay=1.6):
    """Arrival-time-aware min-heap balanced tree delay (monotone non-decreasing)."""
    if not arrivals:
        return 0.0
    if len(arrivals) == 1:
        return max(0.0, float(arrivals[0]))
    step = max(0.0, float(xor_delay))
    heap = [max(0.0, float(a)) for a in arrivals]
    heapq.heapify(heap)
    while len(heap) > 1:
        a = heapq.heappop(heap)
        b = heapq.heappop(heap)
        heapq.heappush(heap, max(a, b) + step)
    return heap[0]


def quine_mccluskey_min_sop(num_vars, minterms, dont_cares=(), max_states=256):
    """Exact Quine-McCluskey 2-level SOP minimizer for 1 <= num_vars <= 6.

    Returns sorted list of (bits, care_mask) tuples, [] for constant-0,
    [(0, 0)] for constant-1, or None on invalid bounds or state overflow.
    """
    if not isinstance(num_vars, int) or isinstance(num_vars, bool):
        return None
    if num_vars < 1 or num_vars > 6:
        return None
    full_mask = (1 << num_vars) - 1
    ms = set()
    for m in minterms:
        if not isinstance(m, int) or isinstance(m, bool) or m < 0 or m > full_mask:
            return None
        ms.add(m)
    dcs = set()
    for d in dont_cares:
        if not isinstance(d, int) or isinstance(d, bool) or d < 0 or d > full_mask:
            return None
        if d not in ms:
            dcs.add(d)
    if not ms:
        return []
    all_on = ms | dcs
    if len(all_on) == (1 << num_vars):
        return [(0, 0)]

    # Iterative prime-implicant generation: (bits, dc_mask) with bits & dc_mask == 0.
    current = {(m, 0) for m in all_on}
    primes = set()
    while current:
        used = set()
        nxt = set()
        by_dc = {}
        for bits, dcm in current:
            by_dc.setdefault(dcm, []).append(bits)
        for dcm, blist in by_dc.items():
            blist.sort()
            bset = set(blist)
            for bits in blist:
                for k in range(num_vars):
                    bit = 1 << k
                    if (dcm & bit) == 0 and (bits & bit) == 0:
                        mate = bits | bit
                        if mate in bset:
                            used.add((bits, dcm))
                            used.add((mate, dcm))
                            nxt.add((bits, dcm | bit))
        for item in current:
            if item not in used:
                primes.add(item)
        current = nxt

    pi_list = sorted(primes, key=lambda t: (t[1].bit_count(), t[1], t[0]))
    ms_list = sorted(ms)
    pi_covers = []
    for idx, (bits, dcm) in enumerate(pi_list):
        care = full_mask & ~dcm
        cov = frozenset(m for m in ms_list if (m & care) == bits)
        pi_covers.append((idx, care.bit_count(), cov))

    # Extract essential prime implicants.
    selected = []
    covered = set()
    uncovered = set(ms_list)
    while True:
        changed = False
        for m in sorted(uncovered):
            owners = [idx for idx, _cc, cov in pi_covers if m in cov and idx not in selected]
            if not owners:
                return None
            if len(owners) == 1:
                pick = owners[0]
                selected.append(pick)
                covered |= pi_covers[pick][2]
                uncovered -= pi_covers[pick][2]
                changed = True
                break
        if not changed:
            break

    if not uncovered:
        res = [(pi_list[i][0], full_mask & ~pi_list[i][1]) for i in selected]
        res.sort(key=lambda t: (t[1], t[0]))
        return res

    # Bounded exact branch-and-bound minimum cover on remaining minterms.
    rem_pis = [
        (idx, cc, cov & uncovered)
        for idx, cc, cov in pi_covers
        if idx not in selected and (cov & uncovered)
    ]
    rem_pis.sort(key=lambda t: (-len(t[2]), t[1], t[0]))
    best = [None]
    best_cost = [None]
    states = [0]
    aborted = [False]

    def _cost(idxs):
        return (len(idxs), sum(pi_covers[i][1] for i in idxs))

    def _search(unc, chosen):
        if aborted[0]:
            return
        states[0] += 1
        if states[0] > max_states:
            aborted[0] = True
            return
        if best_cost[0] is not None and len(chosen) >= best_cost[0][0]:
            return
        if not unc:
            c = _cost(chosen)
            if best_cost[0] is None or c < best_cost[0]:
                best_cost[0] = c
                best[0] = list(chosen)
            return
        # Branch on the minterm covered by the fewest remaining prime implicants.
        best_m = None
        best_cands = None
        for m in sorted(unc):
            cands = [item for item in rem_pis if m in item[2] and item[0] not in chosen]
            if not cands:
                return
            if best_cands is None or len(cands) < len(best_cands):
                best_m = m
                best_cands = cands
        for idx, _cc, cov in best_cands:
            chosen.append(idx)
            _search(unc - cov, chosen)
            chosen.pop()
            if aborted[0]:
                return

    _search(frozenset(uncovered), list(selected))
    if aborted[0] or best[0] is None:
        return None
    res = [(pi_list[i][0], full_mask & ~pi_list[i][1]) for i in best[0]]
    res.sort(key=lambda t: (t[1], t[0]))
    return res


def simplify_const_eq_disjunction(
    terms, ast_equal_fn, const_map=None, signed_fn=None, width_fn=None, max_width=6
):
    """Minimize `(x == c1) || (x == c2) || ...` via bounded exact QM SOP.

    Returns:
      - ("const", 0|1, None, 0, 0, 0, w)
      - ("sop", target_node, pis, n_imp, max_lit, has_inv, w)
      - None (fail-closed)
    """
    if not terms or len(terms) < 2 or signed_fn is None or width_fn is None:
        return None
    target = None
    minterms = set()
    for t in terms:
        n = _unparen(t)
        if not isinstance(n, synth_ir.AST_NODE_TYPES) or _bin_op_text(n) != "==":
            return None
        left = n.get("left")
        right = n.get("right")
        if not isinstance(left, synth_ir.AST_NODE_TYPES) or not isinstance(right, synth_ir.AST_NODE_TYPES):
            return None
        rc = _eval_safe_unsigned_const(right, const_map)
        lc = _eval_safe_unsigned_const(left, const_map)
        if rc is not None and lc is None:
            cand_x, cand_c = _unparen(left), rc
        elif lc is not None and rc is None:
            cand_x, cand_c = _unparen(right), lc
        else:
            return None
        if target is None:
            target = cand_x
        elif not ast_equal_fn(target, cand_x):
            return None
        minterms.add(cand_c)

    if (
        target is None
        or target.get("kind") not in (
            "IdentifierName",
            "ScopedName",
            "MemberAccessExpression",
            "IdentifierSelectName",
            "ElementSelectExpression",
        )
        or signed_fn(target) is not Signedness.UNSIGNED
    ):
        return None
    w = width_fn(target)
    if not isinstance(w, int) or isinstance(w, bool) or w < 1 or w > max_width:
        return None
    max_val = (1 << w) - 1
    if any(c < 0 or c > max_val for c in minterms):
        return None

    pis = quine_mccluskey_min_sop(w, minterms)
    if pis is None:
        return None
    if not pis:
        return ("const", 0, None, 0, 0, 0, w)
    if pis == [(0, 0)]:
        return ("const", 1, None, 0, 0, 0, w)
    n_imp = len(pis)
    max_lit = max(cm.bit_count() for _, cm in pis)
    has_inv = any((bits & cm) != cm for bits, cm in pis)
    return ("sop", target, pis, n_imp, max_lit, int(has_inv), w)


def qm_sop_delay(n_imp, max_lit, has_inv, gate_delay=1.0, inv_delay=0.5):
    """Monotone 2-level SOP delay: optional inv + AND-tree + OR-tree."""
    if n_imp <= 0:
        return 0.0
    if n_imp == 1 and max_lit <= 0:
        return 0.0
    inv_d = max(0.0, float(inv_delay)) if has_inv else 0.0
    if n_imp == 1 and max_lit == 1:
        return inv_d
    g_d = max(0.0, float(gate_delay))
    and_d = math.ceil(math.log2(max_lit)) * g_d if max_lit >= 2 else 0.0
    or_d = math.ceil(math.log2(n_imp)) * g_d if n_imp >= 2 else 0.0
    return inv_d + and_d + or_d


def _flatten_exact_op(node, target_op, limit=64):
    """Flatten nested binary nodes with exact operator `target_op`."""
    out = []
    stack = [node]
    steps = 0
    while stack:
        steps += 1
        if steps > limit:
            return None
        cur = _unparen(stack.pop())
        if isinstance(cur, synth_ir.AST_NODE_TYPES) and _bin_op_text(cur) == target_op and isinstance(cur.get("left"), synth_ir.AST_NODE_TYPES) and isinstance(cur.get("right"), synth_ir.AST_NODE_TYPES):
            stack.append(cur.get("right"))
            stack.append(cur.get("left"))
        else:
            out.append(cur)
    return out


def find_absorbed_indices(op, operands, ast_equal_fn):
    """Return set of operand indices absorbed by exact dual-pair Boolean absorption.

    Only exact dual pairs are permitted: (&, |) and (&&, ||).
    """
    dual = _DUAL_OP.get(op)
    if dual is None or not operands or len(operands) < 2:
        return set()
    _leaf_kinds = (
        "IdentifierName", "IdentifierSelectName",
        "IntegerLiteralExpression", "IntegerVectorExpression",
        "UnbasedUnsizedLiteralExpression",
    )
    if all(isinstance(o, synth_ir.AST_NODE_TYPES) and o.get("kind") in _leaf_kinds for o in operands):
        return set()
    dual_parts = []
    for o in operands:
        n = _unparen(o)
        if isinstance(n, synth_ir.AST_NODE_TYPES) and _bin_op_text(n) == dual and isinstance(n.get("left"), synth_ir.AST_NODE_TYPES) and isinstance(n.get("right"), synth_ir.AST_NODE_TYPES):
            flat = _flatten_exact_op(n, dual)
            dual_parts.append(flat if flat and len(flat) >= 2 else None)
        else:
            dual_parts.append(None)

    absorbed = set()
    for j, parts in enumerate(dual_parts):
        if parts is None:
            continue
        for i, cand in enumerate(operands):
            if i == j or i in absorbed:
                continue
            # Guard symmetric dual-dual drop: only lower index wins.
            if dual_parts[i] is not None and i > j:
                continue
            if any(ast_equal_fn(cand, p) for p in parts):
                absorbed.add(j)
                break
    return absorbed


__all__ = [
    "flatten_gf2_xor",
    "flatten_gf2_xor_terms",
    "huffman_xor_tree_delay",
    "quine_mccluskey_min_sop",
    "simplify_const_eq_disjunction",
    "qm_sop_delay",
    "find_absorbed_indices",
]
