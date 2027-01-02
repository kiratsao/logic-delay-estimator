"""Layer 1: IEEE 1800-2017 signedness and conservative 2-state interval algebra.

Pure stateless evaluators built on const_eval (Layer 1, rank 0) and utils
(Layer 0). Unknown types/bounds always fail closed rather than guessing.
"""

from dataclasses import dataclass
from enum import Enum

import synth_ir
from const_eval import (
    _eval_const_int,
    _extract_invocation_args,
    _extract_sys_name,
    _unwrap_prop_seq_expr,
    contains_unsized_fill_one,
)
from utils import get_text_safe

MAX_INTERVAL_WIDTH = 128


class Signedness(Enum):
    SIGNED = "signed"
    UNSIGNED = "unsigned"
    UNKNOWN = "unknown"


@dataclass(frozen=True, slots=True)
class Interval:
    lo: int
    hi: int
    signedness: Signedness


_ALWAYS_UNSIGNED_BINOPS = frozenset(("==", "!=", "===", "!==", "==?", "!=?", "<", "<=", ">", ">=", "&&", "||"))
_ARITH_BIT_BINOPS = frozenset(("+", "-", "*", "/", "%", "&", "|", "^", "~^", "^~"))
_SHIFT_BINOPS = frozenset(("<<", ">>", "<<<", ">>>"))
_REDUCTION_UNOPS = frozenset(("!", "|", "&", "^", "~|", "~&", "~^", "^~"))


def _literal_signedness(node):
    """Determine signedness of an integer literal node per IEEE 1800-2017."""
    k = node.get("kind", "")
    if k == "IntegerVectorExpression":
        base_node = node.get("base", {})
        base_text = (base_node.get("text", "") if isinstance(base_node, dict) else "").strip().lower()
        return Signedness.SIGNED if "s" in base_text else Signedness.UNSIGNED
    if k == "IntegerLiteralExpression":
        lit = node.get("literal", {})
        text = (lit.get("text", "") if isinstance(lit, dict) else str(lit)).strip()
        if "'" in text:
            _, val = text.split("'", 1)
            return Signedness.SIGNED if val[:1].lower() == "s" else Signedness.UNSIGNED
        return Signedness.SIGNED
    if k == "UnbasedUnsizedLiteralExpression":
        return Signedness.UNSIGNED
    return Signedness.UNKNOWN


def _cast_name_text(cast_node):
    """Extract the leading cast type/size name from a CastExpression node."""
    left = cast_node.get("left") or cast_node.get("type") or {}
    if not isinstance(left, synth_ir.AST_NODE_TYPES):
        return ""
    k = left.get("kind", "")
    if k == "IdentifierName":
        ident = left.get("identifier", {})
        return (ident.get("text", "") if isinstance(ident, dict) else "").strip()
    if k == "ScopedName":
        r = left.get("right", {})
        l_txt = _cast_name_text({"left": left.get("left")})
        r_txt = _cast_name_text({"left": r})
        return f"{l_txt}::{r_txt}" if l_txt and r_txt else (r_txt or l_txt)
    if k == "IntegerLiteralExpression":
        return "__numeric_size_cast__"
    return ""


def _combine_operand_signedness(*items):
    """IEEE 1800 sec 11.8.1: signed iff all operands signed; fail-closed on UNKNOWN."""
    if not items:
        return Signedness.UNKNOWN
    if any(s is Signedness.UNKNOWN for s in items):
        return Signedness.UNKNOWN
    if all(s is Signedness.SIGNED for s in items):
        return Signedness.SIGNED
    return Signedness.UNSIGNED


def _is_range_selector(sel):
    """True if an ElementSelect/RangeSelect AST node denotes a bit-range or slice."""
    if not isinstance(sel, synth_ir.AST_NODE_TYPES):
        return False
    inner = sel.get("selector") if sel.get("kind") == "ElementSelect" else sel
    if not isinstance(inner, synth_ir.AST_NODE_TYPES):
        return False
    sk = inner.get("kind", "")
    return "RangeSelect" in sk or "Slice" in sk


_SIGN_IN_PROGRESS = object()


def infer_signedness(node, type_lookup=None, signed_lookup=None, _memo=None):
    """Infer expression signedness under IEEE 1800-2017 sec 11.8.1.

    Parameters
    ----------
    type_lookup:
        Optional callable(name: str) -> tuple[str, Signedness | None] | None.
        Must return ("size", None) for numeric size casts (preserves inner
        signedness per sec 6.24.1), ("type", Signedness) for type casts, or None.
    signed_lookup:
        Optional callable(node_or_name) -> Signedness for signal/symbol lookups.
    """
    if _memo is None:
        _memo = {}
    orig_node = node
    orig_id = id(orig_node) if isinstance(orig_node, synth_ir.AST_NODE_TYPES) else None
    if orig_id is not None:
        cached = _memo.get(orig_id)
        if cached is not None and cached[0] is orig_node:
            return Signedness.UNKNOWN if cached[1] is _SIGN_IN_PROGRESS else cached[1]
    n = orig_node
    for _ in range(8):
        n = _unwrap_prop_seq_expr(n)
        if isinstance(n, synth_ir.AST_NODE_TYPES) and n.get("kind") == "ParenthesizedExpression":
            inner = n.get("expression") or n.get("expr")
            if isinstance(inner, synth_ir.AST_NODE_TYPES):
                n = inner
                continue
        break
    if not isinstance(n, synth_ir.AST_NODE_TYPES):
        if orig_id is not None:
            _memo[orig_id] = (orig_node, Signedness.UNKNOWN)
        return Signedness.UNKNOWN
    nid = id(n)
    cached = _memo.get(nid)
    if cached is not None and cached[0] is n:
        res = Signedness.UNKNOWN if cached[1] is _SIGN_IN_PROGRESS else cached[1]
        if orig_id is not None and orig_id != nid:
            _memo[orig_id] = (orig_node, res)
        return res
    _memo[nid] = (n, _SIGN_IN_PROGRESS)
    if orig_id is not None and orig_id != nid:
        _memo[orig_id] = (orig_node, _SIGN_IN_PROGRESS)

    def _finish(val):
        _memo[nid] = (n, val)
        if orig_id is not None and orig_id != nid:
            _memo[orig_id] = (orig_node, val)
        return val

    k = n.get("kind", "")

    if k in ("IntegerVectorExpression", "IntegerLiteralExpression", "UnbasedUnsizedLiteralExpression"):
        return _finish(_literal_signedness(n))

    if k in ("ConcatenationExpression", "MultipleConcatenation", "MultipleConcatenationExpression"):
        return _finish(Signedness.UNSIGNED)

    if k == "SignedCastExpression":
        signing = n.get("signing", {})
        txt = (signing.get("text", "") if isinstance(signing, dict) else str(signing)).strip().lower()
        if txt == "signed":
            return _finish(Signedness.SIGNED)
        if txt == "unsigned":
            return _finish(Signedness.UNSIGNED)
        return _finish(Signedness.UNKNOWN)

    if k == "CastExpression":
        inner = n.get("expression") or n.get("expr") or n.get("right") or {}
        cname = _cast_name_text(n)
        if cname == "__numeric_size_cast__":
            return _finish(infer_signedness(inner, type_lookup=type_lookup, signed_lookup=signed_lookup, _memo=_memo))
        if cname and type_lookup is not None:
            info = type_lookup(cname)
            if isinstance(info, tuple) and len(info) == 2:
                ckind, csig = info
                if ckind == "size":
                    return _finish(infer_signedness(inner, type_lookup=type_lookup, signed_lookup=signed_lookup, _memo=_memo))
                if ckind == "type" and isinstance(csig, Signedness):
                    return _finish(csig)
        return _finish(Signedness.UNKNOWN)

    if k in ("IdentifierSelectName", "ElementSelectExpression"):
        # Per IEEE 1800 sec 11.8.1, any range/part-select yields unsigned regardless
        # of the base vector's signedness.
        sels = n.get("selectors") or []
        if any(_is_range_selector(s) for s in sels):
            return _finish(Signedness.UNSIGNED)
        # Single-element select: query signed_lookup for unpacked element signedness;
        # fail closed to UNKNOWN when unknown rather than guessing.
        if signed_lookup is not None:
            res = signed_lookup(n)
            if isinstance(res, Signedness):
                return _finish(res)
        return _finish(Signedness.UNKNOWN)

    if k == "ArtificialExprSelect":
        sels = n.get("selectors") or ()
        if any(_is_range_selector(s) for s in sels):
            return _finish(Signedness.UNSIGNED)
        return _finish(Signedness.UNKNOWN)

    if k == "ArtificialSsaSlot":
        if signed_lookup is not None:
            res = signed_lookup(n)
            if isinstance(res, Signedness) and res is not Signedness.UNKNOWN:
                return _finish(res)
        ds = n.get("__decl_signed")
        if ds is True:
            return _finish(Signedness.SIGNED)
        if ds is False:
            return _finish(Signedness.UNSIGNED)
        return _finish(Signedness.UNKNOWN)

    if k in ("ArtificialExprMember", "ArtificialSeqGraph"):
        return _finish(Signedness.UNKNOWN)

    if k == "ArtificialCoverMax":
        arms = n.get("arms") or ()
        if not arms:
            return _finish(Signedness.UNKNOWN)
        return _finish(_combine_operand_signedness(*(
            infer_signedness(a, type_lookup=type_lookup, signed_lookup=signed_lookup, _memo=_memo)
            for a in arms
        )))

    if k in ("IdentifierName", "ScopedName", "MemberAccessExpression"):
        if signed_lookup is not None:
            res = signed_lookup(n)
            if isinstance(res, Signedness):
                return _finish(res)
        return _finish(Signedness.UNKNOWN)

    if k == "InvocationExpression":
        fn = _extract_sys_name(n.get("left"))
        if fn in ("$clog2", "$bits", "$countones", "$onehot", "$onehot0"):
            return _finish(Signedness.UNSIGNED)
        if fn == "$signed":
            return _finish(Signedness.SIGNED)
        if fn == "$unsigned":
            return _finish(Signedness.UNSIGNED)
        return _finish(Signedness.UNKNOWN)

    if k == "ConditionalExpression":
        ls = infer_signedness(n.get("left"), type_lookup=type_lookup, signed_lookup=signed_lookup, _memo=_memo)
        rs = infer_signedness(n.get("right"), type_lookup=type_lookup, signed_lookup=signed_lookup, _memo=_memo)
        return _finish(_combine_operand_signedness(ls, rs))

    operand = n.get("operand")
    if isinstance(operand, synth_ir.AST_NODE_TYPES) and n.get("left") is None and n.get("right") is None:
        op_tok = n.get("operatorToken", {})
        op = get_text_safe(op_tok) if isinstance(op_tok, dict) else ""
        if op in _REDUCTION_UNOPS:
            return _finish(Signedness.UNSIGNED)
        if op in ("+", "-", "~"):
            return _finish(infer_signedness(operand, type_lookup=type_lookup, signed_lookup=signed_lookup, _memo=_memo))
        return _finish(Signedness.UNKNOWN)

    left = n.get("left")
    right = n.get("right")
    if isinstance(left, synth_ir.AST_NODE_TYPES) and isinstance(right, synth_ir.AST_NODE_TYPES):
        op_tok = n.get("operatorToken", {})
        op = get_text_safe(op_tok) if isinstance(op_tok, dict) else ""
        if k == "PowerExpression" or op == "**":
            return _finish(infer_signedness(left, type_lookup=type_lookup, signed_lookup=signed_lookup, _memo=_memo))
        if op in _ALWAYS_UNSIGNED_BINOPS:
            return _finish(Signedness.UNSIGNED)
        if op in _SHIFT_BINOPS:
            return _finish(infer_signedness(left, type_lookup=type_lookup, signed_lookup=signed_lookup, _memo=_memo))
        if op in _ARITH_BIT_BINOPS:
            ls = infer_signedness(left, type_lookup=type_lookup, signed_lookup=signed_lookup, _memo=_memo)
            rs = infer_signedness(right, type_lookup=type_lookup, signed_lookup=signed_lookup, _memo=_memo)
            return _finish(_combine_operand_signedness(ls, rs))
    return _finish(Signedness.UNKNOWN)


def interval_from_width(width, signedness):
    """Return full numeric Interval for a 2-state vector, or None on invalid/UNKNOWN."""
    if not isinstance(width, int) or width <= 0 or width > MAX_INTERVAL_WIDTH:
        return None
    if signedness is Signedness.UNSIGNED:
        return Interval(0, (1 << width) - 1, Signedness.UNSIGNED)
    if signedness is Signedness.SIGNED:
        half = 1 << (width - 1)
        return Interval(-half, half - 1, Signedness.SIGNED)
    return None


def _unwrap_eval_parens(node, limit=8):
    cur = node
    for _ in range(limit):
        cur = _unwrap_prop_seq_expr(cur)
        if isinstance(cur, synth_ir.AST_NODE_TYPES) and cur.get("kind") == "ParenthesizedExpression":
            nxt = cur.get("expression") or cur.get("expr")
            if isinstance(nxt, synth_ir.AST_NODE_TYPES):
                cur = nxt
                continue
        break
    return cur


def _is_strict_zero_prefix(node, const_map, depth=0):
    """True only for literal '0, literal 0, or strict int-0 IdentifierName."""
    if depth > 16:
        return False
    n = _unwrap_eval_parens(node)
    if not isinstance(n, synth_ir.AST_NODE_TYPES):
        return False
    k = n.get("kind", "")
    if k == "UnbasedUnsizedLiteralExpression":
        lit = n.get("literal")
        return isinstance(lit, dict) and (lit.get("text") or "").strip() == "'0"
    if k in ("IntegerLiteralExpression", "IntegerVectorExpression"):
        v = _eval_const_int(n, None)
        return isinstance(v, int) and not isinstance(v, bool) and v == 0
    if k == "IdentifierName" and const_map:
        ident = n.get("identifier")
        nm = (ident.get("text") or "").strip() if isinstance(ident, dict) else ""
        if nm in const_map:
            v = const_map[nm]
            return isinstance(v, int) and not isinstance(v, bool) and v == 0
        if "." in nm:
            leaf = nm.rsplit(".", 1)[-1]
            if leaf in const_map:
                v = const_map[leaf]
                return isinstance(v, int) and not isinstance(v, bool) and v == 0
    return False


def _eval_strict_cast_width(node, const_map, type_lookup=None, depth=0):
    """Evaluate CastExpression.left strictly (no casts, vectors, '1, bool, or float)."""
    if depth > 16:
        return None
    n = _unwrap_eval_parens(node)
    if not isinstance(n, synth_ir.AST_NODE_TYPES):
        return None
    k = n.get("kind", "")
    if k == "IntegerLiteralExpression":
        lit = n.get("literal")
        txt = (lit.get("text") or "").strip().replace("_", "") if isinstance(lit, dict) else ""
        if not txt or "'" in txt:
            return None
        try:
            v = int(txt, 10)
            return v
        except ValueError:
            return None
    if k == "IdentifierName" and const_map and type_lookup is not None:
        ident = n.get("identifier")
        nm = (ident.get("text") or "").strip() if isinstance(ident, dict) else ""
        info = type_lookup(nm) if nm else None
        if not (isinstance(info, tuple) and len(info) == 2 and info[0] == "size"):
            return None
        if nm in const_map:
            v = const_map[nm]
            return v if isinstance(v, int) and not isinstance(v, bool) else None
        if "." in nm:
            leaf = nm.rsplit(".", 1)[-1]
            if leaf in const_map:
                v = const_map[leaf]
                return v if isinstance(v, int) and not isinstance(v, bool) else None
        return None
    left = n.get("left")
    right = n.get("right")
    if isinstance(left, synth_ir.AST_NODE_TYPES) and isinstance(right, synth_ir.AST_NODE_TYPES):
        op_tok = n.get("operatorToken")
        op = (get_text_safe(op_tok) if isinstance(op_tok, dict) else "").strip()
        if op in ("+", "-", "*"):
            lv = _eval_strict_cast_width(left, const_map, type_lookup, depth + 1)
            rv = _eval_strict_cast_width(right, const_map, type_lookup, depth + 1)
            if lv is None or rv is None:
                return None
            if op == "+":
                return lv + rv
            if op == "-":
                return lv - rv
            return lv * rv
    return None


def eval_interval(node, width_lookup=None, signed_lookup=None, const_map=None, memo=None, type_lookup=None):
    """Conservative 2-state interval propagation; returns None (fail-closed) if unknown."""
    n = _unwrap_prop_seq_expr(node)
    if not isinstance(n, synth_ir.AST_NODE_TYPES):
        return None
    if memo is None:
        memo = {}
    nid = id(n)
    if nid in memo:
        return memo[nid]
    memo[nid] = None  # cycle guard: fail-closed on re-entry

    res = None
    k = n.get("kind", "")

    if contains_unsized_fill_one(n):
        res = None
    elif k in ("IntegerVectorExpression", "IntegerLiteralExpression", "UnbasedUnsizedLiteralExpression"):
        cv = _eval_const_int(n, const_map)
        if cv is not None and isinstance(cv, int) and not isinstance(cv, bool):
            sig = _literal_signedness(n)
            if sig is Signedness.UNSIGNED and cv < 0:
                res = None
            elif sig is not Signedness.UNKNOWN:
                res = Interval(cv, cv, sig)
    elif k == "ConcatenationExpression":
        exprs = [
            e for e in (n.get("expressions") or [])
            if isinstance(e, synth_ir.AST_NODE_TYPES) and e.get("kind") not in ("Comma", "CommaToken")
        ]
        # Safe leading zero-extension pattern: {Z1'd0, ..., x}
        if len(exprs) >= 2 and all(_is_strict_zero_prefix(e, const_map) for e in exprs[:-1]):
            inner_iv = eval_interval(exprs[-1], width_lookup, signed_lookup, const_map, memo, type_lookup)
            if inner_iv is not None and inner_iv.lo >= 0:
                res = Interval(inner_iv.lo, inner_iv.hi, Signedness.UNSIGNED)
    elif k == "CastExpression":
        inner = n.get("expression") or n.get("expr") or n.get("right") or {}
        inner_iv = eval_interval(inner, width_lookup, signed_lookup, const_map, memo, type_lookup)
        if inner_iv is not None and inner_iv.signedness is Signedness.UNSIGNED:
            left = n.get("left") or n.get("type") or {}
            cw = _eval_strict_cast_width(left, const_map, type_lookup=type_lookup)
            if isinstance(cw, int) and not isinstance(cw, bool) and 0 < cw <= MAX_INTERVAL_WIDTH:
                mask_max = (1 << cw) - 1
                if inner_iv.lo >= 0 and inner_iv.hi <= mask_max:
                    res = inner_iv
                else:
                    res = Interval(0, mask_max, Signedness.UNSIGNED)
    elif k == "SignedCastExpression":
        inner = n.get("inner") or n.get("expression") or n.get("expr") or {}
        inner_iv = eval_interval(inner, width_lookup, signed_lookup, const_map, memo, type_lookup)
        signing = n.get("signing", {})
        stxt = (signing.get("text", "") if isinstance(signing, dict) else str(signing)).strip().lower()
        if inner_iv is not None:
            if stxt == "unsigned" and inner_iv.lo >= 0:
                res = Interval(inner_iv.lo, inner_iv.hi, Signedness.UNSIGNED)
            elif stxt == "signed" and inner_iv.signedness is Signedness.SIGNED:
                res = inner_iv
    elif k == "InvocationExpression":
        fn = _extract_sys_name(n.get("left"))
        args = _extract_invocation_args(n)
        if fn == "$clog2" and len(args) == 1:
            aiv = eval_interval(args[0], width_lookup, signed_lookup, const_map, memo, type_lookup)
            if aiv is not None and aiv.lo >= 0:
                hi_log = 0 if aiv.hi <= 1 else (aiv.hi - 1).bit_length()
                lo_log = 0 if aiv.lo <= 1 else (aiv.lo - 1).bit_length()
                res = Interval(lo_log, hi_log, Signedness.UNSIGNED)
    elif k == "ConditionalExpression":
        liv = eval_interval(n.get("left"), width_lookup, signed_lookup, const_map, memo, type_lookup)
        riv = eval_interval(n.get("right"), width_lookup, signed_lookup, const_map, memo, type_lookup)
        if liv is not None and riv is not None and liv.signedness is riv.signedness:
            res = Interval(min(liv.lo, riv.lo), max(liv.hi, riv.hi), liv.signedness)
    elif k in ("IdentifierName", "ScopedName", "MemberAccessExpression", "IdentifierSelectName", "ElementSelectExpression"):
        cv = None if contains_unsized_fill_one(n) else _eval_const_int(n, const_map)
        if cv is not None and isinstance(cv, int) and not isinstance(cv, bool):
            sig = Signedness.UNSIGNED if cv >= 0 else Signedness.SIGNED
            res = Interval(cv, cv, sig)
        elif width_lookup is not None and signed_lookup is not None:
            w = width_lookup(n)
            sig = signed_lookup(n)
            res = interval_from_width(w, sig)
    else:
        left = n.get("left")
        right = n.get("right")
        if isinstance(left, synth_ir.AST_NODE_TYPES) and isinstance(right, synth_ir.AST_NODE_TYPES):
            op_tok = n.get("operatorToken", {})
            op = get_text_safe(op_tok) if isinstance(op_tok, dict) else ""
            liv = eval_interval(left, width_lookup, signed_lookup, const_map, memo, type_lookup)
            riv = eval_interval(right, width_lookup, signed_lookup, const_map, memo, type_lookup)
            if liv is not None and riv is not None:
                sig = _combine_operand_signedness(liv.signedness, riv.signedness)
                if sig is Signedness.UNSIGNED and liv.lo >= 0 and riv.lo >= 0:
                    if op == "+":
                        # Use lo=0 so modular wraparound cannot overestimate lo.
                        res = Interval(0, liv.hi + riv.hi, Signedness.UNSIGNED)
                    elif op == "-" and liv.lo >= riv.hi:
                        res = Interval(liv.lo - riv.hi, liv.hi - riv.lo, Signedness.UNSIGNED)
                    elif op == "&":
                        res = Interval(0, min(liv.hi, riv.hi), Signedness.UNSIGNED)
                    elif op == "|":
                        max_bits = max(liv.hi, riv.hi).bit_length()
                        res = Interval(max(liv.lo, riv.lo), (1 << max_bits) - 1 if max_bits else 0, Signedness.UNSIGNED)

    memo[nid] = res
    return res


def can_simplify_unsigned_div_mod(iv_x, c):
    """True iff arbitrary-precision proof establishes 0 <= X < 2*C for unsigned X, C > 0."""
    if iv_x is None or not isinstance(c, int) or c <= 0:
        return False
    return iv_x.signedness is Signedness.UNSIGNED and iv_x.lo >= 0 and iv_x.hi < 2 * c


def is_high_slice_provably_zero(iv_x, lo_bit):
    """True iff unsigned X satisfies X < (1 << lo_bit), making slice [hi:lo_bit] == 0."""
    if iv_x is None or not isinstance(lo_bit, int) or lo_bit < 0 or lo_bit > MAX_INTERVAL_WIDTH:
        return False
    return iv_x.signedness is Signedness.UNSIGNED and iv_x.lo >= 0 and iv_x.hi < (1 << lo_bit)


def fold_unsigned_add_cmp(iv_x, c1, c2, width, op):
    """Fold unsigned `(X + C1) <op> C2` at width `W` without wraparound bugs.

    Returns:
      - ("const", bool) when provably constant across iv_x;
      - ("cmp", c2 - c1) when provably equivalent to `X <op> (C2 - C1)` with no wrap;
      - None (fail-closed) if overflow/wrap cannot be ruled out or inputs are invalid.
    """
    if iv_x is None or iv_x.signedness is not Signedness.UNSIGNED or iv_x.lo < 0:
        return None
    if (
        not isinstance(c1, int) or isinstance(c1, bool)
        or not isinstance(c2, int) or isinstance(c2, bool)
        or c1 < 0 or c2 < 0
    ):
        return None
    if not isinstance(width, int) or isinstance(width, bool) or width <= 0 or width > MAX_INTERVAL_WIDTH:
        return None
    if op not in ("<", "<=", ">", ">=", "==", "!="):
        return None
    # Exact arbitrary-precision no-wrap check on (X + C1).
    if iv_x.hi + c1 >= (1 << width):
        return None
    # Mathematical signed threshold (NEVER wrap mod 2**W when C2 < C1).
    thresh = c2 - c1
    if thresh < 0:
        if op in ("<", "<=", "=="):
            return ("const", False)
        return ("const", True)
    return ("cmp", thresh)


__all__ = [
    "MAX_INTERVAL_WIDTH",
    "Signedness",
    "Interval",
    "infer_signedness",
    "interval_from_width",
    "eval_interval",
    "can_simplify_unsigned_div_mod",
    "is_high_slice_provably_zero",
    "fold_unsigned_add_cmp",
]
