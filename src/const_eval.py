"""Layer 1: Pure constant-expression evaluators shared across AST and delay layers."""

import re

from utils import get_text_safe

# W31 constant evaluator (item (b)'s generate-scope localparams, ast_extract;
# item (a)'s read bounds, _w31_int): $clog2, **, SV truncating / and %,
# shifts, comparisons, ternary -- never a guess.
_W31_CEVAL_TOK = re.compile(
    r"\s*(\$clog2|\d+'[sS]?[dDhHbBoO][0-9a-fA-F_]+|'[01]|\d+"
    r"|[A-Za-z_][A-Za-z0-9_$]*(?:\.[A-Za-z_][A-Za-z0-9_$]*)*"
    r"|\*\*|<<<|>>>|<<|>>|<=|>=|==|!=|&&|\|\||[()+\-*/%?:<>!~&|^])")
# binary operator -> (precedence, function); SV: ** binds tightest and is
# right-associative, `/` and `%` truncate toward zero
_W31_CEVAL_BIN = {
    "**": (9, None), "*": (8, lambda a, b: a * b), "/": (8, None),
    "%": (8, None), "+": (7, lambda a, b: a + b), "-": (7, lambda a, b: a - b),
    "<<": (6, None), ">>": (6, None), "<<<": (6, None), ">>>": (6, None),
    "<": (5, lambda a, b: int(a < b)), "<=": (5, lambda a, b: int(a <= b)),
    ">": (5, lambda a, b: int(a > b)), ">=": (5, lambda a, b: int(a >= b)),
    "==": (4, lambda a, b: int(a == b)), "!=": (4, lambda a, b: int(a != b)),
    "&": (3, lambda a, b: a & b), "^": (2, lambda a, b: a ^ b),
    "|": (1, lambda a, b: a | b), "&&": (0, lambda a, b: int(bool(a and b))),
    "||": (-1, lambda a, b: int(bool(a or b)))}


def _w31_ceval(text, cm):
    """The integer value of a constant expression's text, identifiers from
    `cm` (a dotted name by its last component), or None -- never a guess."""
    toks, pos = [], 0
    text = (text or "").strip()
    while pos < len(text):
        m = _W31_CEVAL_TOK.match(text, pos)
        if not m:
            return None
        toks.append(m.group(1))
        pos = m.end()
    p = [0]

    def peek():
        return toks[p[0]] if p[0] < len(toks) else None

    def unary():
        t = peek()
        if t is None:
            return None
        p[0] += 1
        if t in ("-", "+", "!", "~"):
            v = unary()
            if v is None:
                return None
            return -v if t == "-" else v if t == "+" else int(not v) if t == "!" else ~v
        if t == "(":
            v = cond()
            if peek() != ")":
                return None
            p[0] += 1
            return v
        if t == "$clog2":
            if peek() != "(":
                return None
            p[0] += 1
            v = cond()
            if peek() != ")" or v is None or v < 0:
                return None
            p[0] += 1
            return 0 if v <= 1 else (v - 1).bit_length()
        if t[0].isdigit():
            if "'" in t:
                sz, _, rest = t.partition("'")
                rest = rest.lstrip("sS")
                base = {"d": 10, "h": 16, "b": 2, "o": 8}[rest[0].lower()]
                try:
                    return int(rest[1:].replace("_", ""), base)
                except ValueError:
                    return None
            return int(t)
        if t in ("'0", "'1"):
            return int(t[1])
        if t[0].isalpha() or t[0] == "_":
            v = cm.get(t) if cm else None
            if v is None and cm and "." in t:
                v = cm.get(t.rsplit(".", 1)[-1])
            return v if isinstance(v, int) and not isinstance(v, bool) else None
        return None

    def binary(minp):
        a = unary()
        while a is not None:
            op = peek()
            ent = _W31_CEVAL_BIN.get(op)
            if ent is None or ent[0] < minp:
                break
            p[0] += 1
            b = binary(ent[0] if op == "**" else ent[0] + 1)
            if b is None:
                return None
            if op == "**":
                if b < 0:
                    return None
                a = a ** b
            elif op in ("/", "%"):
                if b == 0:
                    return None
                q = abs(a) // abs(b)
                q = q if (a >= 0) == (b >= 0) else -q
                a = q if op == "/" else a - b * q
            elif op in ("<<", "<<<"):
                if b < 0:
                    return None
                a = a << b
            elif op in (">>", ">>>"):
                if b < 0:
                    return None
                a = a >> b
            else:
                a = ent[1](a, b)
        return a

    def cond():
        c = binary(-1)
        if c is not None and peek() == "?":
            p[0] += 1
            a = cond()
            if peek() != ":":
                return None
            p[0] += 1
            b = cond()
            if a is None or b is None:
                return None
            return a if c else b
        return c

    try:
        v = cond()
    except (KeyError, IndexError, OverflowError, MemoryError):
        return None
    return v if (v is not None and p[0] == len(toks)) else None


def _r3_expr_text(node):
    """Reconstruct source text from an expression JSON subtree (token
    'text' fields in order, trivia skipped)."""
    out = []
    def walk(n):
        if isinstance(n, dict):
            for k, v in n.items():
                if k == "trivia":
                    continue
                if k == "text" and isinstance(v, str):
                    out.append(v)
                elif isinstance(v, (dict, list)):
                    walk(v)
        elif isinstance(n, list):
            for it in n:
                walk(it)
    walk(node)
    return "".join(out)


def _r3_eval(text, pmap):
    """Compact const evaluator: ints, sized literals, param names, $clog2,
    + - * / parens, ternary, comparisons. Returns int or None (never
    guesses)."""
    import re as _re
    toks = _re.findall(
        r"\$clog2|\d+'[sS]?[dDhHbB][0-9a-fA-F_xzXZ]+|\d+|\w+"
        r"|==|!=|<=|>=|[()+\-*/?:<>]", text or "")
    pos = [0]

    def peek():
        return toks[pos[0]] if pos[0] < len(toks) else None

    def take():
        t = peek()
        pos[0] += 1
        return t

    def factor():
        t = take()
        if t is None:
            return None
        if t == "(":
            v = cond()
            if take() != ")":
                return None
            return v
        if t == "-":
            v = factor()
            return None if v is None else -v
        if t == "$clog2":
            if take() != "(":
                return None
            v = cond()
            if take() != ")":
                return None
            if v is None or v < 0:
                return None
            return 0 if v <= 1 else (v - 1).bit_length()
        m = _re.fullmatch(r"(\d+)'[sS]?([dDhHbB])([0-9a-fA-F_xzXZ]+)", t)
        if m:
            digits = m.group(3).replace("_", "")
            if any(c in "xzXZ" for c in digits):
                return None
            base = {"d": 10, "h": 16, "b": 2}[m.group(2).lower()]
            return int(digits, base)
        if t.isdigit():
            return int(t)
        if _re.fullmatch(r"\w+", t):
            v = pmap.get(t)
            try:
                return int(v)
            except (TypeError, ValueError):
                return None
        return None

    def term():
        v = factor()
        while v is not None and peek() in ("*", "/"):
            o = take()
            r = factor()
            if r is None or (o == "/" and r == 0):
                return None
            v = v * r if o == "*" else v // r
        return v

    def addsub():
        v = term()
        while v is not None and peek() in ("+", "-"):
            o = take()
            r = term()
            if r is None:
                return None
            v = v + r if o == "+" else v - r
        return v

    def cmp_():
        v = addsub()
        if v is not None and peek() in ("==", "!=", "<", ">", "<=", ">="):
            o = take()
            r = addsub()
            if r is None:
                return None
            v = int({"==": v == r, "!=": v != r, "<": v < r, ">": v > r,
                     "<=": v <= r, ">=": v >= r}[o])
        return v

    def cond():
        v = cmp_()
        if v is not None and peek() == "?":
            take()
            a = cond()
            if take() != ":":
                return None
            b = cond()
            if a is None or b is None:
                return None
            v = a if v else b
        return v

    v = cond()
    return v if (v is not None and pos[0] == len(toks)) else None


def _eval_const_int(node, const_map=None):
    """Best-effort constant-int evaluator for loop bounds and substituted indices.
    `const_map` lets IdentifierName references resolve via known module parameters."""
    if not isinstance(node, dict): return None
    k = node.get("kind", "")
    if k == "IdentifierName":
        if const_map:
            ident = node.get("identifier", {})
            nm = ident.get("text", "") if isinstance(ident, dict) else ""
            if nm in const_map: return const_map[nm]
            # prefix_identifiers prepends the module name into the identifier
            # text itself ("bug2_partsel.NEnt"), so a raw lookup misses; fall
            # back to the leaf so part-select bound evaluation still resolves
            # the underlying parameter.
            if '.' in nm:
                leaf = nm.rsplit('.', 1)[-1]
                if leaf in const_map: return const_map[leaf]
        return None
    if k == "ParenthesizedExpression":
        inner = node.get("expression") or node.get("expr") or {}
        return _eval_const_int(inner, const_map)
    if k == "CastExpression":
        # W'(1'b1), $bits(...), etc. -- if the inner is a known constant the
        # whole cast is a constant. Match the same field layout that
        # calculate_tree_delay uses for unwrap.
        inner = node.get("expression") or node.get("expr") or node.get("right") or {}
        return _eval_const_int(inner, const_map)
    if k == "UnbasedUnsizedLiteralExpression":
        lit = node.get("literal", {})
        text = (lit.get("text", "") if isinstance(lit, dict) else "").strip()
        if text == "'0": return 0
        if text == "'1": return 1
        return None
    if k == "IntegerVectorExpression":
        val_node = node.get("value", {})
        base_node = node.get("base", {})
        base_text = (base_node.get("text", "") if isinstance(base_node, dict) else "").strip()
        digits = (val_node.get("text", "") if isinstance(val_node, dict) else "").strip()
        base = base_text[-1].lower() if base_text else 'd'
        try:
            if base == 'd': return int(digits)
            if base == 'h': return int(digits, 16)
            if base == 'b': return int(digits, 2)
            if base == 'o': return int(digits, 8)
        except Exception:
            return None
        return None
    if k == "IntegerLiteralExpression":
        lit = node.get("literal", {})
        text = lit.get("text", "") if isinstance(lit, dict) else str(lit)
        text = text.strip()
        if "'" in text:
            try:
                _, val = text.split("'", 1)
                base = val[0].lower() if val else 'd'
                digits = val[1:]
                if base == 'd': return int(digits)
                if base == 'h': return int(digits, 16)
                if base == 'b': return int(digits, 2)
                if base == 'o': return int(digits, 8)
            except Exception:
                return None
        try: return int(text)
        except Exception: return None
    # Simple integer binary ops over constant operands -- needed for part-select
    # bounds like `NEnt-G_RDY` or `WIDTH*2`. Anything else stays unevaluable.
    left = node.get("left"); right = node.get("right")
    if isinstance(left, dict) and isinstance(right, dict):
        op_tok = node.get("operatorToken", {})
        op_text = get_text_safe(op_tok) if isinstance(op_tok, dict) else ""
        lv = _eval_const_int(left, const_map)
        rv = _eval_const_int(right, const_map)
        if lv is None or rv is None: return None
        if op_text == "+": return lv + rv
        if op_text == "-": return lv - rv
        if op_text == "*": return lv * rv
        if op_text == "/" and rv != 0: return lv // rv
        if op_text == "%" and rv != 0: return lv % rv
        if op_text == "<<": return lv << rv
        if op_text == ">>": return lv >> rv
        return None
    return None


__all__ = [
    "_W31_CEVAL_TOK",
    "_W31_CEVAL_BIN",
    "_w31_ceval",
    "_r3_expr_text",
    "_r3_eval",
    "_eval_const_int",
]
