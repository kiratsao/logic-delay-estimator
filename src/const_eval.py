"""Layer 1: Pure constant-expression evaluators shared across AST and delay layers."""

import re

import fo4_state
import synth_ir
from utils import get_text_safe

_AST_NODE_TYPES = synth_ir.AST_NODE_TYPES

# W31 constant evaluator (item (b)'s generate-scope localparams, ast_extract;
# item (a)'s read bounds, _w31_int): $clog2, **, SV truncating / and %,
# shifts, comparisons, ternary -- never a guess.
_W31_CEVAL_TOK = re.compile(
    r"\s*(\$clog2|\d+'[sS]?[dDhHbBoO][0-9a-fA-F_]+|'[01]|\d+"
    r"|[A-Za-z_][A-Za-z0-9_$]*(?:(?:::|\.)[A-Za-z_][A-Za-z0-9_$]*)*"
    r"|\*\*|<<<|>>>|<<|>>|<=|>=|==|!=|&&|\|\||[()+\-*/%?:<>!~&|^])")
# binary operator -> (precedence, function); SV: ** binds tightest and is
# right-associative, `/` and `%` truncate toward zero
_W31_CEVAL_BIN = fo4_state.external_state_var("const_eval", "_W31_CEVAL_BIN", lambda: {
    "**": (9, None), "*": (8, lambda a, b: a * b), "/": (8, None),
    "%": (8, None), "+": (7, lambda a, b: a + b), "-": (7, lambda a, b: a - b),
    "<<": (6, None), ">>": (6, None), "<<<": (6, None), ">>>": (6, None),
    "<": (5, lambda a, b: int(a < b)), "<=": (5, lambda a, b: int(a <= b)),
    ">": (5, lambda a, b: int(a > b)), ">=": (5, lambda a, b: int(a >= b)),
    "==": (4, lambda a, b: int(a == b)), "!=": (4, lambda a, b: int(a != b)),
    "&": (3, lambda a, b: a & b), "^": (2, lambda a, b: a ^ b),
    "|": (1, lambda a, b: a | b), "&&": (0, lambda a, b: int(bool(a and b))),
    "||": (-1, lambda a, b: int(bool(a or b)))}, "preserve_across_runs", "shared_readonly", "delay_walk")


def _trunc_div(a, b):
    """IEEE 1800 integer division truncating toward zero."""
    q = abs(a) // abs(b)
    return q if (a >= 0) == (b >= 0) else -q


def _trunc_mod(a, b):
    """IEEE 1800 integer remainder matching truncation toward zero."""
    return a - b * _trunc_div(a, b)


def _unwrap_prop_seq_expr(node):
    """Unwrap argument/property/sequence/parenthesis AST wrappers (Blueprint 2.8 #4)."""
    for _ in range(12):
        if type(node) is not dict and not isinstance(node, dict):
            return node
        k = node.get("kind", "")
        if k in ("OrderedArgument", "SimplePropertyExpr", "SimpleSequenceExpr"):
            inner = node.get("expr")
            if type(inner) is dict or isinstance(inner, _AST_NODE_TYPES):
                node = inner
                continue
            break
        if k == "ParenthesizedExpression":
            inner = node.get("expression") or node.get("expr")
            if type(inner) is dict or isinstance(inner, _AST_NODE_TYPES):
                node = inner
                continue
            break
        break
    return node


def is_unsized_fill_one(node):
    """Return True iff node is an unsized fill literal `'1` (context-dependent width)."""
    n = _unwrap_prop_seq_expr(node)
    if not isinstance(n, dict) or n.get("kind") != "UnbasedUnsizedLiteralExpression":
        return False
    lit = n.get("literal", {})
    text = (lit.get("text", "") if isinstance(lit, dict) else "").strip()
    return text == "'1"


def _cached_dag_any(node, cache, pred_fn):
    """Iterative post-order DAG OR-predicate with identity-validated caching on immutable dicts."""
    if not isinstance(node, synth_ir.AST_CONTAINER_TYPES):
        return False
    if isinstance(node, synth_ir.AST_NODE_TYPES):
        if node.get("kind") == "ArtificialSsaSlot":
            return False
        ent = cache.get(id(node))
        if ent is not None and ent[0] is node:
            return ent[1]
    in_progress = set()
    frames = [(0, node)]
    val_stack = []
    cycle_flags = []
    while frames:
        st, cur = frames.pop()
        if st == 0:
            if not isinstance(cur, synth_ir.AST_CONTAINER_TYPES):
                val_stack.append(False)
                continue
            cid = id(cur)
            if isinstance(cur, synth_ir.AST_NODE_TYPES):
                ck = cur.get("kind", "")
                if ck == "ArtificialSsaSlot":
                    val_stack.append(False)
                    continue
                if ck != "ArtificialMux":
                    ent = cache.get(cid)
                    if ent is not None and ent[0] is cur:
                        val_stack.append(ent[1])
                        continue
            if cid in in_progress:
                val_stack.append(False)
                if cycle_flags:
                    cycle_flags[-1] = True
                continue
            if isinstance(cur, synth_ir.AST_NODE_TYPES):
                if pred_fn(cur):
                    if cur.get("kind") != "ArtificialMux":
                        cache[cid] = (cur, True)
                    val_stack.append(True)
                    continue
                children = [v for v in cur.values() if isinstance(v, synth_ir.AST_CONTAINER_TYPES)]
                can_cache = cur.get("kind") != "ArtificialMux"
            else:
                children = [it for it in cur if isinstance(it, synth_ir.AST_CONTAINER_TYPES)]
                can_cache = False
            if not children:
                if can_cache:
                    cache[cid] = (cur, False)
                val_stack.append(False)
                continue
            in_progress.add(cid)
            cycle_flags.append(False)
            frames.append((1, (cid, cur, can_cache, len(children))))
            for ch in reversed(children):
                frames.append((0, ch))
        else:
            cid, cur, can_cache, n_ch = cur
            in_progress.discard(cid)
            hit_cycle = cycle_flags.pop()
            if hit_cycle and cycle_flags:
                cycle_flags[-1] = True
            vals = val_stack[len(val_stack) - n_ch:]
            del val_stack[len(val_stack) - n_ch:]
            res = any(vals)
            if can_cache and not hit_cycle:
                cache[cid] = (cur, res)
            val_stack.append(res)
    return bool(val_stack and val_stack[-1])


def _is_signed_syntax_node(cur):
    k = cur.get("kind", "")
    if k == "SignedCastExpression":
        return True
    if k == "IntegerVectorExpression":
        base_node = cur.get("base")
        btxt = (base_node.get("text", "") if isinstance(base_node, dict) else "").strip().lower()
        if "s" in btxt:
            return True
    elif k == "IntegerLiteralExpression":
        lit = cur.get("literal")
        ltxt = (lit.get("text", "") if isinstance(lit, dict) else "").strip().lower()
        if "'" in ltxt and ltxt.split("'", 1)[1][:1] == "s":
            return True
    elif k == "InvocationExpression":
        if _extract_sys_name(cur.get("left")) == "$signed":
            return True
    return False


def contains_unsized_fill_one(node):
    """Return True iff node or any descendant is an unsized fill literal `'1`."""
    return _cached_dag_any(node, fo4_state._FILL1_CACHE, is_unsized_fill_one)


def contains_cast_expression(node):
    """Return True iff node or any descendant is a CastExpression node."""
    return _cached_dag_any(node, fo4_state._CAST_CACHE, lambda cur: cur.get("kind") == "CastExpression")


def contains_signed_syntax(node):
    """Return True iff node or any descendant contains explicit signed syntax."""
    return _cached_dag_any(node, fo4_state._SIGNED_SYNTAX_CACHE, _is_signed_syntax_node)


_SAFE_UNSIGNED_LEAF_KINDS = frozenset({
    "IntegerLiteralExpression",
    "IntegerVectorExpression",
    "IdentifierName",
})


def eval_safe_unsigned_leaf_int(node, const_map=None):
    """Evaluate non-negative unsigned leaf const int; fail closed on compound/signed/cast/'1."""
    n = _unwrap_prop_seq_expr(node)
    if not isinstance(n, synth_ir.AST_NODE_TYPES) or n.get("kind", "") not in _SAFE_UNSIGNED_LEAF_KINDS:
        return None
    if contains_unsized_fill_one(n) or contains_cast_expression(n) or contains_signed_syntax(n):
        return None
    val = _eval_const_int(n, const_map)
    return val if isinstance(val, int) and not isinstance(val, bool) and val >= 0 else None


def is_safe_zero_leaf(node, const_map=None):
    """True iff node is literal '0 or a safe unsigned leaf const equal to 0."""
    n = _unwrap_prop_seq_expr(node)
    if not isinstance(n, synth_ir.AST_NODE_TYPES):
        return False
    if n.get("kind") == "UnbasedUnsizedLiteralExpression":
        lit = n.get("literal")
        return isinstance(lit, dict) and (lit.get("text") or "").strip() == "'0"
    return eval_safe_unsigned_leaf_int(n, const_map) == 0


def _extract_sys_name(node):
    """Return system function text (e.g. '$clog2') if node is a SystemName."""
    if not isinstance(node, synth_ir.AST_NODE_TYPES):
        return ""
    k = node.get("kind", "")
    if k == "SystemName":
        tok = node.get("systemIdentifier", {})
        return (tok.get("text", "") if isinstance(tok, dict) else "").strip()
    if k == "IdentifierName":
        tok = node.get("identifier", {})
        txt = (tok.get("text", "") if isinstance(tok, dict) else "").strip()
        return txt if txt.startswith("$") else ""
    return ""


def _extract_invocation_args(node):
    """Return list of unwrapped ordered argument expr dicts from InvocationExpression."""
    args_node = node.get("arguments")
    if not isinstance(args_node, synth_ir.AST_NODE_TYPES):
        return []
    params = args_node.get("parameters") or []
    out = []
    for p in params:
        if not isinstance(p, synth_ir.AST_NODE_TYPES):
            continue
        pk = p.get("kind", "")
        if pk in ("Comma", "CommaToken", "OpenParenthesisToken", "CloseParenthesisToken"):
            continue
        if pk == "OrderedArgument":
            out.append(_unwrap_prop_seq_expr(p.get("expr")))
        elif pk != "EmptyArgument":
            out.append(_unwrap_prop_seq_expr(p))
    return out


def _extract_bits_target_name(arg):
    """Extract identifier or scoped name text for `$bits(name)` lookups."""
    n = _unwrap_prop_seq_expr(arg)
    if not isinstance(n, synth_ir.AST_NODE_TYPES):
        return ""
    k = n.get("kind", "")
    if k == "IdentifierName":
        ident = n.get("identifier", {})
        return (ident.get("text", "") if isinstance(ident, dict) else "").strip()
    if k == "ScopedName":
        left = _extract_bits_target_name(n.get("left"))
        right = _extract_bits_target_name(n.get("right"))
        if left and right:
            return f"{left}::{right}"
        return right or left
    return ""


def _lookup_pkg_qual_param(qkey, pmap=None):
    """Resolve a package-qualified parameter name (`pkg::PARAM`) via pmap or fo4_state._PKG_PARAMS."""
    if not isinstance(qkey, str) or "::" not in qkey:
        return None
    if pmap and qkey in pmap:
        v = pmap[qkey]
        if isinstance(v, int) and not isinstance(v, bool):
            return v
    pkg, nm = qkey.rsplit("::", 1)
    if not pkg or not nm:
        return None
    pkg_map = fo4_state._PKG_PARAMS.get(pkg)
    if pkg_map is None and "." in pkg:
        pkg_map = fo4_state._PKG_PARAMS.get(pkg.rsplit(".", 1)[-1])
    if isinstance(pkg_map, dict) and nm in pkg_map:
        v = pkg_map[nm]
        if isinstance(v, int) and not isinstance(v, bool):
            return v
    return None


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
            if "::" in t:
                return _lookup_pkg_qual_param(t, cm)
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
                a = _trunc_div(a, b) if op == "/" else _trunc_mod(a, b)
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
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            for k, v in n.items():
                if k == "trivia":
                    continue
                if k == "text" and isinstance(v, str):
                    out.append(v)
                elif isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    walk(v)
        elif isinstance(n, list):
            for it in n:
                walk(it)
    walk(node)
    return "".join(out)


def _r3_eval(text, pmap):
    """Compact const evaluator: ints, sized literals, param names, $clog2,
    + - * / (truncating toward zero) parens, ternary, comparisons.
    Returns int or None (never guesses)."""
    import re as _re
    toks = _re.findall(
        r"\$clog2|\d+'[sS]?[dDhHbB][0-9a-fA-F_xzXZ]+|\d+|\w+(?:::\w+)*"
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
        if "::" in t:
            return _lookup_pkg_qual_param(t, pmap)
        if _re.fullmatch(r"\w+", t):
            v = pmap.get(t) if pmap else None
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
            v = v * r if o == "*" else _trunc_div(v, r)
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


def _eval_const_sysfunc(node, const_map=None):
    """Evaluate supported constant SV system-function invocations, else None."""
    fn = _extract_sys_name(node.get("left"))
    if not fn:
        return None
    args = _extract_invocation_args(node)
    if len(args) != 1:
        return None
    arg = args[0]
    if fn == "$bits":
        nm = _extract_bits_target_name(arg)
        if not nm or not const_map:
            return None
        v = const_map.get(f"__bits__{nm}")
        if v is None and "::" in nm:
            v = const_map.get(f"__bits__{nm.rsplit('::', 1)[-1]}")
        if v is None and "." in nm:
            v = const_map.get(f"__bits__{nm.rsplit('.', 1)[-1]}")
        return v if isinstance(v, int) and not isinstance(v, bool) else None
    v = _eval_const_int(arg, const_map)
    if v is None or v < 0:
        return None
    if fn == "$clog2":
        return 0 if v <= 1 else (v - 1).bit_length()
    if fn == "$countones":
        return v.bit_count()
    if fn == "$onehot":
        return 1 if (v > 0 and (v & (v - 1)) == 0) else 0
    if fn == "$onehot0":
        return 1 if (v == 0 or (v & (v - 1)) == 0) else 0
    return None


def _is_explicitly_unsigned_const_node(node):
    """True if AST node is provably unsigned under IEEE 1800-2017."""
    n = _unwrap_prop_seq_expr(node)
    if not isinstance(n, synth_ir.AST_NODE_TYPES):
        return False
    k = n.get("kind", "")
    if k == "IntegerVectorExpression":
        base_node = n.get("base", {})
        base_text = (base_node.get("text", "") if isinstance(base_node, dict) else "").strip().lower()
        return "s" not in base_text
    if k == "IntegerLiteralExpression":
        lit = n.get("literal", {})
        text = (lit.get("text", "") if isinstance(lit, dict) else str(lit)).strip().replace("_", "")
        if "'" in text:
            _, val = text.split("'", 1)
            return bool(val) and val[0] not in ("s", "S")
        return False
    if k == "UnbasedUnsizedLiteralExpression":
        return True
    if k == "SignedCastExpression":
        signing = n.get("signing", {})
        stxt = (signing.get("text", "") if isinstance(signing, dict) else str(signing)).strip().lower()
        return stxt == "unsigned"
    if k in ("ConcatenationExpression", "MultipleConcatenation", "MultipleConcatenationExpression"):
        return True
    if k == "InvocationExpression":
        fn = _extract_sys_name(n.get("left"))
        return fn in ("$clog2", "$bits", "$countones", "$onehot", "$onehot0", "$unsigned")
    if k == "ConditionalExpression":
        return (_is_explicitly_unsigned_const_node(n.get("left"))
                or _is_explicitly_unsigned_const_node(n.get("right")))
    operand = n.get("operand")
    if isinstance(operand, synth_ir.AST_NODE_TYPES) and n.get("left") is None and n.get("right") is None:
        op_tok = n.get("operatorToken", {})
        op_text = get_text_safe(op_tok) if isinstance(op_tok, dict) else ""
        if op_text in ("!", "|", "&", "^", "~|", "~&", "~^", "^~"):
            return True
        if op_text in ("+", "-", "~"):
            return _is_explicitly_unsigned_const_node(operand)
        return False
    left = n.get("left")
    right = n.get("right")
    if isinstance(left, synth_ir.AST_NODE_TYPES) and isinstance(right, synth_ir.AST_NODE_TYPES):
        op_tok = n.get("operatorToken", {})
        op_text = get_text_safe(op_tok) if isinstance(op_tok, dict) else ""
        if k == "PowerExpression" and not op_text:
            op_text = "**"
        if op_text in ("==", "!=", "===", "!==", "==?", "!=?", "<", "<=", ">", ">=", "&&", "||"):
            return True
        if op_text in ("<<", ">>", "<<<", ">>>", "**"):
            return _is_explicitly_unsigned_const_node(left)
        if op_text in ("+", "-", "*", "/", "%", "&", "|", "^", "~^", "^~"):
            return (_is_explicitly_unsigned_const_node(left)
                    or _is_explicitly_unsigned_const_node(right))
    return False


def _sized_literal_width(node):
    """Return bit width (1..1024) for a sized based literal node, else None."""
    n = _unwrap_prop_seq_expr(node)
    if not isinstance(n, synth_ir.AST_NODE_TYPES):
        return None
    k = n.get("kind", "")
    size_text = ""
    if k == "IntegerVectorExpression":
        size_node = n.get("size", {})
        size_text = (size_node.get("text", "") if isinstance(size_node, dict) else "").strip().replace("_", "")
    elif k == "IntegerLiteralExpression":
        lit = n.get("literal", {})
        text = (lit.get("text", "") if isinstance(lit, dict) else str(lit)).strip().replace("_", "")
        if "'" in text:
            size_text, _ = text.split("'", 1)
    if not size_text:
        return None
    try:
        sw = int(size_text)
    except ValueError:
        return None
    if 1 <= sw <= 1024:
        return sw
    return None


_CONST_IN_PROGRESS = object()


def _eval_const_expr_select(node, const_map=None, param_types=None, _memo=None):
    """Evaluate constant ArtificialExprSelect with one BitSelect or constant range select.

    Returns (val, width, is_signed) or None (fail-closed).
    """
    if not isinstance(node, synth_ir.AST_NODE_TYPES) or node.get("kind") != "ArtificialExprSelect":
        return None
    sels = node.get("selectors")
    if not isinstance(sels, list) or len(sels) != 1:
        return None
    es = sels[0]
    if not isinstance(es, dict) or es.get("kind") != "ElementSelect":
        return None
    sel = es.get("selector")
    if not isinstance(sel, synth_ir.AST_NODE_TYPES):
        return None
    base_expr = node.get("expr")
    if not isinstance(base_expr, synth_ir.AST_NODE_TYPES) or base_expr.get("__uninit_decl"):
        return None
    base_info = _sv_self_info(base_expr, const_map, param_types or {})
    if base_info is not None and base_info[0] is not None:
        base_val = _eval_const_int(base_expr, const_map, _memo=_memo)
        base_w = base_info[0]
    else:
        base_val = _eval_const_int(base_expr, const_map, _memo=_memo)
        base_w = None
    if base_val is None:
        return None
    if base_val < 0:
        if base_w is None or base_w <= 0:
            return None
        base_u = base_val & ((1 << base_w) - 1)
    else:
        base_u = base_val
    sk = sel.get("kind", "")
    if sk == "BitSelect":
        idx = _eval_const_int(sel.get("expr"), const_map, _memo=_memo)
        if idx is None or idx < 0:
            return None
        if base_w is not None and idx >= base_w:
            return None
        return ((base_u >> idx) & 1, 1, False)
    if sk in ("SimpleRangeSelect", "AscendingRangeSelect", "DescendingRangeSelect"):
        lv = _eval_const_int(sel.get("left"), const_map, _memo=_memo)
        rv = _eval_const_int(sel.get("right"), const_map, _memo=_memo)
        if lv is None or rv is None:
            return None
        if sk == "AscendingRangeSelect":
            lo, width = lv, rv
        elif sk == "DescendingRangeSelect":
            lo, width = lv - rv + 1, rv
        else:
            lo, width = min(lv, rv), abs(lv - rv) + 1
        if lo < 0 or width < 1 or width > 1024:
            return None
        if base_w is not None and lo + width > base_w:
            return None
        return ((base_u >> lo) & ((1 << width) - 1), width, False)
    return None


def _eval_const_int(node, const_map=None, _memo=None):
    """Best-effort constant-int evaluator for loop bounds and substituted indices.
    `const_map` lets IdentifierName references resolve via known module parameters."""
    if not isinstance(node, synth_ir.AST_NODE_TYPES):
        return None
    if _memo is None:
        _memo = {}
    orig_node = node
    orig_id = id(orig_node)
    cached = _memo.get(orig_id)
    if cached is not None and cached[0] is orig_node:
        return None if cached[1] is _CONST_IN_PROGRESS else cached[1]
    node = _unwrap_prop_seq_expr(orig_node)
    if not isinstance(node, synth_ir.AST_NODE_TYPES):
        _memo[orig_id] = (orig_node, None)
        return None
    nid = id(node)
    cached = _memo.get(nid)
    if cached is not None and cached[0] is node:
        res = None if cached[1] is _CONST_IN_PROGRESS else cached[1]
        if orig_id != nid:
            _memo[orig_id] = (orig_node, res)
        return res
    _memo[nid] = (node, _CONST_IN_PROGRESS)
    if orig_id != nid:
        _memo[orig_id] = (orig_node, _CONST_IN_PROGRESS)

    def _done(val):
        _memo[nid] = (node, val)
        if orig_id != nid:
            _memo[orig_id] = (orig_node, val)
        return val

    if node.get("__uninit_decl"):
        return _done(None)
    k = node.get("kind", "")
    if k == "ArtificialExprSelect":
        es_res = _eval_const_expr_select(node, const_map, _memo=_memo)
        return _done(es_res[0] if es_res is not None else None)
    if k == "IdentifierName":
        if const_map:
            ident = node.get("identifier", {})
            nm = ident.get("text", "") if isinstance(ident, dict) else ""
            if nm in const_map:
                v = const_map[nm]
                return _done(v if isinstance(v, int) and not isinstance(v, bool) else None)
            if '.' in nm:
                leaf = nm.rsplit('.', 1)[-1]
                if leaf in const_map:
                    v = const_map[leaf]
                    return _done(v if isinstance(v, int) and not isinstance(v, bool) else None)
        return _done(None)
    if k == "ScopedName":
        sep = node.get("separator")
        if isinstance(sep, dict) and (sep.get("kind") == "DoubleColon" or sep.get("text") == "::"):
            l_node = _unwrap_prop_seq_expr(node.get("left"))
            r_node = _unwrap_prop_seq_expr(node.get("right"))
            if (isinstance(l_node, synth_ir.AST_NODE_TYPES) and l_node.get("kind") == "IdentifierName"
                    and isinstance(r_node, synth_ir.AST_NODE_TYPES) and r_node.get("kind") == "IdentifierName"):
                l_nm = get_text_safe(l_node.get("identifier", {}))
                r_nm = get_text_safe(r_node.get("identifier", {}))
                if l_nm and r_nm:
                    return _done(_lookup_pkg_qual_param(f"{l_nm}::{r_nm}", const_map))
        return _done(None)
    if k == "CastExpression":
        left = node.get("left")
        inner = node.get("expression") or node.get("expr") or node.get("right") or {}
        val = _eval_const_int(inner, const_map, _memo=_memo)
        if val is None or not isinstance(left, synth_ir.AST_NODE_TYPES):
            return _done(None)
        lk = left.get("kind", "")
        builtin_widths = {
            "IntType": (32, True),
            "IntegerType": (32, True),
            "ShortIntType": (16, True),
            "LongIntType": (64, True),
            "ByteType": (8, True),
        }
        if lk in builtin_widths:
            if left.get("dimensions"):
                return _done(None)
            bw, def_signed = builtin_widths[lk]
            signing = left.get("signing", {})
            stxt = (signing.get("text", "") if isinstance(signing, dict) else str(signing)).strip().lower()
            is_signed = (stxt == "signed") if stxt in ("signed", "unsigned") else def_signed
            masked = val & ((1 << bw) - 1)
            if not is_signed:
                return _done(masked)
            return _done(masked - (1 << bw) if masked >= (1 << (bw - 1)) else masked)
        if lk and not lk.endswith("Type") and lk != "NamedType":
            w = _eval_const_int(left, const_map, _memo=_memo)
            if isinstance(w, int) and not isinstance(w, bool) and 0 < w <= 1024:
                masked = val & ((1 << w) - 1)
                if _is_explicitly_unsigned_const_node(inner):
                    return _done(masked)
                if 0 <= masked < (1 << (w - 1)):
                    return _done(masked)
        return _done(None)
    if k == "SignedCastExpression":
        inner = node.get("inner") or node.get("expression") or node.get("expr") or {}
        val = _eval_const_int(inner, const_map, _memo=_memo)
        if val is None:
            return _done(None)
        signing = node.get("signing", {})
        stxt = (signing.get("text", "") if isinstance(signing, dict) else str(signing)).strip().lower()
        if stxt not in ("signed", "unsigned"):
            return _done(None)
        if stxt == "unsigned":
            return _done(None if val < 0 else val)
        if val < 0:
            return _done(val)
        if _is_explicitly_unsigned_const_node(inner):
            sw = _sized_literal_width(inner)
            if sw is not None:
                v = val & ((1 << sw) - 1)
                return _done(v - (1 << sw) if v >= (1 << (sw - 1)) else v)
            return _done(None)
        return _done(val)
    if k == "InvocationExpression":
        return _done(_eval_const_sysfunc(node, const_map))
    if k == "ConditionalExpression":
        pred = node.get("predicate")
        cv = _eval_const_int(pred, const_map, _memo=_memo)
        if cv is None:
            return _done(None)
        branch = node.get("left") if cv else node.get("right")
        res = _eval_const_int(branch, const_map, _memo=_memo)
        if res is not None and res < 0 and _is_explicitly_unsigned_const_node(node):
            return _done(None)
        return _done(res)
    if k == "ConditionalPredicate":
        conds = node.get("conditions") or []
        if len(conds) == 1 and isinstance(conds[0], synth_ir.AST_NODE_TYPES):
            c0 = conds[0]
            if c0.get("kind") not in ("", "ConditionalPattern"):
                return _done(None)
            if c0.get("matchesClause") is not None or not (set(c0.keys()) <= {"kind", "expr"}):
                return _done(None)
            return _done(_eval_const_int(c0.get("expr"), const_map, _memo=_memo))
        return _done(None)
    if k == "UnbasedUnsizedLiteralExpression":
        lit = node.get("literal", {})
        text = (lit.get("text", "") if isinstance(lit, dict) else "").strip()
        if text == "'0":
            return _done(0)
        if text == "'1":
            return _done(1)
        return _done(None)
    if k == "IntegerVectorExpression":
        val_node = node.get("value", {})
        base_node = node.get("base", {})
        size_node = node.get("size", {})
        base_text = (base_node.get("text", "") if isinstance(base_node, dict) else "").strip().lower()
        digits = (val_node.get("text", "") if isinstance(val_node, dict) else "").strip().replace("_", "")
        size_text = (size_node.get("text", "") if isinstance(size_node, dict) else "").strip().replace("_", "")
        base = base_text[-1] if base_text else 'd'
        is_signed_lit = "s" in base_text
        try:
            if base == 'd': v = int(digits)
            elif base == 'h': v = int(digits, 16)
            elif base == 'b': v = int(digits, 2)
            elif base == 'o': v = int(digits, 8)
            else: return _done(None)
        except Exception:
            return _done(None)
        if size_text:
            try:
                sw = int(size_text)
            except ValueError:
                return _done(None)
            if sw <= 0 or sw > 1024:
                return _done(None)
            v &= (1 << sw) - 1
            if is_signed_lit and v >= (1 << (sw - 1)):
                v -= (1 << sw)
        elif is_signed_lit:
            return _done(None)
        return _done(v)
    if k == "IntegerLiteralExpression":
        lit = node.get("literal", {})
        text = lit.get("text", "") if isinstance(lit, dict) else str(lit)
        text = text.strip().replace("_", "")
        if "'" in text:
            try:
                size_text, val = text.split("'", 1)
                is_signed_lit = bool(val) and val[0] in ("s", "S")
                val = val.lstrip("sS")
                base = val[0].lower() if val else 'd'
                digits = val[1:]
                if base == 'd': v = int(digits)
                elif base == 'h': v = int(digits, 16)
                elif base == 'b': v = int(digits, 2)
                elif base == 'o': v = int(digits, 8)
                else: return _done(None)
                if size_text:
                    sw = int(size_text)
                    if sw <= 0 or sw > 1024:
                        return _done(None)
                    v &= (1 << sw) - 1
                    if is_signed_lit and v >= (1 << (sw - 1)):
                        v -= (1 << sw)
                elif is_signed_lit:
                    return _done(None)
                return _done(v)
            except Exception:
                return _done(None)
        try:
            return _done(int(text))
        except Exception:
            return _done(None)
    # Constant unary ops (prefix).
    operand = node.get("operand")
    if isinstance(operand, synth_ir.AST_NODE_TYPES) and node.get("left") is None and node.get("right") is None:
        op_tok = node.get("operatorToken", {})
        op_text = get_text_safe(op_tok) if isinstance(op_tok, dict) else ""
        if op_text in ("-", "+", "!", "~", "|", "&", "^"):
            ov = _eval_const_int(operand, const_map, _memo=_memo)
            if ov is None:
                return _done(None)
            if op_text == "-":
                if ov > 0 and _is_explicitly_unsigned_const_node(operand):
                    return _done(None)
                return _done(-ov)
            if op_text == "+": return _done(ov)
            if op_text == "!": return _done(int(not ov))
            if op_text == "~": return _done(None)  # width unknown; cannot invert safely
            if op_text == "|": return _done(int(ov != 0))
            if op_text == "&": return _done(0 if ov == 0 else None)  # width unknown
            if op_text == "^": return _done((ov.bit_count() & 1) if ov >= 0 else None)
    # Constant binary ops (including PowerExpression, comparisons, bitwise, logical).
    left = node.get("left")
    right = node.get("right")
    if isinstance(left, synth_ir.AST_NODE_TYPES) and isinstance(right, synth_ir.AST_NODE_TYPES):
        op_tok = node.get("operatorToken", {})
        op_text = get_text_safe(op_tok) if isinstance(op_tok, dict) else ""
        if k == "PowerExpression" and not op_text:
            op_text = "**"
        lv = _eval_const_int(left, const_map, _memo=_memo)
        rv = _eval_const_int(right, const_map, _memo=_memo)
        if lv is None or rv is None:
            return _done(None)
        l_uns = _is_explicitly_unsigned_const_node(left)
        r_uns = _is_explicitly_unsigned_const_node(right)
        if op_text in ("+", "-", "*", "/", "%", "&", "|", "^"):
            if (lv < 0 and r_uns) or (rv < 0 and l_uns):
                return _done(None)
            if (lv < 0 and l_uns) or (rv < 0 and r_uns):
                return _done(None)
            if op_text == "+": res = lv + rv
            elif op_text == "-": res = lv - rv
            elif op_text == "*": res = lv * rv
            elif op_text == "/":
                if rv == 0: return _done(None)
                res = _trunc_div(lv, rv)
            elif op_text == "%":
                if rv == 0: return _done(None)
                res = _trunc_mod(lv, rv)
            elif op_text == "&": res = lv & rv
            elif op_text == "|": res = lv | rv
            else: res = lv ^ rv
            if res < 0 and (l_uns or r_uns):
                return _done(None)
            if op_text in ("+", "-", "*"):
                _lw = _const_node_explicit_width(left, const_map)
                _rw = _const_node_explicit_width(right, const_map)
                if _lw is not None or _rw is not None:
                    _mw = max(_lw or 32, _rw or 32)
                    if _mw > 0:
                        if l_uns or r_uns:
                            if res < 0 or res >= (1 << _mw):
                                return _done(None)
                        elif res < -(1 << (_mw - 1)) or res >= (1 << (_mw - 1)):
                            return _done(None)
            return _done(res)
        if op_text == "**":
            if lv < 0 and l_uns:
                return _done(None)
            if 0 <= rv <= 64 and abs(lv) <= (1 << 64):
                try:
                    return _done(lv ** rv)
                except OverflowError:
                    return _done(None)
            return _done(None)
        if op_text in ("<<", "<<<") and 0 <= rv <= 128:
            if lv < 0 and l_uns:
                return _done(None)
            res = lv << rv
            _lw = _const_node_explicit_width(left, const_map)
            if _lw is not None and _lw > 0:
                if l_uns:
                    if res < 0 or res >= (1 << _lw):
                        return _done(None)
                elif res < -(1 << (_lw - 1)) or res >= (1 << (_lw - 1)):
                    return _done(None)
            return _done(res)
        if op_text == ">>>" and 0 <= rv <= 128:
            return _done(None if (lv < 0 and l_uns) else (lv >> rv))
        if op_text == ">>" and 0 <= rv <= 128:
            return _done((lv >> rv) if lv >= 0 else None)
        if op_text in ("==", "!=", "<", "<=", ">", ">="):
            if ((lv < 0 and (l_uns or r_uns))
                    or (rv < 0 and (l_uns or r_uns))):
                return _done(None)
            if op_text == "==": return _done(int(lv == rv))
            if op_text == "!=": return _done(int(lv != rv))
            if op_text == "<": return _done(int(lv < rv))
            if op_text == "<=": return _done(int(lv <= rv))
            if op_text == ">": return _done(int(lv > rv))
            if op_text == ">=": return _done(int(lv >= rv))
        if op_text == "&&": return _done(int(bool(lv and rv)))
        if op_text == "||": return _done(int(bool(lv or rv)))
        return _done(None)
    return _done(None)


def _const_node_explicit_width(node, const_map=None):
    """Return explicit cast/sized-literal width if node has one, else None."""
    n = _unwrap_prop_seq_expr(node)
    if not isinstance(n, synth_ir.AST_NODE_TYPES):
        return None
    k = n.get("kind", "")
    if k == "ParenthesizedExpression":
        return _const_node_explicit_width(n.get("expression") or n.get("expr"), const_map)
    if k == "SignedCastExpression":
        return _const_node_explicit_width(n.get("inner") or n.get("expression") or n.get("expr"), const_map)
    if k == "CastExpression":
        left = n.get("left")
        if isinstance(left, synth_ir.AST_NODE_TYPES):
            lk = left.get("kind", "")
            _bw_map = {"IntType": 32, "IntegerType": 32, "ShortIntType": 16, "LongIntType": 64, "ByteType": 8}
            if lk in _bw_map and not left.get("dimensions"):
                return _bw_map[lk]
            if lk and not lk.endswith("Type") and lk != "NamedType":
                w = _eval_const_int(left, const_map)
                if isinstance(w, int) and not isinstance(w, bool) and 1 <= w <= 1024:
                    return w
        return None
    return _sized_literal_width(n)


def _mask_sv_val(val, width, is_signed):
    masked = val & ((1 << width) - 1)
    if is_signed and masked >= (1 << (width - 1)):
        return masked - (1 << width)
    return masked


def _node_has_risky_sv_op_or_unsigned(node, param_types):
    stack = [node]
    seen = set()
    while stack:
        cur = stack.pop()
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            cid = id(cur)
            if cid in seen:
                continue
            seen.add(cid)
            k = cur.get("kind", "")
            if k in ("CastExpression", "SignedCastExpression"):
                return True
            if k == "IdentifierName" and param_types:
                nm = get_text_safe(cur.get("identifier", ""))
                pt = param_types.get(nm)
                if pt is None and "." in nm:
                    pt = param_types.get(nm.rsplit(".", 1)[-1])
                if pt is not None and not pt[1]:
                    return True
            if cur.get("operand") is not None and cur.get("left") is None and cur.get("right") is None:
                op_t = get_text_safe(cur.get("operatorToken", {}))
                if op_t in ("~", "-"):
                    return True
            if isinstance(cur.get("left"), synth_ir.AST_NODE_TYPES) and isinstance(cur.get("right"), synth_ir.AST_NODE_TYPES):
                op_t = get_text_safe(cur.get("operatorToken", {}))
                if op_t in ("+", "-", "*", "<<", "<<<"):
                    return True
            for v in cur.values():
                if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(v)
        elif isinstance(cur, list):
            cid = id(cur)
            if cid in seen:
                continue
            seen.add(cid)
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
    return False


_SV_BUILTIN_WIDTHS = fo4_state.external_state_var("const_eval", "_SV_BUILTIN_WIDTHS", lambda: {
    "IntType": (32, True),
    "IntegerType": (32, True),
    "ShortIntType": (16, True),
    "LongIntType": (64, True),
    "ByteType": (8, True),
}, "preserve_across_runs", "shared_readonly", "frontend")


def _sv_lookup_val(nm, const_map):
    if not const_map:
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


def _sv_lookup_type(nm, ptypes):
    if not ptypes:
        return None
    if nm in ptypes:
        info = ptypes[nm]
    elif "." in nm:
        info = ptypes.get(nm.rsplit(".", 1)[-1])
    else:
        info = None
    if (
        isinstance(info, tuple)
        and len(info) == 2
        and isinstance(info[0], int)
        and not isinstance(info[0], bool)
        and 1 <= info[0] <= 1024
        and isinstance(info[1], bool)
    ):
        return info
    return None


def _sv_parse_lit(n):
    if not isinstance(n, synth_ir.AST_NODE_TYPES) or n.get("__uninit_decl"):
        return None
    k = n.get("kind", "")
    if k == "UnbasedUnsizedLiteralExpression":
        lit = n.get("literal", {})
        text = (lit.get("text", "") if isinstance(lit, dict) else "").strip()
        if text == "'0":
            return (0, 1, False)
        return None
    if k == "IntegerVectorExpression":
        val_node = n.get("value", {})
        base_node = n.get("base", {})
        size_node = n.get("size", {})
        base_text = (base_node.get("text", "") if isinstance(base_node, dict) else "").strip().lower()
        digits = (val_node.get("text", "") if isinstance(val_node, dict) else "").strip().replace("_", "")
        size_text = (size_node.get("text", "") if isinstance(size_node, dict) else "").strip().replace("_", "")
        base = base_text[-1] if base_text else "d"
        is_s = "s" in base_text
        try:
            if base == "d": v = int(digits)
            elif base == "h": v = int(digits, 16)
            elif base == "b": v = int(digits, 2)
            elif base == "o": v = int(digits, 8)
            else: return None
        except Exception:
            return None
        if size_text:
            try:
                sw = int(size_text)
            except ValueError:
                return None
            if sw <= 0 or sw > 1024:
                return None
            return (_mask_sv_val(v, sw, is_s), sw, is_s)
        if digits.startswith(("-", "+")):
            return None
        sw = max(32, v.bit_length() + (1 if (is_s and base == "d") else 0))
        if sw > 1024:
            return None
        return (_mask_sv_val(v, sw, is_s), sw, is_s)
    if k == "IntegerLiteralExpression":
        lit = n.get("literal")
        raw = lit.get("text") if isinstance(lit, dict) else (lit if isinstance(lit, str) else "")
        if isinstance(raw, str) and raw:
            if raw.isascii() and raw.isdigit():
                return (_mask_sv_val(int(raw), 32, True), 32, True)
            ap = raw.find("'")
            if ap > 0 and raw[:ap].isascii() and raw[:ap].isdigit():
                rest = raw[ap + 1:]
                if len(rest) >= 2 and rest[0] == "d" and rest[1:].isascii() and rest[1:].isdigit():
                    sw = int(raw[:ap])
                    if 0 < sw <= 1024:
                        return (_mask_sv_val(int(rest[1:]), sw, False), sw, False)
                if len(rest) >= 3 and rest[0] == "s" and rest[1] == "d" and rest[2:].isascii() and rest[2:].isdigit():
                    sw = int(raw[:ap])
                    if 0 < sw <= 1024:
                        return (_mask_sv_val(int(rest[2:]), sw, True), sw, True)
        text = (raw if isinstance(raw, str) else str(lit)).strip().replace("_", "")
        if not text.isascii():
            return None
        if "'" in text:
            try:
                size_text, val = text.split("'", 1)
                is_s = bool(val) and val[0] in ("s", "S")
                if is_s:
                    val = val[1:]
                base = val[0].lower() if val else "d"
                digits = val[1:]
                if base == "d": v = int(digits)
                elif base == "h": v = int(digits, 16)
                elif base == "b": v = int(digits, 2)
                elif base == "o": v = int(digits, 8)
                else: return None
                if size_text:
                    sw = int(size_text)
                    if sw <= 0 or sw > 1024:
                        return None
                    return (_mask_sv_val(v, sw, is_s), sw, is_s)
                if digits.startswith(("-", "+")):
                    return None
                sw = max(32, v.bit_length() + (1 if (is_s and base == "d") else 0))
                if sw > 1024:
                    return None
                return (_mask_sv_val(v, sw, is_s), sw, is_s)
            except Exception:
                return None
        try:
            return (_mask_sv_val(int(text), 32, True), 32, True)
        except Exception:
            return None
    return None


def _sv_self_info(n, const_map, ptypes):
    n = _unwrap_prop_seq_expr(n)
    if not isinstance(n, synth_ir.AST_NODE_TYPES):
        return None
    k = n.get("kind", "")
    if k == "ParenthesizedExpression":
        return _sv_self_info(n.get("expression") or n.get("expr"), const_map, ptypes)
    if k == "ConditionalPredicate":
        conds = n.get("conditions") or []
        if len(conds) == 1 and isinstance(conds[0], synth_ir.AST_NODE_TYPES):
            c0 = conds[0]
            if c0.get("kind") not in ("", "ConditionalPattern"):
                return None
            if c0.get("matchesClause") is not None or not (set(c0.keys()) <= {"kind", "expr"}):
                return None
            return _sv_self_info(c0.get("expr"), const_map, ptypes)
        return None
    if k in ("UnbasedUnsizedLiteralExpression", "IntegerVectorExpression", "IntegerLiteralExpression"):
        pl = _sv_parse_lit(n)
        return None if pl is None else (pl[1], pl[2])
    if k == "ArtificialExprSelect":
        es_res = _eval_const_expr_select(n, const_map, ptypes)
        return None if es_res is None else (es_res[1], es_res[2])
    if k == "IdentifierName":
        nm = get_text_safe(n.get("identifier", ""))
        if _sv_lookup_val(nm, const_map) is None:
            return None
        pt = _sv_lookup_type(nm, ptypes)
        return pt if pt is not None else (None, None)
    if k == "ScopedName":
        sep = n.get("separator")
        if isinstance(sep, dict) and (sep.get("kind") == "DoubleColon" or sep.get("text") == "::"):
            l_node = _unwrap_prop_seq_expr(n.get("left"))
            r_node = _unwrap_prop_seq_expr(n.get("right"))
            if (isinstance(l_node, synth_ir.AST_NODE_TYPES) and l_node.get("kind") == "IdentifierName"
                    and isinstance(r_node, synth_ir.AST_NODE_TYPES) and r_node.get("kind") == "IdentifierName"):
                l_nm = get_text_safe(l_node.get("identifier", {}))
                r_nm = get_text_safe(r_node.get("identifier", {}))
                if l_nm and r_nm and _lookup_pkg_qual_param(f"{l_nm}::{r_nm}", const_map) is not None:
                    return (None, None)
        return None
    if k == "CastExpression":
        left = n.get("left")
        inner = n.get("expression") or n.get("expr") or n.get("right")
        if not isinstance(left, synth_ir.AST_NODE_TYPES) or not isinstance(inner, synth_ir.AST_NODE_TYPES):
            return None
        lk = left.get("kind", "")
        if lk in _SV_BUILTIN_WIDTHS:
            if left.get("dimensions"):
                return None
            bw, def_s = _SV_BUILTIN_WIDTHS[lk]
            signing = left.get("signing", {})
            stxt = (signing.get("text", "") if isinstance(signing, dict) else str(signing)).strip().lower()
            is_s = (stxt == "signed") if stxt in ("signed", "unsigned") else def_s
            return (bw, is_s)
        if lk and not lk.endswith("Type") and lk != "NamedType":
            w = _eval_const_int(left, const_map)
            if isinstance(w, int) and not isinstance(w, bool) and 1 <= w <= 1024:
                ii = _sv_self_info(inner, const_map, ptypes)
                if ii is None or ii[1] is None:
                    return None
                return (w, ii[1])
        return None
    if k == "SignedCastExpression":
        inner = n.get("inner") or n.get("expression") or n.get("expr")
        ii = _sv_self_info(inner, const_map, ptypes)
        if ii is None or ii[0] is None:
            return None
        signing = n.get("signing", {})
        stxt = (signing.get("text", "") if isinstance(signing, dict) else str(signing)).strip().lower()
        if stxt not in ("signed", "unsigned"):
            return None
        return (ii[0], stxt == "signed")
    if k == "InvocationExpression":
        sv = _eval_const_sysfunc(n, const_map)
        if sv is None:
            return None
        sfn = _extract_sys_name(n.get("left"))
        if sfn in ("$onehot", "$onehot0"):
            return (1, False)
        return (32, True)
    if k == "ConditionalExpression":
        li = _sv_self_info(n.get("left"), const_map, ptypes)
        ri = _sv_self_info(n.get("right"), const_map, ptypes)
        if li is None or ri is None:
            return None
        if li[0] is None or ri[0] is None:
            return (None, None)
        return (max(li[0], ri[0]), li[1] and ri[1])
    operand = n.get("operand")
    if isinstance(operand, synth_ir.AST_NODE_TYPES) and n.get("left") is None and n.get("right") is None:
        op_t = get_text_safe(n.get("operatorToken", {}))
        if op_t in ("!", "|", "&", "^", "~|", "~&", "~^", "^~"):
            oi = _sv_self_info(operand, const_map, ptypes)
            return None if oi is None else (1, False)
        if op_t in ("+", "-", "~"):
            return _sv_self_info(operand, const_map, ptypes)
        return None
    left = n.get("left")
    right = n.get("right")
    if isinstance(left, synth_ir.AST_NODE_TYPES) and isinstance(right, synth_ir.AST_NODE_TYPES):
        op_t = get_text_safe(n.get("operatorToken", {}))
        if k == "PowerExpression" and not op_t:
            op_t = "**"
        if op_t in ("==", "!=", "===", "!==", "<", "<=", ">", ">=", "&&", "||"):
            return (1, False)
        if op_t in ("<<", ">>", "<<<", ">>>", "**"):
            return _sv_self_info(left, const_map, ptypes)
        if op_t in ("+", "-", "*", "/", "%", "&", "|", "^", "~^", "^~"):
            li = _sv_self_info(left, const_map, ptypes)
            ri = _sv_self_info(right, const_map, ptypes)
            if li is None or ri is None:
                return None
            if li[0] is None or ri[0] is None:
                return (None, None)
            return (max(li[0], ri[0]), li[1] and ri[1])
    return None


def infer_const_expr_type(node, const_map=None, param_types=None):
    """Infer IEEE 1800-2017 self-determined (width, is_signed) or None."""
    info = _sv_self_info(node, const_map, param_types or {})
    if info is None or info[0] is None or info[1] is None:
        return None
    return info


def eval_const_sv_cond(node, const_map=None, param_types=None):
    """Two-pass IEEE 1800-2017 sec. 11.6.1/11.8.1 constant condition evaluator.

    Returns an int (masked/signed according to SV width rules) or None when
    width/signedness/value cannot be proven safely (fail-closed).
    """
    ptypes = param_types or {}

    def _self_info(n):
        return _sv_self_info(n, const_map, ptypes)

    def _safe_untyped_fallback(n):
        if _node_has_risky_sv_op_or_unsigned(n, ptypes):
            return None
        v = _eval_const_int(n, const_map)
        if v is None or v < 0:
            return None
        return v

    def _convert(val, sw, ss, ctx_w, ctx_s):
        u = val & ((1 << sw) - 1)
        if ctx_s and ss and u >= (1 << (sw - 1)):
            u -= (1 << sw)
        return _mask_sv_val(u, ctx_w, ctx_s)

    def _eval_ctx(n, ctx_w, ctx_s):
        n = _unwrap_prop_seq_expr(n)
        if not isinstance(n, synth_ir.AST_NODE_TYPES):
            return None
        k = n.get("kind", "")
        if k == "ParenthesizedExpression":
            return _eval_ctx(n.get("expression") or n.get("expr"), ctx_w, ctx_s)
        if k == "ConditionalPredicate":
            conds = n.get("conditions") or []
            if len(conds) == 1 and isinstance(conds[0], synth_ir.AST_NODE_TYPES):
                c0 = conds[0]
                if c0.get("kind") not in ("", "ConditionalPattern"):
                    return None
                if c0.get("matchesClause") is not None or not (set(c0.keys()) <= {"kind", "expr"}):
                    return None
                return _eval_ctx(c0.get("expr"), ctx_w, ctx_s)
            return None
        if k in ("UnbasedUnsizedLiteralExpression", "IntegerVectorExpression", "IntegerLiteralExpression"):
            pl = _sv_parse_lit(n)
            if pl is None:
                return None
            return _convert(pl[0], pl[1], pl[2], ctx_w, ctx_s)
        if k == "ArtificialExprSelect":
            es_res = _eval_const_expr_select(n, const_map, ptypes)
            if es_res is None:
                return None
            return _convert(es_res[0], es_res[1], es_res[2], ctx_w, ctx_s)
        if k == "IdentifierName":
            nm = get_text_safe(n.get("identifier", ""))
            raw_v = _sv_lookup_val(nm, const_map)
            if raw_v is None:
                return None
            pt = _sv_lookup_type(nm, ptypes)
            if pt is None:
                return None
            return _convert(raw_v, pt[0], pt[1], ctx_w, ctx_s)
        if k == "CastExpression":
            ci = _self_info(n)
            if ci is None or ci[0] is None:
                return None
            inner = n.get("expression") or n.get("expr") or n.get("right")
            ii = _self_info(inner)
            if ii is None or ii[0] is None:
                return None
            iv = _eval_ctx(inner, max(ci[0], ii[0]), ii[1])
            if iv is None:
                return None
            return _convert(iv, ci[0], ci[1], ctx_w, ctx_s)
        if k == "SignedCastExpression":
            ci = _self_info(n)
            if ci is None or ci[0] is None:
                return None
            inner = n.get("inner") or n.get("expression") or n.get("expr")
            ii = _self_info(inner)
            if ii is None or ii[0] is None:
                return None
            iv = _eval_ctx(inner, ii[0], ii[1])
            if iv is None:
                return None
            iv_bits = iv & ((1 << ii[0]) - 1)
            return _convert(iv_bits, ci[0], ci[1], ctx_w, ctx_s)
        if k == "InvocationExpression":
            sv = _eval_const_sysfunc(n, const_map)
            si = _self_info(n)
            if sv is None or si is None or si[0] is None:
                return None
            return _convert(sv, si[0], si[1], ctx_w, ctx_s)
        if k == "ConditionalExpression":
            pred_info = _self_info(n.get("predicate"))
            if pred_info is None:
                return None
            pv = _eval_ctx(n.get("predicate"), pred_info[0], pred_info[1]) if pred_info[0] is not None else _safe_untyped_fallback(n.get("predicate"))
            if pv is None:
                return None
            branch = n.get("left") if pv else n.get("right")
            return _eval_ctx(branch, ctx_w, ctx_s)
        operand = n.get("operand")
        if isinstance(operand, synth_ir.AST_NODE_TYPES) and n.get("left") is None and n.get("right") is None:
            op_t = get_text_safe(n.get("operatorToken", {}))
            if op_t in ("+", "-", "~"):
                ov = _eval_ctx(operand, ctx_w, ctx_s)
                if ov is None:
                    return None
                if op_t == "+": res = ov
                elif op_t == "-": res = -ov
                else: res = ~ov
                return _mask_sv_val(res, ctx_w, ctx_s)
            if op_t in ("!", "|", "&", "^", "~|", "~&", "~^", "^~"):
                oi = _self_info(operand)
                if oi is None or oi[0] is None:
                    return None
                ov = _eval_ctx(operand, oi[0], oi[1])
                if ov is None:
                    return None
                u = ov & ((1 << oi[0]) - 1)
                if op_t == "!": b = int(u == 0)
                elif op_t == "|": b = int(u != 0)
                elif op_t == "&": b = int(u == ((1 << oi[0]) - 1))
                elif op_t == "^": b = u.bit_count() & 1
                elif op_t == "~|": b = int(u == 0)
                elif op_t == "~&": b = int(u != ((1 << oi[0]) - 1))
                else: b = int((u.bit_count() & 1) == 0)
                return _convert(b, 1, False, ctx_w, ctx_s)
            return None
        left = n.get("left")
        right = n.get("right")
        if isinstance(left, synth_ir.AST_NODE_TYPES) and isinstance(right, synth_ir.AST_NODE_TYPES):
            op_t = get_text_safe(n.get("operatorToken", {}))
            if k == "PowerExpression" and not op_t:
                op_t = "**"
            if op_t in ("+", "-", "*", "/", "%", "&", "|", "^", "~^", "^~"):
                lv = _eval_ctx(left, ctx_w, ctx_s)
                rv = _eval_ctx(right, ctx_w, ctx_s)
                if lv is None or rv is None:
                    return None
                if op_t == "+": res = lv + rv
                elif op_t == "-": res = lv - rv
                elif op_t == "*": res = lv * rv
                elif op_t == "/":
                    if rv == 0: return None
                    res = _trunc_div(lv, rv)
                elif op_t == "%":
                    if rv == 0: return None
                    res = _trunc_mod(lv, rv)
                elif op_t == "&": res = lv & rv
                elif op_t == "|": res = lv | rv
                elif op_t == "^": res = lv ^ rv
                else: res = ~(lv ^ rv)
                return _mask_sv_val(res, ctx_w, ctx_s)
            if op_t in ("<<", ">>", "<<<", ">>>"):
                ri = _self_info(right)
                if ri is None or ri[0] is None:
                    return None
                lv = _eval_ctx(left, ctx_w, ctx_s)
                rv_raw = _eval_ctx(right, ri[0], ri[1])
                if lv is None or rv_raw is None:
                    return None
                sh = rv_raw & ((1 << ri[0]) - 1)
                if sh > 1024:
                    return _mask_sv_val(-1 if (op_t == ">>>" and ctx_s and lv < 0) else 0, ctx_w, ctx_s)
                if op_t in ("<<", "<<<"):
                    res = lv << sh
                elif op_t == ">>>" and ctx_s:
                    res = lv >> sh
                else:
                    res = (lv & ((1 << ctx_w) - 1)) >> sh
                return _mask_sv_val(res, ctx_w, ctx_s)
            if op_t == "**":
                ri = _self_info(right)
                if ri is None or ri[0] is None:
                    return None
                lv = _eval_ctx(left, ctx_w, ctx_s)
                rv = _eval_ctx(right, ri[0], ri[1])
                if lv is None or rv is None or rv < 0 or rv > 64 or abs(lv) > (1 << 64):
                    return None
                try:
                    return _mask_sv_val(lv ** rv, ctx_w, ctx_s)
                except OverflowError:
                    return None
            if op_t in ("==", "!=", "===", "!==", "<", "<=", ">", ">="):
                li = _self_info(left)
                ri = _self_info(right)
                if li is None or ri is None:
                    return None
                if li[0] is None or ri[0] is None:
                    lv = _safe_untyped_fallback(left)
                    rv = _safe_untyped_fallback(right)
                    if lv is None or rv is None:
                        return None
                else:
                    pw = max(li[0], ri[0])
                    ps = li[1] and ri[1]
                    lv = _eval_ctx(left, pw, ps)
                    rv = _eval_ctx(right, pw, ps)
                    if lv is None or rv is None:
                        return None
                if op_t in ("==", "==="): b = int(lv == rv)
                elif op_t in ("!=", "!=="): b = int(lv != rv)
                elif op_t == "<": b = int(lv < rv)
                elif op_t == "<=": b = int(lv <= rv)
                elif op_t == ">": b = int(lv > rv)
                else: b = int(lv >= rv)
                return _convert(b, 1, False, ctx_w, ctx_s)
            if op_t in ("&&", "||"):
                def _is_tiny_const_expr(x):
                    x = _unwrap_prop_seq_expr(x)
                    if not isinstance(x, synth_ir.AST_NODE_TYPES):
                        return False
                    xk = x.get("kind", "")
                    if xk in ("UnbasedUnsizedLiteralExpression", "IntegerVectorExpression", "IntegerLiteralExpression", "ArtificialExprSelect"):
                        return True
                    if isinstance(x.get("operand"), synth_ir.AST_NODE_TYPES) and x.get("left") is None and x.get("right") is None:
                        ok_op = get_text_safe(x.get("operatorToken", {}))
                        if ok_op in ("!", "~"):
                            opnd = _unwrap_prop_seq_expr(x.get("operand"))
                            return isinstance(opnd, synth_ir.AST_NODE_TYPES) and opnd.get("kind", "") in (
                                "UnbasedUnsizedLiteralExpression", "IntegerVectorExpression",
                                "IntegerLiteralExpression", "ArtificialExprSelect",
                            )
                    return False

                def _eval_one(side):
                    si = _self_info(side)
                    if si is None:
                        return None
                    return _eval_ctx(side, si[0], si[1]) if si[0] is not None else _safe_untyped_fallback(side)

                if _is_tiny_const_expr(right) and not _is_tiny_const_expr(left):
                    first, second = right, left
                else:
                    first, second = left, right
                v1 = _eval_one(first)
                if op_t == "&&" and v1 == 0:
                    return _convert(0, 1, False, ctx_w, ctx_s)
                if op_t == "||" and v1 is not None and v1 != 0:
                    return _convert(1, 1, False, ctx_w, ctx_s)
                v2 = _eval_one(second)
                if op_t == "&&" and v2 == 0:
                    return _convert(0, 1, False, ctx_w, ctx_s)
                if op_t == "||" and v2 is not None and v2 != 0:
                    return _convert(1, 1, False, ctx_w, ctx_s)
                if v1 is None or v2 is None:
                    return None
                b = int(bool(v1 and v2)) if op_t == "&&" else int(bool(v1 or v2))
                return _convert(b, 1, False, ctx_w, ctx_s)
        return None

    top_info = _self_info(node)
    if top_info is None:
        return None
    if top_info[0] is None:
        return _safe_untyped_fallback(node)
    return _eval_ctx(node, top_info[0], top_info[1])


__all__ = [
    "_W31_CEVAL_TOK",
    "_W31_CEVAL_BIN",
    "_trunc_div",
    "_trunc_mod",
    "_unwrap_prop_seq_expr",
    "is_unsized_fill_one",
    "contains_unsized_fill_one",
    "contains_cast_expression",
    "contains_signed_syntax",
    "eval_safe_unsigned_leaf_int",
    "is_safe_zero_leaf",
    "_extract_sys_name",
    "_extract_invocation_args",
    "_extract_bits_target_name",
    "_w31_ceval",
    "_r3_expr_text",
    "_r3_eval",
    "_eval_const_int",
    "infer_const_expr_type",
    "eval_const_sv_cond",
]
