"""Move-only split from src/ast_extract.py (Wave A1a)."""

import re
import logging
import copy
import fo4_state
import synth_ir
import ast_decl
from types import MappingProxyType
from utils import (
    _canonical_ast, _selector_idx_text, extract_signals, mux_trace_idents, extract_single_name,
    get_base_name, get_node_name, get_text_safe,
)
from const_eval import (
    _eval_const_int, _sv_parse_lit, contains_cast_expression, contains_signed_syntax,
    eval_const_sv_cond,
)

# SV compound-assignment operator AST kinds and the bare binary operator
# each one expands to (immutable module-local constant owned by ast_extract).
_COMPOUND_ASSIGN_OPS = MappingProxyType({
    "OrAssignmentExpression": "|",
    "AndAssignmentExpression": "&",
    "XorAssignmentExpression": "^",
    "AddAssignmentExpression": "+",
    "SubtractAssignmentExpression": "-",
    "MultiplyAssignmentExpression": "*",
    "DivideAssignmentExpression": "/",
    "ModAssignmentExpression": "%",
    "LogicalLeftShiftAssignmentExpression": "<<",
    "LogicalRightShiftAssignmentExpression": ">>",
    "ArithmeticLeftShiftAssignmentExpression": "<<<",
    "ArithmeticRightShiftAssignmentExpression": ">>>",
})


_BASE_IDENT_RE = re.compile(r'[A-Za-z_][A-Za-z0-9_]*')


_SIMPLE_INDEX_RE1 = re.compile(r'^[A-Za-z_][A-Za-z0-9_.]*$')


_SIMPLE_INDEX_RE2 = re.compile(r"^\d+'?[bdhoBDHO]?[0-9a-fA-F_]*$")


_SIMPLE_INDEX_RE3 = re.compile(r'^[A-Za-z0-9_.]+\s*:\s*[A-Za-z0-9_.]+$')


_DOL_IDENT_RE = re.compile(r"\$[A-Za-z_][A-Za-z0-9_]*")


def _has_loop_generate(mod_json):
    """True iff mod_json contains any LoopGenerate node."""
    stack = [mod_json]
    while stack:
        cur = stack.pop()
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            if cur.get("kind") == "LoopGenerate":
                return True
            for v in cur.values():
                if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(v)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
    return False


def _has_param_for_loop(mod_json):
    """True iff mod_json contains a ForLoopStatement and declares parameters."""
    has_for = False
    has_param = False
    stack = [mod_json]
    while stack:
        cur = stack.pop()
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            k = cur.get("kind", "")
            if k in ("ForLoopStatement", "LoopStatement", "DoWhileStatement"):
                has_for = True
            elif k in ("ParameterDeclaration", "ParameterPortList", "TypeParameterDeclaration"):
                has_param = True
            if has_for and has_param:
                return True
            for v in cur.values():
                if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(v)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
    return False


def _collect_gen_local_signals(members, block):
    """Collect manglable direct local signals in a LoopGenerate body.

    Returns (local_sigs, can_mangle). Fails closed ([], False) if any
    descendant is a HierarchyInstantiation, or if any direct DataDeclaration/
    NetDeclaration declares a struct/union, carries an inline initializer,
    or yields no declarator names.
    """
    stack = [block]
    while stack:
        cur = stack.pop()
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            if cur.get("kind") == "HierarchyInstantiation":
                return [], False
            for v in cur.values():
                if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(v)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
    local_sigs = []
    seen = set()
    for m in (members if isinstance(members, list) else ()):
        if not isinstance(m, dict) or m.get("kind") not in ("DataDeclaration", "NetDeclaration"):
            continue
        ty = m.get("type")
        if isinstance(ty, dict) and ty.get("kind") in ("StructUnionType", "StructType", "UnionType"):
            return [], False
        decls = m.get("declarators") or []
        found = 0
        for d in decls:
            if not isinstance(d, dict) or d.get("kind") == "Comma":
                continue
            if d.get("initializer"):
                return [], False
            nm = get_text_safe(d.get("name"))
            if not nm or nm.startswith("__"):
                return [], False
            found += 1
            if nm not in seen:
                seen.add(nm)
                local_sigs.append(nm)
        if found == 0:
            return [], False
    if local_sigs:
        local_set = set(local_sigs)
        loop_blocks = set()
        check_stack = list(members) if isinstance(members, list) else []
        while check_stack:
            cur = check_stack.pop()
            if isinstance(cur, synth_ir.AST_NODE_TYPES):
                ck = cur.get("kind", "")
                if ck == "LoopGenerate" and isinstance(cur.get("block"), synth_ir.AST_NODE_TYPES):
                    loop_blocks.add(id(cur["block"]))
                elif ck == "GenerateBlock" and id(cur) not in loop_blocks:
                    if ast_decl._gen_direct_decl_names(cur.get("members")) & local_set:
                        return [], False
                for v in cur.values():
                    if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                        check_stack.append(v)
            elif isinstance(cur, list):
                for it in cur:
                    if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                        check_stack.append(it)
    return local_sigs, bool(local_sigs)


def _gen_shadows_locals(node, local_names):
    """True iff a nested GenerateBlock inside `node` redeclares any name in `local_names`."""
    if not local_names:
        return False
    stack = [node]
    while stack:
        n = stack.pop()
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            if n.get("kind") == "GenerateBlock" and (
                    ast_decl._gen_direct_decl_names(n.get("members")) & local_names):
                return True
            stack.extend(v for v in n.values() if isinstance(v, synth_ir.AST_CONTAINER_TYPES))
        elif isinstance(n, list):
            stack.extend(v for v in n if isinstance(v, synth_ir.AST_CONTAINER_TYPES))
    return False


def _gen_subst_locals(node, subst, local_names, nonfold_ids=None, cow=False):
    """_substitute_idents dropping any local signal shadowed by a nested GenerateBlock."""
    if isinstance(node, list):
        if cow:
            out_l = None
            for idx, i in enumerate(node):
                if isinstance(i, synth_ir.AST_CONTAINER_TYPES):
                    ni = _gen_subst_locals(i, subst, local_names, nonfold_ids=nonfold_ids, cow=True)
                    if ni is not i:
                        if out_l is None:
                            out_l = list(node[:idx])
                        out_l.append(ni)
                    elif out_l is not None:
                        out_l.append(i)
                elif out_l is not None:
                    out_l.append(i)
            return node if out_l is None else out_l
        return [_gen_subst_locals(i, subst, local_names, nonfold_ids=nonfold_ids, cow=False) if isinstance(i, synth_ir.AST_CONTAINER_TYPES) else i
                for i in node]
    if not local_names or not _gen_shadows_locals(node, local_names):
        return _substitute_idents(node, subst, nonfold_ids=nonfold_ids, _has_brk_keys=False, cow=cow)
    if node.get("kind") == "GenerateBlock":
        own = ast_decl._gen_direct_decl_names(node.get("members")) & local_names
        if own:
            subst = {k: v for k, v in subst.items() if k not in own}
            local_names = local_names - own
    if cow:
        out = None
        for k, v in node.items():
            if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                nv = _gen_subst_locals(v, subst, local_names, nonfold_ids=nonfold_ids, cow=True)
                if nv is not v:
                    if out is None:
                        out = synth_ir.shallow_copy(node)
                    out[k] = nv
        return node if out is None else out
    out = node.copy() if isinstance(node, synth_ir.SynthNode) else {}
    for k, v in node.items():
        if isinstance(node, synth_ir.SynthNode) and k == "kind":
            continue
        out[k] = (_gen_subst_locals(v, subst, local_names, nonfold_ids=nonfold_ids, cow=False)
                  if isinstance(v, synth_ir.AST_CONTAINER_TYPES) else v)
    return out


def _register_gen_mangled_r3(local_sigs, scope_tag, members, eff_cm, cur_mod, block_tds):
    """Register R3 declaration metadata for mangled generate-block local signals."""
    if not local_sigs or not cur_mod:
        return
    r3_tab = fo4_state._R3_DECL.get(cur_mod, {})
    if r3_tab is None:
        return
    _cur_mod_t = fo4_state._R3_TYPES.get(cur_mod, {})
    _pkg_t = fo4_state._R3_TYPES.get("<packages>", {})
    _td_map = (
        ast_decl._resolve_lexical_typedef_map(_cur_mod_t, _pkg_t, block_tds, eff_cm)
        if (block_tds or fo4_state._ENCL_TYPEDEF_STACK) else {}
    )
    _decl_tys = {}
    for _mit in (members or ()):
        if isinstance(_mit, dict) and _mit.get("kind") in ("DataDeclaration", "NetDeclaration"):
            _mty = _mit.get("type")
            for _mdcl in (_mit.get("declarators") or ()):
                if isinstance(_mdcl, synth_ir.AST_NODE_TYPES):
                    _mnm = ((_mdcl.get("name") or {}).get("text")) or ""
                    if _mnm in local_sigs:
                        _decl_tys[_mnm] = (_mty, len(_mdcl.get("dimensions") or []))
    for sig in local_sigs:
        mangled = f"{scope_tag}_{sig}"
        _dt_ent = _decl_tys.get(sig)
        _m_set = False
        _skip_flat_fb = False
        if _dt_ent is not None:
            _mty, _mupd = _dt_ent
            _mtk = (_mty or {}).get("kind", "")
            if _mtk in ast_decl._R3_ATOM_DIMS:
                _mdims, _mtn = ast_decl._R3_ATOM_DIMS[_mtk], None
            elif _mtk == "NamedType":
                _mdims = ast_decl._r3_dims_of(_mty, eff_cm)
                _raw_tn = ast_decl._r3_type_name(_mty)
                if _raw_tn and ast_decl._is_unqual_named_type(_mty) and _raw_tn in _td_map:
                    _tent = _td_map[_raw_tn]
                    _tbw = (
                        _tent["dims"][0]
                        if isinstance(_tent, synth_ir.AST_NODE_TYPES) and _tent.get("k") == "alias"
                        and _tent.get("dims") and len(_tent["dims"]) == 1
                        else None
                    )
                    if isinstance(_tbw, int) and _tbw > 0 and _mdims is not None:
                        _mdims, _mtn = _mdims + (_tbw,), None
                    else:
                        _mdims, _mtn = None, None
                        _skip_flat_fb = True
                else:
                    _mtn = _raw_tn
            else:
                _mdims = ast_decl._r3_dims_of(_mty, eff_cm)
                _mtn = None
            if _mdims is not None or _mtn is not None:
                r3_tab[mangled] = (_mdims, _mupd, _mtn)
                _m_set = True
        if not _m_set and not _skip_flat_fb and sig in r3_tab:
            r3_tab[mangled] = r3_tab[sig]


_CONST_FOR_INC_DEC_KINDS = (
    "PostincrementExpression",
    "PostdecrementExpression",
    "UnaryPreincrementExpression",
    "UnaryPredecrementExpression",
)


def _block_has_const_for_features(node):
    """True iff node contains a ForLoopStatement alongside ++/--, **, or SignedCast, or a while/repeat/do-while with local decls or those features."""
    has_for = False
    has_while = False
    has_decl = False
    has_feat = False
    stack = [node]
    while stack:
        cur = stack.pop()
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            k = cur.get("kind", "")
            if k == "ForLoopStatement":
                has_for = True
            elif k in ("LoopStatement", "DoWhileStatement"):
                has_while = True
            elif k == "DataDeclaration":
                has_decl = True
            elif k in _CONST_FOR_INC_DEC_KINDS or k in ("PowerExpression", "SignedCastExpression"):
                has_feat = True
            if (has_for and has_feat) or (has_while and (has_feat or has_decl)):
                return True
            for v in cur.values():
                if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(v)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
    return False


_SEL_IDENT_SKIP_KEYS = frozenset((
    "kind", "operator", "operatorToken", "attributes", "trivia",
    "openBrace", "closeBrace", "openParen", "closeParen",
    "openBracket", "closeBracket", "comma", "colon", "question",
    "apostrophe", "type", "name", "member",
))


def _ast_expr_uses_any_ident(node, names=None):
    """True iff expression AST `node` references any ident in `names` (or any ident if None)."""
    if not isinstance(node, synth_ir.AST_NODE_TYPES):
        return False
    stack = [(node, False)]
    visited = set()
    while stack:
        cur, in_member = stack.pop()
        if isinstance(cur, list):
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append((it, in_member))
            continue
        if not isinstance(cur, synth_ir.AST_NODE_TYPES):
            continue
        vkey = (id(cur), in_member)
        if vkey in visited:
            continue
        visited.add(vkey)
        ck = cur.get("kind", "")
        if ck == "IdentifierName":
            if not (in_member and names is not None):
                nm = get_text_safe(cur.get("identifier", {}))
                if nm and (names is None or nm in names):
                    return True
            continue
        if ck == "IdentifierSelectName":
            if not (in_member and names is not None):
                nm = get_text_safe(cur.get("identifier", {}))
                if nm and (names is None or nm in names):
                    return True
            sels = cur.get("selectors")
            if isinstance(sels, synth_ir.AST_CONTAINER_TYPES):
                stack.append((sels, False))
            continue
        if ck in ("ScopedName", "ClassScopedName"):
            sep_node = cur.get("separator")
            is_scope_res = ck == "ClassScopedName" or (
                isinstance(sep_node, synth_ir.AST_NODE_TYPES) and (
                    sep_node.get("text") == "::" or sep_node.get("kind") == "DoubleColon"
                )
            )
            if not is_scope_res:
                left = cur.get("left")
                if isinstance(left, synth_ir.AST_CONTAINER_TYPES):
                    stack.append((left, in_member))
            right = cur.get("right")
            if isinstance(right, synth_ir.AST_CONTAINER_TYPES):
                stack.append((right, True))
            continue
        if ck in ("ElementSelectExpression", "ElementSelect"):
            sel = cur.get("selector")
            if isinstance(sel, synth_ir.AST_CONTAINER_TYPES):
                stack.append((sel, False))
            base = cur.get("left") or cur.get("value") or cur.get("expr")
            if isinstance(base, synth_ir.AST_CONTAINER_TYPES):
                stack.append((base, in_member))
            continue
        if ck == "MemberAccessExpression":
            base = cur.get("value") or cur.get("expression") or cur.get("expr") or cur.get("left")
            if isinstance(base, synth_ir.AST_CONTAINER_TYPES):
                stack.append((base, in_member))
            continue
        if ck == "InvocationExpression":
            args = cur.get("arguments")
            if isinstance(args, synth_ir.AST_CONTAINER_TYPES):
                stack.append((args, False))
            continue
        if ck in ("NamedArgument", "NamedPortConnection"):
            ex = cur.get("expr")
            if isinstance(ex, synth_ir.AST_CONTAINER_TYPES):
                stack.append((ex, False))
            continue
        if ck in ("CastExpression", "SignedCastExpression"):
            for key in ("left", "right", "expression", "expr", "inner"):
                val = cur.get(key)
                if isinstance(val, synth_ir.AST_CONTAINER_TYPES):
                    stack.append((val, in_member))
            continue
        for key, val in cur.items():
            if key in _SEL_IDENT_SKIP_KEYS:
                continue
            if isinstance(val, synth_ir.AST_CONTAINER_TYPES):
                stack.append((val, in_member))
    return False


def _iter_signal_selectors(node):
    """Yield selector subtrees attached to an indexed signal AST node."""
    stack = [node]
    visited = set()
    while stack:
        cur = stack.pop()
        if not isinstance(cur, synth_ir.AST_NODE_TYPES):
            continue
        cid = id(cur)
        if cid in visited:
            continue
        visited.add(cid)
        ck = cur.get("kind", "")
        if ck == "IdentifierSelectName":
            for sel in (cur.get("selectors") or ()):
                if isinstance(sel, synth_ir.AST_NODE_TYPES) and sel.get("kind", "") != "MemberSelect":
                    yield sel
            continue
        if ck in ("ElementSelectExpression", "ElementSelect"):
            sel = cur.get("selector")
            if isinstance(sel, synth_ir.AST_NODE_TYPES):
                yield sel
            nxt = cur.get("left") or cur.get("value") or cur.get("expr")
            if isinstance(nxt, synth_ir.AST_NODE_TYPES):
                stack.append(nxt)
            continue
        if ck == "MemberAccessExpression":
            nxt = cur.get("value") or cur.get("expression") or cur.get("expr") or cur.get("left")
            if isinstance(nxt, synth_ir.AST_NODE_TYPES):
                stack.append(nxt)
            continue
        if ck == "ScopedName":
            sep_node = cur.get("separator")
            is_scope_res = isinstance(sep_node, synth_ir.AST_NODE_TYPES) and (
                sep_node.get("text") == "::" or sep_node.get("kind") == "DoubleColon"
            )
            r = cur.get("right")
            l = cur.get("left")
            if isinstance(r, synth_ir.AST_NODE_TYPES):
                stack.append(r)
            if not is_scope_res and isinstance(l, synth_ir.AST_NODE_TYPES):
                stack.append(l)
            continue


def _ast_node_has_folded_sym_select(node):
    """True iff any selector of signal AST `node` contains a `__folded_sym` literal."""
    if isinstance(node, synth_ir.AST_NODE_TYPES) and node.get("kind") == "IdentifierName":
        return False
    if isinstance(node, synth_ir.AST_NODE_TYPES) and node.get("kind") == "IdentifierSelectName":
        sels = node.get("selectors")
        if isinstance(sels, list) and len(sels) == 1:
            es = sels[0]
            if isinstance(es, dict) and es.get("kind") == "ElementSelect":
                sl = es.get("selector")
                if isinstance(sl, dict) and sl.get("kind") == "BitSelect":
                    ex = sl.get("expr")
                    if isinstance(ex, dict) and ex.get("kind") == "IntegerLiteralExpression":
                        return bool(ex.get("__folded_sym"))
    stack = list(_iter_signal_selectors(node))
    visited = set()
    while stack:
        cur = stack.pop()
        if isinstance(cur, list):
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
            continue
        if not isinstance(cur, synth_ir.AST_NODE_TYPES):
            continue
        cid = id(cur)
        if cid in visited:
            continue
        visited.add(cid)
        if cur.get("__folded_sym"):
            return True
        for val in cur.values():
            if isinstance(val, synth_ir.AST_CONTAINER_TYPES):
                stack.append(val)
    return False


def _signal_node_selectors_use_any_ident(node, names):
    """True iff any selector subtree of signal AST `node` references an ident in `names`."""
    if not names:
        return False
    for sel in _iter_signal_selectors(node):
        if _ast_expr_uses_any_ident(sel, names):
            return True
    return False


def _collect_select_signals_where(node, pred, descend_selectors=False, _depth=0, _visited=None, _out=None):
    """Collect get_node_name strings of signal leaves in `node` satisfying `pred(sig_node)`."""
    out = [] if _out is None else _out
    if _depth > fo4_state._NAME_MAX_DEPTH or not isinstance(node, synth_ir.AST_NODE_TYPES):
        return out
    kind = node.get("kind", "")
    if not kind or kind == "IdentifierName" or kind in _SUBST_LEAF_KINDS:
        return out
    if _visited is None:
        _visited = set()
    nid = id(node)
    if nid in _visited:
        return out
    _visited.add(nid)
    if kind in ("IdentifierSelectName", "MemberAccessExpression",
                "ElementSelectExpression", "ElementSelect", "ScopedName"):
        if pred(node):
            nm = get_node_name(node)
            if nm:
                out.append(nm)
        if descend_selectors:
            if kind == "IdentifierSelectName":
                sels = node.get("selectors")
                if isinstance(sels, list) and len(sels) == 1:
                    es = sels[0]
                    if isinstance(es, dict) and es.get("kind") == "ElementSelect":
                        sl = es.get("selector")
                        if isinstance(sl, dict) and sl.get("kind") == "BitSelect":
                            ex = sl.get("expr")
                            if isinstance(ex, dict) and ex.get("kind") == "IntegerLiteralExpression":
                                return out
            for sel in _iter_signal_selectors(node):
                _collect_select_signals_where(sel, pred, True, _depth + 1, _visited, out)
        return out
    for k, v in node.items():
        if k in _SUBST_SKIP_KEYS or k in ("kind", "operator", "attributes", "type", "selector", "name", "key", "port", "port_name"):
            continue
        if isinstance(v, synth_ir.AST_NODE_TYPES):
            if "text" in v or v.get("kind", "") in _SUBST_LEAF_KINDS:
                continue
            _collect_select_signals_where(v, pred, descend_selectors, _depth + 1, _visited, out)
        elif isinstance(v, list):
            for item in v:
                if isinstance(item, synth_ir.AST_NODE_TYPES):
                    if "text" in item or item.get("kind", "") in _SUBST_LEAF_KINDS:
                        continue
                    _collect_select_signals_where(item, pred, descend_selectors, _depth + 1, _visited, out)
    return out


def _collect_select_ident_signals(node, names, _visited=None):
    """Collect signal keys whose selector AST references any identifier in `names`."""
    if not names or not isinstance(node, synth_ir.AST_NODE_TYPES):
        return []
    return _collect_select_signals_where(
        node,
        lambda sn: _signal_node_selectors_use_any_ident(sn, names),
        descend_selectors=True,
        _visited=_visited,
    )


def _collect_folded_select_signals(node, _visited=None):
    """Collect signal keys whose selector AST carries any folded identifier-bearing literal."""
    if not isinstance(node, synth_ir.AST_NODE_TYPES):
        return []
    if node.get("kind") == "IdentifierSelectName":
        sels = node.get("selectors")
        if isinstance(sels, list) and len(sels) == 1:
            es = sels[0]
            if isinstance(es, dict) and es.get("kind") == "ElementSelect":
                sl = es.get("selector")
                if isinstance(sl, dict) and sl.get("kind") == "BitSelect":
                    ex = sl.get("expr")
                    if (isinstance(ex, synth_ir.AST_NODE_TYPES)
                            and ex.get("kind") == "IntegerLiteralExpression"
                            and "__folded_sym" not in ex):
                        return []
    return _collect_select_signals_where(
        node,
        _ast_node_has_folded_sym_select,
        descend_selectors=True,
        _visited=_visited,
    )


def _stamp_folded_select_lit(expr, val):
    """Build canonical int literal node preserving dunder markers and original source index text."""
    lit = ast_decl._int_literal_node(val)
    for _dk, _dv in expr.items():
        if _dk.startswith("__"):
            lit[_dk] = _dv
    if not lit.get("__folded_sym") and _ast_expr_uses_any_ident(expr, None):
        lit["__folded_sym"] = True
    if not lit.get("__orig_src"):
        _raw_txt = _selector_idx_text(expr)
        if _raw_txt and _raw_txt != str(val) and _raw_txt != "?":
            lit["__orig_src"] = _raw_txt
    return lit


_FOLD_SKIP_KEYS = frozenset((
    "trivia", "openBracket", "closeBracket", "openParen", "closeParen",
    "operatorToken", "semicolon", "equals", "keyword", "ifKeyword",
    "elseKeyword", "begin", "end", "forKeyword", "attributes",
    "openBrace", "closeBrace", "comma", "colon", "question", "dot",
    "timingControl", "label", "name", "identifier",
))


_SUBST_LEAF_KINDS = frozenset((
    "IntegerLiteralExpression", "RealLiteralExpression",
    "StringLiteralExpression", "UnbasedUnsizedLiteralExpression",
    "IntegerVectorExpression",
))


_FOLD_LEAF_KINDS = _SUBST_LEAF_KINDS | frozenset(("IdentifierName",))


def _fold_const_selects(node, const_map, param_types=None):
    """Fold constant BitSelect and range-select endpoints in AST JSON."""
    if isinstance(node, list):
        out_l = None
        for idx, x in enumerate(node):
            fx = _fold_const_selects(x, const_map, param_types)
            if fx is not x:
                if out_l is None:
                    out_l = list(node[:idx])
                out_l.append(fx)
            elif out_l is not None:
                out_l.append(x)
        return node if out_l is None else out_l
    if not isinstance(node, synth_ir.AST_NODE_TYPES):
        return node
    k = node.get("kind", "")
    if not k or k in _FOLD_LEAF_KINDS or "text" in node:
        return node
    if k == "ArtificialExprSelect":
        base_expr = node.get("expr")
        sels = node.get("selectors")
        if (isinstance(base_expr, synth_ir.AST_NODE_TYPES)
                and base_expr.get("kind") in (
                    "IntegerLiteralExpression",
                    "IntegerVectorExpression",
                    "UnbasedUnsizedLiteralExpression",
                )
                and isinstance(sels, list) and len(sels) == 1
                and isinstance(sels[0], dict) and sels[0].get("kind") == "ElementSelect"):
            sel = sels[0].get("selector")
            if isinstance(sel, dict) and sel.get("kind") == "BitSelect":
                sel_expr = sel.get("expr")
                if (isinstance(sel_expr, synth_ir.AST_NODE_TYPES)
                        and "__orig_src" not in base_expr and "__folded_sym" not in base_expr
                        and "__orig_src" not in sel_expr and "__folded_sym" not in sel_expr):
                    base_info = _sv_parse_lit(base_expr)
                    idx_v = ast_decl._eval_select_index(sel_expr, const_map, param_types)
                    if base_info is not None and idx_v is not None:
                        base_v, base_w, _ = base_info
                        if base_w is not None and 0 <= idx_v < base_w:
                            base_u = (base_v & ((1 << base_w) - 1)) if base_v < 0 else base_v
                            return ast_decl._typed_int_literal_node((base_u >> idx_v) & 1, (1, False))
    if k == "BitSelect":
        expr = node.get("expr")
        if isinstance(expr, synth_ir.AST_NODE_TYPES):
            if ast_decl._is_canon_int_lit(expr):
                return node
            val = ast_decl._eval_select_index(expr, const_map, param_types)
            if val is not None:
                out = synth_ir.shallow_copy(node)
                out["expr"] = _stamp_folded_select_lit(expr, val)
                return out
    if k in ast_decl._RANGE_SELECT_KINDS:
        out = None
        for side in ("left", "right"):
            ep = node.get(side)
            if isinstance(ep, synth_ir.AST_NODE_TYPES):
                if ast_decl._is_canon_int_lit(ep):
                    continue
                val = ast_decl._eval_select_index(ep, const_map, param_types)
                if val is not None:
                    if out is None:
                        out = synth_ir.shallow_copy(node)
                    out[side] = _stamp_folded_select_lit(ep, val)
                else:
                    sub_ep = _fold_const_selects(ep, const_map, param_types)
                    if sub_ep is not ep:
                        if out is None:
                            out = synth_ir.shallow_copy(node)
                        out[side] = sub_ep
        return node if out is None else out
    if const_map and k == "SequentialBlockStatement":
        items = node.get("items")
        if isinstance(items, list):
            cur_cm = const_map
            cur_pt = param_types
            new_items = None
            for idx, it in enumerate(items):
                decl_names = ast_decl._direct_block_decl_names(it) if isinstance(it, synth_ir.AST_NODE_TYPES) else set()
                if decl_names:
                    cur_cm = ast_decl._strip_shadow(cur_cm, decl_names)
                    cur_pt = ast_decl._strip_shadow(cur_pt, decl_names)
                nit = _fold_const_selects(it, cur_cm, cur_pt)
                if nit is not it:
                    if new_items is None:
                        new_items = list(items[:idx])
                    new_items.append(nit)
                elif new_items is not None:
                    new_items.append(it)
            if new_items is None:
                return node
            out = synth_ir.shallow_copy(node)
            out["items"] = new_items
            return out
    if const_map and k == "ForLoopStatement":
        init_list = node.get("initializers")
        new_inits = None
        shadow = set()
        if isinstance(init_list, list):
            cur_cm = const_map
            cur_pt = param_types
            for idx, init_n in enumerate(init_list):
                if isinstance(init_n, synth_ir.AST_NODE_TYPES):
                    ik = init_n.get("kind", "")
                    nms = []
                    if ik == "ForVariableDeclaration":
                        decl = init_n.get("declarator") or init_n.get("declarators")
                        decls = decl if isinstance(decl, list) else [decl] if isinstance(decl, synth_ir.AST_NODE_TYPES) else []
                        for dec in decls:
                            if isinstance(dec, dict) and dec.get("kind") != "Comma":
                                nm = get_text_safe(dec.get("name"))
                                if nm:
                                    nms.append(nm)
                    elif ik == "AssignmentExpression":
                        nm = get_base_name(init_n.get("left"))
                        if nm:
                            nms.append(nm)
                    if nms:
                        shadow.update(nms)
                        cur_cm = ast_decl._strip_shadow(cur_cm, nms)
                        cur_pt = ast_decl._strip_shadow(cur_pt, nms)
                ni = _fold_const_selects(init_n, cur_cm, cur_pt)
                if ni is not init_n:
                    if new_inits is None:
                        new_inits = list(init_list[:idx])
                    new_inits.append(ni)
                elif new_inits is not None:
                    new_inits.append(init_n)
        stmt = node.get("statement")
        if isinstance(stmt, synth_ir.AST_NODE_TYPES):
            shadow |= ast_decl._loop_body_decl_names(stmt)
        if shadow:
            inner_cm = ast_decl._strip_shadow(const_map, shadow)
            inner_pt = ast_decl._strip_shadow(param_types, shadow)
            out = None
            if new_inits is not None:
                out = synth_ir.shallow_copy(node)
                out["initializers"] = new_inits
            for kk, vv in node.items():
                if kk == "initializers" or kk in _FOLD_SKIP_KEYS:
                    continue
                if isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                    nv = _fold_const_selects(vv, inner_cm, inner_pt)
                    if nv is not vv:
                        if out is None:
                            out = synth_ir.shallow_copy(node)
                        out[kk] = nv
            return node if out is None else out
        if new_inits is not None:
            out = synth_ir.shallow_copy(node)
            out["initializers"] = new_inits
            for kk, vv in node.items():
                if kk == "initializers" or kk in _FOLD_SKIP_KEYS:
                    continue
                if isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                    nv = _fold_const_selects(vv, const_map, param_types)
                    if nv is not vv:
                        out[kk] = nv
            return out
    if const_map and k == "LoopGenerate":
        gv = get_text_safe(node.get("identifier"))
        if gv:
            inner_cm = ast_decl._strip_shadow(const_map, (gv,))
            inner_pt = ast_decl._strip_shadow(param_types, (gv,))
            out = None
            for kk, vv in node.items():
                if kk in _FOLD_SKIP_KEYS:
                    continue
                if isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                    if kk == "initialExpr":
                        nv = _fold_const_selects(vv, const_map, param_types)
                    else:
                        nv = _fold_const_selects(vv, inner_cm, inner_pt)
                    if nv is not vv:
                        if out is None:
                            out = synth_ir.shallow_copy(node)
                        out[kk] = nv
            return node if out is None else out
    if const_map and k == "GenerateBlock":
        mems = node.get("members")
        shadow = set()
        if isinstance(mems, list):
            shadow |= ast_decl._gen_direct_decl_names(mems)
            shadow |= {nm for nm, _ in ast_decl._w31_scope_lps(mems)}
        if shadow:
            inner_cm = ast_decl._strip_shadow(const_map, shadow)
            inner_pt = ast_decl._strip_shadow(param_types, shadow)
            out = None
            for kk, vv in node.items():
                if kk in _FOLD_SKIP_KEYS:
                    continue
                if isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                    nv = _fold_const_selects(vv, inner_cm, inner_pt)
                    if nv is not vv:
                        if out is None:
                            out = synth_ir.shallow_copy(node)
                        out[kk] = nv
            return node if out is None else out
    out = None
    for kk, vv in node.items():
        if kk in _FOLD_SKIP_KEYS:
            continue
        if isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
            nv = _fold_const_selects(vv, const_map, param_types)
            if nv is not vv:
                if out is None:
                    out = synth_ir.shallow_copy(node)
                out[kk] = nv
    return node if out is None else out


def _strip_shadow_unroll(ucm, names):
    """Apply _strip_shadow across None, a single unroll dict, or a sequence of dicts."""
    if ucm is None or not names:
        return ucm
    if isinstance(ucm, dict):
        return ast_decl._strip_shadow(ucm, names) or {}
    return tuple(None if cm is None else (ast_decl._strip_shadow(cm, names) or {}) for cm in ucm)


def _bind_unroll_var(ucm, var, val):
    """Bind loop variable var=val across None, a single unroll dict, or a sequence of dicts."""
    if ucm is None:
        return None
    if isinstance(ucm, dict):
        out = dict(ucm)
        out[var] = val
        return out
    return tuple(None if cm is None else {**cm, var: val} for cm in ucm)


def _merge_unroll_dict(ucm, extra):
    """Overlay dict `extra` onto None, a single unroll dict, or a sequence of dicts."""
    if ucm is None or not extra:
        return ucm
    if isinstance(ucm, dict):
        out = dict(ucm)
        out.update(extra)
        return out
    return tuple(None if cm is None else {**cm, **extra} for cm in ucm)


def _active_stripped_params(const_map, unroll_const_map):
    """Return unshadowed parameter names present in unroll_const_map but missing from const_map."""
    if unroll_const_map is None:
        return ()
    cands = (unroll_const_map,) if isinstance(unroll_const_map, dict) else unroll_const_map
    cm = const_map or ()
    stripped = {
        k
        for d in cands
        if isinstance(d, synth_ir.AST_NODE_TYPES)
        for k in d
        if k not in cm
    }
    if not stripped:
        return ()
    out_slot = fo4_state._PARAM_SYM_OUT[0]
    if out_slot is not None and out_slot[2]:
        stripped -= out_slot[2].keys()
    return stripped


def _record_folded_select_reads(node, _visited=None):
    """Record read signal keys whose selector AST carries a folded identifier-bearing literal."""
    fout = fo4_state._FOLDED_READS_OUT[0]
    if fout is None or not isinstance(node, synth_ir.AST_NODE_TYPES):
        return
    for sn in _collect_folded_select_signals(node, _visited=_visited):
        if '[' in sn and not sn.endswith("_dpin"):
            fout.add(sn)


def _record_param_sym_reads(node, const_map, unroll_const_map, _visited_fold=None, _visited_ident=None, _visited_sig=None):
    """Record folded-select reads and stripped-param symbolic reads from `node`."""
    if not isinstance(node, synth_ir.AST_NODE_TYPES):
        return
    _record_folded_select_reads(node, _visited=_visited_fold)
    out_slot = fo4_state._PARAM_SYM_OUT[0]
    if out_slot is None or unroll_const_map is None:
        return
    stripped = _active_stripped_params(const_map, unroll_const_map)
    if not stripped:
        return
    read_set = out_slot[1]
    for sn in _collect_select_ident_signals(node, stripped, _visited=_visited_ident):
        if '[' in sn:
            read_set.add(sn)
    for sn in extract_signals(node, _visited=_visited_sig):
        if '[' in sn and fo4_state.bracket_uses_any_ident(sn, stripped):
            read_set.add(sn)


def _record_param_sym_lhs(lhs_name, rhs, const_map, unroll_const_map, is_ff=False, lhs_node=None):
    """Record stripped-param symbolic LHS writes (non-FF) and RHS reads (always)."""
    is_struct_ret = isinstance(rhs, synth_ir.AST_NODE_TYPES) and rhs.get("kind") == "InlinedStructReturn"
    if is_struct_ret:
        _vf = set()
        _vi = set()
        _vs = set()
        for _fn in rhs.get("fields", {}).values():
            _record_param_sym_reads(
                _fn, const_map, unroll_const_map,
                _visited_fold=_vf, _visited_ident=_vi, _visited_sig=_vs,
            )
    else:
        _record_param_sym_reads(rhs, const_map, unroll_const_map)
    out_slot = fo4_state._PARAM_SYM_OUT[0]
    if out_slot is None or unroll_const_map is None or is_ff:
        return
    stripped = _active_stripped_params(const_map, unroll_const_map)
    if not stripped:
        return
    lhs_set = out_slot[0]
    ast_lhs = set(_collect_select_ident_signals(lhs_node, stripped)) if isinstance(lhs_node, synth_ir.AST_NODE_TYPES) else set()
    lhs_uses = bool(
        lhs_name
        and '[' in lhs_name
        and (lhs_name in ast_lhs or fo4_state.bracket_uses_any_ident(lhs_name, stripped))
    )
    if is_struct_ret:
        for _suf in rhs.get("fields", {}):
            _base = lhs_name + ("" if _suf.startswith("[") else ".") + _suf
            if '[' in _base and (lhs_uses or fo4_state.bracket_uses_any_ident(_base, stripped)):
                lhs_set.add(_base)
        if lhs_uses:
            lhs_set.add(lhs_name)
    elif lhs_uses and not lhs_name.endswith("_dpin"):
        lhs_set.add(lhs_name)


def _record_param_sym_inst(node, const_map, unroll_const_map):
    """Record active stripped-param names visible at a HierarchyInstantiation site."""
    out_slot = fo4_state._PARAM_SYM_OUT[0]
    if out_slot is None or unroll_const_map is None or not isinstance(node, synth_ir.AST_NODE_TYPES):
        return
    mod_type = get_base_name(node.get("type", {}))
    if not mod_type:
        return
    stripped = _active_stripped_params(const_map, unroll_const_map)
    inst_map_out = out_slot[3]
    for inst in node.get("instances", ()):
        if not isinstance(inst, synth_ir.AST_NODE_TYPES):
            continue
        inst_name = get_text_safe(inst.get("name"))
        if not inst_name:
            inst_name = get_text_safe(inst.get("decl", {}).get("name"))
        if inst_name:
            inst_map_out.setdefault((inst_name, mod_type), set()).update(stripped)


def _resolve_covering_loop_iters(extractor_fn, node, const_map, unroll_const_map):
    """Resolve loop bounds using covering candidate unroll_const_map when const_map misses.

    Returns an 8-tuple: (*bounds6, ov_iters, opt_info) where opt_info is
    (optional_iters_frozenset, cand_vals_tuple) or None.
    """
    if unroll_const_map is None:
        res = extractor_fn(node, const_map)
        return (*res, None, None)
    base_res = extractor_fn(node, const_map, record_census=False)
    if all(x is not None for x in base_res[:5]):
        extractor_fn(node, const_map, record_census=True)
        return (*base_res, None, None)
    cands = (unroll_const_map,) if isinstance(unroll_const_map, dict) else tuple(unroll_const_map)
    if not cands:
        res = extractor_fn(node, const_map)
        return (*res, None, None)
    max_iter = fo4_state._UNROLL_CAP
    valid_res = []
    vals_list = []
    capped_list = []
    first_reason_res = None
    for cm in cands:
        if cm is None:
            continue
        r = extractor_fn(node, cm, record_census=False)
        if all(x is not None for x in r[:5]):
            vals = []
            cur_i = r[1]
            n = 0
            while n < max_iter and ast_decl._loop_continues(cur_i, r[2], r[3]):
                vals.append(cur_i)
                cur_i += r[4]
                n += 1
            capped = bool(n >= max_iter and ast_decl._loop_continues(cur_i, r[2], r[3]))
            valid_res.append((cm, r))
            vals_list.append(vals)
            capped_list.append(capped)
        elif first_reason_res is None and r[5] is not None:
            first_reason_res = (cm, r)
    if not valid_res:
        if first_reason_res is not None:
            extractor_fn(node, first_reason_res[0], record_census=True)
            return (*first_reason_res[1], None, None)
        res = extractor_fn(node, const_map, record_census=True)
        return (*res, None, None)
    best = max(range(len(valid_res)), key=lambda idx: (capped_list[idx], len(vals_list[idx])))
    best_cm, best_r = valid_res[best]
    extractor_fn(node, best_cm, record_census=True)
    incomplete = len(valid_res) < len(cands)
    if incomplete:
        inter_set = set()
    else:
        inter_set = set(vals_list[0])
        for vs in vals_list[1:]:
            inter_set &= set(vs)
    best_set = set(vals_list[best])
    if capped_list[best] or all(set(vs) <= best_set for vs in vals_list):
        ov_iters = None
        run_vals = vals_list[best]
    else:
        seen = set()
        union_vals = []
        for vs in vals_list:
            for v in vs:
                if v not in seen:
                    seen.add(v)
                    union_vals.append(v)
        steps = [r[4] for _, r in valid_res]
        if all(s > 0 for s in steps):
            union_vals.sort()
        elif all(s < 0 for s in steps):
            union_vals.sort(reverse=True)
        union_capped = len(union_vals) > max_iter
        run_vals = union_vals[:max_iter]
        ov_iters = (run_vals, union_capped)
    opt_iters = frozenset(v for v in run_vals if v not in inter_set)
    cand_vals = tuple(tuple(vs) for vs in vals_list)
    if incomplete and () not in cand_vals:
        cand_vals = cand_vals + ((),)
    opt_info = (opt_iters, cand_vals) if (opt_iters or len(set(cand_vals)) > 1) else None
    return (*best_r, ov_iters, opt_info)


def _for_header_decl_names(for_node):
    """Return all variable names declared by ForVariableDeclaration entries in initializers."""
    names = set()
    if not isinstance(for_node, synth_ir.AST_NODE_TYPES):
        return names
    for init_n in (for_node.get("initializers") or ()):
        if isinstance(init_n, dict) and init_n.get("kind") == "ForVariableDeclaration":
            decl = init_n.get("declarator") or init_n.get("declarators")
            decls = decl if isinstance(decl, list) else [decl] if isinstance(decl, synth_ir.AST_NODE_TYPES) else []
            for d in decls:
                if isinstance(d, dict) and d.get("kind") != "Comma":
                    nm = get_text_safe(d.get("name"))
                    if nm:
                        names.add(nm)
    return names


def _restore_scalar_locals(saved, scalar_env, scalar_decls, scalar_ptypes):
    """Restore outer scalar_env/scalar_decls/scalar_ptypes entries shadowed in a block."""
    for nm, (had_env, old_env, had_decl, had_pt, old_pt) in saved.items():
        if had_env:
            scalar_env[nm] = old_env
        else:
            scalar_env.pop(nm, None)
        if had_decl:
            scalar_decls.add(nm)
        else:
            scalar_decls.discard(nm)
        if had_pt:
            scalar_ptypes[nm] = old_pt
        else:
            scalar_ptypes.pop(nm, None)


def _is_int_scalar_decl_type(type_node):
    """True iff type_node is an un-dimensioned integer scalar (int/integer/shortint/longint/byte)."""
    if not isinstance(type_node, synth_ir.AST_NODE_TYPES):
        return False
    if type_node.get("kind") != "IntType":
        return False
    dims = type_node.get("dimensions")
    return not dims


def _scalar_base_name(nm):
    """Strip bit/field selects to match a tracked scalar base identifier."""
    if not nm:
        return ""
    return nm.split("[", 1)[0].split(".", 1)[0]


def _lhs_written_bases(lhs):
    """Return base signal names written by an assignment LHS (recursing nested concats)."""
    out = []
    stack = [lhs]
    while stack:
        cur = stack.pop()
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            ck = cur.get("kind", "")
            if ck == "ConcatenationExpression":
                for sub in cur.get("expressions") or ():
                    if isinstance(sub, dict) and sub.get("kind") != "Comma":
                        stack.append(sub)
                continue
            if ck == "StreamingConcatenationExpression":
                for sub in cur.get("expressions") or ():
                    if isinstance(sub, dict) and sub.get("kind") != "Comma":
                        stack.append(sub)
                continue
            if ck == "StreamExpression":
                inner = cur.get("expression")
                if isinstance(inner, synth_ir.AST_NODE_TYPES):
                    stack.append(inner)
                continue
            if ck == "ParenthesizedExpression":
                inner = cur.get("expression") or cur.get("expr")
                if isinstance(inner, synth_ir.AST_NODE_TYPES):
                    stack.append(inner)
                continue
            bn = _scalar_base_name(extract_single_name(cur))
            if bn:
                out.append(bn)
    return out


_SUBST_SKIP_KEYS = frozenset((
    "trivia", "operatorToken", "openBrace", "closeBrace",
    "openParen", "closeParen", "openBracket", "closeBracket",
    "comma", "semicolon", "colon", "question", "dot",
))


_POISON_SKIP_KEYS = _SUBST_SKIP_KEYS | frozenset(("identifier", "literal"))


def _eval_const_cond_stmt(stmt, const_map, param_types=None):
    """Evaluate a ConditionalStatement predicate to 0, 1, or None (runtime)."""
    pred = stmt.get("predicate")
    if not isinstance(pred, synth_ir.AST_NODE_TYPES):
        return None
    conds = pred.get("conditions") or []
    if not conds:
        return None
    result = 1
    for c in conds:
        if not isinstance(c, synth_ir.AST_NODE_TYPES):
            return None
        if c.get("kind") not in ("", "ConditionalPattern"):
            return None
        if c.get("matchesClause") is not None or not (set(c.keys()) <= {"kind", "expr"}):
            return None
        expr = c.get("expr")
        v = eval_const_sv_cond(expr, const_map, param_types)
        if v is None:
            return None
        if v == 0:
            result = 0
    return result


def extract_function_decls(mod_json):
    """Walk a ModuleDeclaration JSON and collect FunctionDeclaration nodes."""
    funcs = {}
    def walk(n):
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            if n.get("kind") == "FunctionDeclaration":
                proto = n.get("prototype", {}) or {}
                # Function name is in proto.name (an IdentifierName)
                name_node = proto.get("name", {})
                fname = ""
                if isinstance(name_node, synth_ir.AST_NODE_TYPES):
                    ident = name_node.get("identifier", {})
                    if isinstance(ident, dict):
                        fname = ident.get("text", "")
                    elif name_node.get("text"):
                        fname = name_node.get("text", "")
                if not fname:
                    fname = get_text_safe(name_node)
                # Formal arg names from portList (+ their DECLARATION
                # DEFAULTS -- W19 review fix: an omitted defaulted formal
                # must bind to its default expression, never dangle as a
                # phantom signal billed at declared width)
                formals = []
                defaults = {}
                formal_types = {}
                cur_dir = "input"
                cur_dt = None
                has_mut_port = False
                ports = proto.get("portList", {}) or {}
                for p in ports.get("ports", []) if isinstance(ports, synth_ir.AST_NODE_TYPES) else []:
                    if isinstance(p, synth_ir.AST_NODE_TYPES):
                        _dir = get_text_safe(p.get("direction", "")).strip().lower()
                        _dt = p.get("dataType")
                        _is_explicit_dt = isinstance(_dt, synth_ir.AST_NODE_TYPES) and not (
                            _dt.get("kind") == "ImplicitType" and not (_dt.get("dimensions") or [])
                        )
                        if _dir:
                            cur_dir = _dir
                            cur_dt = _dt if _is_explicit_dt else None
                        elif _is_explicit_dt:
                            cur_dt = _dt
                        _eff_dt = _dt if _is_explicit_dt else cur_dt
                        decl = p.get("declarator", {})
                        if isinstance(decl, synth_ir.AST_NODE_TYPES):
                            nm = get_text_safe(decl.get("name"))
                            if nm:
                                formals.append(nm)
                                if cur_dir in ("output", "inout", "ref"):
                                    has_mut_port = True
                                if (
                                    cur_dir == "input"
                                    and not decl.get("dimensions")
                                    and isinstance(_eff_dt, synth_ir.AST_NODE_TYPES)
                                ):
                                    formal_types[nm] = _eff_dt
                                _ini = decl.get("initializer")
                                if isinstance(_ini, dict) and _ini.get("kind") == "EqualsValueClause":
                                    _ini = _ini.get("expr", {})
                                if isinstance(_ini, synth_ir.AST_NODE_TYPES) and _ini.get("kind"):
                                    defaults[nm] = _ini
                # Body items + return expression. The return may be wrapped in
                # a begin...end block, or use the implicit `fname = expr;`
                # idiom -- pass fname so _find_func_return can recover both.
                items = n.get("items", [])
                for _it in items if isinstance(items, list) else ():
                    if isinstance(_it, dict) and _it.get("kind") == "PortDeclaration":
                        _hdr = _it.get("header")
                        _ndir = get_text_safe(
                            (_hdr.get("direction") if isinstance(_hdr, synth_ir.AST_NODE_TYPES) else None)
                            or _it.get("direction", "")
                        ).strip().lower()
                        if _ndir in ("output", "inout", "ref"):
                            has_mut_port = True
                ret = _find_func_return(items, fname)
                if fname and not fname.startswith("$"):
                    funcs[fname] = {
                        "formals": formals,
                        "items": items,
                        "return_expr": ret,
                        "defaults": defaults,
                        "formal_types": formal_types,
                        "has_mut_port": has_mut_port,
                    }
                return  # do not recurse into the function body for further func_decls
            for v in n.values(): walk(v)
        elif isinstance(n, list):
            for i in n: walk(i)
    walk(mod_json)
    return funcs


def _last_assign_rhs_to(items, target):
    """RHS of the LAST assignment whose lvalue is `target`, scanning the whole
    body (descending into block wrappers). Used to recover the return value of
    a function that uses the SystemVerilog implicit-return idiom
    (`funcname = expr;`) instead of a `return` statement. Returns None if the
    name is never assigned."""
    result = [None]
    def walk(node):
        if isinstance(node, synth_ir.AST_NODE_TYPES):
            k = node.get("kind", "")
            if k == "FunctionDeclaration":
                return  # don't cross into a nested function's body
            expr = node.get("expr") if k == "ExpressionStatement" else (
                node if (k == "AssignmentExpression" or k in _COMPOUND_ASSIGN_OPS) else None)
            if isinstance(expr, synth_ir.AST_NODE_TYPES) and (
                    expr.get("kind") == "AssignmentExpression"
                    or expr.get("kind") in _COMPOUND_ASSIGN_OPS):
                if extract_single_name(expr.get("left", {})) == target:
                    result[0] = expr.get("right")  # keep the last one in body order
            for v in node.values(): walk(v)
        elif isinstance(node, list):
            for it in node: walk(it)
    walk(items)
    return result[0]


def _find_func_return(items, fname=None):
    """Return value for a function body. First scans `items` in order for a
    `return` statement, descending into plain block wrappers (begin...end /
    fork...join) -- real RTL frequently wraps the body in a block, and a
    top-level-only scan would miss the return, leaving return_expr=None so the
    call never inlines. Does NOT descend into conditionals / loops, preserving
    the original "first top-level return" semantics for early-return functions.

    Fallback: if there is no `return` statement and `fname` is given, use the
    RHS of the last `fname = expr;` assignment -- the SystemVerilog
    implicit-return idiom. The body inliner resolves the local-variable chain
    that RHS depends on via local_vars before the final substitution."""
    def _scan(items):
        if not isinstance(items, list):
            items = [items] if isinstance(items, synth_ir.AST_NODE_TYPES) else []
        for it in items:
            if not isinstance(it, synth_ir.AST_NODE_TYPES): continue
            k = it.get("kind", "")
            if k == "ReturnStatement":
                return it.get("returnValue")
            if k in ("SequentialBlockStatement", "ParallelBlockStatement"):
                r = _scan(it.get("items", []) or [])
                if r is not None:
                    return r
        return None
    ret = _scan(items)
    if ret is not None:
        return ret
    if fname:
        return _last_assign_rhs_to(items, fname)
    return None


_PLAIN_NAME_KINDS = frozenset((
    "IdentifierName",
    "IdentifierSelectName",
    "ScopedName",
    "MemberAccessExpression",
    "ElementSelectExpression",
))


_PROPAGATED_DUNDERS = frozenset(("__capped", "__decl_width", "__decl_type"))


def _copy_dunders(src, dst):
    """Return a dict copy of `dst` carrying propagatable `__`-prefixed keys from `src`."""
    if not isinstance(src, synth_ir.AST_NODE_TYPES) or not isinstance(dst, synth_ir.AST_NODE_TYPES):
        return dst
    dunders = {k: v for k, v in src.items() if k in _PROPAGATED_DUNDERS}
    if not dunders:
        return dst
    out = synth_ir.shallow_copy(dst)
    out.update(dunders)
    return out


def _packed_dims_product(dims_node, const_map):
    """Return product of packed RangeDimensionSpecifier widths, or None when unresolved."""
    if not dims_node:
        return 1
    mult = 1
    for dim in dims_node:
        if not isinstance(dim, synth_ir.AST_NODE_TYPES):
            return None
        spec = dim.get("specifier")
        sel = spec.get("selector") if isinstance(spec, dict) and spec.get("kind") == "RangeDimensionSpecifier" else None
        if not isinstance(sel, dict) or sel.get("kind") not in ("SimpleRangeSelect", "RangeSelect"):
            return None
        hi = _eval_const_int(sel.get("left"), const_map)
        lo = _eval_const_int(sel.get("right"), const_map)
        if hi is None or lo is None:
            return None
        w = abs(hi - lo) + 1
        if w <= 0 or w > 4096:
            return None
        mult *= w
        if mult > 65536:
            return None
    return mult


def _packed_selectors_product(selectors, const_map):
    """Return product of packed ElementSelect SimpleRangeSelect/RangeSelect widths, or None."""
    if not selectors:
        return 1
    mult = 1
    for s in selectors:
        sel = s.get("selector") if s.get("kind") == "ElementSelect" else s
        if not isinstance(sel, dict) or sel.get("kind") not in ("SimpleRangeSelect", "RangeSelect"):
            return None
        hi = _eval_const_int(sel.get("left"), const_map)
        lo = _eval_const_int(sel.get("right"), const_map)
        if hi is None or lo is None:
            return None
        w = abs(hi - lo) + 1
        if w <= 0 or w > 4096:
            return None
        mult *= w
        if mult > 65536:
            return None
    return mult


def _extract_decl_packed_meta(type_node, const_map=None, _depth=0):
    """Return (decl_width_int_or_None, decl_type_tuple_or_None) for a packed SV type."""
    if _depth > 8 or not isinstance(type_node, synth_ir.AST_NODE_TYPES):
        return (None, None)
    tk = type_node.get("kind", "")
    dims = type_node.get("dimensions") or []
    builtin_w = {
        "IntType": 32,
        "IntegerType": 32,
        "ShortIntType": 16,
        "LongIntType": 64,
        "ByteType": 8,
    }
    if tk in builtin_w:
        mult = _packed_dims_product(dims, const_map)
        return (builtin_w[tk] * mult, None) if mult is not None else (None, None)
    if tk in ("LogicType", "BitType", "RegType", "ImplicitType"):
        if tk == "ImplicitType" and not dims:
            return (None, None)
        mult = _packed_dims_product(dims, const_map)
        return (mult, None) if (mult is not None and mult > 0) else (None, None)
    if tk == "NamedType":
        tname = ast_decl._r3_type_name(type_node)
        mult = _packed_dims_product(dims, const_map)
        smult = _packed_selectors_product(ast_decl._named_type_packed_selectors(type_node), const_map)
        if tname and mult is not None and mult > 0 and smult is not None and smult > 0:
            return (None, (fo4_state._CUR_MODULE[0] or "", tname, mult * smult))
        return (None, None)
    if tk in ("StructType", "UnionType"):
        mult = _packed_dims_product(dims, const_map)
        if mult is None or mult <= 0:
            return (None, None)
        total = 0
        mx = 0
        members = type_node.get("members") or ()
        for mem in members:
            if not isinstance(mem, synth_ir.AST_NODE_TYPES):
                continue
            mtype = mem.get("dataType") or mem.get("type")
            mw, mt = _extract_decl_packed_meta(mtype, const_map, _depth + 1)
            if mw is None or mt is not None:
                return (None, None)
            decls = mem.get("declarators") or ()
            cnt = 0
            for d in decls:
                if not isinstance(d, dict) or d.get("kind") == "Comma":
                    continue
                if d.get("dimensions"):
                    return (None, None)
                cnt += 1
            if cnt == 0:
                cnt = 1
            total += mw * cnt
            if mw > mx:
                mx = mw
        base = mx if tk == "UnionType" else total
        return (base * mult, None) if base > 0 else (None, None)
    return (None, None)


def _stamp_decl_meta_on_node(node, meta, nonfold_ids=None, no_inv_ids=None, dag_budget=None):
    """Non-mutatingly attach `__decl_width` / `__decl_type` from `meta` onto dict `node`."""
    if not isinstance(node, synth_ir.AST_NODE_TYPES) or not meta:
        return node
    dw, dt = meta
    if dw is None and dt is None:
        return node
    if (dw is None or node.get("__decl_width") == dw) and (dt is None or node.get("__decl_type") == dt):
        return node
    out = synth_ir.shallow_copy(node)
    if dw is not None:
        out["__decl_width"] = dw
    if dt is not None:
        out["__decl_type"] = dt
    old_id = id(node)
    new_id = id(out)
    if nonfold_ids is not None and old_id in nonfold_ids:
        nonfold_ids[new_id] = out
    if no_inv_ids is not None and old_id in no_inv_ids:
        no_inv_ids[new_id] = out
    if dag_budget is not None:
        old_dm = dag_budget[4].get(old_id)
        if old_dm is not None and old_dm[0] is node:
            dag_budget[4][new_id] = (out, old_dm[1], old_dm[2])
    return out


def _r3_lookup_type_ast(tname, mod):
    """Look up `_R3_TYPES` entry for `tname` (module scope then `<packages>`), following aliases."""
    cur_name = tname
    for _ in range(9):
        if not cur_name:
            return None
        entry = None
        for sc in (mod, "<packages>"):
            if not sc:
                continue
            cand = fo4_state._R3_TYPES.get(sc, {}).get(cur_name)
            if cand is not None:
                entry = cand
                break
        if entry is None:
            return None
        if entry.get("k") != "alias":
            return entry
        nxt = entry.get("base")
        if not nxt:
            return entry
        cur_name = nxt
    return None


def _r3_type_is_union(decl_type):
    """True iff `decl_type = (mod, tname, mult)` resolves to a union in `_R3_TYPES`."""
    if not (isinstance(decl_type, tuple) and len(decl_type) == 3):
        return False
    mod, tname, _ = decl_type
    entry = _r3_lookup_type_ast(tname, mod)
    return bool(entry is not None and entry.get("k") == "union")


def _r3_member_decl_meta(decl_type, m_tag):
    """Resolve `(decl_width, decl_type_tuple, is_union)` for dotted member `m_tag`."""
    if not m_tag or not (isinstance(decl_type, tuple) and len(decl_type) == 3):
        return (None, None, False)
    mod, tname, _ = decl_type
    cur_t = _r3_lookup_type_ast(tname, mod)
    if cur_t is None:
        return (None, None, False)
    segs = [s for s in m_tag.split(".") if s]
    for idx, seg in enumerate(segs):
        if cur_t is None or cur_t.get("k") not in ("struct", "union"):
            return (None, None, False)
        me = (cur_t.get("members") or {}).get(seg)
        if me is None:
            return (None, None, False)
        dims, upd, next_tn = me
        if upd > 0:
            return (None, None, False)
        mult = None
        if dims is not None:
            mult = 1
            for d in dims:
                try:
                    mult *= int(d)
                except Exception:
                    mult = None
                    break
        if idx == len(segs) - 1:
            if next_tn:
                nt = _r3_lookup_type_ast(next_tn, mod)
                is_u = bool(nt is not None and nt.get("k") == "union")
                return (None, (mod, next_tn, mult if (mult is not None and mult > 0) else 1), is_u)
            return (mult if (mult is not None and mult > 0) else None, None, False)
        if not next_tn:
            return (None, None, False)
        cur_t = _r3_lookup_type_ast(next_tn, mod)
    return (None, None, False)


def _is_union_node(node):
    """True iff AST dict `node` carries union type metadata."""
    return isinstance(node, synth_ir.AST_NODE_TYPES) and (
        bool(node.get("__decl_is_union")) or _r3_type_is_union(node.get("__decl_type"))
    )


def _extract_nonconst_sel_exprs(node_or_list):
    """Extract non-constant selector index expressions from AST selector nodes."""
    out = []
    stack = [node_or_list]
    visited = set()
    while stack:
        cur = stack.pop()
        if isinstance(cur, list):
            for it in reversed(cur):
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
            continue
        if not isinstance(cur, synth_ir.AST_NODE_TYPES):
            continue
        cid = id(cur)
        if cid in visited:
            continue
        visited.add(cid)
        ck = cur.get("kind", "")
        if ck in ("ElementSelect", "BitSelect"):
            inner = cur.get("expr") or cur.get("selector")
            if isinstance(inner, synth_ir.AST_NODE_TYPES):
                ik = inner.get("kind", "")
                if ik in ("BitSelect", "AscendingRangeSelect", "DescendingRangeSelect",
                          "SimpleRangeSelect", "RangeSelect"):
                    stack.append(inner)
                elif _eval_const_int(inner) is None:
                    out.append(inner)
        elif ck in ("AscendingRangeSelect", "DescendingRangeSelect",
                    "SimpleRangeSelect", "RangeSelect"):
            for side in ("left", "right"):
                ep = cur.get(side)
                if isinstance(ep, synth_ir.AST_NODE_TYPES) and _eval_const_int(ep) is None:
                    out.append(ep)
        elif ck == "IdentifierSelectName":
            sels = cur.get("selectors")
            if isinstance(sels, list):
                stack.append(sels)
        elif ck in ("ScopedName", "ClassScopedName"):
            r = cur.get("right")
            l = cur.get("left")
            if isinstance(r, synth_ir.AST_NODE_TYPES):
                stack.append(r)
            if isinstance(l, synth_ir.AST_NODE_TYPES):
                stack.append(l)
        elif ck == "ElementSelectExpression":
            sel = cur.get("selector")
            if isinstance(sel, synth_ir.AST_NODE_TYPES):
                stack.append(sel)
            base = cur.get("left") or cur.get("value") or cur.get("expr")
            if isinstance(base, synth_ir.AST_NODE_TYPES):
                stack.append(base)
    return out


def _apply_select_to_expr(actual, subst_sels, template_node, share_refs):
    """Apply substituted selectors to `actual` when replacing an IdentifierSelectName base."""
    if not isinstance(actual, synth_ir.AST_NODE_TYPES):
        return actual
    ak = actual.get("kind", "")
    if ak == "IdentifierName":
        actual_ident = actual.get("identifier", {})
        actual_name = actual_ident.get("text", "") if isinstance(actual_ident, dict) else ""
        if actual_name:
            new_node = copy.deepcopy(template_node)
            new_node["identifier"] = {"kind": "Identifier", "text": actual_name}
            new_node["selectors"] = subst_sels
            # W23-LOOPFORM round-4 fix 3: `new_node` is a deepcopy of
            # the ORIGINAL select node (`node`), never of `actual` --
            # any `__`-prefixed marker stamped on `actual` (e.g. the
            # fn-inline unroller's `__capped=<site>`) was silently
            # dropped here. Copy every dunder-prefixed key from
            # `actual` onto the rebuilt node so a capped return value
            # selected with `t[3:0]` keeps carrying its stamp.
            for _dk, _dv in actual.items():
                if _dk in _PROPAGATED_DUNDERS:
                    new_node[_dk] = _dv
            return new_node
    if ak == "ArtificialCoverMax":
        new_arms = [
            _apply_select_to_expr(arm, subst_sels, template_node, share_refs)
            for arm in (actual.get("arms") or ())
        ]
        _res = synth_ir.ArtificialCoverMax(
            provenance=synth_ir.Provenance.COVER_SUBKEYS,
            arms=new_arms,
        )
        if actual.get("loop_conds"):
            _res.loop_conds = actual["loop_conds"]
        return _copy_dunders(actual, _res)
    base_val = actual if share_refs else copy.deepcopy(actual)
    return _copy_dunders(actual, synth_ir.ArtificialExprSelect(
        provenance=synth_ir.Provenance.EXPR_SELECT,
        expr=base_val,
        selectors=subst_sels,
    ))


def _extract_member_tag_and_sels(right_node):
    """Extract (dotted_member_tag, selector_list) from a member-position AST node."""
    if not isinstance(right_node, synth_ir.AST_NODE_TYPES):
        return (get_text_safe(right_node), [])
    rk = right_node.get("kind", "")
    if rk == "IdentifierName":
        return (get_text_safe(right_node.get("identifier", {})), [])
    if rk == "IdentifierSelectName":
        return (
            get_text_safe(right_node.get("identifier", {})),
            list(right_node.get("selectors") or ()),
        )
    if rk == "ScopedName":
        lt, ls = _extract_member_tag_and_sels(right_node.get("left"))
        rt, rs = _extract_member_tag_and_sels(right_node.get("right"))
        tag = f"{lt}.{rt}" if (lt and rt) else (lt or rt)
        return (tag, ls + rs)
    return (get_node_name(right_node) or get_text_safe(right_node), [])


def _apply_member_to_expr(new_left, new_right, template_node, share_refs, is_member_access=False, allow_plain_scoped=True):
    """Apply a member access to `new_left`, distributing over ArtificialCoverMax."""
    if not isinstance(new_left, synth_ir.AST_NODE_TYPES):
        return new_left
    lk = new_left.get("kind", "")
    if lk in _PLAIN_NAME_KINDS and allow_plain_scoped:
        if is_member_access:
            out = synth_ir.shallow_copy(template_node)
            for key in ("value", "expression", "expr", "left"):
                if key in out:
                    out[key] = new_left
                    break
            if isinstance(new_right, synth_ir.AST_NODE_TYPES):
                out["name"] = copy.deepcopy(new_right)
            return out
        out = synth_ir.shallow_copy(template_node)
        out["left"] = new_left
        out["right"] = new_right
        return out
    if lk == "ArtificialCoverMax" and not _is_union_node(new_left):
        new_arms = [
            _apply_member_to_expr(
                arm, new_right, template_node, share_refs,
                is_member_access=is_member_access, allow_plain_scoped=allow_plain_scoped,
            )
            for arm in (new_left.get("arms") or ())
        ]
        _res = synth_ir.ArtificialCoverMax(
            provenance=synth_ir.Provenance.COVER_SUBKEYS,
            arms=new_arms,
        )
        if new_left.get("loop_conds"):
            _res.loop_conds = new_left["loop_conds"]
        return _copy_dunders(new_left, _res)
    if lk == "InlinedStructReturn":
        m_tag, m_sels = _extract_member_tag_and_sels(new_right)
        fields = new_left.get("fields") or {}
        full_m = get_node_name(new_right) if isinstance(new_right, synth_ir.AST_NODE_TYPES) else ""
        _is_union = _is_union_node(new_left)
        _has_u_sibling = False
        if _is_union and m_tag and fields:
            _p_dot = m_tag + "."
            _p_brk = m_tag + "["
            _has_u_sibling = any(
                fk != full_m and fk != m_tag
                and not fk.startswith(_p_dot) and not fk.startswith(_p_brk)
                for fk in fields
            )
        if not _has_u_sibling:
            if full_m and full_m in fields:
                fval = fields[full_m]
                return _copy_dunders(new_left, fval if share_refs else copy.deepcopy(fval))
            if m_tag in fields:
                fval = fields[m_tag]
                if m_sels:
                    return _copy_dunders(new_left, _apply_select_to_expr(fval, m_sels, new_right, share_refs))
                return _copy_dunders(new_left, fval if share_refs else copy.deepcopy(fval))
            if m_tag:
                p_dot = m_tag + "."
                p_brk = m_tag + "["
                sub_dot = {
                    fk[len(p_dot):]: (fv if share_refs else copy.deepcopy(fv))
                    for fk, fv in fields.items()
                    if fk.startswith(p_dot)
                }
                sub_brk = [fk for fk in fields if fk.startswith(p_brk)]
                base_e = new_left.get("base_expr")
                if sub_dot and not m_sels and not sub_brk:
                    sub_isr = synth_ir.InlinedStructReturn(
                        provenance=synth_ir.Provenance.SUBST_STRUCT,
                        base=f"{new_left.get('base', '')}.{m_tag}",
                        fields=sub_dot,
                    )
                    if isinstance(base_e, synth_ir.AST_NODE_TYPES):
                        sub_isr["base_expr"] = _project_dotted_member(base_e, m_tag, share_refs)
                    out_sub = _copy_dunders(new_left, sub_isr)
                    if out_sub is sub_isr:
                        out_sub = synth_ir.shallow_copy(sub_isr)
                    out_sub.pop("__decl_width", None)
                    out_sub.pop("__decl_type", None)
                    out_sub.pop("__decl_is_union", None)
                    _mw, _mt, _mu = _r3_member_decl_meta(new_left.get("__decl_type"), m_tag)
                    if _mw is not None:
                        out_sub["__decl_width"] = _mw
                    if _mt is not None:
                        out_sub["__decl_type"] = _mt
                    if _mu:
                        out_sub["__decl_is_union"] = True
                    return out_sub
                if not sub_dot and not sub_brk:
                    if not (_is_union and fields):
                        if isinstance(base_e, synth_ir.AST_NODE_TYPES):
                            return _copy_dunders(
                                new_left,
                                _apply_member_to_expr(
                                    base_e, new_right, template_node, share_refs,
                                    is_member_access=is_member_access, allow_plain_scoped=allow_plain_scoped,
                                ),
                            )
                        return _copy_dunders(
                            new_left,
                            {"kind": "IntegerLiteralExpression", "literal": {"kind": "IntegerLiteral", "text": "0"}},
                        )
    if lk == "AssignmentPatternExpression":
        m_tag, m_sels = _extract_member_tag_and_sels(new_right)
        pat = new_left.get("pattern")
        if (m_tag and "." not in m_tag and isinstance(pat, synth_ir.AST_NODE_TYPES)
                and pat.get("kind") == "StructuredAssignmentPattern"):
            for item in (pat.get("items") or ()):
                if not isinstance(item, dict) or item.get("kind") != "AssignmentPatternItem":
                    continue
                k_node = item.get("key")
                k_txt = get_text_safe(k_node.get("identifier", {})) if isinstance(k_node, synth_ir.AST_NODE_TYPES) else ""
                if k_txt == m_tag and isinstance(item.get("expr"), synth_ir.AST_NODE_TYPES):
                    fval = item["expr"]
                    if m_sels:
                        return _copy_dunders(new_left, _apply_select_to_expr(fval, m_sels, new_right, share_refs))
                    return _copy_dunders(new_left, fval if share_refs else copy.deepcopy(fval))
    m_tag, m_sels = _extract_member_tag_and_sels(new_right)
    if lk == "ArtificialExprMember" and not new_left.get("selectors"):
        prev_tag = (new_left.get("member_tag") or {}).get("text", "")
        combined_tag = f"{prev_tag}.{m_tag}" if (prev_tag and m_tag) else (prev_tag or m_tag)
        inner_e = new_left.get("expr")
        res = synth_ir.ArtificialExprMember(
            provenance=synth_ir.Provenance.EXPR_MEMBER,
            expr=inner_e if share_refs else copy.deepcopy(inner_e),
            member_tag=synth_ir.ArtificialTag(
                provenance=synth_ir.Provenance.SYNTH_TAG,
                text=combined_tag,
            ),
        )
        if m_sels:
            res.selectors = m_sels
        return _copy_dunders(new_left, res)
    base_val = new_left if share_refs else copy.deepcopy(new_left)
    res = synth_ir.ArtificialExprMember(
        provenance=synth_ir.Provenance.EXPR_MEMBER,
        expr=base_val,
        member_tag=synth_ir.ArtificialTag(
            provenance=synth_ir.Provenance.SYNTH_TAG,
            text=m_tag,
        ),
    )
    if m_sels:
        res.selectors = m_sels
    return _copy_dunders(new_left, res)


def _project_dotted_member(val, dotted_tag, share_refs):
    """Apply each dotted segment of `dotted_tag` sequentially onto `val`."""
    cur = val
    for seg in dotted_tag.split("."):
        if not seg:
            continue
        cur = _apply_member_to_expr(
            cur,
            {"kind": "IdentifierName", "identifier": {"kind": "Identifier", "text": seg}},
            {"kind": "ScopedName"},
            share_refs=share_refs,
            is_member_access=False,
            allow_plain_scoped=False,
        )
    return cur


def _has_shadow_prefix(base_k, rel_tag, vmap):
    """Return True if any dotted prefix along `rel_tag` under `base_k` (inclusive) is in `vmap`."""
    cur_k = base_k
    for seg in rel_tag.split("."):
        if not seg:
            continue
        cur_k = f"{cur_k}.{seg}"
        if cur_k in vmap:
            return True
    return False


def _member_position_guard(node, var_map, share_refs=False, nonfold_ids=None):
    """W19 item 1 (ruled): a MEMBER-NAME position (the RIGHT leg of a
    ScopedName, the `name` of a MemberAccessExpression) names a field of
    the LEFT's type -- it is NEVER a reference to a function local or
    formal, so it must NEVER be substituted. The pre-W19 generic tail
    recursed into these positions and replaced any leaf whose name
    collided with a local: an uninitialized local's placeholder
    (IntegerLiteral "0") minted `pkt_entry.0` (a minted-dotted artefact),
    an initialized one minted `pkt_entry.rr`. SELECTOR INDICES inside the member position stay
    substitutable (`s.arr[i]` -- i is a real loop-var reference)."""
    if not isinstance(node, synth_ir.AST_NODE_TYPES): return node
    k = node.get("kind", "")
    if k == "IdentifierName":
        return copy.deepcopy(node)                      # member leaf: keep
    if k == "IdentifierSelectName":
        out = copy.deepcopy(node)                       # keep the identifier
        out["selectors"] = [_substitute_idents(sel, var_map, share_refs=share_refs, nonfold_ids=nonfold_ids)
                            for sel in node.get("selectors", [])]
        return out
    # Anything else (nested ScopedName etc.): normal walk -- its own
    # member positions are protected by the ScopedName/MemberAccess
    # branches below.
    return _substitute_idents(node, var_map, share_refs=share_refs, nonfold_ids=nonfold_ids)


def _has_sized_or_based_lit(node):
    """True iff subtree contains a sized/based or unbased-unsized SV literal."""
    stack = [node]
    seen = set()
    while stack:
        cur = stack.pop()
        cid = id(cur)
        if cid in seen:
            continue
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            seen.add(cid)
            k = cur.get("kind", "")
            if k in ("IntegerVectorExpression", "UnbasedUnsizedLiteralExpression"):
                return True
            if k == "IntegerLiteralExpression":
                lit = cur.get("literal", {})
                txt = lit.get("text", "") if isinstance(lit, dict) else str(lit)
                if "'" in txt:
                    return True
            for v in cur.values():
                if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(v)
        elif isinstance(cur, list):
            seen.add(cid)
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
    return False


_NEVER_FOLD_KINDS = frozenset((
    "IdentifierName",
    "IdentifierSelectName",
    "ScopedName",
    "ClassScopedName",
    "MemberAccessExpression",
    "ElementSelectExpression",
    "ArtificialCoverMax",
    "ArtificialMux",
    "ArtificialExprSelect",
    "ArtificialExprMember",
    "ArtificialSeqGraph",
    "ArtificialSsaSlot",
    "ConcatenationExpression",
    "MultipleConcatenationExpression",
    "AssignmentPatternExpression",
    "StreamingConcatenationExpression",
))


_ALWAYS_NONCONST_KINDS = _NEVER_FOLD_KINDS - frozenset(("IdentifierName",))


def _expr_proven_nonconst(node, cm_keys, nc_set):
    """Iterative structural proof that `_eval_select_index(node, cm, ...)` must return None
    for any `cm` whose key set is a subset of `cm_keys`. Caches proven nodes in `nc_set`."""
    if not isinstance(node, synth_ir.AST_NODE_TYPES):
        return False
    if id(node) in nc_set:
        return True
    frames = [(0, node)]
    res_stack = []
    seen = set()
    while frames:
        st, cur = frames.pop()
        if st == 0:
            if not isinstance(cur, synth_ir.AST_NODE_TYPES):
                res_stack.append(False)
                continue
            cid = id(cur)
            if cid in nc_set:
                res_stack.append(True)
                continue
            if cid in seen:
                res_stack.append(False)
                continue
            seen.add(cid)
            k = cur.get("kind", "")
            if k in _ALWAYS_NONCONST_KINDS:
                nc_set[cid] = cur
                res_stack.append(True)
                continue
            if k == "IdentifierName":
                ident = cur.get("identifier", {})
                nm = ident.get("text", "") if isinstance(ident, dict) else ""
                in_cm = nm in cm_keys or ("." in nm and nm.rsplit(".", 1)[-1] in cm_keys)
                if not in_cm:
                    nc_set[cid] = cur
                    res_stack.append(True)
                else:
                    res_stack.append(False)
                continue
            if k in ("ParenthesizedExpression", "ConditionalPattern", "SimplePropertyExpr", "SimpleSequenceExpr"):
                inner = cur.get("expression") or cur.get("expr")
                frames.append((1, (cur, cid, "any", 1)))
                frames.append((0, inner))
            elif k == "CastExpression":
                inner = cur.get("expression") or cur.get("expr") or cur.get("right")
                frames.append((1, (cur, cid, "any", 1)))
                frames.append((0, inner))
            elif k == "SignedCastExpression":
                inner = cur.get("inner") or cur.get("expression") or cur.get("expr")
                frames.append((1, (cur, cid, "any", 1)))
                frames.append((0, inner))
            elif k == "ConditionalPredicate":
                conds = cur.get("conditions") or ()
                if len(conds) == 1 and isinstance(conds[0], synth_ir.AST_NODE_TYPES):
                    frames.append((1, (cur, cid, "any", 1)))
                    frames.append((0, conds[0]))
                else:
                    res_stack.append(False)
            elif k == "ConditionalExpression":
                frames.append((1, (cur, cid, "cond", 3)))
                frames.append((0, cur.get("right")))
                frames.append((0, cur.get("left")))
                frames.append((0, cur.get("predicate")))
            elif isinstance(cur.get("operand"), synth_ir.AST_NODE_TYPES) and cur.get("left") is None and cur.get("right") is None:
                frames.append((1, (cur, cid, "any", 1)))
                frames.append((0, cur.get("operand")))
            elif isinstance(cur.get("left"), synth_ir.AST_NODE_TYPES) and isinstance(cur.get("right"), synth_ir.AST_NODE_TYPES):
                l, r = cur.get("left"), cur.get("right")
                if id(l) in nc_set or id(r) in nc_set:
                    nc_set[cid] = cur
                    res_stack.append(True)
                else:
                    frames.append((1, (cur, cid, "any", 2)))
                    frames.append((0, r))
                    frames.append((0, l))
            else:
                res_stack.append(False)
        else:
            cur, cid, mode, nch = cur
            parts = res_stack[len(res_stack) - nch:]
            del res_stack[len(res_stack) - nch:]
            proved = (parts[0] or (parts[1] and parts[2])) if mode == "cond" else any(parts)
            if proved:
                nc_set[cid] = cur
            res_stack.append(proved)
    return bool(res_stack and res_stack[-1])


def _resolve_lhs_target(lhs, var_map, share_refs=True, nonfold_ids=None):
    """Preserve base variable/field identifiers while substituting selector index expressions."""
    if not isinstance(lhs, synth_ir.AST_NODE_TYPES):
        return lhs
    lk = lhs.get("kind", "")
    if lk == "IdentifierName":
        return lhs
    if lk == "IdentifierSelectName":
        out = dict(lhs)
        out["selectors"] = [
            _substitute_idents(s, var_map, share_refs=share_refs, nonfold_ids=nonfold_ids)
            for s in (lhs.get("selectors") or ())
        ]
        return out
    if lk == "ScopedName":
        out = dict(lhs)
        if isinstance(lhs.get("left"), synth_ir.AST_NODE_TYPES):
            out["left"] = _resolve_lhs_target(lhs["left"], var_map, share_refs=share_refs, nonfold_ids=nonfold_ids)
        if isinstance(lhs.get("right"), synth_ir.AST_NODE_TYPES):
            out["right"] = _member_position_guard(lhs["right"], var_map, share_refs=share_refs, nonfold_ids=nonfold_ids)
        return out
    if lk == "MemberAccessExpression":
        out = dict(lhs)
        for key in ("value", "expression", "expr", "left"):
            if key in out and isinstance(out[key], synth_ir.AST_NODE_TYPES):
                out[key] = _resolve_lhs_target(out[key], var_map, share_refs=share_refs, nonfold_ids=nonfold_ids)
                break
        return out
    if lk == "ConcatenationExpression":
        out = dict(lhs)
        out["expressions"] = [
            _resolve_lhs_target(e, var_map, share_refs=share_refs, nonfold_ids=nonfold_ids)
            if isinstance(e, synth_ir.AST_NODE_TYPES) else e
            for e in (lhs.get("expressions") or ())
        ]
        return out
    if lk == "ParenthesizedExpression":
        out = dict(lhs)
        for key in ("expression", "expr"):
            if key in out and isinstance(out[key], synth_ir.AST_NODE_TYPES):
                out[key] = _resolve_lhs_target(out[key], var_map, share_refs=share_refs, nonfold_ids=nonfold_ids)
                break
        return out
    return lhs


def _extract_lhs_targets(lhs_sub):
    """Return ordered unique assignment target names for simple or concatenated LHS."""
    out = []
    seen = set()

    def _walk(cur):
        if not isinstance(cur, synth_ir.AST_NODE_TYPES):
            return
        ck = cur.get("kind", "")
        if ck == "Comma":
            return
        if ck == "ParenthesizedExpression":
            inner = cur.get("expression") or cur.get("expr")
            if isinstance(inner, synth_ir.AST_NODE_TYPES):
                _walk(inner)
            return
        if ck == "ConcatenationExpression":
            for el in cur.get("expressions") or ():
                if isinstance(el, synth_ir.AST_NODE_TYPES):
                    _walk(el)
            return
        nm = extract_single_name(cur)
        if nm and nm not in seen:
            seen.add(nm)
            out.append(nm)

    _walk(lhs_sub)
    return out


def _overlapping_local_sub_keys(full_cand, sub_keys):
    """Return sorted local sub-keys in `sub_keys` overlapping `full_cand`."""
    if not full_cand or not sub_keys:
        return []
    p_brk = full_cand + "["
    p_dot = full_cand + "."
    sib_set = set(fo4_state.opt_overlapping_siblings(full_cand, sub_keys))
    out = []
    for sk in sub_keys:
        if (sk.startswith(p_brk) or sk.startswith(p_dot) or sk in sib_set
                or (fo4_state.has_symbolic_bracket(sk)
                    and fo4_state.sym_key_may_alias(full_cand, sk, ext_part_sel=False))):
            out.append(sk)
    return out


def _selector_has_range(sels):
    """True iff any selector wraps a part/range select."""
    for s in sels or ():
        if not isinstance(s, synth_ir.AST_NODE_TYPES):
            continue
        inner = s.get("selector", s) if s.get("kind") == "ElementSelect" else s
        if isinstance(inner, synth_ir.AST_NODE_TYPES) and inner.get("kind", "") in ast_decl._RANGE_SELECT_KINDS:
            return True
    return False


def _extract_bracket_segs(s):
    """Extract consecutive `[idx]` segments starting at the first `[` in `s`."""
    if "[" not in s:
        return []
    segs = []
    pos = s.find("[")
    while pos != -1 and pos < len(s) and s[pos] == "[":
        end = s.find("]", pos + 1)
        if end == -1:
            break
        segs.append(s[pos + 1:end])
        pos = end + 1
    return segs


def _array_select_mux_info(keys, subst_sels, decl_dims=()):
    """Compute (mux_width, array_dims) for dynamic local-array indexing."""
    parsed = [_extract_bracket_segs(k) for k in keys]
    max_key_dims = max((len(p) for p in parsed), default=0)
    arr_dims = max(max_key_dims, len(decl_dims or ()))
    dyn_pos = [
        p for p in range(min(len(subst_sels), arr_dims))
        if _extract_nonconst_sel_exprs([subst_sels[p]])
    ]
    if not dyn_pos:
        return (1, arr_dims)
    tuples = set()
    for segs in parsed:
        if all(p < len(segs) for p in dyn_pos):
            tuples.add(tuple(segs[p] for p in dyn_pos))
    tuple_cnt = len(tuples)
    decl_prod = 0
    if decl_dims and all(
        p < len(decl_dims) and isinstance(decl_dims[p], int) and decl_dims[p] > 0
        for p in dyn_pos
    ):
        decl_prod = 1
        for p in dyn_pos:
            decl_prod *= decl_dims[p]
    return (decl_prod if decl_prod > 0 else tuple_cnt, arr_dims)


def _replace_decl_dunders(node, mw, mt, mu):
    """Return a shallow copy of `node` with stale __decl_* keys replaced by `(mw, mt, mu)`."""
    out = synth_ir.shallow_copy(node)
    out.pop("__decl_width", None)
    out.pop("__decl_type", None)
    out.pop("__decl_is_union", None)
    if mw is not None:
        out["__decl_width"] = mw
    if mt is not None:
        out["__decl_type"] = mt
    if mu:
        out["__decl_is_union"] = True
    return out


def _with_newer_sub_keys(key, val, var_map, share_refs):
    """Combine `val` with any field/element sub-keys written under `key`."""
    p_dot = key + "."
    p_brk = key + "["
    dot_keys = sorted(k for k in var_map if k.startswith(p_dot))
    brk_keys = sorted(k for k in var_map if k.startswith(p_brk))
    if not dot_keys and not brk_keys:
        if share_refs or not isinstance(val, synth_ir.AST_NODE_TYPES):
            return val
        vk = val.get("kind")
        if vk == "IdentifierName" and len(val) == 2 and isinstance(val.get("identifier"), dict):
            return {"kind": "IdentifierName", "identifier": dict(val["identifier"])}
        if vk in ("IntegerLiteralExpression", "IntegerVectorExpression") and len(val) <= 3:
            if all(not isinstance(fv, list) for fv in val.values()):
                return {fk: (dict(fv) if isinstance(fv, synth_ir.AST_NODE_TYPES) else fv) for fk, fv in val.items()}
        return copy.deepcopy(val)
    _mem_meta = None
    if isinstance(val, synth_ir.AST_NODE_TYPES) and val.get("kind") == "ArtificialExprMember" and not val.get("selectors"):
        _mt_tag = (val.get("member_tag") or {}).get("text", "")
        if _mt_tag:
            _cand_meta = _r3_member_decl_meta(val.get("__decl_type"), _mt_tag)
            if _cand_meta[0] is not None or _cand_meta[1] is not None or _cand_meta[2]:
                _mem_meta = _cand_meta
    if dot_keys and not brk_keys:
        fields = {
            sk[len(p_dot):]: (var_map[sk] if share_refs else copy.deepcopy(var_map[sk]))
            for sk in dot_keys
        }
        isr = synth_ir.InlinedStructReturn(
            provenance=synth_ir.Provenance.SUBST_STRUCT,
            base=key,
            fields=fields,
        )
        if isinstance(val, synth_ir.AST_NODE_TYPES) and not val.get("__uninit_decl"):
            isr["base_expr"] = val if share_refs else copy.deepcopy(val)
        res = _copy_dunders(val, isr)
        return _replace_decl_dunders(res, *_mem_meta) if _mem_meta is not None else res
    sub_vals = [
        var_map[sk] if share_refs else copy.deepcopy(var_map[sk])
        for sk in sorted(dot_keys + brk_keys)
    ]
    if isinstance(val, synth_ir.AST_NODE_TYPES) and val.get("__uninit_decl"):
        if len(sub_vals) == 1:
            return _copy_dunders(val, sub_vals[0])
        res = _copy_dunders(val, synth_ir.ArtificialCoverMax(
            provenance=synth_ir.Provenance.COVER_SUBKEYS,
            arms=sub_vals,
        ))
        return _replace_decl_dunders(res, *_mem_meta) if _mem_meta is not None else res
    base = val if share_refs else copy.deepcopy(val)
    res = _copy_dunders(val, synth_ir.ArtificialCoverMax(
        provenance=synth_ir.Provenance.COVER_SUBKEYS,
        arms=[base] + sub_vals,
    ))
    return _replace_decl_dunders(res, *_mem_meta) if _mem_meta is not None else res


def _r3_lookup_type_raw(tname, mod):
    """Look up raw `_R3_TYPES` entry for `tname` (module scope then `<packages>`) without unwrapping aliases."""
    if not tname:
        return None
    for sc in (mod, "<packages>"):
        if not sc:
            continue
        cand = fo4_state._R3_TYPES.get(sc, {}).get(tname)
        if cand is not None:
            return cand
    return None


def _split_access_steps(suffix):
    """Parse a suffix like `[1].w` or `.u[0].b[1]` into `[('.', name) | ('[', idx_txt), ...]`."""
    steps = []
    i = 0
    n = len(suffix)
    while i < n:
        ch = suffix[i]
        if ch == ".":
            i += 1
            j = i
            while j < n and suffix[j] not in (".", "["):
                j += 1
            if j > i:
                steps.append((".", suffix[i:j]))
            i = j
        elif ch == "[":
            depth = 0
            j = i
            while j < n:
                if suffix[j] == "[":
                    depth += 1
                elif suffix[j] == "]":
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            if j >= n or suffix[j] != "]":
                break
            steps.append(("[", suffix[i + 1:j]))
            i = j + 1
        else:
            break
    return steps


def _r3_peel_one_array_dim(cur_t, cur_dims, _depth=0):
    """Peel one array index dimension from `(cur_t, cur_dims)` -> `(next_t, next_dims)`."""
    if _depth > 8 or not (isinstance(cur_t, tuple) and len(cur_t) == 3):
        return (None, None)
    mod, tname, mult = cur_t
    if cur_dims is None:
        raw = _r3_lookup_type_raw(tname, mod)
        if raw is None:
            return ((mod, tname, 1), ()) if mult > 1 else (None, None)
        rk = raw.get("k")
        rdims = raw.get("dims") or ()
        if rk == "alias":
            if mult > 1:
                return ((mod, tname, 1), tuple(rdims))
            if len(rdims) > 1:
                return ((mod, tname, 1), tuple(rdims[1:]))
            if len(rdims) == 1:
                base = raw.get("base")
                return ((mod, base, 1), None) if base else (None, None)
            base = raw.get("base")
            if base:
                return _r3_peel_one_array_dim((mod, base, 1), None, _depth + 1)
            return (None, None)
        if rk in ("struct", "union"):
            if mult > 1:
                return ((mod, tname, 1), tuple(rdims))
            if len(rdims) >= 1:
                return ((mod, tname, 1), tuple(rdims[1:]))
            return ((mod, tname, 1), ())
        return (None, None)
    if len(cur_dims) > 1:
        return (cur_t, tuple(cur_dims[1:]))
    if len(cur_dims) == 1:
        raw = _r3_lookup_type_raw(tname, mod)
        if raw is not None and raw.get("k") == "alias" and raw.get("base"):
            return ((mod, raw["base"], 1), None)
        return ((mod, tname, 1), ())
    return ((mod, tname, 1), ())


def _resolve_union_scoped_read(full_key, sub_right, node, var_map, share_refs):
    """Preserve sibling member writes when reading a field of a local union or array/struct-nested union."""
    for p_nm in ast_decl._parent_prefixes(full_key):
        if p_nm not in var_map:
            continue
        if not (full_key.startswith(p_nm + ".") or full_key.startswith(p_nm + "[")):
            continue
        p_val = var_map[p_nm]
        if not isinstance(p_val, synth_ir.AST_NODE_TYPES):
            continue
        steps = _split_access_steps(full_key[len(p_nm):])
        if not steps:
            continue
        cur_pref = p_nm
        cur_t = p_val.get("__decl_type") or p_val.get("__decl_elem_type")
        cur_w = p_val.get("__decl_width") if p_val.get("__decl_type") else None
        cur_is_u = _is_union_node(p_val)
        cur_dims = None
        rel_steps = []
        candidates = []
        for sk, sval in steps:
            if sk == ".":
                if cur_is_u:
                    candidates.append((
                        cur_pref,
                        tuple(rel_steps),
                        (None if cur_t is not None else cur_w, cur_t, True),
                    ))
                cur_pref = f"{cur_pref}.{sval}"
                rel_steps.append((sk, sval))
                if cur_t is not None:
                    cur_w, cur_t, cur_is_u = _r3_member_decl_meta(cur_t, sval)
                else:
                    cur_w, cur_t, cur_is_u = (None, None, False)
                cur_dims = None
            else:
                cur_pref = f"{cur_pref}[{sval}]"
                rel_steps.append((sk, sval))
                if cur_t is not None:
                    cur_t, cur_dims = _r3_peel_one_array_dim(cur_t, cur_dims)
                    if cur_t is not None:
                        cur_is_u = _r3_type_is_union(cur_t)
                else:
                    cur_dims = None
                cur_w = None
        for u_pref, r_steps, u_meta in reversed(candidates):
            if not full_key.startswith(u_pref + "."):
                continue
            up_dot = u_pref + "."
            up_brk = u_pref + "["
            fk_dot = full_key + "."
            fk_brk = full_key + "["
            has_sib = any(
                (sk.startswith(up_dot) or sk.startswith(up_brk))
                and sk != full_key
                and not sk.startswith(fk_dot)
                and not sk.startswith(fk_brk)
                for sk in var_map
            )
            if not has_sib:
                continue
            if not r_steps:
                u_base = p_val
            elif p_val.get("__uninit_decl"):
                u_base = _replace_decl_dunders(
                    {
                        "kind": "IntegerLiteralExpression",
                        "literal": {"kind": "IntegerLiteral", "text": "0"},
                        "__uninit_decl": True,
                    },
                    *u_meta,
                )
            else:
                proj = p_val
                for rsk, rsval in r_steps:
                    if rsk == ".":
                        proj = _project_dotted_member(proj, rsval, share_refs)
                    elif rsk == "[":
                        _idx_node = {"kind": "IntegerLiteralExpression", "literal": {"kind": "IntegerLiteral", "text": rsval}}
                        proj = _apply_select_to_expr(
                            proj,
                            [{"kind": "ElementSelect", "selector": {"kind": "BitSelect", "expr": _idx_node}}],
                            node,
                            share_refs,
                        )
                u_base = _replace_decl_dunders(proj, *u_meta)
            u_val = _with_newer_sub_keys(u_pref, u_base, var_map, share_refs)
            rem_rel = full_key[len(u_pref) + 1:]
            rem_segs = [s for s in rem_rel.split(".") if s]
            cur = u_val
            if len(rem_segs) > 1:
                cur = _project_dotted_member(cur, ".".join(rem_segs[:-1]), share_refs)
            return _apply_member_to_expr(
                cur, sub_right, node, share_refs,
                is_member_access=False, allow_plain_scoped=(not share_refs),
            )
    return None


def _merge_local_sibling_writes(cand, base_nm, val, var_map, share_refs):
    """Merge dynamic or overlapping sibling array writes into an exact element hit."""
    base_expr = _with_newer_sub_keys(cand, val, var_map, share_refs)
    p_base = base_nm + "["
    p_brk = cand + "["
    p_dot = cand + "."
    cand_has_brk = "[" in cand
    _p_len = len(p_base)
    _cand_simple = cand_has_brk and cand.endswith("]") and cand[_p_len:-1].isdigit()
    sib_keys = []
    for sk in var_map:
        if sk == cand or not sk.startswith(p_base):
            continue
        if sk.startswith(p_brk) or sk.startswith(p_dot):
            continue
        if _cand_simple and sk.endswith("]") and sk[_p_len:-1].isdigit():
            continue
        if ((fo4_state.has_symbolic_bracket(sk) and fo4_state.sym_key_may_alias(cand, sk, ext_part_sel=False))
                or (cand_has_brk and fo4_state.opt_overlapping_siblings(cand, (sk,)))):
            sib_keys.append(sk)
    if not sib_keys:
        return base_expr
    if len(sib_keys) > 1:
        sib_keys.sort()
    sib_vals = [var_map[sk] if share_refs else copy.deepcopy(var_map[sk]) for sk in sib_keys]
    return _copy_dunders(val, synth_ir.ArtificialCoverMax(
        provenance=synth_ir.Provenance.COVER_SUBKEYS,
        arms=[base_expr] + sib_vals,
        # Distinct tag per read key so c[0]^c[1] does not GF(2)-cancel while c[0]^c[0] still does.
        slot_tag=synth_ir.ArtificialTag(
            provenance=synth_ir.Provenance.SYNTH_TAG,
            text=cand,
        ),
    ))


def _merge_scoped_local_siblings(full_key, left_key, val, var_map, share_refs):
    """Merge sibling array/field writes into a resolved ScopedName local read."""
    if "[" in full_key:
        return _merge_local_sibling_writes(
            full_key, full_key[:full_key.find("[")], val, var_map, share_refs
        )
    base_expr = _with_newer_sub_keys(full_key, val, var_map, share_refs)
    if left_key:
        p_lb = left_key + "["
        brk_sibs = [sk for sk in sorted(var_map) if sk.startswith(p_lb)]
        if brk_sibs:
            sib_vals = [var_map[sk] if share_refs else copy.deepcopy(var_map[sk]) for sk in brk_sibs]
            return _copy_dunders(val, synth_ir.ArtificialCoverMax(
                provenance=synth_ir.Provenance.COVER_SUBKEYS,
                arms=[base_expr] + sib_vals,
                slot_tag=synth_ir.ArtificialTag(
                    provenance=synth_ir.Provenance.SYNTH_TAG,
                    text=full_key,
                ),
            ))
    return base_expr


def _is_nonfold(n, nonfold_ids):
    return isinstance(n, synth_ir.AST_NODE_TYPES) and (
        n.get("kind", "") in _NEVER_FOLD_KINDS
        or (nonfold_ids is not None and id(n) in nonfold_ids)
    )


def _collect_var_subtree_ids(node, var_names, nonfold_ids=None):
    """Collect ids of subtrees containing any ident in `var_names` or pending constant folds."""
    if not isinstance(node, synth_ir.AST_CONTAINER_TYPES) or not var_names:
        return set()
    target_ids = set()
    in_progress = set()
    done = set()
    stack = [(0, node)]
    while stack:
        st, cur = stack.pop()
        if st == 0:
            cid = id(cur)
            if cid in done or cid in in_progress:
                if cid in in_progress:
                    target_ids.add(cid)
                continue
            if isinstance(cur, synth_ir.AST_NODE_TYPES):
                ck = cur.get("kind", "")
                if ck in _SUBST_LEAF_KINDS or "text" in cur:
                    done.add(cid)
                    continue
                hit = False
                if ck in ("IdentifierName", "IdentifierSelectName"):
                    ident = cur.get("identifier")
                    if isinstance(ident, dict) and ident.get("text") in var_names:
                        hit = True
                elif ck == "BitSelect":
                    expr = cur.get("expr")
                    if isinstance(expr, synth_ir.AST_NODE_TYPES) and not ast_decl._is_canon_int_lit(expr) and not _is_nonfold(cur, nonfold_ids):
                        hit = True
                elif ck in ast_decl._RANGE_SELECT_KINDS:
                    if not _is_nonfold(cur, nonfold_ids):
                        for side in ("left", "right"):
                            ep = cur.get(side)
                            if isinstance(ep, synth_ir.AST_NODE_TYPES) and not ast_decl._is_canon_int_lit(ep):
                                hit = True
                                break
                elif (ck != "CastExpression"
                      and isinstance(cur.get("left"), synth_ir.AST_NODE_TYPES)
                      and isinstance(cur.get("right"), synth_ir.AST_NODE_TYPES)
                      and not _is_nonfold(cur, nonfold_ids)
                      and _eval_const_int(cur) is not None):
                    hit = True
                elif (ck in ("ParenthesizedExpression", "UnaryExpression", "ConditionalPredicate")
                      and not _is_nonfold(cur, nonfold_ids)
                      and _eval_const_int(cur) is not None):
                    hit = True
                ch = [
                    vv for kk, vv in cur.items()
                    if kk not in _SUBST_SKIP_KEYS and isinstance(vv, synth_ir.AST_CONTAINER_TYPES)
                ]
                if not ch:
                    if hit:
                        target_ids.add(cid)
                    done.add(cid)
                    continue
                in_progress.add(cid)
                stack.append((1, (cid, hit, ch)))
                for vv in reversed(ch):
                    stack.append((0, vv))
            else:
                ch = [it for it in cur if isinstance(it, synth_ir.AST_CONTAINER_TYPES)]
                if not ch:
                    done.add(cid)
                    continue
                in_progress.add(cid)
                stack.append((1, (cid, False, ch)))
                for it in reversed(ch):
                    stack.append((0, it))
        else:
            cid, hit, ch = cur
            in_progress.discard(cid)
            if hit or any(id(c) in target_ids for c in ch):
                target_ids.add(cid)
            done.add(cid)
    return target_ids


def _substitute_idents(node, var_map, share_refs=False, nonfold_ids=None, _has_brk_keys=None, cow=False, target_ids=None, _has_sub_keys=None):
    """Deep-copy node with identifiers replaced when their text matches var_map.
    Handles IdentifierName as well as IdentifierSelectName (replaces base name, recurses into selectors).
    W19: member-name positions are NEVER substituted (_member_position_guard).
    When `share_refs=True`, replacement nodes from `var_map` are shared by reference
    (callers must treat them as immutable) to avoid exponential copying in loops.
    When `cow=True`, unchanged subtrees are returned by reference without allocating copies.
    When `nonfold_ids` is a dict, records nodes proven non-foldable under const_map=None
    so repeated loop iterations skip O(N) fold/cast/signed rescans in O(1)."""
    if not isinstance(node, synth_ir.AST_NODE_TYPES): return node
    if cow and target_ids is not None and id(node) not in target_ids:
        return node
    kind = node.get("kind", "")
    if cow:
        if kind in _SUBST_LEAF_KINDS:
            return node
        if "text" in node:
            return node
    if _has_brk_keys is None:
        _has_brk_keys = any('[' in _vk for _vk in var_map) if var_map else False
    if _has_sub_keys is None:
        _has_sub_keys = (_has_brk_keys or any('.' in _vk for _vk in var_map)) if var_map else False
    if kind in ("ScopedName", "ClassScopedName"):
        sep_node = node.get("separator")
        is_scope_res = (kind == "ClassScopedName") or (
            isinstance(sep_node, synth_ir.AST_NODE_TYPES) and (
                sep_node.get("text") == "::" or sep_node.get("kind") == "DoubleColon"
            )
        )
        if not is_scope_res and isinstance(node.get("left"), synth_ir.AST_NODE_TYPES) and isinstance(node.get("right"), synth_ir.AST_NODE_TYPES):
            sub_right = _member_position_guard(node["right"], var_map, share_refs=share_refs, nonfold_ids=nonfold_ids)
            lhs_view = _resolve_lhs_target(node["left"], var_map, share_refs=share_refs, nonfold_ids=nonfold_ids)
            full_key = get_node_name({"kind": "ScopedName", "left": lhs_view, "right": sub_right})
            left_key = get_node_name(lhs_view)
            if full_key and not _extract_nonconst_sel_exprs(lhs_view):
                _u_res = _resolve_union_scoped_read(full_key, sub_right, node, var_map, share_refs)
                if _u_res is not None:
                    return _u_res
            if full_key and full_key in var_map:
                return _merge_scoped_local_siblings(full_key, left_key, var_map[full_key], var_map, share_refs)
            if isinstance(sub_right, synth_ir.AST_NODE_TYPES) and sub_right.get("kind") == "IdentifierSelectName":
                r_ident = get_text_safe(sub_right.get("identifier", {}))
                r_sels = list(sub_right.get("selectors") or ())
                if left_key and r_ident:
                    for k_len in range(len(r_sels), 0, -1):
                        cand = f"{left_key}." + get_node_name({
                            "kind": "IdentifierSelectName",
                            "identifier": sub_right["identifier"],
                            "selectors": r_sels[:k_len],
                        })
                        if cand in var_map:
                            v = var_map[cand]
                            if k_len == len(r_sels):
                                return _merge_local_sibling_writes(cand, f"{left_key}.{r_ident}", v, var_map, share_refs)
                            return _apply_select_to_expr(v, r_sels[k_len:], sub_right, share_refs)
                    base_mem = f"{left_key}.{r_ident}"
                    if base_mem in var_map:
                        b_val = var_map[base_mem]
                        sub_keys = sorted(k for k in var_map if k.startswith(base_mem + "["))
                        if sub_keys and _extract_nonconst_sel_exprs(r_sels):
                            base_v = b_val if share_refs else copy.deepcopy(b_val)
                            sub_vals = [var_map[sk] if share_refs else copy.deepcopy(var_map[sk]) for sk in sub_keys]
                            cover = _copy_dunders(b_val, synth_ir.ArtificialCoverMax(
                                provenance=synth_ir.Provenance.COVER_SUBKEYS,
                                arms=[base_v] + sub_vals,
                            ))
                            res = _apply_select_to_expr(cover, r_sels, sub_right, share_refs)
                            if isinstance(res, synth_ir.AST_NODE_TYPES):
                                mux_w, arr_dims = _array_select_mux_info(sub_keys, r_sels, b_val.get("__decl_dims") or () if isinstance(b_val, synth_ir.AST_NODE_TYPES) else ())
                                if mux_w > 1:
                                    res["__mux_width"] = mux_w
                                if arr_dims >= 1:
                                    res["__array_dims"] = arr_dims
                            return res
                        if sub_keys and full_key:
                            ov_keys = _overlapping_local_sub_keys(full_key, sub_keys)
                            if ov_keys:
                                base_v = b_val if share_refs else copy.deepcopy(b_val)
                                sub_vals = [var_map[sk] if share_refs else copy.deepcopy(var_map[sk]) for sk in ov_keys]
                                cover = _copy_dunders(b_val, synth_ir.ArtificialCoverMax(
                                    provenance=synth_ir.Provenance.COVER_SUBKEYS,
                                    arms=[base_v] + sub_vals,
                                ))
                                return _apply_select_to_expr(cover, r_sels, sub_right, share_refs)
                        return _apply_select_to_expr(b_val, r_sels, sub_right, share_refs)
            _base_isel = lhs_view
            _prefix_tags = []
            while isinstance(_base_isel, synth_ir.AST_NODE_TYPES) and _base_isel.get("kind") == "ScopedName":
                _bl = _base_isel.get("left")
                _br = _base_isel.get("right")
                _pt, _ps = _extract_member_tag_and_sels(_br)
                if _ps:
                    _base_isel = None
                    break
                if _pt:
                    _prefix_tags.append(_pt)
                _base_isel = _bl
            if isinstance(_base_isel, synth_ir.AST_NODE_TYPES) and _base_isel.get("kind") == "IdentifierSelectName":
                b_nm = get_text_safe(_base_isel.get("identifier", {}))
                b_sels = list(_base_isel.get("selectors") or ())
                b_val = var_map.get(b_nm)
                if (b_nm and isinstance(b_val, synth_ir.AST_NODE_TYPES) and b_val.get("__uninit_decl")
                        and _extract_nonconst_sel_exprs(b_sels)):
                    r_tag, r_sels = _extract_member_tag_and_sels(sub_right)
                    _all_tags = list(reversed(_prefix_tags)) + ([r_tag] if r_tag else [])
                    full_r_tag = ".".join(_all_tags)
                    all_arr_keys = sorted(k for k in var_map if k.startswith(b_nm + "["))
                    arms = []
                    for k in all_arr_keys:
                        rem = k[len(b_nm):]
                        while rem.startswith("["):
                            b_depth = 0
                            end = -1
                            for ci, ch in enumerate(rem):
                                if ch == "[":
                                    b_depth += 1
                                elif ch == "]":
                                    b_depth -= 1
                                    if b_depth == 0:
                                        end = ci
                                        break
                            if end < 0:
                                break
                            rem = rem[end + 1:]
                        if (not full_r_tag or rem == "." + full_r_tag
                                or rem.startswith("." + full_r_tag + ".")
                                or rem.startswith("." + full_r_tag + "[")):
                            arms.append(var_map[k] if share_refs else copy.deepcopy(var_map[k]))
                        elif rem == "":
                            if not _has_shadow_prefix(k, full_r_tag, var_map):
                                arms.append(_project_dotted_member(var_map[k], full_r_tag, share_refs))
                        elif rem.startswith(".") and full_r_tag.startswith(rem[1:] + "."):
                            rem_tag = full_r_tag[len(rem):]
                            if not _has_shadow_prefix(k, rem_tag, var_map):
                                arms.append(_project_dotted_member(var_map[k], rem_tag, share_refs))
                        elif _is_union_node(b_val) and rem.startswith("."):
                            arms.append(var_map[k] if share_refs else copy.deepcopy(var_map[k]))
                    if arms:
                        cover = arms[0] if len(arms) == 1 else synth_ir.ArtificialCoverMax(provenance=synth_ir.Provenance.COVER_SUBKEYS, arms=arms)
                        res = _copy_dunders(b_val, synth_ir.ArtificialExprSelect(
                            provenance=synth_ir.Provenance.EXPR_SELECT,
                            expr=cover,
                            selectors=b_sels,
                        ))
                        mux_w, arr_dims = _array_select_mux_info(all_arr_keys, b_sels, b_val.get("__decl_dims") or ())
                        if mux_w > 1:
                            res["__mux_width"] = mux_w
                        if arr_dims >= 1:
                            res["__array_dims"] = arr_dims
                        _elem_t = b_val.get("__decl_type") or b_val.get("__decl_elem_type")
                        _elem_dims = None
                        if _elem_t is not None:
                            for _ in range(len(b_sels)):
                                _elem_t, _elem_dims = _r3_peel_one_array_dim(_elem_t, _elem_dims)
                                if _elem_t is None:
                                    break
                        if full_r_tag and _elem_t is not None and (r_sels or _is_union_node(b_val)):
                            _mnode = synth_ir.ArtificialExprMember(
                                provenance=synth_ir.Provenance.EXPR_MEMBER,
                                expr=res,
                                member_tag={"kind": "Identifier", "text": full_r_tag},
                                decl_type=_elem_t,
                            )
                            if r_sels:
                                _mnode.selectors = list(r_sels)
                            return _mnode
                        if r_sels:
                            return _apply_select_to_expr(res, r_sels, sub_right, share_refs)
                        return res
                    return _copy_dunders(
                        b_val,
                        {
                            "kind": "IntegerLiteralExpression",
                            "literal": {"kind": "IntegerLiteral", "text": "0"},
                            "__uninit_decl": True,
                        },
                    )
            if full_key and not _extract_nonconst_sel_exprs(lhs_view):
                for p_nm in ast_decl._parent_prefixes(full_key):
                    if p_nm not in var_map:
                        continue
                    p_val = var_map[p_nm]
                    if isinstance(p_val, synth_ir.AST_NODE_TYPES) and p_val.get("__uninit_decl"):
                        if isinstance(sub_right, synth_ir.AST_NODE_TYPES) and sub_right.get("kind") == "IdentifierSelectName" and left_key:
                            r_ident = get_text_safe(sub_right.get("identifier", {}))
                            r_sels = list(sub_right.get("selectors") or ())
                            if r_ident and (_extract_nonconst_sel_exprs(r_sels) or _selector_has_range(r_sels)):
                                base_mem = f"{left_key}.{r_ident}"
                                mem_brks = sorted(k for k in var_map if k.startswith(base_mem + "["))
                                if mem_brks:
                                    arms = [var_map[sk] if share_refs else copy.deepcopy(var_map[sk]) for sk in mem_brks]
                                    cover = arms[0] if len(arms) == 1 else synth_ir.ArtificialCoverMax(provenance=synth_ir.Provenance.COVER_SUBKEYS, arms=arms)
                                    res = _copy_dunders(p_val, synth_ir.ArtificialExprSelect(
                                        provenance=synth_ir.Provenance.EXPR_SELECT,
                                        expr=cover,
                                        selectors=r_sels,
                                    ))
                                    if _extract_nonconst_sel_exprs(r_sels):
                                        mux_w, arr_dims = _array_select_mux_info(mem_brks, r_sels, ())
                                        if mux_w > 1:
                                            res["__mux_width"] = mux_w
                                        if arr_dims >= 1:
                                            res["__array_dims"] = arr_dims
                                    return res
                        p_dot = full_key + "."
                        p_brk = full_key + "["
                        dot_subs = sorted(k for k in var_map if k.startswith(p_dot))
                        brk_subs = sorted(k for k in var_map if k.startswith(p_brk))
                        if dot_subs and not brk_subs:
                            fields = {
                                sk[len(p_dot):]: (var_map[sk] if share_refs else copy.deepcopy(var_map[sk]))
                                for sk in dot_subs
                            }
                            res_isr = _copy_dunders(
                                p_val,
                                synth_ir.InlinedStructReturn(
                                    provenance=synth_ir.Provenance.SUBST_STRUCT,
                                    base=full_key,
                                    fields=fields,
                                ),
                            )
                            if full_key.startswith(p_nm + "."):
                                _rel = full_key[len(p_nm) + 1:]
                                _rm = _r3_member_decl_meta(p_val.get("__decl_type"), _rel)
                                if _rm[0] is not None or _rm[1] is not None or _rm[2]:
                                    res_isr = _replace_decl_dunders(res_isr, *_rm)
                            return res_isr
                        if dot_subs or brk_subs:
                            arms = [
                                var_map[sk] if share_refs else copy.deepcopy(var_map[sk])
                                for sk in sorted(dot_subs + brk_subs)
                            ]
                            return _copy_dunders(p_val, arms[0] if len(arms) == 1 else synth_ir.ArtificialCoverMax(provenance=synth_ir.Provenance.COVER_SUBKEYS, arms=arms))
                        _z = _copy_dunders(
                            p_val,
                            {
                                "kind": "IntegerLiteralExpression",
                                "literal": {"kind": "IntegerLiteral", "text": "0"},
                                "__uninit_decl": True,
                            },
                        )
                        return _merge_scoped_local_siblings(full_key, left_key, _z, var_map, share_refs)
                    elif p_nm == left_key:
                        mem_expr = _apply_member_to_expr(
                            p_val, sub_right, node, share_refs,
                            is_member_access=False, allow_plain_scoped=(not share_refs),
                        )
                        if isinstance(sub_right, synth_ir.AST_NODE_TYPES) and sub_right.get("kind") == "IdentifierSelectName":
                            r_ident = get_text_safe(sub_right.get("identifier", {}))
                            r_sels = list(sub_right.get("selectors") or ())
                            if r_ident:
                                base_mem = f"{left_key}.{r_ident}"
                                sub_keys = sorted(k for k in var_map if k.startswith(base_mem + "["))
                                if sub_keys:
                                    if _extract_nonconst_sel_exprs(r_sels):
                                        sub_vals = [var_map[sk] if share_refs else copy.deepcopy(var_map[sk]) for sk in sub_keys]
                                        cover = _copy_dunders(p_val, synth_ir.ArtificialCoverMax(provenance=synth_ir.Provenance.COVER_SUBKEYS, arms=[mem_expr] + sub_vals))
                                        return _with_newer_sub_keys(full_key, cover, var_map, share_refs)
                                    ov_keys = _overlapping_local_sub_keys(full_key, sub_keys) if full_key else []
                                    if ov_keys:
                                        sub_vals = [var_map[sk] if share_refs else copy.deepcopy(var_map[sk]) for sk in ov_keys]
                                        cover = _copy_dunders(p_val, synth_ir.ArtificialCoverMax(provenance=synth_ir.Provenance.COVER_SUBKEYS, arms=[mem_expr] + sub_vals))
                                        return _with_newer_sub_keys(full_key, cover, var_map, share_refs)
                        return _merge_scoped_local_siblings(full_key, left_key, mem_expr, var_map, share_refs)
                    else:
                        break
        out = None if cow else {}
        for k, v in node.items():
            if k == "right":
                nv = _member_position_guard(v, var_map, share_refs=share_refs, nonfold_ids=nonfold_ids) if isinstance(v, synth_ir.AST_NODE_TYPES) else v
            elif is_scope_res and k == "left":
                nv = v if cow else (copy.deepcopy(v) if isinstance(v, synth_ir.AST_NODE_TYPES) else v)
            elif cow and k in _SUBST_SKIP_KEYS:
                nv = v
            elif isinstance(v, synth_ir.AST_NODE_TYPES):
                nv = _substitute_idents(v, var_map, share_refs=share_refs, nonfold_ids=nonfold_ids, _has_brk_keys=_has_brk_keys, cow=cow, target_ids=target_ids, _has_sub_keys=_has_sub_keys)
            elif isinstance(v, list):
                _nl = None
                for _li, _it in enumerate(v):
                    if isinstance(_it, synth_ir.AST_NODE_TYPES):
                        _ni = _substitute_idents(_it, var_map, share_refs=share_refs, nonfold_ids=nonfold_ids, _has_brk_keys=_has_brk_keys, cow=cow, target_ids=target_ids, _has_sub_keys=_has_sub_keys)
                        if _ni is not _it:
                            if _nl is None:
                                _nl = list(v[:_li])
                            _nl.append(_ni)
                        elif _nl is not None:
                            _nl.append(_it)
                    elif _nl is not None:
                        _nl.append(_it)
                nv = v if _nl is None else _nl
            else:
                nv = v
            if nv is not v and out is None:
                out = synth_ir.shallow_copy(node)
            if out is not None:
                out[k] = nv
        if out is None:
            return node
        if not is_scope_res:
            new_left = out.get("left")
            if isinstance(new_left, synth_ir.AST_NODE_TYPES) and (
                new_left.get("kind") not in _PLAIN_NAME_KINDS
                or (share_refs and new_left is not node.get("left"))
            ):
                return _apply_member_to_expr(
                    new_left, out.get("right"), node, share_refs,
                    is_member_access=False, allow_plain_scoped=(not share_refs),
                )
        return out
    if kind == "MemberAccessExpression":
        out = None if cow else {}
        base_key = None
        for k, v in node.items():
            if k == "name":
                nv = v if cow else copy.deepcopy(v)               # member position
            elif cow and k in _SUBST_SKIP_KEYS:
                nv = v
            elif isinstance(v, synth_ir.AST_NODE_TYPES):
                if k in ("value", "expression", "expr", "left") and base_key is None:
                    base_key = k
                nv = _substitute_idents(v, var_map, share_refs=share_refs, nonfold_ids=nonfold_ids, _has_brk_keys=_has_brk_keys, cow=cow, target_ids=target_ids, _has_sub_keys=_has_sub_keys)
            elif isinstance(v, list):
                _nl = None
                for _li, _it in enumerate(v):
                    if isinstance(_it, synth_ir.AST_NODE_TYPES):
                        _ni = _substitute_idents(_it, var_map, share_refs=share_refs, nonfold_ids=nonfold_ids, _has_brk_keys=_has_brk_keys, cow=cow, target_ids=target_ids, _has_sub_keys=_has_sub_keys)
                        if _ni is not _it:
                            if _nl is None:
                                _nl = list(v[:_li])
                            _nl.append(_ni)
                        elif _nl is not None:
                            _nl.append(_it)
                    elif _nl is not None:
                        _nl.append(_it)
                nv = v if _nl is None else _nl
            else:
                nv = v
            if nv is not v and out is None:
                out = synth_ir.shallow_copy(node)
            if out is not None:
                out[k] = nv
        if out is None:
            return node
        if base_key is not None:
            new_base = out.get(base_key)
            if isinstance(new_base, synth_ir.AST_NODE_TYPES) and (
                new_base.get("kind") not in _PLAIN_NAME_KINDS
                or (share_refs and new_base is not node.get(base_key))
            ):
                return _apply_member_to_expr(
                    new_base, out.get("name"), node, share_refs,
                    is_member_access=True, allow_plain_scoped=(not share_refs),
                )
        return out
    if kind == "IdentifierName":
        ident = node.get("identifier", {})
        nm = ident.get("text", "") if isinstance(ident, dict) else ""
        if nm in var_map:
            if not _has_sub_keys:
                val = var_map[nm]
                if share_refs or not isinstance(val, synth_ir.AST_NODE_TYPES):
                    return val
                vk = val.get("kind")
                if vk == "IdentifierName" and len(val) == 2 and isinstance(val.get("identifier"), dict):
                    return {"kind": "IdentifierName", "identifier": dict(val["identifier"])}
                if vk in ("IntegerLiteralExpression", "IntegerVectorExpression") and len(val) <= 3:
                    if all(not isinstance(fv, list) for fv in val.values()):
                        return {fk: (dict(fv) if isinstance(fv, synth_ir.AST_NODE_TYPES) else fv) for fk, fv in val.items()}
                return copy.deepcopy(val)
            return _with_newer_sub_keys(nm, var_map[nm], var_map, share_refs)
        if cow:
            return node
    elif kind == "IdentifierSelectName":
        ident = node.get("identifier", {})
        nm = ident.get("text", "") if isinstance(ident, dict) else ""
        orig_sels = node.get("selectors", [])
        subst_sels = None
        for _si, s in enumerate(orig_sels):
            ns = _substitute_idents(s, var_map, share_refs=share_refs, nonfold_ids=nonfold_ids, _has_brk_keys=_has_brk_keys, cow=cow, target_ids=target_ids, _has_sub_keys=_has_sub_keys)
            if ns is not s:
                if subst_sels is None:
                    subst_sels = list(orig_sels[:_si])
                subst_sels.append(ns)
            elif subst_sels is not None:
                subst_sels.append(s)
        _sels_changed = subst_sels is not None
        if subst_sels is None:
            subst_sels = orig_sels
        if _has_brk_keys:
            for k_len in range(len(subst_sels), 0, -1):
                cand = get_node_name({
                    "kind": "IdentifierSelectName",
                    "identifier": ident,
                    "selectors": subst_sels[:k_len],
                })
                if cand and cand in var_map:
                    v = var_map[cand]
                    if k_len == len(subst_sels):
                        return _merge_local_sibling_writes(cand, nm, v, var_map, share_refs)
                    tail_sels = subst_sels[k_len:]
                    brk_subs = sorted(k for k in var_map if k.startswith(cand + "["))
                    dot_subs = sorted(k for k in var_map if k.startswith(cand + "."))
                    p_base = nm + "["
                    p_brk = cand + "["
                    p_dot = cand + "."
                    cand_has_brk = "[" in cand
                    sib_keys = [
                        sk for sk in sorted(var_map)
                        if (sk != cand and sk.startswith(p_base)
                            and not sk.startswith(p_brk) and not sk.startswith(p_dot)
                            and ((fo4_state.has_symbolic_bracket(sk) and fo4_state.sym_key_may_alias(cand, sk, ext_part_sel=False))
                                 or (cand_has_brk and fo4_state.opt_overlapping_siblings(cand, (sk,)))))
                    ]
                    extra_keys = []
                    if brk_subs and (
                        _extract_nonconst_sel_exprs(tail_sels)
                        or _selector_has_range(tail_sels)
                        or any(":" in sk for sk in brk_subs)
                    ):
                        extra_keys.extend(brk_subs)
                    if dot_subs:
                        extra_keys.extend(dot_subs)
                    if sib_keys:
                        extra_keys.extend(sib_keys)
                    if extra_keys:
                        base_v = v if share_refs else copy.deepcopy(v)
                        sub_vals = [var_map[sk] if share_refs else copy.deepcopy(var_map[sk]) for sk in sorted(set(extra_keys))]
                        merged = synth_ir.ArtificialCoverMax(provenance=synth_ir.Provenance.COVER_SUBKEYS, arms=[base_v] + sub_vals)
                        if sib_keys:
                            merged.slot_tag = synth_ir.ArtificialTag(provenance=synth_ir.Provenance.SYNTH_TAG, text=cand)
                        return _apply_select_to_expr(merged, tail_sels, node, share_refs)
                    return _apply_select_to_expr(v, tail_sels, node, share_refs)
        if nm in var_map:
            val = var_map[nm]
            if isinstance(val, synth_ir.AST_NODE_TYPES) and val.get("__uninit_decl"):
                if not _extract_nonconst_sel_exprs(subst_sels) and not _selector_has_range(subst_sels):
                    full_cand = get_node_name({
                        "kind": "IdentifierSelectName",
                        "identifier": ident,
                        "selectors": subst_sels,
                    })
                    if full_cand:
                        p_dot = full_cand + "."
                        p_brk = full_cand + "["
                        dot_subs = sorted(k for k in var_map if k.startswith(p_dot))
                        brk_subs = sorted(k for k in var_map if k.startswith(p_brk))
                        if dot_subs and not brk_subs:
                            fields = {
                                sk[len(p_dot):]: (var_map[sk] if share_refs else copy.deepcopy(var_map[sk]))
                                for sk in dot_subs
                            }
                            return _copy_dunders(
                                val,
                                synth_ir.InlinedStructReturn(
                                    provenance=synth_ir.Provenance.SUBST_STRUCT,
                                    base=full_cand,
                                    fields=fields,
                                ),
                            )
                        if dot_subs or brk_subs:
                            arms = [
                                var_map[sk] if share_refs else copy.deepcopy(var_map[sk])
                                for sk in sorted(dot_subs + brk_subs)
                            ]
                            return _copy_dunders(val, arms[0] if len(arms) == 1 else synth_ir.ArtificialCoverMax(provenance=synth_ir.Provenance.COVER_SUBKEYS, arms=arms))
                sub_keys = sorted(k for k in var_map if k.startswith(nm + "["))
                dot_keys = sorted(k for k in var_map if k.startswith(nm + "."))
                if (sub_keys or dot_keys) and (
                    dot_keys
                    or _extract_nonconst_sel_exprs(subst_sels)
                    or _selector_has_range(subst_sels)
                    or any(":" in sk for sk in sub_keys)
                ):
                    all_u_keys = sorted(set(sub_keys) | set(dot_keys))
                    arms = [var_map[sk] if share_refs else copy.deepcopy(var_map[sk]) for sk in all_u_keys]
                    cover = arms[0] if len(arms) == 1 else synth_ir.ArtificialCoverMax(provenance=synth_ir.Provenance.COVER_SUBKEYS, arms=arms)
                    res = _copy_dunders(val, synth_ir.ArtificialExprSelect(
                        provenance=synth_ir.Provenance.EXPR_SELECT,
                        expr=cover,
                        selectors=subst_sels,
                    ))
                    if sub_keys and _extract_nonconst_sel_exprs(subst_sels):
                        mux_w, arr_dims = _array_select_mux_info(sub_keys, subst_sels, val.get("__decl_dims") or ())
                        if mux_w > 1:
                            res["__mux_width"] = mux_w
                        if arr_dims >= 1:
                            res["__array_dims"] = arr_dims
                    return res
            sub_keys = sorted(k for k in var_map if k.startswith(nm + "["))
            dot_keys = sorted(k for k in var_map if k.startswith(nm + "."))
            if sub_keys or dot_keys:
                if _extract_nonconst_sel_exprs(subst_sels):
                    base_v = val if share_refs else copy.deepcopy(val)
                    all_i_keys = sorted(set(sub_keys) | set(dot_keys))
                    sub_vals = [var_map[sk] if share_refs else copy.deepcopy(var_map[sk]) for sk in all_i_keys]
                    cover = _copy_dunders(val, synth_ir.ArtificialCoverMax(provenance=synth_ir.Provenance.COVER_SUBKEYS, arms=[base_v] + sub_vals))
                    res = _apply_select_to_expr(cover, subst_sels, node, share_refs)
                    if sub_keys and isinstance(res, synth_ir.AST_NODE_TYPES):
                        mux_w, arr_dims = _array_select_mux_info(sub_keys, subst_sels, val.get("__decl_dims") or () if isinstance(val, synth_ir.AST_NODE_TYPES) else ())
                        if mux_w > 1:
                            res["__mux_width"] = mux_w
                        if arr_dims >= 1:
                            res["__array_dims"] = arr_dims
                    return res
                full_cand = get_node_name({
                    "kind": "IdentifierSelectName",
                    "identifier": ident,
                    "selectors": subst_sels,
                })
                ov_keys = _overlapping_local_sub_keys(full_cand, sub_keys) if (full_cand and sub_keys) else []
                merged_keys = sorted(set(ov_keys) | set(dot_keys))
                if merged_keys:
                    base_v = val if share_refs else copy.deepcopy(val)
                    sub_vals = [var_map[sk] if share_refs else copy.deepcopy(var_map[sk]) for sk in merged_keys]
                    cover = _copy_dunders(val, synth_ir.ArtificialCoverMax(provenance=synth_ir.Provenance.COVER_SUBKEYS, arms=[base_v] + sub_vals))
                    return _apply_select_to_expr(cover, subst_sels, node, share_refs)
            return _apply_select_to_expr(val, subst_sels, node, share_refs)
        return node if (cow and not _sels_changed) else synth_ir.with_fields(node, {"selectors": subst_sels})
    _node_is_synth = isinstance(node, synth_ir.SynthNode)
    out = None if cow else (node.copy() if _node_is_synth else {})
    changed = False
    for k, v in node.items():
        if _node_is_synth and k == "kind":
            continue
        if cow and k in _SUBST_SKIP_KEYS:
            if out is not None:
                out[k] = v
        elif isinstance(v, synth_ir.AST_NODE_TYPES):
            nv = _substitute_idents(v, var_map, share_refs=share_refs, nonfold_ids=nonfold_ids, _has_brk_keys=_has_brk_keys, cow=cow, target_ids=target_ids, _has_sub_keys=_has_sub_keys)
            if nv is not v:
                changed = True
                if out is None:
                    out = synth_ir.shallow_copy(node)
            if out is not None:
                out[k] = nv
        elif isinstance(v, list):
            nl = None
            for _li, _it in enumerate(v):
                if isinstance(_it, synth_ir.AST_NODE_TYPES):
                    ni = _substitute_idents(_it, var_map, share_refs=share_refs, nonfold_ids=nonfold_ids, _has_brk_keys=_has_brk_keys, cow=cow, target_ids=target_ids, _has_sub_keys=_has_sub_keys)
                    if ni is not _it:
                        if nl is None:
                            nl = list(v[:_li])
                        nl.append(ni)
                    elif nl is not None:
                        nl.append(_it)
                elif nl is not None:
                    nl.append(_it)
            if nl is not None:
                changed = True
                if out is None:
                    out = synth_ir.shallow_copy(node)
                out[k] = nl
            elif out is not None:
                out[k] = v
        else:
            if out is not None:
                out[k] = v
    if kind == "BitSelect":
        if out is None:
            _expr = node.get("expr")
            if not isinstance(_expr, synth_ir.AST_NODE_TYPES) or ast_decl._is_canon_int_lit(_expr) or _is_nonfold(node, nonfold_ids):
                return node
            _fpi = ast_decl._fast_plain_lit_info(_expr) if ("__orig_src" not in _expr and "__folded_sym" not in _expr) else None
            _folded = _fpi[0] if _fpi is not None else eval_const_sv_cond(_expr)
            if _folded is None:
                if nonfold_ids is not None:
                    nonfold_ids[id(node)] = node
                return node
            _lit = ast_decl._int_literal_node(_folded)
            for _dk, _dv in _expr.items():
                if _dk.startswith("__"):
                    _lit[_dk] = _dv
            out = synth_ir.shallow_copy(node)
            out["expr"] = _lit
            return out
        _expr = out.get("expr")
        if isinstance(_expr, synth_ir.AST_NODE_TYPES):
            _orig = node.get("expr")
            if ast_decl._is_canon_int_lit(_expr) and "__folded_sym" not in _expr:
                return out
            _fpi = ast_decl._fast_plain_lit_info(_expr) if ("__orig_src" not in _expr and "__folded_sym" not in _expr) else None
            _folded = _fpi[0] if _fpi is not None else eval_const_sv_cond(_expr)
            if _folded is not None:
                _has_meta = ("__orig_src" in _expr or "__folded_sym" in _expr)
                _changed = _has_meta and (_expr is not _orig) and (
                    _expr.get("kind") != _orig.get("kind") or _canonical_ast(_expr) != _canonical_ast(_orig)
                )
                _lit = ast_decl._int_literal_node(_folded)
                for _dk, _dv in _expr.items():
                    if _dk.startswith("__") and not (_changed and _dk in ("__orig_src", "__folded_sym")):
                        _lit[_dk] = _dv
                out["expr"] = _lit
        return out
    if kind in ast_decl._RANGE_SELECT_KINDS:
        if out is None:
            if _is_nonfold(node, nonfold_ids):
                return node
            for _side in ("left", "right"):
                _ep = node.get(_side)
                if isinstance(_ep, synth_ir.AST_NODE_TYPES) and not ast_decl._is_canon_int_lit(_ep):
                    _fpi = ast_decl._fast_plain_lit_info(_ep) if ("__orig_src" not in _ep and "__folded_sym" not in _ep) else None
                    _folded = _fpi[0] if _fpi is not None else eval_const_sv_cond(_ep)
                    if _folded is not None:
                        _lit = ast_decl._int_literal_node(_folded)
                        for _dk, _dv in _ep.items():
                            if _dk.startswith("__"):
                                _lit[_dk] = _dv
                        if out is None:
                            out = synth_ir.shallow_copy(node)
                        out[_side] = _lit
            if out is None:
                if nonfold_ids is not None:
                    nonfold_ids[id(node)] = node
                return node
            return out
        for _side in ("left", "right"):
            _ep = out.get(_side)
            if isinstance(_ep, synth_ir.AST_NODE_TYPES):
                _orig = node.get(_side)
                if ast_decl._is_canon_int_lit(_ep) and "__folded_sym" not in _ep:
                    continue
                _fpi = ast_decl._fast_plain_lit_info(_ep) if ("__orig_src" not in _ep and "__folded_sym" not in _ep) else None
                _folded = _fpi[0] if _fpi is not None else eval_const_sv_cond(_ep)
                if _folded is not None:
                    _has_meta = ("__orig_src" in _ep or "__folded_sym" in _ep)
                    _changed = _has_meta and (_ep is not _orig) and (
                        _ep.get("kind") != _orig.get("kind") or _canonical_ast(_ep) != _canonical_ast(_orig)
                    )
                    _lit = ast_decl._int_literal_node(_folded)
                    for _dk, _dv in _ep.items():
                        if _dk.startswith("__") and not (_changed and _dk in ("__orig_src", "__folded_sym")):
                            _lit[_dk] = _dv
                    out[_side] = _lit
        return out
    _tgt = node if out is None else out
    _okind = _tgt.get("kind", "")
    if _okind == "ArtificialExprSelect":
        _sels = _tgt.get("selectors")
        _bexpr = _tgt.get("expr")
        if (isinstance(_bexpr, synth_ir.AST_NODE_TYPES)
                and isinstance(_sels, list) and len(_sels) == 1
                and isinstance(_sels[0], dict) and _sels[0].get("kind") == "ElementSelect"):
            _sel = _sels[0].get("selector")
            if isinstance(_sel, dict) and _sel.get("kind") == "BitSelect":
                _sexpr = _sel.get("expr")
                if (isinstance(_sexpr, synth_ir.AST_NODE_TYPES)
                        and "__orig_src" not in _bexpr and "__folded_sym" not in _bexpr
                        and "__orig_src" not in _sexpr and "__folded_sym" not in _sexpr):
                    _bi = ast_decl._fast_plain_lit_info(_bexpr)
                    _ii = ast_decl._fast_plain_lit_info(_sexpr)
                    if _bi is not None and _ii is not None:
                        _bval, _bw, _ = _bi
                        _idx = _ii[0]
                        if _idx >= 0 and (_bw is None or _idx < _bw):
                            _bu = (_bval & ((1 << _bw) - 1)) if _bval < 0 else _bval
                            return ast_decl._typed_int_literal_node((_bu >> _idx) & 1, (1, False))
    if changed:
        if _okind in ("UnaryLogicalNotExpression", "PrefixUnaryExpression"):
            _ot = _tgt.get("operatorToken")
            if isinstance(_ot, dict) and _ot.get("text") == "!":
                _opnd = _tgt.get("operand")
                if (isinstance(_opnd, dict) and _opnd.get("kind") == "IntegerLiteralExpression"
                        and "__orig_src" not in _opnd and "__folded_sym" not in _opnd):
                    _lit_d = _opnd.get("literal")
                    _ltxt = _lit_d.get("text") if isinstance(_lit_d, dict) else None
                    if _ltxt == "1'd0":
                        return ast_decl._typed_int_literal_node(1, (1, False))
                    if _ltxt == "1'd1":
                        return ast_decl._typed_int_literal_node(0, (1, False))
        elif _okind in ("LogicalAndExpression", "BinaryExpression"):
            _ot = _tgt.get("operatorToken")
            if isinstance(_ot, dict) and _ot.get("text") == "&&":
                _al = _tgt.get("left")
                _ar = _tgt.get("right")
                if isinstance(_al, synth_ir.AST_NODE_TYPES) and isinstance(_ar, synth_ir.AST_NODE_TYPES):
                    if (_ar.get("kind") == "IntegerLiteralExpression"
                            and "__orig_src" not in _ar and "__folded_sym" not in _ar
                            and isinstance(_ar.get("literal"), dict) and _ar["literal"].get("text") == "1'd1"
                            and _al.get("kind") in ast_decl._ONE_BIT_LOGICAL_KINDS):
                        return _al
                    if (_al.get("kind") == "IntegerLiteralExpression"
                            and "__orig_src" not in _al and "__folded_sym" not in _al
                            and isinstance(_al.get("literal"), dict) and _al["literal"].get("text") == "1'd1"
                            and _ar.get("kind") in ast_decl._ONE_BIT_LOGICAL_KINDS):
                        return _ar
    # W24-A-i: constant index-arithmetic fold. The substitution above swaps
    # only the genvar/loop-var IDENTIFIER leaf -- an index expression like
    # `2*k` or `k+1` is left as an unfolded arithmetic node (`2*0`, `0+1`)
    # after substitution, and is rendered VERBATIM by utils.get_node_name /
    # _selector_idx_text. That spelling fails the simple-index regexes on a
    # write (register_assignment's non-simple-index base-merge promotes the
    # base key to an ArtificialMux) and misses the per-slot key on a read
    # (falls through to the miss ladder's base rung). Fold HERE, before any
    # name is ever rendered, so both the write key and the read spelling
    # land on the SAME literal (`flatten_grp_or[6]`) -- but ONLY when every
    # operand already resolved to a literal: _eval_const_int is called with
    # NO const_map, so a surviving symbolic identifier (anything var_map
    # left untouched) makes the fold fail closed instead of guessing.
    # Never strip casts, signedness, or sized/based literals (context widths).
    _oleft = _tgt.get("left")
    _oright = _tgt.get("right")
    if (_okind != "CastExpression"
            and isinstance(_oleft, synth_ir.AST_NODE_TYPES)
            and isinstance(_oright, synth_ir.AST_NODE_TYPES)):
        if out is None and _is_nonfold(_tgt, nonfold_ids):
            return _tgt
        if _okind == "ConditionalExpression":
            _skip_fold = _is_nonfold(_tgt.get("predicate"), nonfold_ids) or (
                _is_nonfold(_oleft, nonfold_ids) and _is_nonfold(_oright, nonfold_ids)
            )
        else:
            _skip_fold = _is_nonfold(_oleft, nonfold_ids) or _is_nonfold(_oright, nonfold_ids)
        if _skip_fold:
            if nonfold_ids is not None:
                nonfold_ids[id(_tgt)] = _tgt
            return _tgt
        _folded = _eval_const_int(_tgt)
        if _folded is None:
            if nonfold_ids is not None:
                nonfold_ids[id(_tgt)] = _tgt
            return _tgt
        _blocked = (
            contains_cast_expression(_tgt)
            or contains_signed_syntax(_tgt)
            or _has_sized_or_based_lit(_tgt)
        )
        if _blocked:
            if nonfold_ids is not None:
                nonfold_ids[id(_tgt)] = _tgt
            return _tgt
        if -(1 << 31) <= _folded < (1 << 31):
            _lit = ast_decl._int_literal_node(_folded)
            for _dk, _dv in _tgt.items():          # preserve dunder stamps
                if _dk.startswith("__"):
                    _lit[_dk] = _dv
            return _lit
        return _tgt
    if nonfold_ids is not None:
        if _okind in ("ParenthesizedExpression", "ConditionalPattern"):
            _inner = _tgt.get("expression") or _tgt.get("expr")
            if _is_nonfold(_inner, nonfold_ids):
                nonfold_ids[id(_tgt)] = _tgt
        elif isinstance(_tgt.get("operand"), synth_ir.AST_NODE_TYPES) and _oleft is None and _oright is None:
            if _is_nonfold(_tgt.get("operand"), nonfold_ids):
                nonfold_ids[id(_tgt)] = _tgt
        elif _okind == "ConditionalPredicate":
            _conds = _tgt.get("conditions") or ()
            if len(_conds) == 1 and _is_nonfold(_conds[0], nonfold_ids):
                nonfold_ids[id(_tgt)] = _tgt
    return _tgt


# ---------------------------------------------------------
# Control-Flow & AST Logic Mapper
# ---------------------------------------------------------
# incremented by behavioral ForLoopStatement unroll;


# read by register_assignment to tag the origin of each branch so the
# mux dispatcher can distinguish a for-loop one-hot fanout (decoded)
# from a hand-written if / else-if priority chain that happens to also
# use `sel[i]` shaped conditions.
# stack of name-sets, one per active behavioral


# for-loop unroll. register_assignment consults the union to decide whether
# an assignment target is a per-iteration loop-local temp (skip-from-mux:
# register as a plain last-write assignment) rather than a real mux. Nested
# loops push their own frame, so inner locals shadow correctly.



def _base_ident(name):
    # Bare leading identifier of an lhs/rhs name, stripping any index / member
    # / suffix (`acc[3]` -> `acc`, `r.sum` -> `r`).
    m = _BASE_IDENT_RE.match(name or "")
    return m.group(0) if m else (name or "")


def _is_loop_local_name(name):
    # True when `name` (or its bare leading identifier) was declared inside a
    # currently-unrolling for-loop body.
    if not fo4_state._LOOP_LOCAL_FRAMES or not name:
        return False
    base = _base_ident(name)
    for frame in fo4_state._LOOP_LOCAL_FRAMES:
        if name in frame or base in frame:
            return True
    return False


def _node_mentions_base(node, base):
    # True if RHS subtree `node` references an identifier whose bare leading
    # name equals `base`. Detects a self-referential accumulator.
    stack = [node]
    seen = set()
    while stack:
        cur = stack.pop()
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            cid = id(cur)
            if cid in seen:
                continue
            seen.add(cid)
            if cur.get("kind") in ("IdentifierName", "IdentifierSelectName"):
                ident = cur.get("identifier", {})
                txt = ident.get("text", "") if isinstance(ident, dict) else ""
                if _base_ident(txt) == base:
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


def _assignment_is_accumulating(lhs_name, rhs_json):
    # An accumulator depends on its own previous value, so successive iteration
    # writes MUST merge into the ArtificialMux (AOI / reduction tree) even when
    # the target is declared in an enclosing loop scope. Two signatures:
    #   * compound assign (`|=`/`&=`/...) rewritten to `lhs = lhs OP rhs` and
    #     tagged with __compound_op, and
    #   * a hand-written `lhs = lhs OP x` whose RHS names the lhs.
    # A plain per-iteration temp (`rd_sel = sel[i]`) matches neither, so it
    # still skips-from-mux.
    if not isinstance(rhs_json, synth_ir.AST_NODE_TYPES):
        return False
    if rhs_json.get("__compound_op"):
        return True
    base = _base_ident(lhs_name)
    return bool(base) and _node_mentions_base(rhs_json, base)


def _is_range_slice_with_parent_in_map(name, local_map):
    """True iff `name` is a literal range-slice write whose parent (or dot-prefix) is already in `local_map`."""
    if not name or name.endswith("_dpin") or not name.endswith(']'):
        return False
    bdepth = 0
    last_open = -1
    for bi in range(len(name) - 1, -1, -1):
        bc = name[bi]
        if bc == ']':
            bdepth += 1
        elif bc == '[':
            bdepth -= 1
            if bdepth == 0:
                last_open = bi
                break
    if last_open <= 0:
        return False
    tail = name[last_open + 1:-1].strip()
    if ':' not in tail:
        return False
    r = fo4_state._lit_bracket_range_ext(tail)
    if r is None or r[1] <= r[0]:
        return False
    parent = name[:last_open]
    if '[' not in parent and '.' not in parent:
        return False
    if parent in local_map:
        return True
    dot_p = parent
    while '.' in dot_p:
        dot_p = dot_p.rsplit('.', 1)[0]
        if dot_p in local_map:
            return True
    return False


def _mark_proc_dirty(key):
    _stk = fo4_state._PROC_DIRTY_KEYS_STACK
    if _stk and key:
        _stk[-1].add(key)


def register_assignment(lhs_name, rhs_json, local_map, active_conds=None, skip_base_strip=False):
    """Register one assignment lhs := rhs into `local_map`, applying the
    merge semantics the mux/AOI models depend on: a second driver for the same
    LHS merges into an ArtificialMux (condition-aware; over-count-safe, NEVER
    last-wins) unless the write is loop-local (skip-from-mux frame) or an
    accumulating self-reference (x = x | term -> AOI/compound path). Also
    registers indexed/base variants (skip_base_strip=True when the caller
    already resolved bus vs indexed keys). Mutates local_map; returns None."""
    if not lhs_name or not isinstance(rhs_json, synth_ir.AST_NODE_TYPES): return
    active_conds = active_conds or []
    origin = "loop" if fo4_state._FOR_LOOP_DEPTH[0] > 0 else "stmt"

    # Skip-from-mux: a target declared inside the unrolling for-loop body is a
    # per-iteration temporary, not a real N-way mux. Register it as a plain
    # last-write-wins assignment so successive iterations don't merge into a
    # phantom priority ArtificialMux, and so the single signal-map entry stays
    # present for downstream readers (e.g. a `|=` AOI term referencing it).
    # Exception: an ACCUMULATOR (compound `|=`/`&=`, or a self-referential
    # `acc = acc | x`) declared in an *enclosing* loop scope is loop-local by
    # name but its inner-loop writes genuinely accumulate -- those must still
    # merge into the AOI / reduction ArtificialMux, never be skipped.
    if _is_loop_local_name(lhs_name) and not _assignment_is_accumulating(lhs_name, rhs_json):
        _mark_proc_dirty(lhs_name)
        if lhs_name in local_map and isinstance(rhs_json, synth_ir.AST_NODE_TYPES):
            local_map[lhs_name] = synth_ir.with_fields(rhs_json, {"__multi_write": True})
        else:
            local_map[lhs_name] = rhs_json
        return

    def _add_to_map(name, node, conds):
        _mark_proc_dirty(name)
        # Compound-assign marker: when `|=` / `&=` was rewritten upstream
        # to `lhs = lhs OP rhs`, the synthetic RHS carries __compound_op.
        # Promote that onto the ArtificialMux so the dispatcher can route
        # the mux to the AOI / parallel model rather than a priority chain.
        compound_op = node.get("__compound_op") if isinstance(node, synth_ir.AST_NODE_TYPES) else None
        _base_nm = name.split("[", 1)[0].split(".", 1)[0]
        _obs_acc = False
        _rdr_acc = False
        _in_acc_set = False
        for _all_a, _obs_a, _rdr_a in fo4_state._LOOP_ACC_FLAGS_STACK:
            if _base_nm in _all_a or name in _all_a:
                _in_acc_set = True
            if _base_nm in _obs_a or name in _obs_a:
                _obs_acc = True
            if _base_nm in _rdr_a or name in _rdr_a:
                _rdr_acc = True
        _active_jumps = []
        if fo4_state._LOOP_JUMP_STACK:
            _seen_j = set()
            for _cont_l, _brk_l in fo4_state._LOOP_JUMP_STACK:
                for _jc in _cont_l:
                    if id(_jc) not in _seen_j:
                        _active_jumps.append(_jc)
                        _seen_j.add(id(_jc))
                for _jb in _brk_l:
                    if id(_jb) not in _seen_j:
                        _active_jumps.append(_jb)
                        _seen_j.add(id(_jb))
        _ex_pre = local_map.get(name)
        _is_acc_tgt = _in_acc_set or (
            isinstance(_ex_pre, synth_ir.AST_NODE_TYPES)
            and _ex_pre.get("kind") == "ArtificialMux"
            and bool(_ex_pre.get("compound_op") in ("+", "-", "*") or compound_op in ("+", "-", "*"))
        )
        _eff_conds = conds
        _jump_guards = tuple(_active_jumps) if _active_jumps else ()
        if _active_jumps and _is_acc_tgt and name not in local_map:
            _eff_conds = list(conds or ())
            _seen_ec = {id(_c) for _c in _eff_conds}
            for _jc in _active_jumps:
                if id(_jc) not in _seen_ec:
                    _eff_conds.append(_jc)
                    _seen_ec.add(id(_jc))
        _opt_set = fo4_state._OPT_WRITE_OUT[0]
        if _opt_set is not None and not name.endswith("_dpin"):
            if fo4_state._OPTIONAL_WRITE_DEPTH[0] > 0:
                if name not in local_map:
                    _opt_set.add(name)
                else:
                    _prev_ex = local_map[name]
                    if (isinstance(_prev_ex, synth_ir.AST_NODE_TYPES)
                            and _prev_ex.get("kind") == "ArtificialMux"
                            and _prev_ex.get("selects")):
                        _opt_set.add(name)
            elif (_eff_conds or fo4_state._COND_ELSE_DEPTH[0] > 0) and ('[' in name or '.' in name):
                if name not in local_map:
                    _opt_set.add(name)
            elif not _eff_conds and fo4_state._COND_ELSE_DEPTH[0] == 0:
                _opt_set.discard(name)
        _trace_act = None                      # W8 LDE_MUX_TRACE
        _stamp_key = False                     # W8-M merge rule (self-ref)
        if name in local_map:
            ex = local_map[name]
            if isinstance(ex, synth_ir.AST_NODE_TYPES) and ex.get("kind") == "ArtificialMux":
                if ex.get("__snap_frozen"):
                    if isinstance(ex, synth_ir.ArtificialMux):
                        ex = ex.unfreeze_copy()
                    else:
                        ex = synth_ir.shallow_copy(ex)
                        ex["branches"] = list(ex.get("branches") or ())
                        ex["selects"] = list(ex.get("selects") or ())
                        if "branch_origins" in ex:
                            ex["branch_origins"] = list(ex["branch_origins"])
                        if "__loop_jump_conds" in ex:
                            ex["__loop_jump_conds"] = list(ex["__loop_jump_conds"])
                        if "__seq_non_else" in ex:
                            ex["__seq_non_else"] = list(ex["__seq_non_else"])
                        ex.pop("__snap_frozen", None)
                    local_map[name] = ex
                ex["branches"].append(node)
                ex.setdefault("branch_origins", ["stmt"] * (len(ex["branches"]) - 1)).append(origin)
                if (origin == "stmt" and fo4_state._COND_ELSE_DEPTH[0] == 0
                        and not ex.get("is_case") and not compound_op
                        and ('[' in name or '.' in name) and len(ex["branches"]) <= 16):
                    ex.setdefault("__seq_non_else", []).append(len(ex["branches"]) - 1)
                if _eff_conds:
                    _seen_sel = {id(_s) for _s in ex["selects"]}
                    for _c in _eff_conds:
                        if id(_c) not in _seen_sel:
                            ex["selects"].append(_c)
                            _seen_sel.add(id(_c))
                    if fo4_state._COND_ELSE_DEPTH[0] > 0:
                        ex.pop("__opt_implicit_hold", None)
                        ex.pop("__opt_hold_parent", None)
                else:
                    ex.pop("__opt_implicit_hold", None)
                    ex.pop("__opt_hold_parent", None)
                if compound_op and not ex.get("compound_op"):
                    ex["compound_op"] = compound_op
                _trace_act = "append-branch"
                _stamp_key = True
            else:
                _new_pm = synth_ir.ArtificialMux(
                    provenance=synth_ir.Provenance.PROMOTE_MUX,
                    branches=[ex, node],
                    selects=list(_eff_conds or ()),
                    # First branch (the previously-stored value) had its own
                    # origin, which we don't track here -- mark it "stmt" so
                    # the for-loop-one-hot check sees only iteration-origin
                    # branches BEYOND the implicit init.
                    branch_origins=["stmt", origin],
                    compound_op=compound_op,
                )
                if (origin == "stmt" and fo4_state._COND_ELSE_DEPTH[0] == 0
                        and not compound_op and ('[' in name or '.' in name)):
                    _new_pm.seq_non_else = [1]
                local_map[name] = _new_pm
                _trace_act = "promote-to-mux"
                _stamp_key = True
        else:
            if _eff_conds:
                _new_mux = synth_ir.ArtificialMux(
                    provenance=synth_ir.Provenance.COND_BRANCH,
                    branches=[node],
                    selects=list(_eff_conds),
                    branch_origins=[origin],
                    compound_op=compound_op,
                )
                if _is_range_slice_with_parent_in_map(name, local_map):
                    _new_mux.opt_implicit_hold = True
                local_map[name] = _new_mux
                _trace_act = "new-conditional"
                _stamp_key = True
            else:
                local_map[name] = node
                _trace_act = "plain-store"

        # W8-M merge rule: every ArtificialMux container carries its own
        # registration key. The emitter needs it for the STRUCTURAL
        # self-reference exclusion (a branch whose identifier resolves to
        # the site's own key is an accumulate, and the LoopBreak channel
        # alone provably misses the stmt-origin form -- the
        # selfref_notloop gate caught exactly that). Composition-time
        # re-registration overwrites the stamp with the composed key, so
        # the emitter sees the full name.
        if _stamp_key:
            _c = local_map.get(name)
            if isinstance(_c, synth_ir.AST_NODE_TYPES) and _c.get("kind") == "ArtificialMux":
                _c["__key"] = name
        if _jump_guards or _obs_acc or _rdr_acc:
            _c = local_map.get(name)
            if isinstance(_c, synth_ir.AST_NODE_TYPES) and _c.get("kind") == "ArtificialMux":
                if _jump_guards:
                    _lj = _c.setdefault("__loop_jump_conds", [])
                    _seen_lj = {id(_j) for _j in _lj}
                    for _jc in _jump_guards:
                        if id(_jc) not in _seen_lj:
                            _lj.append(_jc)
                            _seen_lj.add(id(_jc))
                    _c["__no_csa"] = True
                if _obs_acc:
                    _c["__no_csa"] = True
                    _c["__serial_acc"] = True
                elif _rdr_acc:
                    _c["__no_csa"] = True

        # W8 LDE_MUX_TRACE (opt-in, env-gated; zero effect when unset):
        # registration-side record so KEY FORMATION is visible, not just
        # emission. Uncapped, undeduped -- every matching call prints. The
        # ArtificialMux container is stamped with its key/module/psig so the
        # emission side (which otherwise has no key) can match and report;
        # the stamp exists ONLY under the env var, so default node shapes
        # are untouched.
        if fo4_state._MUX_TRACE:
            _pat = fo4_state._MUX_TRACE
            _cur = local_map.get(name)
            if isinstance(_cur, synth_ir.AST_NODE_TYPES) and _cur.get("kind") == "ArtificialMux":
                _cur["__trace_key"] = name
                _cur["__trace_mod"] = fo4_state._TRACE_CUR_MODULE[0] or ""
                _cur["__trace_psig"] = repr(fo4_state._PSIG_CTX[0])[:120]
            _idents = mux_trace_idents(node)
            _mod = fo4_state._TRACE_CUR_MODULE[0] or ""
            if (_pat in name or _pat in _mod
                    or any(_pat in _i for _i in _idents)):
                import sys as _ts
                print("[MUX-TRACE][REG] module=%r key=%r action=%s origin=%s "
                      "conds=%d compound_op=%r psig=%s rhs_kind=%s "
                      "rhs_idents=%s"
                      % (_mod, name, _trace_act, origin,
                         len(conds or []), compound_op,
                         repr(fo4_state._PSIG_CTX[0])[:100],
                         node.get("kind") if isinstance(node, synth_ir.AST_NODE_TYPES) else "?",
                         _idents), file=_ts.stderr)

    if not skip_base_strip and not lhs_name.endswith("_dpin") and lhs_name.endswith(']') and lhs_name.count('[') >= 2:
        _bdepth = 0
        _last_open = -1
        for _bi in range(len(lhs_name) - 1, -1, -1):
            _bc = lhs_name[_bi]
            if _bc == ']':
                _bdepth += 1
            elif _bc == '[':
                _bdepth -= 1
                if _bdepth == 0:
                    _last_open = _bi
                    break
        if _last_open > 0:
            _parent_name = lhs_name[:_last_open]
            _tail = lhs_name[_last_open + 1:-1].strip()
            if (_parent_name and '[' in _parent_name
                    and fo4_state._lit_bracket_range_ext(_tail) is None
                    and (('+:' in _tail or '-:' in _tail)
                         or (':' not in _tail
                             and isinstance(rhs_json, synth_ir.AST_NODE_TYPES)
                             and rhs_json.get("kind") == "ArtificialDynWriteSel"))):
                register_assignment(_parent_name, rhs_json, local_map, active_conds)
                return

    _add_to_map(lhs_name, rhs_json, active_conds)
    if skip_base_strip:
        return
    if '[' in lhs_name:
        # strip the bracket group but preserve any suffix (e.g. _dpin)
        b_open = lhs_name.index('[')
        depth = 0
        b_close = -1
        for i in range(b_open, len(lhs_name)):
            c = lhs_name[i]
            if c == '[': depth += 1
            elif c == ']':
                depth -= 1
                if depth == 0:
                    b_close = i
                    break
        if b_close >= 0:
            base_name = lhs_name[:b_open] + lhs_name[b_close+1:]
            bracket_content = lhs_name[b_open+1:b_close]
        else:
            base_name = lhs_name[:b_open]
            bracket_content = lhs_name[b_open+1:]
        # Bug 3: skip base-name registration when the lhs uses a "simple" index
        # (literal number, slice like "3:0", or a single bare identifier such
        # as a genvar). Those generate per-element fanouts rather than a true
        # priority-mux on the base; merging them all into one base ArtificialMux
        # produces a fake N-deep priority chain. Reader-side code falls back to
        # enumerated-entry lookup for `signal[*]` when the base is missing.
        # Fix A: dotted identifiers (prefix_identifiers turns g_ent into
        # mod.g_ent; the dot is harmless but used to break this check).
        # Pure-identifier (with optional dotted hierarchy), pure literal,
        # or range-select-of-simple all count as "simple".
        _stripped = bracket_content.strip()
        is_simple_index = (
            not _stripped or
            bool(_SIMPLE_INDEX_RE1.match(_stripped)) or
            bool(_SIMPLE_INDEX_RE2.match(_stripped)) or
            bool(_SIMPLE_INDEX_RE3.match(_stripped))
        )
        if base_name and base_name != lhs_name and not is_simple_index:
            # DEBUG: trace base merges so we can see which lhs patterns escape
            # the simple-index filter on real designs. Logged at DEBUG level so
            # `-v` exposes them; otherwise silent.
            try:
                logging.getLogger(__name__).debug(
                    "BASE MERGE: lhs=%r -> base=%r, idx=%r", lhs_name, base_name, bracket_content)
            except Exception:
                pass
            _add_to_map(base_name, rhs_json, active_conds)
        if not lhs_name.endswith("_dpin") and lhs_name.endswith(']') and lhs_name.count('[') >= 2:
            _bdepth = 0
            _last_open = -1
            for _bi in range(len(lhs_name) - 1, -1, -1):
                _bc = lhs_name[_bi]
                if _bc == ']':
                    _bdepth += 1
                elif _bc == '[':
                    _bdepth -= 1
                    if _bdepth == 0:
                        _last_open = _bi
                        break
            if _last_open > 0:
                _parent_name = lhs_name[:_last_open]
                _tail = lhs_name[_last_open + 1:-1].strip()
                if _parent_name and '[' in _parent_name and ':' in _tail:
                    _r = fo4_state._lit_bracket_range_ext(_tail)
                    if _r is not None and _r[1] > _r[0]:
                        _is_cond_or_ps = (
                            bool(active_conds)
                            or (isinstance(rhs_json, synth_ir.AST_NODE_TYPES) and rhs_json.get("kind") == "ConditionalExpression")
                        )
                        _pm_key = (id(local_map), _parent_name)
                        _entry = fo4_state._PENDING_2D_RANGE_MERGES.get(_pm_key)
                        if _entry is None or _entry[0] is not local_map:
                            _entry = [local_map, [], False]
                            fo4_state._PENDING_2D_RANGE_MERGES[_pm_key] = _entry
                        _pending = _entry[1]
                        _cond_copy = list(active_conds) if active_conds is not None else None
                        _cond_id_sig = tuple(id(_c) for _c in active_conds) if active_conds else ()

                        def _bind_hold_parent(_sig_key):
                            _ex_k = local_map.get(_sig_key)
                            if isinstance(_ex_k, synth_ir.AST_NODE_TYPES) and _ex_k.get("__opt_implicit_hold"):
                                if _ex_k.get("__snap_frozen"):
                                    if isinstance(_ex_k, synth_ir.ArtificialMux):
                                        _ex_k = _ex_k.unfreeze_copy()
                                    else:
                                        _ex_k = synth_ir.shallow_copy(_ex_k)
                                        _ex_k["branches"] = list(_ex_k.get("branches") or ())
                                        _ex_k["selects"] = list(_ex_k.get("selects") or ())
                                        if "branch_origins" in _ex_k:
                                            _ex_k["branch_origins"] = list(_ex_k["branch_origins"])
                                        if "__loop_jump_conds" in _ex_k:
                                            _ex_k["__loop_jump_conds"] = list(_ex_k["__loop_jump_conds"])
                                        if "__seq_non_else" in _ex_k:
                                            _ex_k["__seq_non_else"] = list(_ex_k["__seq_non_else"])
                                        _ex_k.pop("__snap_frozen", None)
                                    _mark_proc_dirty(_sig_key)
                                    local_map[_sig_key] = _ex_k
                                _ex_k["__opt_hold_parent"] = _parent_name

                        def _merge_parent_slice(_rhs_m, _conds_m, _mark_opt=False):
                            _opt_s = fo4_state._OPT_WRITE_OUT[0]
                            _keep_opt = (_opt_s is not None and (_mark_opt or _parent_name in _opt_s))
                            _add_to_map(_parent_name, _rhs_m, _conds_m)
                            _p_node = local_map.get(_parent_name)
                            if isinstance(_p_node, synth_ir.AST_NODE_TYPES) and _p_node.get("kind") == "ArtificialMux":
                                _p_node["__opt_is_hold_parent"] = _parent_name
                            if _keep_opt and not _parent_name.endswith("_dpin"):
                                _opt_s.add(_parent_name)

                        if _entry[2]:
                            _bind_hold_parent(lhs_name)
                            _merge_parent_slice(rhs_json, active_conds)
                            _pending.append((_r, rhs_json, _cond_copy, _is_cond_or_ps, lhs_name, _cond_id_sig))
                        else:
                            if any(
                                (
                                    _r != _rp
                                    or (
                                        bool(active_conds) and _cp
                                        and (fo4_state._COND_ELSE_DEPTH[0] == 0 or _cond_id_sig != _csig_p)
                                    )
                                )
                                and _r[0] <= _rp[1] and _rp[0] <= _r[1]
                                and (_is_cond_or_ps or _cp)
                                for _rp, _, _, _cp, _, _csig_p in _pending
                            ):
                                _entry[2] = True
                                _parent_was_new = (_parent_name not in local_map)
                                _bind_hold_parent(lhs_name)
                                for _, _rhs_p, _conds_p, _, _k_p, _ in _pending:
                                    _bind_hold_parent(_k_p)
                                    _merge_parent_slice(_rhs_p, _conds_p, _mark_opt=_parent_was_new)
                                _merge_parent_slice(rhs_json, active_conds, _mark_opt=_parent_was_new)
                            _pending.append((_r, rhs_json, _cond_copy, _is_cond_or_ps, lhs_name, _cond_id_sig))


def _register_assignment_expand(lhs_name, rhs, local_map, active_conds=None, is_ff=False):
    """register_assignment, but if `rhs` is an InlinedStructReturn (the inline
    result of a struct field-return function, see inline_function_call), expand
    it into per-field keys `lhs.suffix` so each field (e.g.
    entry_s1[g].pkt.payload_dat) is a real, resolvable signal/endpoint. The
    whole struct is also registered under `lhs` for whole-struct readers. For
    a non-struct rhs this is exactly register_assignment (with the `_dpin`
    suffix when is_ff)."""
    if isinstance(rhs, synth_ir.AST_NODE_TYPES) and rhs.get("kind") == "InlinedStructReturn":
        for _suffix, _fnode in rhs.get("fields", {}).items():
            _base = lhs_name + ("" if _suffix.startswith("[") else ".") + _suffix
            _key = f"{_base}_dpin" if is_ff else _base
            register_assignment(_key, _fnode, local_map, active_conds)
        _whole = f"{lhs_name}_dpin" if is_ff else lhs_name
        register_assignment(_whole, rhs, local_map, active_conds)
    else:
        _key = f"{lhs_name}_dpin" if is_ff else lhs_name
        register_assignment(_key, rhs, local_map, active_conds)


def _apply_seq_pkg_import(stmt, blk_imp_v, blk_non_imp, blk_lp_vals, blk_lp_types,
                          cur_cm, cur_pt, cur_ucm, proc_const, pc_saved):
    """Apply one PackageImportDeclaration inside a SequentialBlockStatement using
    whole-block SV LRM 26.3 precedence (explicit > wildcard, local decls win)."""
    _dn = ast_decl._collect_pkg_import_names(stmt) - blk_non_imp
    if _dn:
        cur_cm = ast_decl._strip_shadow(cur_cm, _dn) or {}
        cur_pt = ast_decl._strip_shadow(cur_pt, _dn)
        cur_ucm = _strip_shadow_unroll(cur_ucm, _dn)
        if "*" in _dn:
            if blk_lp_vals:
                cur_cm = dict(cur_cm)
                cur_cm.update(blk_lp_vals)
                if cur_ucm is not None:
                    cur_ucm = _merge_unroll_dict(cur_ucm, blk_lp_vals)
            if blk_lp_types:
                cur_pt = dict(cur_pt or {})
                cur_pt.update(blk_lp_types)
        if proc_const is not None:
            for _dnm in _dn:
                if _dnm != "*":
                    if _dnm not in pc_saved:
                        pc_saved[_dnm] = (_dnm in proc_const, proc_const.get(_dnm))
                    proc_const.pop(_dnm, None)
    _add_imp = (
        {k: v for k, v in blk_imp_v.items() if "*" in _dn or k in _dn}
        if (blk_imp_v and _dn) else {}
    )
    if _add_imp:
        cur_cm = dict(cur_cm)
        cur_cm.update(_add_imp)
        if cur_ucm is not None:
            cur_ucm = _merge_unroll_dict(cur_ucm, _add_imp)
        if proc_const is not None:
            for _ik in _add_imp:
                if _ik not in pc_saved:
                    pc_saved[_ik] = (_ik in proc_const, proc_const.get(_ik))
                proc_const.pop(_ik, None)
    return cur_cm, cur_pt, cur_ucm, _dn, _add_imp
