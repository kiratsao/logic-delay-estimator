import re
import logging
import copy
import time
from types import MappingProxyType
import fo4_state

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
from utils import (_canonical_ast, _psig_warn_once, _selector_idx_text, _syntax_text, extract_signals,
                   mux_trace_idents, extract_single_name, get_base_name, get_node_name, get_text_safe)
from const_eval import (_eval_const_int, _extract_invocation_args, _extract_sys_name,
                        _r3_eval, _r3_expr_text, _sv_parse_lit, _trunc_div,
                        contains_cast_expression, contains_signed_syntax,
                        eval_const_sv_cond, infer_const_expr_type)
from knobs import W31_B_ON as _W31_B_ON

__all__ = ['walk_json_for_assignments', 'extract_function_decls', 'extract_param_values', 'extract_param_types', '_last_assign_rhs_to', '_find_func_return', '_substitute_idents', '_fold_const_selects', '_collect_select_ident_signals', '_collect_folded_select_signals', '_strip_shadow', '_extract_for_bounds', '_extract_genvar_bounds', '_extract_step_value', '_extract_loop_step', '_step_reaches_bound', '_cur_module_name', '_loop_body_lhs_names', '_warn_loopform_unrecognised', '_report_unroll_cap', '_loop_continues', '_int_literal_node', '_loop_body_decl_names', '_detect_popcount_for', '_extract_predicate_expr', '_process_stmt_inline', '_unwrap_prop_seq', '_extract_call_fname', '_body_has_return_stmt', '_body_assigns_func_name', 'inline_function_call', 'inline_calls_in_tree', '_base_ident', '_is_loop_local_name', '_node_mentions_base', '_assignment_is_accumulating', 'register_assignment', '_register_assignment_expand', '_psig_of_body', '_reachable_visit_key', '_int_params_of_body', '_ifgen_cond_loop_invariant', '_genblock_label', '_ifgen_chain', '_scan_bare_ifgen', '_has_loop_generate', '_has_param_for_loop', '_walk_ifgen_psig', '_psig_resolve_count', '_resolve_module_signals', '_resolve_module_const_map', '_resolve_module_for_bodies', 'extract_decl_widths', 'parse_module_interface', '_psig_of_body_memo', '_census_scan_wrapper_params']


def _has_loop_generate(mod_json):
    """True iff mod_json contains any LoopGenerate node."""
    stack = [mod_json]
    while stack:
        cur = stack.pop()
        if isinstance(cur, dict):
            if cur.get("kind") == "LoopGenerate":
                return True
            for v in cur.values():
                if isinstance(v, (dict, list)):
                    stack.append(v)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
    return False


def _has_param_for_loop(mod_json):
    """True iff mod_json contains a ForLoopStatement and declares parameters."""
    has_for = False
    has_param = False
    stack = [mod_json]
    while stack:
        cur = stack.pop()
        if isinstance(cur, dict):
            k = cur.get("kind", "")
            if k in ("ForLoopStatement", "LoopStatement", "DoWhileStatement"):
                has_for = True
            elif k in ("ParameterDeclaration", "ParameterPortList", "TypeParameterDeclaration"):
                has_param = True
            if has_for and has_param:
                return True
            for v in cur.values():
                if isinstance(v, (dict, list)):
                    stack.append(v)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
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
        if isinstance(cur, dict):
            if cur.get("kind") == "HierarchyInstantiation":
                return [], False
            for v in cur.values():
                if isinstance(v, (dict, list)):
                    stack.append(v)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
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
            if isinstance(cur, dict):
                ck = cur.get("kind", "")
                if ck == "LoopGenerate" and isinstance(cur.get("block"), dict):
                    loop_blocks.add(id(cur["block"]))
                elif ck == "GenerateBlock" and id(cur) not in loop_blocks:
                    if _gen_direct_decl_names(cur.get("members")) & local_set:
                        return [], False
                for v in cur.values():
                    if isinstance(v, (dict, list)):
                        check_stack.append(v)
            elif isinstance(cur, list):
                for it in cur:
                    if isinstance(it, (dict, list)):
                        check_stack.append(it)
    return local_sigs, bool(local_sigs)


def _collect_enum_member_names(type_node):
    """Collect enumerator constant names from EnumType (including nested in structs/unions)."""
    names = set()
    if not isinstance(type_node, dict):
        return names
    stack = [type_node]
    while stack:
        cur = stack.pop()
        if not isinstance(cur, dict):
            continue
        ck = cur.get("kind", "")
        if ck == "EnumType":
            for em in (cur.get("members") or ()):
                if isinstance(em, dict) and em.get("kind") != "Comma":
                    nm = get_text_safe(em.get("name"))
                    if nm:
                        names.add(nm)
        elif ck in ("StructType", "UnionType", "StructUnionType"):
            for sm in (cur.get("members") or ()):
                if isinstance(sm, dict):
                    sty = sm.get("type")
                    if isinstance(sty, dict):
                        stack.append(sty)
    return names


def _collect_pkg_import_names(node):
    """Collect imported item names (or '*' for unknown wildcard) from PackageImportDeclaration."""
    names = set()
    if not isinstance(node, dict):
        return names
    for item in (node.get("items") or ()):
        if not isinstance(item, dict) or item.get("kind") != "PackageImportItem":
            continue
        it = item.get("item")
        if isinstance(it, dict):
            if it.get("kind") == "Star" or get_text_safe(it) == "*":
                pkg_nm = get_text_safe(item.get("package"))
                pkg_syms = fo4_state._PKG_EXPORT_NAMES.get(pkg_nm) if pkg_nm else None
                if pkg_syms is not None:
                    names.update(pkg_syms)
                else:
                    names.add("*")
            else:
                nm = get_text_safe(it)
                if nm:
                    names.add(nm)
    return names


def _gen_direct_decl_names(members):
    """Return direct declaration and enum-member names introduced in `members`."""
    names = set()
    for m in (members if isinstance(members, list) else ()):
        if not isinstance(m, dict):
            continue
        mk = m.get("kind", "")
        if mk in ("DataDeclaration", "NetDeclaration"):
            for d in (m.get("declarators") or ()):
                if isinstance(d, dict) and d.get("kind") != "Comma":
                    nm = get_text_safe(d.get("name"))
                    if nm:
                        names.add(nm)
            names.update(_collect_enum_member_names(m.get("type")))
        elif mk == "TypedefDeclaration":
            nm = get_text_safe(m.get("name"))
            if nm:
                names.add(nm)
            names.update(_collect_enum_member_names(m.get("type")))
        elif mk == "ParameterDeclarationStatement":
            pd = m.get("parameter")
            if isinstance(pd, dict) and pd.get("kind") == "ParameterDeclaration":
                names.update(_collect_enum_member_names(pd.get("type")))
        elif mk == "GenvarDeclaration":
            for ident in (m.get("identifiers") or ()):
                if isinstance(ident, dict) and ident.get("kind") != "Comma":
                    nm = get_base_name(ident)
                    if nm:
                        names.add(nm)
        elif mk == "PackageImportDeclaration":
            names.update(_collect_pkg_import_names(m))
    return names


def _gen_shadows_locals(node, local_names):
    """True iff a nested GenerateBlock inside `node` redeclares any name in `local_names`."""
    if not local_names:
        return False
    stack = [node]
    while stack:
        n = stack.pop()
        if isinstance(n, dict):
            if n.get("kind") == "GenerateBlock" and (
                    _gen_direct_decl_names(n.get("members")) & local_names):
                return True
            stack.extend(v for v in n.values() if isinstance(v, (dict, list)))
        elif isinstance(n, list):
            stack.extend(v for v in n if isinstance(v, (dict, list)))
    return False


def _gen_subst_locals(node, subst, local_names, nonfold_ids=None, cow=False):
    """_substitute_idents dropping any local signal shadowed by a nested GenerateBlock."""
    if isinstance(node, list):
        if cow:
            out_l = None
            for idx, i in enumerate(node):
                if isinstance(i, (dict, list)):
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
        return [_gen_subst_locals(i, subst, local_names, nonfold_ids=nonfold_ids, cow=False) if isinstance(i, (dict, list)) else i
                for i in node]
    if not local_names or not _gen_shadows_locals(node, local_names):
        return _substitute_idents(node, subst, nonfold_ids=nonfold_ids, _has_brk_keys=False, cow=cow)
    if node.get("kind") == "GenerateBlock":
        own = _gen_direct_decl_names(node.get("members")) & local_names
        if own:
            subst = {k: v for k, v in subst.items() if k not in own}
            local_names = local_names - own
    if cow:
        out = None
        for k, v in node.items():
            if isinstance(v, (dict, list)):
                nv = _gen_subst_locals(v, subst, local_names, nonfold_ids=nonfold_ids, cow=True)
                if nv is not v:
                    if out is None:
                        out = dict(node)
                    out[k] = nv
        return node if out is None else out
    out = {}
    for k, v in node.items():
        out[k] = (_gen_subst_locals(v, subst, local_names, nonfold_ids=nonfold_ids, cow=False)
                  if isinstance(v, (dict, list)) else v)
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
        _resolve_lexical_typedef_map(_cur_mod_t, _pkg_t, block_tds, eff_cm)
        if (block_tds or fo4_state._ENCL_TYPEDEF_STACK) else {}
    )
    _decl_tys = {}
    for _mit in (members or ()):
        if isinstance(_mit, dict) and _mit.get("kind") in ("DataDeclaration", "NetDeclaration"):
            _mty = _mit.get("type")
            for _mdcl in (_mit.get("declarators") or ()):
                if isinstance(_mdcl, dict):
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
            if _mtk in _R3_ATOM_DIMS:
                _mdims, _mtn = _R3_ATOM_DIMS[_mtk], None
            elif _mtk == "NamedType":
                _mdims = _r3_dims_of(_mty, eff_cm)
                _raw_tn = _r3_type_name(_mty)
                if _raw_tn and _is_unqual_named_type(_mty) and _raw_tn in _td_map:
                    _tent = _td_map[_raw_tn]
                    _tbw = (
                        _tent["dims"][0]
                        if isinstance(_tent, dict) and _tent.get("k") == "alias"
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
                _mdims = _r3_dims_of(_mty, eff_cm)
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
        if isinstance(cur, dict):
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
                if isinstance(v, (dict, list)):
                    stack.append(v)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
    return False


def _eval_select_index(expr, const_map=None, param_types=None):
    """Evaluate a constant select/range endpoint using SV width/signedness rules first."""
    val = eval_const_sv_cond(expr, const_map, param_types)
    if val is not None:
        return val
    if not const_map:
        return None
    return _eval_const_int(expr, const_map)


_RANGE_SELECT_KINDS = (
    "SimpleRangeSelect",
    "RangeSelect",
    "AscendingRangeSelect",
    "DescendingRangeSelect",
)


def _is_canon_int_lit(expr):
    """True iff expr is already a canonical decimal IntegerLiteralExpression without __orig_src."""
    if expr.get("kind") != "IntegerLiteralExpression" or "__orig_src" in expr or expr.get("__uninit_decl"):
        return False
    lit = expr.get("literal")
    txt = lit.get("text", "") if isinstance(lit, dict) else ""
    return bool(txt) and (txt == "0" or (txt.isdigit() and not txt.startswith("0")))


_ONE_BIT_LOGICAL_KINDS = frozenset((
    "LogicalAndExpression", "LogicalOrExpression", "UnaryLogicalNotExpression",
    "EqualityExpression", "InequalityExpression",
    "LessThanExpression", "GreaterThanExpression",
    "LessThanEqualExpression", "GreaterThanEqualExpression",
    "CaseEqualityExpression", "CaseInequalityExpression",
))


def _fast_plain_lit_info(node):
    """Return (val, width, is_signed) for plain decimal or <w>'d/<w>'sd literals without full SV eval."""
    if not isinstance(node, dict) or node.get("__uninit_decl"):
        return None
    k = node.get("kind", "")
    if k == "IntegerLiteralExpression":
        lit = node.get("literal")
        raw = lit.get("text", "") if isinstance(lit, dict) else ""
        if not raw:
            return None
        if raw.isascii() and raw.isdigit():
            return (int(raw), 32, True)
        ap = raw.find("'")
        if ap > 0 and raw[:ap].isascii() and raw[:ap].isdigit():
            rest = raw[ap + 1:]
            if len(rest) >= 2 and rest[0] == "d" and rest[1:].isascii() and rest[1:].isdigit():
                sw = int(raw[:ap])
                if 0 < sw <= 1024:
                    return (int(rest[1:]) & ((1 << sw) - 1), sw, False)
            if len(rest) >= 3 and rest[0] == "s" and rest[1] == "d" and rest[2:].isascii() and rest[2:].isdigit():
                sw = int(raw[:ap])
                if 0 < sw <= 1024:
                    v = int(rest[2:]) & ((1 << sw) - 1)
                    if v >= (1 << (sw - 1)):
                        v -= (1 << sw)
                    return (v, sw, True)
        return None
    if k == "IntegerVectorExpression":
        base_n = node.get("base")
        val_n = node.get("value")
        sz_n = node.get("size")
        base_t = (base_n.get("text", "") if isinstance(base_n, dict) else "").strip().lower()
        val_t = (val_n.get("text", "") if isinstance(val_n, dict) else "").strip()
        sz_t = (sz_n.get("text", "") if isinstance(sz_n, dict) else "").strip()
        if base_t in ("'d", "d") and val_t.isascii() and val_t.isdigit():
            v = int(val_t)
            if not sz_t:
                return (v, max(32, v.bit_length()), False)
            if sz_t.isascii() and sz_t.isdigit():
                sw = int(sz_t)
                if 0 < sw <= 1024:
                    return (v & ((1 << sw) - 1), sw, False)
        return None
    return None


_SEL_IDENT_SKIP_KEYS = frozenset((
    "kind", "operator", "operatorToken", "attributes", "trivia",
    "openBrace", "closeBrace", "openParen", "closeParen",
    "openBracket", "closeBracket", "comma", "colon", "question",
    "apostrophe", "type", "name", "member",
))


def _ast_expr_uses_any_ident(node, names=None):
    """True iff expression AST `node` references any ident in `names` (or any ident if None)."""
    if not isinstance(node, dict):
        return False
    stack = [(node, False)]
    visited = set()
    while stack:
        cur, in_member = stack.pop()
        if isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append((it, in_member))
            continue
        if not isinstance(cur, dict):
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
            if isinstance(sels, (dict, list)):
                stack.append((sels, False))
            continue
        if ck in ("ScopedName", "ClassScopedName"):
            sep_node = cur.get("separator")
            is_scope_res = ck == "ClassScopedName" or (
                isinstance(sep_node, dict) and (
                    sep_node.get("text") == "::" or sep_node.get("kind") == "DoubleColon"
                )
            )
            if not is_scope_res:
                left = cur.get("left")
                if isinstance(left, (dict, list)):
                    stack.append((left, in_member))
            right = cur.get("right")
            if isinstance(right, (dict, list)):
                stack.append((right, True))
            continue
        if ck in ("ElementSelectExpression", "ElementSelect"):
            sel = cur.get("selector")
            if isinstance(sel, (dict, list)):
                stack.append((sel, False))
            base = cur.get("left") or cur.get("value") or cur.get("expr")
            if isinstance(base, (dict, list)):
                stack.append((base, in_member))
            continue
        if ck == "MemberAccessExpression":
            base = cur.get("value") or cur.get("expression") or cur.get("expr") or cur.get("left")
            if isinstance(base, (dict, list)):
                stack.append((base, in_member))
            continue
        if ck == "InvocationExpression":
            args = cur.get("arguments")
            if isinstance(args, (dict, list)):
                stack.append((args, False))
            continue
        if ck in ("NamedArgument", "NamedPortConnection"):
            ex = cur.get("expr")
            if isinstance(ex, (dict, list)):
                stack.append((ex, False))
            continue
        if ck in ("CastExpression", "SignedCastExpression"):
            for key in ("left", "right", "expression", "expr", "inner"):
                val = cur.get(key)
                if isinstance(val, (dict, list)):
                    stack.append((val, in_member))
            continue
        for key, val in cur.items():
            if key in _SEL_IDENT_SKIP_KEYS:
                continue
            if isinstance(val, (dict, list)):
                stack.append((val, in_member))
    return False


def _iter_signal_selectors(node):
    """Yield selector subtrees attached to an indexed signal AST node."""
    stack = [node]
    visited = set()
    while stack:
        cur = stack.pop()
        if not isinstance(cur, dict):
            continue
        cid = id(cur)
        if cid in visited:
            continue
        visited.add(cid)
        ck = cur.get("kind", "")
        if ck == "IdentifierSelectName":
            for sel in (cur.get("selectors") or ()):
                if isinstance(sel, dict) and sel.get("kind", "") != "MemberSelect":
                    yield sel
            continue
        if ck in ("ElementSelectExpression", "ElementSelect"):
            sel = cur.get("selector")
            if isinstance(sel, dict):
                yield sel
            nxt = cur.get("left") or cur.get("value") or cur.get("expr")
            if isinstance(nxt, dict):
                stack.append(nxt)
            continue
        if ck == "MemberAccessExpression":
            nxt = cur.get("value") or cur.get("expression") or cur.get("expr") or cur.get("left")
            if isinstance(nxt, dict):
                stack.append(nxt)
            continue
        if ck == "ScopedName":
            sep_node = cur.get("separator")
            is_scope_res = isinstance(sep_node, dict) and (
                sep_node.get("text") == "::" or sep_node.get("kind") == "DoubleColon"
            )
            r = cur.get("right")
            l = cur.get("left")
            if isinstance(r, dict):
                stack.append(r)
            if not is_scope_res and isinstance(l, dict):
                stack.append(l)
            continue


def _ast_node_has_folded_sym_select(node):
    """True iff any selector of signal AST `node` contains a `__folded_sym` literal."""
    if isinstance(node, dict) and node.get("kind") == "IdentifierName":
        return False
    if isinstance(node, dict) and node.get("kind") == "IdentifierSelectName":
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
                if isinstance(it, (dict, list)):
                    stack.append(it)
            continue
        if not isinstance(cur, dict):
            continue
        cid = id(cur)
        if cid in visited:
            continue
        visited.add(cid)
        if cur.get("__folded_sym"):
            return True
        for val in cur.values():
            if isinstance(val, (dict, list)):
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
    if _depth > fo4_state._NAME_MAX_DEPTH or not isinstance(node, dict):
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
        if isinstance(v, dict):
            if "text" in v or v.get("kind", "") in _SUBST_LEAF_KINDS:
                continue
            _collect_select_signals_where(v, pred, descend_selectors, _depth + 1, _visited, out)
        elif isinstance(v, list):
            for item in v:
                if isinstance(item, dict):
                    if "text" in item or item.get("kind", "") in _SUBST_LEAF_KINDS:
                        continue
                    _collect_select_signals_where(item, pred, descend_selectors, _depth + 1, _visited, out)
    return out


def _collect_select_ident_signals(node, names, _visited=None):
    """Collect signal keys whose selector AST references any identifier in `names`."""
    if not names or not isinstance(node, dict):
        return []
    return _collect_select_signals_where(
        node,
        lambda sn: _signal_node_selectors_use_any_ident(sn, names),
        descend_selectors=True,
        _visited=_visited,
    )


def _collect_folded_select_signals(node, _visited=None):
    """Collect signal keys whose selector AST carries any folded identifier-bearing literal."""
    if not isinstance(node, dict):
        return []
    if node.get("kind") == "IdentifierSelectName":
        sels = node.get("selectors")
        if isinstance(sels, list) and len(sels) == 1:
            es = sels[0]
            if isinstance(es, dict) and es.get("kind") == "ElementSelect":
                sl = es.get("selector")
                if isinstance(sl, dict) and sl.get("kind") == "BitSelect":
                    ex = sl.get("expr")
                    if (isinstance(ex, dict)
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
    lit = _int_literal_node(val)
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
    if not isinstance(node, dict):
        return node
    k = node.get("kind", "")
    if not k or k in _FOLD_LEAF_KINDS or "text" in node:
        return node
    if k == "ArtificialExprSelect":
        base_expr = node.get("expr")
        sels = node.get("selectors")
        if (isinstance(base_expr, dict)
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
                if (isinstance(sel_expr, dict)
                        and "__orig_src" not in base_expr and "__folded_sym" not in base_expr
                        and "__orig_src" not in sel_expr and "__folded_sym" not in sel_expr):
                    base_info = _sv_parse_lit(base_expr)
                    idx_v = _eval_select_index(sel_expr, const_map, param_types)
                    if base_info is not None and idx_v is not None:
                        base_v, base_w, _ = base_info
                        if base_w is not None and 0 <= idx_v < base_w:
                            base_u = (base_v & ((1 << base_w) - 1)) if base_v < 0 else base_v
                            return _typed_int_literal_node((base_u >> idx_v) & 1, (1, False))
    if k == "BitSelect":
        expr = node.get("expr")
        if isinstance(expr, dict):
            if _is_canon_int_lit(expr):
                return node
            val = _eval_select_index(expr, const_map, param_types)
            if val is not None:
                out = dict(node)
                out["expr"] = _stamp_folded_select_lit(expr, val)
                return out
    if k in _RANGE_SELECT_KINDS:
        out = None
        for side in ("left", "right"):
            ep = node.get(side)
            if isinstance(ep, dict):
                if _is_canon_int_lit(ep):
                    continue
                val = _eval_select_index(ep, const_map, param_types)
                if val is not None:
                    if out is None:
                        out = dict(node)
                    out[side] = _stamp_folded_select_lit(ep, val)
                else:
                    sub_ep = _fold_const_selects(ep, const_map, param_types)
                    if sub_ep is not ep:
                        if out is None:
                            out = dict(node)
                        out[side] = sub_ep
        return node if out is None else out
    if const_map and k == "SequentialBlockStatement":
        items = node.get("items")
        if isinstance(items, list):
            cur_cm = const_map
            cur_pt = param_types
            new_items = None
            for idx, it in enumerate(items):
                decl_names = _direct_block_decl_names(it) if isinstance(it, dict) else set()
                if decl_names:
                    cur_cm = _strip_shadow(cur_cm, decl_names)
                    cur_pt = _strip_shadow(cur_pt, decl_names)
                nit = _fold_const_selects(it, cur_cm, cur_pt)
                if nit is not it:
                    if new_items is None:
                        new_items = list(items[:idx])
                    new_items.append(nit)
                elif new_items is not None:
                    new_items.append(it)
            if new_items is None:
                return node
            out = dict(node)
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
                if isinstance(init_n, dict):
                    ik = init_n.get("kind", "")
                    nms = []
                    if ik == "ForVariableDeclaration":
                        decl = init_n.get("declarator") or init_n.get("declarators")
                        decls = decl if isinstance(decl, list) else [decl] if isinstance(decl, dict) else []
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
                        cur_cm = _strip_shadow(cur_cm, nms)
                        cur_pt = _strip_shadow(cur_pt, nms)
                ni = _fold_const_selects(init_n, cur_cm, cur_pt)
                if ni is not init_n:
                    if new_inits is None:
                        new_inits = list(init_list[:idx])
                    new_inits.append(ni)
                elif new_inits is not None:
                    new_inits.append(init_n)
        stmt = node.get("statement")
        if isinstance(stmt, dict):
            shadow |= _loop_body_decl_names(stmt)
        if shadow:
            inner_cm = _strip_shadow(const_map, shadow)
            inner_pt = _strip_shadow(param_types, shadow)
            out = None
            if new_inits is not None:
                out = dict(node)
                out["initializers"] = new_inits
            for kk, vv in node.items():
                if kk == "initializers" or kk in _FOLD_SKIP_KEYS:
                    continue
                if isinstance(vv, (dict, list)):
                    nv = _fold_const_selects(vv, inner_cm, inner_pt)
                    if nv is not vv:
                        if out is None:
                            out = dict(node)
                        out[kk] = nv
            return node if out is None else out
        if new_inits is not None:
            out = dict(node)
            out["initializers"] = new_inits
            for kk, vv in node.items():
                if kk == "initializers" or kk in _FOLD_SKIP_KEYS:
                    continue
                if isinstance(vv, (dict, list)):
                    nv = _fold_const_selects(vv, const_map, param_types)
                    if nv is not vv:
                        out[kk] = nv
            return out
    if const_map and k == "LoopGenerate":
        gv = get_text_safe(node.get("identifier"))
        if gv:
            inner_cm = _strip_shadow(const_map, (gv,))
            inner_pt = _strip_shadow(param_types, (gv,))
            out = None
            for kk, vv in node.items():
                if kk in _FOLD_SKIP_KEYS:
                    continue
                if isinstance(vv, (dict, list)):
                    if kk == "initialExpr":
                        nv = _fold_const_selects(vv, const_map, param_types)
                    else:
                        nv = _fold_const_selects(vv, inner_cm, inner_pt)
                    if nv is not vv:
                        if out is None:
                            out = dict(node)
                        out[kk] = nv
            return node if out is None else out
    if const_map and k == "GenerateBlock":
        mems = node.get("members")
        shadow = set()
        if isinstance(mems, list):
            shadow |= _gen_direct_decl_names(mems)
            shadow |= {nm for nm, _ in _w31_scope_lps(mems)}
        if shadow:
            inner_cm = _strip_shadow(const_map, shadow)
            inner_pt = _strip_shadow(param_types, shadow)
            out = None
            for kk, vv in node.items():
                if kk in _FOLD_SKIP_KEYS:
                    continue
                if isinstance(vv, (dict, list)):
                    nv = _fold_const_selects(vv, inner_cm, inner_pt)
                    if nv is not vv:
                        if out is None:
                            out = dict(node)
                        out[kk] = nv
            return node if out is None else out
    out = None
    for kk, vv in node.items():
        if kk in _FOLD_SKIP_KEYS:
            continue
        if isinstance(vv, (dict, list)):
            nv = _fold_const_selects(vv, const_map, param_types)
            if nv is not vv:
                if out is None:
                    out = dict(node)
                out[kk] = nv
    return node if out is None else out


def _strip_shadow(mapping, names):
    """Return mapping without shadowed names (preserving None/empty)."""
    if not mapping or not names:
        return mapping
    if "*" in names:
        return {}
    return {
        kk: vv for kk, vv in mapping.items()
        if kk not in names and not (kk.startswith("__bits__") and kk[8:] in names)
    }


def _strip_shadow_unroll(ucm, names):
    """Apply _strip_shadow across None, a single unroll dict, or a sequence of dicts."""
    if ucm is None or not names:
        return ucm
    if isinstance(ucm, dict):
        return _strip_shadow(ucm, names) or {}
    return tuple(None if cm is None else (_strip_shadow(cm, names) or {}) for cm in ucm)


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


def _eval_block_lps_unroll(ucm, members, lps, direct_sh, extra_cm=None):
    """Evaluate block-local localparams per unroll candidate without touching const_map."""
    if ucm is None or not lps:
        return ucm
    typed_lps = _w31_scope_lps_typed(members)
    block_tds = _collect_block_typedefs(members)
    lp_names = {nm for nm, _ in lps}
    base_sh = direct_sh | lp_names
    is_single = isinstance(ucm, dict)
    cands = (ucm,) if is_single else ucm
    out = []
    for cm in cands:
        if cm is None:
            out.append(None)
            continue
        eval_cm = dict(_strip_shadow(_w31_scope_cm(lps, cm), direct_sh) or {})
        if extra_cm:
            eval_cm.update(extra_cm)
        vals, _ = _eval_block_lps_with_bits(typed_lps, block_tds, eval_cm)
        nxt = dict(_strip_shadow(cm, base_sh) or {})
        if extra_cm:
            nxt.update(extra_cm)
        if vals:
            nxt.update(vals)
        out.append(nxt)
    return out[0] if is_single else tuple(out)


def _active_stripped_params(const_map, unroll_const_map):
    """Return unshadowed parameter names present in unroll_const_map but missing from const_map."""
    if unroll_const_map is None:
        return ()
    cands = (unroll_const_map,) if isinstance(unroll_const_map, dict) else unroll_const_map
    cm = const_map or ()
    stripped = {
        k
        for d in cands
        if isinstance(d, dict)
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
    if fout is None or not isinstance(node, dict):
        return
    for sn in _collect_folded_select_signals(node, _visited=_visited):
        if '[' in sn and not sn.endswith("_dpin"):
            fout.add(sn)


def _record_param_sym_reads(node, const_map, unroll_const_map, _visited_fold=None, _visited_ident=None, _visited_sig=None):
    """Record folded-select reads and stripped-param symbolic reads from `node`."""
    if not isinstance(node, dict):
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
    is_struct_ret = isinstance(rhs, dict) and rhs.get("kind") == "InlinedStructReturn"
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
    ast_lhs = set(_collect_select_ident_signals(lhs_node, stripped)) if isinstance(lhs_node, dict) else set()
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


def _compute_block_const_lp_env(prev_env, members, lps, direct_sh, const_map, resolved_in_cm=None, extra_cm=None):
    """Compute lexically scoped constant-localparam env for a GenerateBlock/LoopGenerate."""
    lp_names = {nm for nm, _ in (lps or ())}
    kill = set(direct_sh or ()) | lp_names | set(resolved_in_cm or ())
    base_env = _strip_shadow(prev_env, kill) or {}
    if not lps:
        return base_env
    probe_cm = dict(_strip_shadow(_w31_scope_cm(lps, const_map), direct_sh) or {})
    if extra_cm:
        probe_cm.update(extra_cm)
    if base_env:
        probe_cm.update(base_env)
    const_vals, _ = _eval_block_lps_with_bits(
        _w31_scope_lps_typed(members), _collect_block_typedefs(members), probe_cm,
    )
    if const_vals:
        for nm, val in const_vals.items():
            if resolved_in_cm and nm in resolved_in_cm:
                continue
            base_env[nm] = val
    return base_env


def _record_param_sym_inst(node, const_map, unroll_const_map):
    """Record active stripped-param names visible at a HierarchyInstantiation site."""
    out_slot = fo4_state._PARAM_SYM_OUT[0]
    if out_slot is None or unroll_const_map is None or not isinstance(node, dict):
        return
    mod_type = get_base_name(node.get("type", {}))
    if not mod_type:
        return
    stripped = _active_stripped_params(const_map, unroll_const_map)
    inst_map_out = out_slot[3]
    for inst in node.get("instances", ()):
        if not isinstance(inst, dict):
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
            while n < max_iter and _loop_continues(cur_i, r[2], r[3]):
                vals.append(cur_i)
                cur_i += r[4]
                n += 1
            capped = bool(n >= max_iter and _loop_continues(cur_i, r[2], r[3]))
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


def _direct_block_decl_names(stmt):
    """Return direct declaration and enum-member names from a block statement."""
    names = set()
    if not isinstance(stmt, dict):
        return names
    sk = stmt.get("kind", "")
    decls = None
    if sk in ("DataDeclaration", "NetDeclaration"):
        decls = stmt.get("declarators")
        names.update(_collect_enum_member_names(stmt.get("type")))
    elif sk == "ParameterDeclarationStatement":
        pd = stmt.get("parameter")
        if isinstance(pd, dict) and pd.get("kind") == "ParameterDeclaration":
            decls = pd.get("declarators")
            names.update(_collect_enum_member_names(pd.get("type")))
    elif sk == "TypedefDeclaration":
        nm = get_text_safe(stmt.get("name"))
        if nm:
            names.add(nm)
        names.update(_collect_enum_member_names(stmt.get("type")))
    elif sk == "PackageImportDeclaration":
        names.update(_collect_pkg_import_names(stmt))
    for d in (decls or ()):
        if isinstance(d, dict) and d.get("kind") != "Comma":
            nm = get_text_safe(d.get("name"))
            if nm:
                names.add(nm)
    return names


def _for_header_decl_names(for_node):
    """Return all variable names declared by ForVariableDeclaration entries in initializers."""
    names = set()
    if not isinstance(for_node, dict):
        return names
    for init_n in (for_node.get("initializers") or ()):
        if isinstance(init_n, dict) and init_n.get("kind") == "ForVariableDeclaration":
            decl = init_n.get("declarator") or init_n.get("declarators")
            decls = decl if isinstance(decl, list) else [decl] if isinstance(decl, dict) else []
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
    if not isinstance(type_node, dict):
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
        if isinstance(cur, dict):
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
                if isinstance(inner, dict):
                    stack.append(inner)
                continue
            if ck == "ParenthesizedExpression":
                inner = cur.get("expression") or cur.get("expr")
                if isinstance(inner, dict):
                    stack.append(inner)
                continue
            bn = _scalar_base_name(extract_single_name(cur))
            if bn:
                out.append(bn)
    return out


def _call_may_mutate_arg_bases(inv_node, func_map=None):
    """Return base ident names from call args when a call may mutate caller locals."""
    left = inv_node.get("left")
    sys_nm = _extract_sys_name(left)
    if sys_nm:
        if sys_nm == "$cast":
            args = _extract_invocation_args(inv_node)
            if args:
                a0 = args[0].get("expr") if isinstance(args[0], dict) and args[0].get("kind") == "NamedArgument" else args[0]
                return _collect_all_idents(a0) if isinstance(a0, dict) else set()
        return set()
    if func_map is not None and isinstance(left, dict) and left.get("kind") == "IdentifierName":
        fname = _extract_call_fname(inv_node)
        frec = func_map.get(fname) if fname else None
        if frec is not None and not frec.get("has_mut_port", True):
            return set()
    out = set()
    for _arg in _extract_invocation_args(inv_node):
        if isinstance(_arg, dict) and _arg.get("kind") == "NamedArgument":
            _arg = _arg.get("expr")
        if isinstance(_arg, dict):
            out.update(_collect_all_idents(_arg))
    return out


_SUBST_SKIP_KEYS = frozenset((
    "trivia", "operatorToken", "openBrace", "closeBrace",
    "openParen", "closeParen", "openBracket", "closeBracket",
    "comma", "semicolon", "colon", "question", "dot",
))
_POISON_SKIP_KEYS = _SUBST_SKIP_KEYS | frozenset(("identifier", "literal"))


def _poison_modified_scalars(node, scalar_env, func_map=None):
    """Mark any tracked scalar modified inside an unresolvable branch as None (fail-closed)."""
    if (not scalar_env or node is None
            or not any(isinstance(v, int) and not isinstance(v, bool) for v in scalar_env.values())):
        return
    stack = [node]
    while stack:
        cur = stack.pop()
        if isinstance(cur, dict):
            k = cur.get("kind", "")
            if k in _SUBST_LEAF_KINDS or "text" in cur:
                continue
            if k in _CONST_FOR_INC_DEC_KINDS:
                base_nm = _scalar_base_name(extract_single_name(cur.get("operand")))
                if base_nm in scalar_env:
                    scalar_env[base_nm] = None
            elif (k in ("AssignmentExpression", "NonblockingAssignmentExpression")
                  or k in _COMPOUND_ASSIGN_OPS):
                for base_nm in _lhs_written_bases(cur.get("left")):
                    if base_nm in scalar_env:
                        scalar_env[base_nm] = None
            elif k == "InvocationExpression":
                for base_nm in _call_may_mutate_arg_bases(cur, func_map):
                    if base_nm in scalar_env:
                        scalar_env[base_nm] = None
            for kk, v in cur.items():
                if kk not in _POISON_SKIP_KEYS and isinstance(v, (dict, list)):
                    stack.append(v)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)


def _eval_const_cond_stmt(stmt, const_map, param_types=None):
    """Evaluate a ConditionalStatement predicate to 0, 1, or None (runtime)."""
    pred = stmt.get("predicate")
    if not isinstance(pred, dict):
        return None
    conds = pred.get("conditions") or []
    if not conds:
        return None
    result = 1
    for c in conds:
        if not isinstance(c, dict):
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


def _collect_proc_written_bases(node, func_map=None):
    """Collect base names written by assignment/compound/inc-dec/mutating calls in `node`."""
    out = set()
    stack = [node]
    while stack:
        cur = stack.pop()
        if isinstance(cur, dict):
            k = cur.get("kind", "")
            if k in _SUBST_LEAF_KINDS or "text" in cur:
                continue
            if k in _CONST_FOR_INC_DEC_KINDS:
                bn = _scalar_base_name(extract_single_name(cur.get("operand")))
                if bn:
                    out.add(bn)
            elif (k in ("AssignmentExpression", "NonblockingAssignmentExpression")
                  or k in _COMPOUND_ASSIGN_OPS):
                for bn in _lhs_written_bases(cur.get("left")):
                    out.add(bn)
            elif k == "InvocationExpression":
                out.update(_call_may_mutate_arg_bases(cur, func_map))
            for kk, v in cur.items():
                if kk not in _POISON_SKIP_KEYS and isinstance(v, (dict, list)):
                    stack.append(v)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
    return out


def _collect_proc_block_info(node):
    """Return (reassigned_bases, has_task_call, needs_proc_const) for a procedural block."""
    counts = {}
    has_task_call = False
    needs_proc_const = False
    _pc_loop_kinds = ("LoopStatement", "DoWhileStatement", "WhileLoopStatement", "DoWhileLoopStatement")
    _loop_kinds = (
        "ForLoopStatement",
        "LoopStatement",
        "DoWhileStatement",
        "WhileLoopStatement",
        "DoWhileLoopStatement",
        "RepeatLoopStatement",
        "ForeachLoopStatement",
    )
    stack = [(node, False)]
    while stack:
        cur, in_loop = stack.pop()
        if isinstance(cur, dict):
            k = cur.get("kind", "")
            if k in _SUBST_LEAF_KINDS or "text" in cur:
                continue
            if not needs_proc_const and (
                k in _pc_loop_kinds
                or (k == "ForLoopStatement" and not cur.get("steps"))
            ):
                needs_proc_const = True
            weight = 2 if in_loop else 1
            if k in ("ExpressionStatement", "VoidCastedCallStatement"):
                inner = cur.get("expr")
                while isinstance(inner, dict) and inner.get("kind") in (
                    "ParenthesizedExpression", "VoidCastExpression",
                ):
                    inner = inner.get("expression") or inner.get("expr") or inner.get("right")
                if isinstance(inner, dict):
                    ik = inner.get("kind", "")
                    if ik == "InvocationExpression":
                        if not _extract_sys_name(inner.get("left")):
                            has_task_call = True
                    elif ik in ("IdentifierName", "ScopedName", "ClassScopedName", "MemberAccessExpression"):
                        if not _extract_sys_name(inner):
                            has_task_call = True
            if k == "InvocationExpression":
                if not _extract_sys_name(cur.get("left")):
                    for _arg in _extract_invocation_args(cur):
                        if isinstance(_arg, dict) and _arg.get("kind") == "NamedArgument":
                            _arg = _arg.get("expr")
                        if isinstance(_arg, dict):
                            for _bn in _collect_all_idents(_arg):
                                if _bn:
                                    counts[_bn] = counts.get(_bn, 0) + 2
                            stack.append((_arg, in_loop))
                    continue
            if k in _CONST_FOR_INC_DEC_KINDS:
                bn = _scalar_base_name(extract_single_name(cur.get("operand")))
                if bn:
                    counts[bn] = counts.get(bn, 0) + weight
                continue
            if (k in ("AssignmentExpression", "NonblockingAssignmentExpression")
                    or k in _COMPOUND_ASSIGN_OPS):
                for bn in _lhs_written_bases(cur.get("left")):
                    counts[bn] = counts.get(bn, 0) + weight
                if isinstance(cur.get("right"), (dict, list)):
                    stack.append((cur["right"], in_loop))
                continue
            if k == "DataDeclaration":
                for d in cur.get("declarators") or ():
                    if not isinstance(d, dict) or d.get("kind") not in ("Declarator", "VariableDeclarator"):
                        continue
                    if d.get("initializer") is not None:
                        bn = _scalar_base_name(get_text_safe(d.get("name")))
                        if bn:
                            counts[bn] = counts.get(bn, 0) + weight
                        init = d.get("initializer")
                        if isinstance(init, (dict, list)):
                            stack.append((init, in_loop))
                continue
            child_loop = in_loop or (k in _loop_kinds)
            for kk, v in cur.items():
                if kk in ("kind", "attributes", "type") or kk in _SUBST_SKIP_KEYS:
                    continue
                if isinstance(v, (dict, list)):
                    stack.append((v, child_loop))
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append((it, in_loop))
    return {bn for bn, c in counts.items() if c >= 2}, has_task_call, needs_proc_const


def _collect_proc_reassignment_info(node):
    """Return (reassigned_bases, has_task_call) for a procedural block."""
    reassigned, has_task_call, _ = _collect_proc_block_info(node)
    return reassigned, has_task_call


def _collect_proc_reassigned_bases(node):
    """Return base signal names with >=2 procedural write sites in a procedural block."""
    return _collect_proc_reassignment_info(node)[0]


def _walk_const_for_item(item, local_map, active_conds, func_map, const_map, scalar_env, scalar_decls,
                         param_types=None, scalar_ptypes=None, shadow_decls=None, block_saved=None,
                         fn_const_map=None, fn_param_types=None, unroll_const_map=None,
                         fn_unroll_const_map=None, proc_const=None, pc_saved=None):
    """Walk statements in a block using constant-cond pruning and local scalar tracking."""
    if scalar_ptypes is None:
        scalar_ptypes = {}
    if shadow_decls is None:
        shadow_decls = set()
    if fn_const_map is None:
        fn_const_map = const_map
        if fn_param_types is None:
            fn_param_types = param_types
        if fn_unroll_const_map is None:
            fn_unroll_const_map = unroll_const_map

    def _save_pc(nm):
        if proc_const is not None and pc_saved is not None and nm not in pc_saved:
            pc_saved[nm] = (nm in proc_const, proc_const.get(nm))

    if isinstance(item, list):
        for sub in item:
            _walk_const_for_item(sub, local_map, active_conds, func_map, const_map, scalar_env, scalar_decls,
                                 param_types=param_types, scalar_ptypes=scalar_ptypes,
                                 shadow_decls=shadow_decls, block_saved=block_saved,
                                 fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                 unroll_const_map=unroll_const_map,
                                 fn_unroll_const_map=fn_unroll_const_map,
                                 proc_const=proc_const, pc_saved=pc_saved)
        return
    if not isinstance(item, dict):
        return
    k = item.get("kind", "")
    if k in ("NetDeclaration", "ParameterDeclarationStatement", "TypedefDeclaration", "PackageImportDeclaration"):
        _decl_nms = _direct_block_decl_names(item)
        if _decl_nms:
            _kill_scalars = (
                set(scalar_env) | set(scalar_decls) | set(scalar_ptypes)
                if "*" in _decl_nms
                else _decl_nms
            )
            if block_saved is not None:
                for _dn in _kill_scalars:
                    if _dn not in block_saved:
                        block_saved[_dn] = (
                            _dn in scalar_env, scalar_env.get(_dn),
                            _dn in scalar_decls,
                            _dn in scalar_ptypes, scalar_ptypes.get(_dn),
                        )
            shadow_decls.update(_decl_nms)
            for _dn in _kill_scalars:
                scalar_env.pop(_dn, None)
                scalar_ptypes.pop(_dn, None)
                scalar_decls.discard(_dn)
                if proc_const is not None and _dn in proc_const:
                    _save_pc(_dn)
                    proc_const.pop(_dn, None)
    if k == "DataDeclaration":
        for _en in _collect_enum_member_names(item.get("type")):
            if block_saved is not None and _en not in block_saved:
                block_saved[_en] = (
                    _en in scalar_env, scalar_env.get(_en),
                    _en in scalar_decls,
                    _en in scalar_ptypes, scalar_ptypes.get(_en),
                )
            shadow_decls.add(_en)
            scalar_env.pop(_en, None)
            scalar_ptypes.pop(_en, None)
            scalar_decls.discard(_en)
            if proc_const is not None:
                _save_pc(_en)
                proc_const.pop(_en, None)
        _is_int_scalar = _is_int_scalar_decl_type(item.get("type"))
        _tinfo = _param_decl_type_info(item.get("type"), const_map) if _is_int_scalar else None
        for d in item.get("declarators") or ():
            if not isinstance(d, dict) or d.get("kind") == "Comma":
                continue
            nm = get_text_safe(d.get("name"))
            _is_scalar_decl = bool(
                _is_int_scalar
                and d.get("kind") in ("Declarator", "VariableDeclarator")
                and not d.get("dimensions")
            )
            if nm:
                if block_saved is not None and nm not in block_saved:
                    block_saved[nm] = (
                        nm in scalar_env, scalar_env.get(nm),
                        nm in scalar_decls,
                        nm in scalar_ptypes, scalar_ptypes.get(nm),
                    )
                shadow_decls.add(nm)
                scalar_env.pop(nm, None)
                scalar_ptypes.pop(nm, None)
                if not _is_scalar_decl:
                    scalar_decls.discard(nm)
                if proc_const is not None:
                    _save_pc(nm)
                    proc_const.pop(nm, None)
            raw_init = d.get("initializer")
            if raw_init is not None:
                _poison_modified_scalars(raw_init, scalar_env, func_map=func_map)
                _poison_proc_const(raw_init, proc_const, func_map=func_map)
            if not (_is_scalar_decl and nm):
                continue
            scalar_decls.add(nm)
            if _tinfo is not None:
                scalar_ptypes[nm] = _tinfo
            init = raw_init
            if isinstance(init, dict) and init.get("kind") == "EqualsValueClause":
                init = init.get("expr")
            if not isinstance(init, dict):
                continue
            eff_cm = dict(_strip_shadow(const_map, shadow_decls) or {})
            eff_pt = dict(_strip_shadow(param_types, shadow_decls) or {})
            subst_map = {}
            for sn, sv in scalar_env.items():
                if isinstance(sv, int):
                    eff_cm[sn] = sv
                    if sn in scalar_ptypes:
                        eff_pt[sn] = scalar_ptypes[sn]
                    subst_map[sn] = _typed_int_literal_node(sv, scalar_ptypes.get(sn))
            val = _eval_const_int(init, eff_cm)
            if isinstance(val, int) and not isinstance(val, bool):
                scalar_env[nm] = val
                if proc_const is not None:
                    proc_const[nm] = val
                register_assignment(nm, _typed_int_literal_node(val, scalar_ptypes.get(nm)), local_map, active_conds)
            else:
                scalar_env[nm] = None
                if proc_const is not None:
                    proc_const[nm] = None
                sub_sm = {sn: sv for sn, sv in subst_map.items() if sn != nm}
                rhs_sub = _substitute_idents(init, sub_sm) if sub_sm else init
                synth = {
                    "kind": "AssignmentExpression",
                    "left": {"kind": "IdentifierName", "identifier": {"text": nm}},
                    "right": _fold_const_selects(rhs_sub, eff_cm, eff_pt),
                    "operatorToken": {"text": "="},
                }
                _call_cm = _strip_shadow(const_map, scalar_decls | shadow_decls) or {}
                _call_pt = _strip_shadow(param_types, scalar_decls | shadow_decls)
                _call_ucm = _strip_shadow_unroll(unroll_const_map, scalar_decls | shadow_decls)
                walk_json_for_assignments(synth, local_map, active_conds, func_map, _call_cm, param_types=_call_pt,
                                          fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                          unroll_const_map=_call_ucm)
        return
    if k == "SequentialBlockStatement":
        _blk_items = item.get("items") or []
        _blk_imp_v, _blk_non_imp = _resolve_block_pkg_import_params(_blk_items)
        _blk_lp_vals = {}
        _blk_lp_types = {}
        _blk_tds = []
        blk_shadow = set(shadow_decls)
        blk_saved = {}
        blk_pc_saved = {} if proc_const is not None else None
        cur_cm = const_map
        cur_pt = param_types
        cur_ucm = unroll_const_map
        try:
            for sub in _blk_items:
                if isinstance(sub, dict) and sub.get("kind") == "TypedefDeclaration":
                    _tn = ((sub.get("name") or {}).get("text")) or ""
                    _ty = sub.get("type")
                    if _tn and isinstance(_ty, dict):
                        _blk_tds.append((_tn, _ty, len(sub.get("dimensions") or [])))
                    _td_dn = _direct_block_decl_names(sub)
                    if _td_dn:
                        cur_cm = _strip_shadow(cur_cm, _td_dn) or {}
                        cur_pt = _strip_shadow(cur_pt, _td_dn)
                        cur_ucm = _strip_shadow_unroll(cur_ucm, _td_dn)
                        _td_kill = _td_dn - {"*"}
                        blk_shadow.update(_td_kill)
                        for _sn in _td_kill:
                            if _sn not in blk_saved:
                                blk_saved[_sn] = (
                                    _sn in scalar_env, scalar_env.get(_sn),
                                    _sn in scalar_decls,
                                    _sn in scalar_ptypes, scalar_ptypes.get(_sn),
                                )
                            scalar_env.pop(_sn, None)
                            scalar_decls.discard(_sn)
                            scalar_ptypes.pop(_sn, None)
                            if proc_const is not None and _sn in proc_const:
                                if _sn not in blk_pc_saved:
                                    blk_pc_saved[_sn] = (True, proc_const.get(_sn))
                                proc_const.pop(_sn, None)
                    _td_bits = _block_typedef_bits_map(
                        _blk_tds, _strip_shadow(cur_cm, blk_shadow) or {}
                    )
                    if _td_bits:
                        cur_cm = {**(cur_cm or {}), **_td_bits}
                        if cur_ucm is not None:
                            cur_ucm = _merge_unroll_dict(cur_ucm, _td_bits)
                        for _bk in _td_bits:
                            blk_shadow.discard(_bk[8:])
                    continue
                if isinstance(sub, dict) and sub.get("kind") == "PackageImportDeclaration":
                    cur_cm, cur_pt, cur_ucm, _sub_dn, _add_imp = _apply_seq_pkg_import(
                        sub, _blk_imp_v, _blk_non_imp, _blk_lp_vals, _blk_lp_types,
                        cur_cm, cur_pt, cur_ucm, proc_const, blk_pc_saved,
                    )
                    if _sub_dn:
                        _kill_scalars = (
                            ((set(scalar_env) | set(scalar_decls) | set(scalar_ptypes)) - _blk_non_imp)
                            if "*" in _sub_dn else _sub_dn
                        )
                        for _sn in _kill_scalars:
                            if _sn == "*":
                                continue
                            if _sn not in blk_saved:
                                blk_saved[_sn] = (
                                    _sn in scalar_env, scalar_env.get(_sn),
                                    _sn in scalar_decls,
                                    _sn in scalar_ptypes, scalar_ptypes.get(_sn),
                                )
                            scalar_env.pop(_sn, None)
                            scalar_decls.discard(_sn)
                            scalar_ptypes.pop(_sn, None)
                        blk_shadow.update(_sub_dn - {"*"})
                    if _add_imp:
                        blk_shadow.difference_update(_add_imp.keys())
                    if _blk_lp_vals:
                        blk_shadow.difference_update(_blk_lp_vals.keys())
                    continue
                if _blk_tds:
                    fo4_state._ENCL_TYPEDEF_STACK.append(
                        (_blk_tds, _strip_shadow(cur_cm, blk_shadow) or {})
                    )
                try:
                    _walk_const_for_item(sub, local_map, active_conds, func_map, cur_cm, scalar_env, scalar_decls,
                                         param_types=cur_pt, scalar_ptypes=scalar_ptypes,
                                         shadow_decls=blk_shadow, block_saved=blk_saved,
                                         fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                         unroll_const_map=cur_ucm,
                                         proc_const=proc_const, pc_saved=blk_pc_saved)
                finally:
                    if _blk_tds:
                        fo4_state._ENCL_TYPEDEF_STACK.pop()
                if isinstance(sub, dict) and sub.get("kind") == "ParameterDeclarationStatement":
                    _lp_eval_cm = _strip_shadow(cur_cm, blk_shadow) or {}
                    _lp_eval_pt = _strip_shadow(cur_pt, blk_shadow)
                    _lp_pt = {}
                    _lp_v, _ = _eval_block_lps_with_bits(
                        _w31_scope_lps_typed([sub]), _blk_tds, _lp_eval_cm,
                        out_types=_lp_pt, param_types=_lp_eval_pt,
                    )
                    if _lp_v:
                        _blk_lp_vals.update(_lp_v)
                        cur_cm = dict(cur_cm or {})
                        cur_cm.update(_lp_v)
                        if cur_ucm is not None:
                            cur_ucm = _merge_unroll_dict(cur_ucm, _lp_v)
                        if _lp_pt:
                            _blk_lp_types.update(_lp_pt)
                            cur_pt = dict(cur_pt or {})
                            cur_pt.update(_lp_pt)
                        blk_shadow.difference_update(_lp_v.keys())
                if (fo4_state._LOOP_JUMP_STACK and isinstance(sub, dict)
                        and sub.get("kind") in ("ConditionalStatement", "CaseStatement")):
                    _eff_cm = dict(_strip_shadow(cur_cm, blk_shadow) or {})
                    _eff_pt = dict(_strip_shadow(cur_pt, blk_shadow) or {})
                    for _sn, _sv in scalar_env.items():
                        if isinstance(_sv, int):
                            _eff_cm[_sn] = _sv
                            if _sn in scalar_ptypes:
                                _eff_pt[_sn] = scalar_ptypes[_sn]
                    _cp, _bp = _extract_jump_preds(sub, _eff_cm, _eff_pt)
                    if _cp:
                        fo4_state._LOOP_JUMP_STACK[-1][0].extend(_cp)
                    if _bp:
                        fo4_state._LOOP_JUMP_STACK[-1][1].extend(_bp)
        finally:
            _restore_scalar_locals(blk_saved, scalar_env, scalar_decls, scalar_ptypes)
            if proc_const is not None and blk_pc_saved:
                for _pnm, (_had_p, _old_p) in blk_pc_saved.items():
                    if _had_p:
                        proc_const[_pnm] = _old_p
                    else:
                        proc_const.pop(_pnm, None)
        return
    if k == "ExpressionStatement":
        expr = item.get("expr")
        if isinstance(expr, dict):
            _walk_const_for_item(expr, local_map, active_conds, func_map, const_map, scalar_env, scalar_decls,
                                 param_types=param_types, scalar_ptypes=scalar_ptypes,
                                 shadow_decls=shadow_decls, block_saved=block_saved,
                                 fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                 unroll_const_map=unroll_const_map,
                                 proc_const=proc_const, pc_saved=pc_saved)
        return
    if k in _CONST_FOR_INC_DEC_KINDS:
        _poison_modified_scalars(item.get("operand"), scalar_env, func_map=func_map)
        nm = extract_single_name(item.get("operand"))
        base_nm = _scalar_base_name(nm)
        if nm in scalar_decls:
            cur = scalar_env.get(nm)
            if isinstance(cur, int):
                delta = 1 if "increment" in k else -1
                nval = cur + delta
                scalar_env[nm] = nval
                if proc_const is not None:
                    proc_const[nm] = nval
                register_assignment(nm, _typed_int_literal_node(nval, scalar_ptypes.get(nm)), local_map, active_conds)
                return
            scalar_env[nm] = None
            if proc_const is not None:
                proc_const[nm] = None
        elif base_nm in scalar_decls:
            scalar_env[base_nm] = None
            if proc_const is not None:
                proc_const[base_nm] = None
        elif proc_const is not None and nm and "[" not in nm and "." not in nm:
            cur_pc = proc_const.get(nm)
            if isinstance(cur_pc, int) and not isinstance(cur_pc, bool):
                delta = 1 if "increment" in k else -1
                proc_const[nm] = cur_pc + delta
            else:
                proc_const[nm] = None
        else:
            _poison_proc_const(item.get("operand"), proc_const, func_map=func_map)
        _inc_cm = _strip_shadow(const_map, shadow_decls) or {}
        _inc_pt = _strip_shadow(param_types, shadow_decls)
        _inc_ucm = _strip_shadow_unroll(unroll_const_map, shadow_decls)
        walk_json_for_assignments(item, local_map, active_conds, func_map, _inc_cm, param_types=_inc_pt,
                                  fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                  unroll_const_map=_inc_ucm)
        return
    if k == "AssignmentExpression":
        lhs_name = extract_single_name(item.get("left"))
        lhs_base = _scalar_base_name(lhs_name)
        eff_cm = dict(_strip_shadow(const_map, shadow_decls) or {})
        eff_pt = dict(_strip_shadow(param_types, shadow_decls) or {})
        subst_map = {}
        for sn, sv in scalar_env.items():
            if isinstance(sv, int):
                eff_cm[sn] = sv
                if sn in scalar_ptypes:
                    eff_pt[sn] = scalar_ptypes[sn]
                if sn != lhs_base:
                    subst_map[sn] = _typed_int_literal_node(sv, scalar_ptypes.get(sn))
        if lhs_name and lhs_name in scalar_decls:
            _poison_modified_scalars(item.get("left"), scalar_env, func_map=func_map)
            _poison_modified_scalars(item.get("right"), scalar_env, func_map=func_map)
            _poison_proc_const(item.get("left"), proc_const, func_map=func_map)
            _poison_proc_const(item.get("right"), proc_const, func_map=func_map)
            val = _eval_const_int(item.get("right"), eff_cm)
            if isinstance(val, int) and not isinstance(val, bool):
                scalar_env[lhs_name] = val
                if proc_const is not None:
                    proc_const[lhs_name] = val
                register_assignment(lhs_name, _typed_int_literal_node(val, scalar_ptypes.get(lhs_name)), local_map, active_conds)
                return
            scalar_env[lhs_name] = None
            if proc_const is not None:
                proc_const[lhs_name] = None
            rewritten = dict(item)
            if "left" in item:
                rewritten["left"] = _fold_const_selects(item["left"], eff_cm, eff_pt)
            if "right" in item:
                rhs_sub = _substitute_idents(item["right"], subst_map) if subst_map else item["right"]
                rewritten["right"] = _fold_const_selects(rhs_sub, eff_cm, eff_pt)
            _call_cm = _strip_shadow(const_map, scalar_decls | shadow_decls) or {}
            _call_pt = _strip_shadow(param_types, scalar_decls | shadow_decls)
            _call_ucm = _strip_shadow_unroll(unroll_const_map, scalar_decls | shadow_decls)
            walk_json_for_assignments(rewritten, local_map, active_conds, func_map, _call_cm, param_types=_call_pt,
                                      fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                      unroll_const_map=_call_ucm)
            return
        _lhs_bns = _lhs_written_bases(item.get("left"))
        if any(_bn in scalar_decls for _bn in _lhs_bns):
            _poison_modified_scalars(item.get("left"), scalar_env, func_map=func_map)
            _poison_modified_scalars(item.get("right"), scalar_env, func_map=func_map)
            for _bn in _lhs_bns:
                if _bn in scalar_decls:
                    scalar_env[_bn] = None
    if k == "NonblockingAssignmentExpression":
        _lhs_bns = _lhs_written_bases(item.get("left"))
        if any(_bn in scalar_decls for _bn in _lhs_bns):
            _poison_modified_scalars(item.get("left"), scalar_env, func_map=func_map)
            _poison_modified_scalars(item.get("right"), scalar_env, func_map=func_map)
            for _bn in _lhs_bns:
                if _bn in scalar_decls:
                    scalar_env[_bn] = None
    if k in _COMPOUND_ASSIGN_OPS:
        lhs_name = extract_single_name(item.get("left"))
        lhs_base = _scalar_base_name(lhs_name)
        if lhs_base and lhs_base in scalar_decls:
            eff_cm = dict(_strip_shadow(const_map, shadow_decls) or {})
            eff_pt = dict(_strip_shadow(param_types, shadow_decls) or {})
            subst_map = {}
            for sn, sv in scalar_env.items():
                if isinstance(sv, int):
                    eff_cm[sn] = sv
                    if sn in scalar_ptypes:
                        eff_pt[sn] = scalar_ptypes[sn]
                    if sn != lhs_base:
                        subst_map[sn] = _typed_int_literal_node(sv, scalar_ptypes.get(sn))
            _poison_modified_scalars(item.get("left"), scalar_env, func_map=func_map)
            _poison_modified_scalars(item.get("right"), scalar_env, func_map=func_map)
            _poison_proc_const(item, proc_const, func_map=func_map)
            scalar_env[lhs_base] = None
            if proc_const is not None:
                proc_const[lhs_base] = None
            rewritten = dict(item)
            if "left" in item:
                rewritten["left"] = _fold_const_selects(item["left"], eff_cm, eff_pt)
            if "right" in item:
                rhs_sub = _substitute_idents(item["right"], subst_map) if subst_map else item["right"]
                rewritten["right"] = _fold_const_selects(rhs_sub, eff_cm, eff_pt)
            _call_cm = _strip_shadow(const_map, scalar_decls | shadow_decls) or {}
            _call_pt = _strip_shadow(param_types, scalar_decls | shadow_decls)
            _call_ucm = _strip_shadow_unroll(unroll_const_map, scalar_decls | shadow_decls)
            walk_json_for_assignments(rewritten, local_map, active_conds, func_map, _call_cm, param_types=_call_pt,
                                      fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                      unroll_const_map=_call_ucm)
            return
    if k == "ConditionalStatement":
        _poison_modified_scalars(item.get("predicate"), scalar_env, func_map=func_map)
        _poison_proc_const(item.get("predicate"), proc_const, func_map=func_map)
        _no_sc_sh = not shadow_decls and not scalar_env and not scalar_decls
        if _no_sc_sh:
            eff_cm = const_map or {}
            eff_pt = param_types
        else:
            eff_cm = dict(_strip_shadow(const_map, shadow_decls) or {})
            eff_pt = dict(_strip_shadow(param_types, shadow_decls) or {})
            for sn, sv in scalar_env.items():
                if isinstance(sv, int):
                    eff_cm[sn] = sv
                    if sn in scalar_ptypes:
                        eff_pt[sn] = scalar_ptypes[sn]
        cv = _eval_const_cond_stmt(item, eff_cm, eff_pt)
        if cv == 1:
            _walk_const_for_item(item.get("statement"), local_map, active_conds, func_map, const_map, scalar_env, scalar_decls,
                                 param_types=param_types, scalar_ptypes=scalar_ptypes,
                                 shadow_decls=shadow_decls, block_saved=block_saved,
                                 fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                 unroll_const_map=unroll_const_map,
                                 proc_const=proc_const, pc_saved=pc_saved)
            return
        if cv == 0:
            if "elseClause" in item:
                _walk_const_for_item(item.get("elseClause"), local_map, active_conds, func_map, const_map, scalar_env, scalar_decls,
                                     param_types=param_types, scalar_ptypes=scalar_ptypes,
                                     shadow_decls=shadow_decls, block_saved=block_saved,
                                     fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                     unroll_const_map=unroll_const_map,
                                     proc_const=proc_const, pc_saved=pc_saved)
            return
        # Runtime condition: poison modified scalars and fall back to normal walk.
        _poison_modified_scalars(item.get("statement"), scalar_env, func_map=func_map)
        _poison_modified_scalars(item.get("elseClause"), scalar_env, func_map=func_map)
        if _no_sc_sh:
            _cond_cm = const_map or {}
            _cond_pt = param_types
            _cond_ucm = unroll_const_map
        else:
            _cond_cm = dict(_strip_shadow(const_map, scalar_decls | shadow_decls) or {})
            _cond_pt = dict(_strip_shadow(param_types, scalar_decls | shadow_decls) or {})
            _scalar_ints = {sn: sv for sn, sv in scalar_env.items() if isinstance(sv, int)}
            for sn, sv in _scalar_ints.items():
                _cond_cm[sn] = sv
                if sn in scalar_ptypes:
                    _cond_pt[sn] = scalar_ptypes[sn]
            _cond_ucm = _merge_unroll_dict(
                _strip_shadow_unroll(unroll_const_map, scalar_decls | shadow_decls),
                _scalar_ints,
            )
        walk_json_for_assignments(item, local_map, active_conds, func_map, _cond_cm, param_types=_cond_pt,
                                  fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                  unroll_const_map=_cond_ucm, proc_const=proc_const)
        return
    if k == "ElseClause":
        _walk_const_for_item(item.get("clause"), local_map, active_conds, func_map, const_map, scalar_env, scalar_decls,
                             param_types=param_types, scalar_ptypes=scalar_ptypes,
                             shadow_decls=shadow_decls, block_saved=block_saved,
                             fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                             unroll_const_map=unroll_const_map,
                             proc_const=proc_const, pc_saved=pc_saved)
        return
    if k == "ForLoopStatement":
        eff_cm = dict(_strip_shadow(const_map, shadow_decls) or {})
        eff_pt = dict(_strip_shadow(param_types, shadow_decls) or {})
        _scalar_ints = {sn: sv for sn, sv in scalar_env.items() if isinstance(sv, int)}
        for sn, sv in _scalar_ints.items():
            eff_cm[sn] = sv
            if sn in scalar_ptypes:
                eff_pt[sn] = scalar_ptypes[sn]
        eff_ucm = _merge_unroll_dict(
            _strip_shadow_unroll(unroll_const_map, shadow_decls),
            _scalar_ints,
        )
        _hdr_decls = _for_header_decl_names(item)
        hdr_cm = _strip_shadow(eff_cm, _hdr_decls) or {}
        hdr_pt = _strip_shadow(eff_pt, _hdr_decls)
        hdr_ucm = _strip_shadow_unroll(eff_ucm, _hdr_decls)
        for_hdr_saved = {}
        pc_hdr_saved = {} if proc_const is not None else None
        for _dn in _hdr_decls:
            for_hdr_saved[_dn] = (
                _dn in scalar_env, scalar_env.get(_dn),
                _dn in scalar_decls,
                _dn in scalar_ptypes, scalar_ptypes.get(_dn),
            )
            scalar_env.pop(_dn, None)
            scalar_decls.discard(_dn)
            scalar_ptypes.pop(_dn, None)
            if proc_const is not None:
                pc_hdr_saved[_dn] = (_dn in proc_const, proc_const.get(_dn))
                proc_const.pop(_dn, None)
        try:
            loop_var, init_val, bound, cmp_op, step, _lf_reason, _ov_iters, _opt_info = _resolve_covering_loop_iters(
                _extract_for_bounds, item, hdr_cm, hdr_ucm
            )
            _opt_iters = _opt_info[0] if _opt_info is not None else frozenset()
            if (loop_var is not None and init_val is not None and bound is not None
                    and cmp_op is not None and step is not None):
                body = item.get("statement", {})
                if _lf_reason is None:
                    if _ov_iters is not None:
                        _sf_vals, _sf_capped = _ov_iters
                    else:
                        _sf_vals = []
                        _sf_i = init_val
                        _sf_n = 0
                        while _sf_n < fo4_state._UNROLL_CAP and _loop_continues(_sf_i, bound, cmp_op):
                            _sf_vals.append(_sf_i)
                            _sf_i += step
                            _sf_n += 1
                        _sf_capped = _loop_continues(_sf_i, bound, cmp_op)
                    if len(_sf_vals) >= 2 and not _sf_capped:
                        _pc_match = _detect_popcount_for(item) if not active_conds else None
                        if _pc_match is not None:
                            _pc_acc = _pc_match.get("acc_name", "")
                            if (not _is_bare_any_const_int(local_map.get(_pc_acc), eff_cm)
                                    or any(_mk.startswith(_pc_acc + "[") or _mk.startswith(_pc_acc + ".")
                                           for _mk in local_map)):
                                _pc_match = None
                        _sf_match = (
                            None if _pc_match is not None
                            else _detect_sticky_first_hit_for(
                                item, local_map, loop_var, active_conds=active_conds, const_map=hdr_cm
                            )
                        )
                        if _pc_match is not None or _sf_match is not None:
                            _exempt = {loop_var}
                            if _pc_match is not None and _pc_match.get("acc_name"):
                                _exempt.add(_pc_match["acc_name"])
                            if _sf_match is not None and _sf_match.get("flag_name"):
                                _exempt.add(_sf_match["flag_name"])
                            _body_rw = _collect_proc_written_bases(body, func_map=func_map) | _collect_all_idents(body)
                            _other_tracked = any(
                                isinstance(scalar_env.get(bn), int) and bn not in _exempt
                                for bn in _body_rw
                            )
                            if not _other_tracked:
                                _poison_modified_scalars(item, scalar_env, func_map=func_map)
                                _poison_proc_const(item, proc_const, func_map=func_map)
                                walk_json_for_assignments(item, local_map, active_conds, func_map, eff_cm, param_types=eff_pt,
                                                          fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                                          unroll_const_map=eff_ucm)
                                return
                _lv_type = None if loop_var in _hdr_decls else scalar_ptypes.get(loop_var)
                for _init_n in (item.get("initializers") or ()):
                    if isinstance(_init_n, dict) and _init_n.get("kind") == "ForVariableDeclaration":
                        _decl = _init_n.get("declarator") or _init_n.get("declarators")
                        _decls = _decl if isinstance(_decl, list) else [_decl] if isinstance(_decl, dict) else []
                        _found = False
                        for _d in _decls:
                            if isinstance(_d, dict) and _d.get("kind") != "Comma" and get_text_safe(_d.get("name")) == loop_var:
                                _lv_t = _param_decl_type_info(_init_n.get("type"), hdr_cm)
                                if _lv_t is not None:
                                    _lv_type = _lv_t
                                _found = True
                                break
                        if _found:
                            break
                for _hdr_key in ("initializers", "stopExpr", "steps"):
                    _poison_modified_scalars(item.get(_hdr_key), scalar_env, func_map=func_map)
                    _poison_proc_const(item.get(_hdr_key), proc_const, func_map=func_map)
                _body_shadow = set(shadow_decls) | (_hdr_decls - {loop_var})
                i = init_val
                n = 0
                max_iter = fo4_state._UNROLL_CAP
                if _ov_iters is not None:
                    _run_vals, _run_capped = _ov_iters
                else:
                    _run_vals = []
                    _tmp_i = init_val
                    while n < max_iter and _loop_continues(_tmp_i, bound, cmp_op):
                        _run_vals.append(_tmp_i)
                        _tmp_i += step
                        n += 1
                    _run_capped = bool(n >= max_iter and _loop_continues(_tmp_i, bound, cmp_op))
                n = 0
                fo4_state._FOR_LOOP_DEPTH[0] += 1
                fo4_state._LOOP_ACC_FLAGS_STACK.append(_analyze_loop_body_accum(body))
                fo4_state._LOOP_JUMP_STACK.append([[], []])
                _poisoned_opt = False
                _loop_nf = {}
                _loop_tids = (
                    _collect_var_subtree_ids(body, {loop_var}, nonfold_ids=_loop_nf)
                    if len(_run_vals) > 1 else None
                )
                _body_has_jump = False
                if isinstance(body, (dict, list)):
                    _j_stk = [body]
                    _j_seen = set()
                    while _j_stk:
                        _jn = _j_stk.pop()
                        _jid = id(_jn)
                        if _jid in _j_seen:
                            continue
                        _j_seen.add(_jid)
                        if isinstance(_jn, dict):
                            if "text" in _jn:
                                continue
                            _jk = _jn.get("kind", "")
                            if _jk in ("BreakStatement", "ContinueStatement"):
                                _body_has_jump = True
                                break
                            if _jk in _SUBST_LEAF_KINDS:
                                continue
                            for _jkk, _jvv in _jn.items():
                                if _jkk not in _SUBST_SKIP_KEYS and isinstance(_jvv, (dict, list)):
                                    _j_stk.append(_jvv)
                        else:
                            for _jit in _jn:
                                if isinstance(_jit, (dict, list)):
                                    _j_stk.append(_jit)
                _hoist_cm = None
                _hoist_pt = None
                _hoist_ucm = None
                if not scalar_env:
                    _hoist_cm = _strip_shadow(const_map, _body_shadow) or {}
                    _hoist_pt = dict(_strip_shadow(param_types, _body_shadow) or {})
                    if _lv_type is not None:
                        _hoist_pt[loop_var] = _lv_type
                    elif loop_var in _hdr_decls:
                        _hoist_pt.pop(loop_var, None)
                    _hoist_ucm = _strip_shadow_unroll(unroll_const_map, _body_shadow)
                _fast_if = None
                if (not scalar_env and proc_const is None and not _body_has_jump
                        and not _opt_iters and _hoist_cm is not None
                        and isinstance(body, dict)
                        and body.get("kind") == "ConditionalStatement"
                        and body.get("elseClause") is None):
                    _fp_pnode = body.get("predicate")
                    _fp_conds = _fp_pnode.get("conditions") if isinstance(_fp_pnode, dict) and _fp_pnode.get("kind") == "ConditionalPredicate" else None
                    if (isinstance(_fp_conds, list) and len(_fp_conds) == 1
                            and isinstance(_fp_conds[0], dict)
                            and _fp_conds[0].get("kind") in ("", "ConditionalPattern")
                            and _fp_conds[0].get("matchesClause") is None
                            and set(_fp_conds[0].keys()) <= {"kind", "expr"}
                            and isinstance(_fp_conds[0].get("expr"), dict)):
                        _fp_stmt = body.get("statement")
                        if isinstance(_fp_stmt, dict) and _fp_stmt.get("kind") == "ExpressionStatement":
                            _fp_stmt = _fp_stmt.get("expr")
                        if isinstance(_fp_stmt, dict) and _fp_stmt.get("kind") == "AssignmentExpression":
                            _fp_op = _fp_stmt.get("operator", "")
                            _fp_ot = _fp_stmt.get("operatorToken")
                            if isinstance(_fp_ot, dict) and _fp_ot.get("text"):
                                _fp_op = _fp_ot["text"]
                            _fp_lhs = _fp_stmt.get("left")
                            _fp_rhs = _fp_stmt.get("right")
                            _fp_pexpr = _fp_conds[0]["expr"]
                            if (_fp_op != "<=" and "Nonblocking" not in _fp_op
                                    and isinstance(_fp_lhs, dict)
                                    and _fp_lhs.get("kind") not in ("ConcatenationExpression", "ParenthesizedExpression")
                                    and isinstance(_fp_rhs, dict)
                                    and not _has_side_effect_expr(_fp_pexpr)
                                    and not _has_side_effect_expr(_fp_lhs)
                                    and not _has_side_effect_expr(_fp_rhs)):
                                _fast_if = (_fp_pexpr, _fp_lhs, _fp_rhs)
                try:
                    if _fast_if is not None:
                        _fp_pred, _fp_lhs, _fp_rhs = _fast_if

                        def _is_const_bit_sel_of_lv(_n):
                            if not isinstance(_n, dict) or _n.get("kind") != "ArtificialExprSelect":
                                return None
                            _be = _n.get("expr")
                            if (not isinstance(_be, dict)
                                    or "__orig_src" in _be
                                    or "__folded_sym" in _be):
                                return None
                            _bi = _fast_plain_lit_info(_be)
                            if _bi is None:
                                return None
                            _sels = _n.get("selectors")
                            if not (isinstance(_sels, list) and len(_sels) == 1
                                    and isinstance(_sels[0], dict)
                                    and _sels[0].get("kind") == "ElementSelect"):
                                return None
                            _sel = _sels[0].get("selector")
                            if not (isinstance(_sel, dict) and _sel.get("kind") == "BitSelect"):
                                return None
                            _se = _sel.get("expr")
                            if (isinstance(_se, dict) and _se.get("kind") == "IdentifierName"
                                    and isinstance(_se.get("identifier"), dict)
                                    and _se["identifier"].get("text") == loop_var):
                                _bval, _bw, _ = _bi
                                if _bw is not None and _bw > 0:
                                    _bu = (_bval & ((1 << _bw) - 1)) if _bval < 0 else _bval
                                    return (_bu, _bw)
                            return None

                        def _extract_mask_bit_info(_node):
                            if not isinstance(_node, dict):
                                return None
                            _nk = _node.get("kind", "")
                            _neg = 0
                            _inner = _node
                            if _nk in ("UnaryLogicalNotExpression", "PrefixUnaryExpression"):
                                _ot = _node.get("operatorToken")
                                if isinstance(_ot, dict) and _ot.get("text") == "!":
                                    _neg = 1
                                    _inner = _node.get("operand")
                            _res = _is_const_bit_sel_of_lv(_inner)
                            if _res is not None:
                                return (_res[0], _res[1], _neg)
                            return None

                        def _subtree_needs_fold(root):
                            if _lv_type not in (None, (32, True)):
                                return True
                            _stk = [root]
                            while _stk:
                                _cur = _stk.pop()
                                if isinstance(_cur, list):
                                    for _it in _cur:
                                        if isinstance(_it, (dict, list)):
                                            _stk.append(_it)
                                    continue
                                if not isinstance(_cur, dict):
                                    continue
                                _ck = _cur.get("kind", "")
                                if _ck in _RANGE_SELECT_KINDS:
                                    return True
                                if _ck == "ArtificialExprSelect":
                                    if _fast_plain_lit_info(_cur.get("expr")) is not None:
                                        _asels = _cur.get("selectors")
                                        if (isinstance(_asels, list) and len(_asels) == 1
                                                and isinstance(_asels[0], dict)
                                                and _asels[0].get("kind") == "ElementSelect"):
                                            _asel = _asels[0].get("selector")
                                            if isinstance(_asel, dict) and _asel.get("kind") == "BitSelect":
                                                _abe = _asel.get("expr")
                                                if isinstance(_abe, dict) and (
                                                    _is_canon_int_lit(_abe)
                                                    or (_abe.get("kind") == "IdentifierName"
                                                        and isinstance(_abe.get("identifier"), dict)
                                                        and _abe["identifier"].get("text") == loop_var)
                                                ):
                                                    continue
                                    return True
                                if _ck == "BitSelect":
                                    _be = _cur.get("expr")
                                    if isinstance(_be, dict):
                                        if _is_canon_int_lit(_be):
                                            continue
                                        if (_be.get("kind") == "IdentifierName"
                                                and isinstance(_be.get("identifier"), dict)
                                                and _be["identifier"].get("text") == loop_var):
                                            continue
                                    return True
                                if _ck == "IdentifierSelectName":
                                    _id_d = _cur.get("identifier")
                                    if isinstance(_id_d, dict) and _id_d.get("text") == loop_var:
                                        return True
                                for _kk, _vv in _cur.items():
                                    if _kk not in _FOLD_SKIP_KEYS and isinstance(_vv, (dict, list)):
                                        _stk.append(_vv)
                            return False

                        _mask_info = None
                        if (_fp_pred.get("kind") in ("LogicalAndExpression", "BinaryExpression")
                                and isinstance(_fp_pred.get("operatorToken"), dict)
                                and _fp_pred["operatorToken"].get("text") == "&&"):
                            _ml = _fp_pred.get("left")
                            _mr = _fp_pred.get("right")
                            _mi_r = _extract_mask_bit_info(_mr)
                            if (_mi_r is not None and isinstance(_ml, dict)
                                    and _ml.get("kind") in _ONE_BIT_LOGICAL_KINDS):
                                _mask_info = (_mi_r[0], _mi_r[1], _mi_r[2], _ml)
                            else:
                                _mi_l = _extract_mask_bit_info(_ml)
                                if (_mi_l is not None and isinstance(_mr, dict)
                                        and _mr.get("kind") in _ONE_BIT_LOGICAL_KINDS):
                                    _mask_info = (_mi_l[0], _mi_l[1], _mi_l[2], _mr)
                        _eff_fp_pred = _mask_info[3] if _mask_info is not None else _fp_pred
                        _pred_tids = _collect_var_subtree_ids(_eff_fp_pred, {loop_var}, nonfold_ids=_loop_nf) if len(_run_vals) > 1 else None
                        _lhs_tids = _collect_var_subtree_ids(_fp_lhs, {loop_var}, nonfold_ids=_loop_nf) if len(_run_vals) > 1 else None
                        _rhs_tids = _collect_var_subtree_ids(_fp_rhs, {loop_var}, nonfold_ids=_loop_nf) if len(_run_vals) > 1 else None
                        _pred_nf = _subtree_needs_fold(_eff_fp_pred)
                        _lhs_nf = _subtree_needs_fold(_fp_lhs)
                        _rhs_nf = _subtree_needs_fold(_fp_rhs)
                        _fast_cm = dict(_hoist_cm)
                        _psym_active = fo4_state._PARAM_SYM_OUT[0] is not None
                        for i in _run_vals:
                            fo4_state._LOOP_JUMP_STACK[-1][0].clear()
                            if _mask_info is not None:
                                _m_u, _m_w, _m_neg, _ = _mask_info
                                if 0 <= i < _m_w:
                                    if (((_m_u >> i) & 1) ^ _m_neg) == 0:
                                        n += 1
                                        continue
                                else:
                                    _mask_info = None
                                    _eff_fp_pred = _fp_pred
                                    _pred_tids = _collect_var_subtree_ids(_eff_fp_pred, {loop_var}, nonfold_ids=_loop_nf) if len(_run_vals) > 1 else None
                                    _pred_nf = _subtree_needs_fold(_eff_fp_pred)
                            _fast_cm[loop_var] = i
                            _sub_map = {loop_var: _typed_int_literal_node(i, _lv_type)}
                            sub_pred = _substitute_idents(
                                _eff_fp_pred, _sub_map, nonfold_ids=_loop_nf,
                                _has_brk_keys=False, cow=True, target_ids=_pred_tids, _has_sub_keys=False,
                            )
                            if _pred_nf:
                                sub_pred = _fold_const_selects(sub_pred, _fast_cm, _hoist_pt)
                            _sp_k = sub_pred.get("kind", "")
                            if _sp_k == "IntegerLiteralExpression" and isinstance(sub_pred.get("literal"), dict) and sub_pred["literal"].get("text") in ("0", "1'd0"):
                                cv = 0
                            elif _sp_k == "LogicalAndExpression":
                                _sl = sub_pred.get("left")
                                _sr = sub_pred.get("right")
                                if ((isinstance(_sl, dict) and _sl.get("kind") == "IntegerLiteralExpression" and isinstance(_sl.get("literal"), dict) and _sl["literal"].get("text") in ("0", "1'd0"))
                                        or (isinstance(_sr, dict) and _sr.get("kind") == "IntegerLiteralExpression" and isinstance(_sr.get("literal"), dict) and _sr["literal"].get("text") in ("0", "1'd0"))):
                                    cv = 0
                                elif (isinstance(_sl, dict) and isinstance(_sr, dict)
                                      and ((_sl.get("kind") == "IdentifierName" and _sr.get("kind") == "IdentifierSelectName")
                                           or (_sr.get("kind") == "IdentifierName" and _sl.get("kind") == "IdentifierSelectName"))
                                      and isinstance(_sl.get("identifier"), dict) and isinstance(_sr.get("identifier"), dict)
                                      and _sl["identifier"].get("text") not in _fast_cm
                                      and _sr["identifier"].get("text") not in _fast_cm):
                                    cv = None
                                else:
                                    cv = eval_const_sv_cond(sub_pred, _fast_cm, _hoist_pt)
                            else:
                                cv = eval_const_sv_cond(sub_pred, _fast_cm, _hoist_pt)
                            if cv == 0:
                                n += 1
                                continue
                            sub_lhs = _substitute_idents(
                                _fp_lhs, _sub_map, nonfold_ids=_loop_nf,
                                _has_brk_keys=False, cow=True, target_ids=_lhs_tids, _has_sub_keys=False,
                            )
                            sub_rhs = _substitute_idents(
                                _fp_rhs, _sub_map, nonfold_ids=_loop_nf,
                                _has_brk_keys=False, cow=True, target_ids=_rhs_tids, _has_sub_keys=False,
                            )
                            if _lhs_nf:
                                sub_lhs = _fold_const_selects(sub_lhs, _fast_cm, _hoist_pt)
                            if _rhs_nf:
                                sub_rhs = _fold_const_selects(sub_rhs, _fast_cm, _hoist_pt)
                            if cv is not None and cv != 0:
                                eff_conds = active_conds
                                iter_ucm = _bind_unroll_var(_hoist_ucm, loop_var, i) if _psym_active else None
                            else:
                                eff_conds = active_conds + [sub_pred]
                                iter_ucm = _bind_unroll_var(_hoist_ucm, loop_var, i) if _psym_active else None
                                if _psym_active:
                                    _record_param_sym_reads(sub_pred, _fast_cm, iter_ucm)
                            if sub_lhs.get("kind") in ("IdentifierName", "IdentifierSelectName"):
                                _nm_lhs = get_node_name(sub_lhs)
                                _lhs_sigs = (_nm_lhs,) if _nm_lhs else ()
                            else:
                                _lhs_sigs = extract_signals(sub_lhs)
                            for lhs_name in _lhs_sigs:
                                _rhs_eff = _wrap_dyn_write_rhs(sub_rhs, sub_lhs, lhs_name, _fast_cm)
                                if _psym_active:
                                    _record_param_sym_lhs(lhs_name, _rhs_eff, _fast_cm, iter_ucm, is_ff=False, lhs_node=sub_lhs)
                                _register_assignment_expand(lhs_name, _rhs_eff, local_map, eff_conds, is_ff=False)
                            n += 1
                    else:
                        for _li_idx, i in enumerate(_run_vals):
                            fo4_state._LOOP_JUMP_STACK[-1][0].clear()
                            _is_opt = i in _opt_iters
                            if _is_opt and not _poisoned_opt:
                                _poison_modified_scalars(body, scalar_env, func_map=func_map)
                                _poisoned_opt = True
                            if _hoist_cm is not None and not scalar_env:
                                iter_cm = {**_hoist_cm, loop_var: i}
                                iter_pt = _hoist_pt
                                iter_ucm = _bind_unroll_var(_hoist_ucm, loop_var, i)
                            else:
                                iter_cm = dict(_strip_shadow(const_map, _body_shadow) or {})
                                _cur_scalars = {sn: sv for sn, sv in scalar_env.items() if isinstance(sv, int)}
                                iter_cm.update(_cur_scalars)
                                iter_cm[loop_var] = i
                                iter_ucm = _bind_unroll_var(
                                    _merge_unroll_dict(
                                        _strip_shadow_unroll(unroll_const_map, _body_shadow),
                                        _cur_scalars,
                                    ),
                                    loop_var,
                                    i,
                                )
                                iter_pt = dict(_strip_shadow(param_types, _body_shadow) or {})
                                if _lv_type is not None:
                                    iter_pt[loop_var] = _lv_type
                                elif loop_var in _hdr_decls:
                                    iter_pt.pop(loop_var, None)
                            # Substitute ONLY loop_var across the body so mutable tracked
                            # scalars (e.g. `idx++`) remain writable identifiers.
                            subst_body = _substitute_idents(
                                body, {loop_var: _typed_int_literal_node(i, _lv_type)},
                                nonfold_ids=_loop_nf, _has_brk_keys=False, cow=True,
                                target_ids=_loop_tids, _has_sub_keys=False,
                            )
                            iter_saved = {}
                            iter_pc_saved = {} if proc_const is not None else None
                            _pre_opt_pc = dict(proc_const) if (_is_opt and proc_const is not None) else None
                            if _is_opt:
                                fo4_state._OPTIONAL_WRITE_DEPTH[0] += 1
                            try:
                                _walk_const_for_item(subst_body, local_map, active_conds, func_map, iter_cm, scalar_env, scalar_decls,
                                                     param_types=iter_pt, scalar_ptypes=scalar_ptypes,
                                                     shadow_decls=set(_body_shadow), block_saved=iter_saved,
                                                     fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                                     unroll_const_map=iter_ucm,
                                                     fn_unroll_const_map=fn_unroll_const_map,
                                                     proc_const=proc_const, pc_saved=iter_pc_saved)
                                if (_body_has_jump
                                        and isinstance(subst_body, dict)
                                        and subst_body.get("kind") in ("ConditionalStatement", "CaseStatement")):
                                    _, _bp = _extract_jump_preds(subst_body, iter_cm, iter_pt)
                                    if _bp:
                                        fo4_state._LOOP_JUMP_STACK[-1][1].extend(_bp)
                            finally:
                                if _is_opt:
                                    fo4_state._OPTIONAL_WRITE_DEPTH[0] -= 1
                                _restore_scalar_locals(iter_saved, scalar_env, scalar_decls, scalar_ptypes)
                                if proc_const is not None and iter_pc_saved:
                                    for _pnm, (_had_p, _old_p) in iter_pc_saved.items():
                                        if _had_p:
                                            proc_const[_pnm] = _old_p
                                        else:
                                            proc_const.pop(_pnm, None)
                                if _pre_opt_pc is not None:
                                    _merge_proc_const(proc_const, [_pre_opt_pc, proc_const])
                            n += 1
                    if proc_const is not None and loop_var not in _hdr_decls:
                        proc_const[loop_var] = None
                    if _run_capped:
                        _lhs_names = _loop_body_lhs_names(body)
                        _stop_r = item.get("stopExpr", {}).get("right") if isinstance(item.get("stopExpr"), dict) else None
                        _site = _report_unroll_cap("for-loop", loop_var, init_val,
                                                   _stop_r, bound, cmp_op, step, n, _lhs_names)
                        _base_names = {_nm.split('[', 1)[0] for _nm in _lhs_names}
                        for _mk, _mv in local_map.items():
                            if isinstance(_mv, dict) and _mk.split('[', 1)[0] in _base_names:
                                _mark_proc_dirty(_mk)
                                local_map[_mk] = {**_mv, "__capped": _site}
                finally:
                    fo4_state._LOOP_JUMP_STACK.pop()
                    fo4_state._LOOP_ACC_FLAGS_STACK.pop()
                    fo4_state._FOR_LOOP_DEPTH[0] -= 1
                return
            _poison_modified_scalars(item, scalar_env, func_map=func_map)
            walk_json_for_assignments(item, local_map, active_conds, func_map, hdr_cm, param_types=hdr_pt,
                                      fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                      unroll_const_map=hdr_ucm, proc_const=proc_const)
            return
        finally:
            _restore_scalar_locals(for_hdr_saved, scalar_env, scalar_decls, scalar_ptypes)
            if proc_const is not None and pc_hdr_saved:
                for _pnm, (_had_p, _old_p) in pc_hdr_saved.items():
                    if _had_p:
                        proc_const[_pnm] = _old_p
                    else:
                        proc_const.pop(_pnm, None)
    if k in ("LoopStatement", "DoWhileStatement"):
        _is_dw = (k == "DoWhileStatement")
        _rw_tok = item.get("repeatOrWhile")
        _rw_txt = (_rw_tok.get("text", "") if isinstance(_rw_tok, dict) else "").lower()
        _eff_cm = dict(_strip_shadow(const_map, shadow_decls) or {})
        _eff_pt = dict(_strip_shadow(param_types, shadow_decls) or {})
        _scalar_ints = {sn: sv for sn, sv in scalar_env.items() if isinstance(sv, int)}
        for sn, sv in _scalar_ints.items():
            _eff_cm[sn] = sv
            if sn in scalar_ptypes:
                _eff_pt[sn] = scalar_ptypes[sn]
        _eff_ucm = _merge_unroll_dict(_strip_shadow_unroll(unroll_const_map, shadow_decls), _scalar_ints)
        _lbody = item.get("statement", {})
        _wl_cm = (
            {**_eff_ucm, **(_eff_cm or {})}
            if isinstance(_eff_ucm, dict) and _eff_ucm
            else _eff_cm
        )
        if not _is_dw and _rw_txt == "repeat":
            _cnt_v = _eval_const_int(item.get("expr"), _wl_cm)
            if _cnt_v is not None and _cnt_v >= 0:
                _limit = min(_cnt_v, fo4_state._UNROLL_CAP)
                _run_capped = _cnt_v > fo4_state._UNROLL_CAP
                _b_decls = _loop_body_decl_names(_lbody)
                if (_stmt_can_use_while_ssa(_lbody)
                        and not any(_stmt_writes_var(_lbody, _sn) for _sn in scalar_decls)):
                    _sm = {
                        _sn: _typed_int_literal_node(_sv, scalar_ptypes.get(_sn))
                        for _sn, _sv in _scalar_ints.items()
                    }
                    _rep_body = _substitute_idents(_lbody, _sm) if _sm else _lbody
                    _ssa_ok = _unroll_while_via_ssa(
                        [_rep_body] * _limit, local_map, active_conds, func_map,
                        _eff_cm, _eff_pt, _eff_ucm,
                        fn_const_map, fn_param_types, fn_unroll_const_map,
                        _b_decls,
                    )
                    if _ssa_ok:
                        _poison_proc_const(_lbody, proc_const, func_map=func_map)
                        if _run_capped:
                            _lhs_names = _loop_body_lhs_names(_lbody)
                            _site = _report_unroll_cap("behavioral-repeat", "repeat", 0,
                                                       item.get("expr"), _cnt_v, "<", 1, _limit, _lhs_names)
                            _base_names = {_nm.split("[", 1)[0] for _nm in _lhs_names}
                            for _mk, _mv in local_map.items():
                                if isinstance(_mv, dict) and _mk.split("[", 1)[0] in _base_names:
                                    _mark_proc_dirty(_mk)
                                    local_map[_mk] = {**_mv, "__capped": _site}
                        return
                fo4_state._FOR_LOOP_DEPTH[0] += 1
                fo4_state._LOOP_ACC_FLAGS_STACK.append(_analyze_loop_body_accum(_lbody))
                fo4_state._LOOP_JUMP_STACK.append([[], []])
                try:
                    for _ in range(_limit):
                        fo4_state._LOOP_JUMP_STACK[-1][0].clear()
                        _iter_saved = {}
                        _iter_pc_saved = {} if proc_const is not None else None
                        _walk_const_for_item(
                            _lbody, local_map, active_conds, func_map, _eff_cm, scalar_env, scalar_decls,
                            param_types=_eff_pt, scalar_ptypes=scalar_ptypes,
                            shadow_decls=set(shadow_decls), block_saved=_iter_saved,
                            fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                            unroll_const_map=_eff_ucm, fn_unroll_const_map=fn_unroll_const_map,
                            proc_const=proc_const, pc_saved=_iter_pc_saved,
                        )
                        _restore_scalar_locals(_iter_saved, scalar_env, scalar_decls, scalar_ptypes)
                        if proc_const is not None and _iter_pc_saved:
                            for _pnm, (_had_p, _old_p) in _iter_pc_saved.items():
                                if _had_p:
                                    proc_const[_pnm] = _old_p
                                else:
                                    proc_const.pop(_pnm, None)
                    if _run_capped:
                        _lhs_names = _loop_body_lhs_names(_lbody)
                        _site = _report_unroll_cap("behavioral-repeat", "repeat", 0,
                                                   item.get("expr"), _cnt_v, "<", 1, _limit, _lhs_names)
                        _base_names = {_nm.split("[", 1)[0] for _nm in _lhs_names}
                        for _mk, _mv in local_map.items():
                            if isinstance(_mv, dict) and _mk.split("[", 1)[0] in _base_names:
                                _mark_proc_dirty(_mk)
                                local_map[_mk] = {**_mv, "__capped": _site}
                finally:
                    fo4_state._LOOP_JUMP_STACK.pop()
                    fo4_state._LOOP_ACC_FLAGS_STACK.pop()
                    fo4_state._FOR_LOOP_DEPTH[0] -= 1
                return
        else:
            def _cf_wl_init(lv):
                if lv in scalar_env and isinstance(scalar_env[lv], int):
                    return scalar_env[lv]
                if lv in scalar_decls:
                    if proc_const is not None and lv in proc_const:
                        _pv = proc_const[lv]
                        return _pv if isinstance(_pv, int) and not isinstance(_pv, bool) else None
                    return None
                if proc_const is not None and lv in proc_const:
                    _pv = proc_const[lv]
                    return _pv if isinstance(_pv, int) and not isinstance(_pv, bool) else None
                _lv_v = local_map.get(lv)
                if not isinstance(_lv_v, dict) or _lv_v.get("__uninit_decl"):
                    return None
                if _lv_v.get("kind") in ("ArtificialMux", "ArtificialCoverMax", "LoopBreak"):
                    return None
                return _eval_const_int(_lv_v, _wl_cm)
            _wlv, _winit, _wbnd, _wcmp, _wstep, _wsi, _wrsn = _extract_while_bounds(
                item, _cf_wl_init, _wl_cm, is_do_while=_is_dw,
            )
            if _wlv is not None and _winit is not None and _wbnd is not None and _wstep is not None and _wrsn is None:
                _wvals, _wcapped, _wfinal = _compute_while_run_vals(
                    _winit, _wbnd, _wcmp, _wstep, fo4_state._UNROLL_CAP, is_do_while=_is_dw,
                )
                _wtype = scalar_ptypes.get(_wlv)
                _b_decls = _loop_body_decl_names(_lbody)
                if (_stmt_can_use_while_ssa(_lbody)
                        and not any(_stmt_writes_var(_lbody, _sn) for _sn in scalar_decls if _sn != _wlv)):
                    _sm = {
                        _sn: _typed_int_literal_node(_sv, scalar_ptypes.get(_sn))
                        for _sn, _sv in _scalar_ints.items()
                        if _sn != _wlv
                    }
                    _sub_body = _substitute_idents(_lbody, _sm) if _sm else _lbody
                    _iter_stmts = [
                        _build_while_iter_stmt(_sub_body, _wlv, _wi, _wstep, _wsi, _wtype)
                        for _wi in _wvals
                    ]
                    _ssa_ok = _unroll_while_via_ssa(
                        _iter_stmts, local_map, active_conds, func_map,
                        _eff_cm, _eff_pt, _eff_ucm,
                        fn_const_map, fn_param_types, fn_unroll_const_map,
                        _b_decls, loop_var=_wlv,
                    )
                    if _ssa_ok:
                        _poison_proc_const(_lbody, proc_const, func_map=func_map)
                        if not _wcapped and "break" not in _stmt_jump_kinds(_lbody):
                            if proc_const is not None:
                                proc_const[_wlv] = _wfinal
                            if _wlv in scalar_decls:
                                scalar_env[_wlv] = _wfinal
                            elif not active_conds and fo4_state._COND_ELSE_DEPTH[0] == 0:
                                local_map[_wlv] = _typed_int_literal_node(_wfinal, _wtype)
                            else:
                                register_assignment(_wlv, _typed_int_literal_node(_wfinal, _wtype), local_map, active_conds)
                        else:
                            if proc_const is not None:
                                proc_const[_wlv] = None
                            if _wlv in scalar_decls:
                                scalar_env[_wlv] = None
                            if _wcapped:
                                _lhs_names = _loop_body_lhs_names(_lbody)
                                _site = _report_unroll_cap("behavioral-while", _wlv, _winit,
                                                           item.get("expr"), _wbnd, _wcmp, _wstep, len(_wvals), _lhs_names)
                                _base_names = {_nm.split("[", 1)[0] for _nm in _lhs_names}
                                for _mk, _mv in local_map.items():
                                    if isinstance(_mv, dict) and _mk.split("[", 1)[0] in _base_names:
                                        _mark_proc_dirty(_mk)
                                        local_map[_mk] = {**_mv, "__capped": _site}
                        return
                _saw_brk = False
                fo4_state._FOR_LOOP_DEPTH[0] += 1
                fo4_state._LOOP_ACC_FLAGS_STACK.append(_analyze_loop_body_accum(_lbody))
                fo4_state._LOOP_JUMP_STACK.append([[], []])
                try:
                    for _wi in _wvals:
                        fo4_state._LOOP_JUMP_STACK[-1][0].clear()
                        _wb_sub = _build_while_iter_stmt(_lbody, _wlv, _wi, _wstep, _wsi, _wtype)
                        _iter_cm = dict(_eff_cm)
                        _iter_cm[_wlv] = _wi
                        _iter_ucm = _bind_unroll_var(_eff_ucm, _wlv, _wi)
                        _iter_saved = {}
                        _iter_pc_saved = {} if proc_const is not None else None
                        _walk_const_for_item(
                            _wb_sub, local_map, active_conds, func_map, _iter_cm, scalar_env, scalar_decls,
                            param_types=_eff_pt, scalar_ptypes=scalar_ptypes,
                            shadow_decls=set(shadow_decls), block_saved=_iter_saved,
                            fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                            unroll_const_map=_iter_ucm, fn_unroll_const_map=fn_unroll_const_map,
                            proc_const=proc_const, pc_saved=_iter_pc_saved,
                        )
                        if fo4_state._LOOP_JUMP_STACK[-1][1]:
                            _saw_brk = True
                        _restore_scalar_locals(_iter_saved, scalar_env, scalar_decls, scalar_ptypes)
                        if proc_const is not None and _iter_pc_saved:
                            for _pnm, (_had_p, _old_p) in _iter_pc_saved.items():
                                if _had_p:
                                    proc_const[_pnm] = _old_p
                                else:
                                    proc_const.pop(_pnm, None)
                    _poison_proc_const(_lbody, proc_const, func_map=func_map)
                    if not _saw_brk and not _wcapped:
                        if proc_const is not None:
                            proc_const[_wlv] = _wfinal
                        if _wlv in scalar_decls:
                            scalar_env[_wlv] = _wfinal
                        elif not active_conds and fo4_state._COND_ELSE_DEPTH[0] == 0:
                            local_map[_wlv] = _typed_int_literal_node(_wfinal, _wtype)
                        else:
                            register_assignment(_wlv, _typed_int_literal_node(_wfinal, _wtype), local_map, active_conds)
                    else:
                        if proc_const is not None:
                            proc_const[_wlv] = None
                        if _wlv in scalar_decls:
                            scalar_env[_wlv] = None
                    if _wcapped:
                        _lhs_names = _loop_body_lhs_names(_lbody)
                        _site = _report_unroll_cap("behavioral-while", _wlv, _winit,
                                                   item.get("expr"), _wbnd, _wcmp, _wstep, len(_wvals), _lhs_names)
                        _base_names = {_nm.split("[", 1)[0] for _nm in _lhs_names}
                        for _mk, _mv in local_map.items():
                            if isinstance(_mv, dict) and _mk.split("[", 1)[0] in _base_names:
                                _mark_proc_dirty(_mk)
                                local_map[_mk] = {**_mv, "__capped": _site}
                finally:
                    fo4_state._LOOP_JUMP_STACK.pop()
                    fo4_state._LOOP_ACC_FLAGS_STACK.pop()
                    fo4_state._FOR_LOOP_DEPTH[0] -= 1
                return
        _poison_modified_scalars(item, scalar_env, func_map=func_map)
        walk_json_for_assignments(item, local_map, active_conds, func_map, _eff_cm, param_types=_eff_pt,
                                  fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                  fn_unroll_const_map=fn_unroll_const_map, unroll_const_map=_eff_ucm,
                                  proc_const=proc_const)
        return
    if k in ("AssignmentExpression", "NonblockingAssignmentExpression") or k in _COMPOUND_ASSIGN_OPS:
        lhs_name_pc = extract_single_name(item.get("left"))
        lhs_base = _scalar_base_name(lhs_name_pc)
        eff_cm = dict(_strip_shadow(const_map, shadow_decls) or {})
        eff_pt = dict(_strip_shadow(param_types, shadow_decls) or {})
        subst_map = {}
        for sn, sv in scalar_env.items():
            if isinstance(sv, int):
                eff_cm[sn] = sv
                if sn in scalar_ptypes:
                    eff_pt[sn] = scalar_ptypes[sn]
                if sn != lhs_base:
                    subst_map[sn] = _typed_int_literal_node(sv, scalar_ptypes.get(sn))
        if proc_const is not None:
            if k == "AssignmentExpression" and lhs_name_pc and "[" not in lhs_name_pc and "." not in lhs_name_pc:
                _poison_proc_const(item.get("right"), proc_const, func_map=func_map)
                _val_pc = _eval_const_int(item.get("right"), eff_cm)
                proc_const[lhs_name_pc] = _val_pc if (isinstance(_val_pc, int) and not isinstance(_val_pc, bool)) else None
            else:
                _poison_proc_const(item, proc_const, func_map=func_map)
        _poison_modified_scalars(item.get("left"), scalar_env, func_map=func_map)
        _poison_modified_scalars(item.get("right"), scalar_env, func_map=func_map)
        for _bn in _lhs_written_bases(item.get("left")):
            if _bn in scalar_decls:
                scalar_env[_bn] = None
        rewritten = dict(item)
        if "left" in item:
            rewritten["left"] = _fold_const_selects(item["left"], eff_cm, eff_pt)
        if "right" in item:
            rhs_sub = _substitute_idents(item["right"], subst_map) if subst_map else item["right"]
            rewritten["right"] = _fold_const_selects(rhs_sub, eff_cm, eff_pt)
        _call_cm = _strip_shadow(const_map, scalar_decls | shadow_decls) or {}
        _call_pt = _strip_shadow(param_types, scalar_decls | shadow_decls)
        _call_ucm = _strip_shadow_unroll(unroll_const_map, scalar_decls | shadow_decls)
        walk_json_for_assignments(rewritten, local_map, active_conds, func_map, _call_cm, param_types=_call_pt,
                                  fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                  unroll_const_map=_call_ucm)
        return
    _poison_modified_scalars(item, scalar_env, func_map=func_map)
    _fb_cm = _strip_shadow(const_map, shadow_decls) or {}
    _fb_pt = _strip_shadow(param_types, shadow_decls)
    _fb_ucm = _strip_shadow_unroll(unroll_const_map, shadow_decls)
    walk_json_for_assignments(item, local_map, active_conds, func_map, _fb_cm, param_types=_fb_pt,
                              fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                              unroll_const_map=_fb_ucm, proc_const=proc_const)


def _extract_dyn_write_part_sels(lhs_node, lhs_name, const_map):
    """Return (dyn_base_exprs, target_base) for dynamic +:/-: or 2-D bit-write LHS selects."""
    if not isinstance(lhs_node, dict) or not lhs_name:
        return ([], "")
    if '[' not in lhs_name:
        return ([], "")
    if ':' not in lhs_name and lhs_name.count('[') == 1 and lhs_name.endswith(']'):
        _idx_txt = lhs_name[lhs_name.find('[') + 1:-1].strip()
        if _idx_txt.isdigit():
            return ([], "")
    dyn_sels = []
    stack = [lhs_node]
    seen = set()
    while stack:
        cur = stack.pop()
        if isinstance(cur, list):
            for it in reversed(cur):
                if isinstance(it, (dict, list)):
                    stack.append(it)
            continue
        if not isinstance(cur, dict):
            continue
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        ck = cur.get("kind", "")
        if ck in ("AscendingRangeSelect", "DescendingRangeSelect"):
            lp = cur.get("left")
            if isinstance(lp, dict) and _eval_const_int(lp, const_map) is None:
                dyn_sels.append(lp)
        elif ck in ("ElementSelect", "BitSelect"):
            inner = cur.get("selector") or cur.get("expr")
            if isinstance(inner, dict) and inner.get("kind") in (
                "AscendingRangeSelect", "DescendingRangeSelect",
            ):
                stack.append(inner)
        elif ck == "IdentifierSelectName":
            sels = cur.get("selectors")
            if isinstance(sels, list):
                stack.append(sels)
        elif ck == "ElementSelectExpression":
            sel = cur.get("selector")
            if isinstance(sel, dict) and sel.get("kind") in (
                "ElementSelect", "BitSelect", "AscendingRangeSelect", "DescendingRangeSelect",
            ):
                stack.append(sel)
            base_n = cur.get("left") or cur.get("value") or cur.get("expr")
            if isinstance(base_n, dict):
                stack.append(base_n)
        elif ck in ("ScopedName", "ClassScopedName"):
            for sk in ("right", "left"):
                sn = cur.get(sk)
                if isinstance(sn, dict):
                    stack.append(sn)
        elif ck == "MemberAccessExpression":
            bn = cur.get("value") or cur.get("expression") or cur.get("expr") or cur.get("left")
            if isinstance(bn, dict):
                stack.append(bn)
    if not dyn_sels:
        if lhs_name.endswith(']') and '[' in lhs_name:
            _bdepth = 0
            _last_open = -1
            for _i in range(len(lhs_name) - 1, -1, -1):
                _ch = lhs_name[_i]
                if _ch == ']':
                    _bdepth += 1
                elif _ch == '[':
                    _bdepth -= 1
                    if _bdepth == 0:
                        _last_open = _i
                        break
            if _last_open > 0:
                _parent_name = lhs_name[:_last_open]
                _tail = lhs_name[_last_open + 1:-1].strip()
                if ('[' in _parent_name and ':' not in _tail
                        and fo4_state._lit_bracket_range_ext(_tail) is None):
                    _is_unpacked_idx = False
                    if '.' not in lhs_name:
                        _n_brks = 0
                        _d2 = 0
                        for _ch in lhs_name[lhs_name.find('['):]:
                            if _ch == '[':
                                if _d2 == 0:
                                    _n_brks += 1
                                _d2 += 1
                            elif _ch == ']' and _d2 > 0:
                                _d2 -= 1
                        _cur_mod = fo4_state._CUR_MODULE[0]
                        _base_id = lhs_name.split('[', 1)[0]
                        _r3_ent = (fo4_state._R3_DECL.get(_cur_mod, {}).get(_base_id)
                                   if _cur_mod else None)
                        _is_unpacked_idx = (
                            isinstance(_r3_ent, tuple) and len(_r3_ent) >= 2
                            and isinstance(_r3_ent[1], int) and _r3_ent[1] >= _n_brks
                        )
                    if not _is_unpacked_idx:
                        _unw = lhs_node
                        while isinstance(_unw, dict) and _unw.get("kind") in (
                            "MemberAccessExpression", "ScopedName", "ClassScopedName",
                        ):
                            _uk = _unw.get("kind")
                            if _uk == "MemberAccessExpression":
                                _unw = _unw.get("right") or _unw.get("name") or _unw.get("member") or _unw.get("value")
                            else:
                                _unw = _unw.get("right") or _unw.get("left")
                        _raw_sel = None
                        if isinstance(_unw, dict):
                            _uk = _unw.get("kind", "")
                            if _uk == "IdentifierSelectName":
                                _slist = [s for s in (_unw.get("selectors") or ()) if isinstance(s, dict)]
                                if _slist:
                                    _raw_sel = _slist[-1]
                            elif _uk == "ElementSelectExpression":
                                _raw_sel = _unw.get("selector")
                        _sel_expr = _raw_sel
                        if isinstance(_sel_expr, dict) and _sel_expr.get("kind") == "ElementSelect":
                            _sel_expr = _sel_expr.get("selector")
                        if isinstance(_sel_expr, dict) and _sel_expr.get("kind") == "BitSelect":
                            _sel_expr = _sel_expr.get("expr")
                        if (isinstance(_sel_expr, dict)
                                and _sel_expr.get("kind") not in (
                                    "AscendingRangeSelect", "DescendingRangeSelect",
                                    "SimpleRangeSelect", "RangeSelect",
                                )
                                and _eval_const_int(_sel_expr, const_map) is None):
                            return ([_sel_expr], _parent_name)
        return ([], "")
    target_base = lhs_name
    if lhs_name.endswith(']') and '[' in lhs_name:
        depth = 0
        last_open = -1
        for _i in range(len(lhs_name) - 1, -1, -1):
            _ch = lhs_name[_i]
            if _ch == ']':
                depth += 1
            elif _ch == '[':
                depth -= 1
                if depth == 0:
                    last_open = _i
                    break
        if last_open > 0:
            _tail = lhs_name[last_open + 1:-1]
            if "+:" in _tail or "-:" in _tail:
                target_base = lhs_name[:last_open]
    return (dyn_sels, target_base)


def _extract_dyn_elem_fixed_bit_sels(lhs_node, lhs_name, const_map):
    """Return (dyn_elem_exprs, parent_base) for fixed-bit/slice writes into dynamically indexed elements."""
    if (not isinstance(lhs_node, dict) or not lhs_name
            or not lhs_name.endswith(']') or lhs_name.count('[') < 2):
        return ([], "")
    bdepth = 0
    last_open = -1
    for i in range(len(lhs_name) - 1, -1, -1):
        ch = lhs_name[i]
        if ch == ']':
            bdepth += 1
        elif ch == '[':
            bdepth -= 1
            if bdepth == 0:
                last_open = i
                break
    if last_open <= 0:
        return ([], "")
    parent_name = lhs_name[:last_open]
    tail = lhs_name[last_open + 1:-1].strip()
    if '[' not in parent_name or fo4_state._lit_bracket_range_ext(tail) is None:
        return ([], "")
    all_sels = []

    def _collect_lhs_sels(n):
        if not isinstance(n, dict):
            return
        nk = n.get("kind", "")
        if nk == "ParenthesizedExpression":
            _collect_lhs_sels(n.get("expression") or n.get("expr"))
        elif nk in ("ScopedName", "ClassScopedName"):
            _collect_lhs_sels(n.get("left"))
            _collect_lhs_sels(n.get("right"))
        elif nk == "MemberAccessExpression":
            _collect_lhs_sels(n.get("value") or n.get("expression") or n.get("expr") or n.get("left"))
            _collect_lhs_sels(n.get("right") or n.get("name") or n.get("member"))
        elif nk == "ElementSelectExpression":
            _collect_lhs_sels(n.get("left") or n.get("value") or n.get("expr"))
            sel = n.get("selector")
            if isinstance(sel, dict):
                all_sels.append(sel)
        elif nk == "IdentifierSelectName":
            for s in (n.get("selectors") or ()):
                if isinstance(s, dict):
                    all_sels.append(s)

    _collect_lhs_sels(lhs_node)
    if len(all_sels) < 2:
        return ([], "")
    dyn_sels = []
    for sel in all_sels[:-1]:
        cur = sel
        if cur.get("kind") == "ElementSelect":
            cur = cur.get("selector")
        if isinstance(cur, dict) and cur.get("kind") == "BitSelect":
            cur = cur.get("expr")
        if (isinstance(cur, dict)
                and cur.get("kind") not in (
                    "SimpleRangeSelect", "RangeSelect",
                    "AscendingRangeSelect", "DescendingRangeSelect",
                )
                and _eval_const_int(cur, const_map) is None):
            dyn_sels.append(cur)
    return (dyn_sels, parent_name) if dyn_sels else ([], "")


def _wrap_dyn_write_rhs(rhs_node, lhs_node, lhs_name, const_map):
    if not isinstance(rhs_node, dict):
        return rhs_node
    dyn_sels, target_base = _extract_dyn_write_part_sels(lhs_node, lhs_name, const_map)
    if dyn_sels:
        return {
            "kind": "ArtificialDynWriteSel",
            "expr": rhs_node,
            "selectors": dyn_sels,
            "target_base": target_base,
        }
    elem_sels, parent_base = _extract_dyn_elem_fixed_bit_sels(lhs_node, lhs_name, const_map)
    if elem_sels:
        return {
            "kind": "ArtificialDynWriteSel",
            "expr": rhs_node,
            "selectors": elem_sels,
            "target_base": parent_base,
            "__mux_width": 2,
            "__dyn_elem_decode": True,
        }
    return rhs_node


def walk_json_for_assignments(json_node, local_map, active_conds=None, func_map=None, const_map=None, param_types=None,
                              fn_const_map=None, fn_param_types=None, unroll_const_map=None,
                              fn_unroll_const_map=None, proc_const=None):
    """Main AST-JSON dispatcher: walk a module body and register every
    assignment into `local_map` (signal -> RHS expression tree). Handles
    continuous/procedural/compound assigns, if/case condition contexts
    (`active_conds` accumulates predicates for mux modeling), for-loop and
    generate-for unrolling (bounds + signed step from `const_map`; shared
    fo4_state._UNROLL_CAP iteration cap, per-site [UNROLL-CAP] warning +
    fo4_state._CAPPED_LOOPS registration on every hit -- W23-LOOPFORM), an
    unrecognised step/comparison form falls back to the symbolic walk
    (warn-once, never a silent default), loop-local frames (skip-from-mux),
    function inlining via `func_map`, and the popcount/accumulator
    rewrites. Mutates local_map; returns None."""
    if active_conds is None: active_conds = []
    if func_map is None: func_map = {}
    if const_map is None: const_map = {}

    if not isinstance(json_node, dict):
        if isinstance(json_node, list):
            for item in json_node:
                walk_json_for_assignments(item, local_map, active_conds, func_map, const_map, param_types=param_types,
                                          fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                          unroll_const_map=unroll_const_map,
                                          fn_unroll_const_map=fn_unroll_const_map,
                                          proc_const=proc_const)
        return
    if "text" in json_node:
        return

    kind = json_node.get("kind", "")
    if not kind or kind in _SUBST_LEAF_KINDS:
        return
    if kind == "ModuleDeclaration" and param_types is None:
        param_types = extract_param_types(json_node, const_map)
    if fn_const_map is None:
        fn_const_map = const_map
        if fn_param_types is None:
            fn_param_types = param_types
        if fn_unroll_const_map is None:
            fn_unroll_const_map = unroll_const_map

    if (kind == "SequentialBlockStatement"
            and fo4_state._FOR_LOOP_DEPTH[0] == 0
            and _block_has_const_for_features(json_node)):
        _scalar_env = {}
        _scalar_decls = set()
        _walk_const_for_item(json_node, local_map, active_conds, func_map, const_map, _scalar_env, _scalar_decls,
                             param_types=param_types, fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                             unroll_const_map=unroll_const_map, proc_const=proc_const)
        return

    if kind == "SequentialBlockStatement":
        _blk_items = json_node.get("items") or ()
        _blk_imp_v, _blk_non_imp = _resolve_block_pkg_import_params(_blk_items)
        _blk_lp_vals = {}
        _blk_lp_types = {}
        _blk_tds = []
        cur_cm = const_map
        cur_pt = param_types
        cur_ucm = unroll_const_map
        _seq_pc_saved = {} if proc_const is not None else None
        try:
            for _sub in _blk_items:
                if isinstance(_sub, dict):
                    if _sub.get("kind") == "PackageImportDeclaration":
                        cur_cm, cur_pt, cur_ucm, _, _ = _apply_seq_pkg_import(
                            _sub, _blk_imp_v, _blk_non_imp, _blk_lp_vals, _blk_lp_types,
                            cur_cm, cur_pt, cur_ucm, proc_const, _seq_pc_saved,
                        )
                        continue
                    _dn = _direct_block_decl_names(_sub)
                    if _dn:
                        cur_cm = _strip_shadow(cur_cm, _dn) or {}
                        cur_pt = _strip_shadow(cur_pt, _dn)
                        cur_ucm = _strip_shadow_unroll(cur_ucm, _dn)
                        if proc_const is not None:
                            for _dnm in _dn:
                                if _dnm != "*" and _dnm not in _seq_pc_saved:
                                    _seq_pc_saved[_dnm] = (_dnm in proc_const, proc_const.get(_dnm))
                                if _dnm != "*":
                                    proc_const.pop(_dnm, None)
                    if _sub.get("kind") == "TypedefDeclaration":
                        _tn = ((_sub.get("name") or {}).get("text")) or ""
                        _ty = _sub.get("type")
                        if _tn and isinstance(_ty, dict):
                            _blk_tds.append((_tn, _ty, len(_sub.get("dimensions") or [])))
                        _td_bits = _block_typedef_bits_map(_blk_tds, cur_cm)
                        if _td_bits:
                            cur_cm = {**(cur_cm or {}), **_td_bits}
                            if cur_ucm is not None:
                                cur_ucm = _merge_unroll_dict(cur_ucm, _td_bits)
                        continue
                    if _sub.get("kind") == "ParameterDeclarationStatement":
                        _lp_pt = {}
                        _lp_v, _ = _eval_block_lps_with_bits(
                            _w31_scope_lps_typed([_sub]), _blk_tds, cur_cm,
                            out_types=_lp_pt, param_types=cur_pt,
                        )
                        if _lp_v:
                            _blk_lp_vals.update(_lp_v)
                            cur_cm = dict(cur_cm or {})
                            cur_cm.update(_lp_v)
                            if cur_ucm is not None:
                                cur_ucm = _merge_unroll_dict(cur_ucm, _lp_v)
                            if _lp_pt:
                                _blk_lp_types.update(_lp_pt)
                                cur_pt = dict(cur_pt or {})
                                cur_pt.update(_lp_pt)
                if _blk_tds:
                    fo4_state._ENCL_TYPEDEF_STACK.append((_blk_tds, cur_cm))
                try:
                    walk_json_for_assignments(_sub, local_map, active_conds, func_map, cur_cm, param_types=cur_pt,
                                              fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                              unroll_const_map=cur_ucm, proc_const=proc_const)
                finally:
                    if _blk_tds:
                        fo4_state._ENCL_TYPEDEF_STACK.pop()
                if (fo4_state._LOOP_JUMP_STACK and isinstance(_sub, dict)
                        and _sub.get("kind") in ("ConditionalStatement", "CaseStatement")):
                    _cp, _bp = _extract_jump_preds(_sub, cur_cm, cur_pt)
                    if _cp:
                        fo4_state._LOOP_JUMP_STACK[-1][0].extend(_cp)
                    if _bp:
                        fo4_state._LOOP_JUMP_STACK[-1][1].extend(_bp)
        finally:
            if proc_const is not None and _seq_pc_saved:
                for _pnm, (_had_p, _old_p) in _seq_pc_saved.items():
                    if _had_p:
                        proc_const[_pnm] = _old_p
                    else:
                        proc_const.pop(_pnm, None)
        return

    # Skip function decl bodies -- they're inlined on demand at call sites.
    if kind == "FunctionDeclaration": return

    if kind == "HierarchyInstantiation":
        _record_param_sym_inst(json_node, const_map, unroll_const_map)
        return

    if kind == "ExpressionStatement":
        _es_expr = json_node.get("expr")
        if isinstance(_es_expr, dict):
            walk_json_for_assignments(_es_expr, local_map, active_conds, func_map, const_map, param_types=param_types,
                                      fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                      unroll_const_map=unroll_const_map, proc_const=proc_const)
        return

    if kind in ("ProceduralBlock", "AlwaysCombBlock", "AlwaysBlock", "AlwaysFFBlock", "AlwaysLatchBlock"):
        _p_stmt = json_node.get("statement")
        if not isinstance(_p_stmt, dict):
            return
        _reassigned, _has_task_call, _needs_pc = _collect_proc_block_info(_p_stmt)
        _proc_pc = {} if _needs_pc else None
        if not _has_task_call and _reassigned:
            _has_re_cond = False
            _pc_stk = [_p_stmt]
            _pc_seen = set()
            while _pc_stk:
                _cur = _pc_stk.pop()
                _cid = id(_cur)
                if _cid in _pc_seen:
                    continue
                _pc_seen.add(_cid)
                _ck = _cur.get("kind", "")
                if not _ck or _ck in _SUBST_LEAF_KINDS:
                    continue
                if func_map and _ck == "InvocationExpression":
                    _has_re_cond = True
                    break
                if _ck == "ConditionalStatement":
                    if _ast_mentions_any_ident(_cur.get("predicate"), _reassigned):
                        _has_re_cond = True
                        break
                elif _ck == "CaseStatement":
                    if _ast_mentions_any_ident(_cur.get("expr") or _cur.get("expression"), _reassigned):
                        _has_re_cond = True
                        break
                elif _ck == "ConditionalExpression":
                    if _ast_mentions_any_ident(_cur.get("predicate"), _reassigned):
                        _has_re_cond = True
                        break
                for _kk, _vv in _cur.items():
                    if _kk in _SUBST_SKIP_KEYS:
                        continue
                    if isinstance(_vv, dict):
                        _pc_stk.append(_vv)
                    elif isinstance(_vv, list):
                        for _it in _vv:
                            if isinstance(_it, dict):
                                _pc_stk.append(_it)
        else:
            _has_re_cond = False
        if not _has_task_call and not _has_re_cond:
            walk_json_for_assignments(_p_stmt, local_map, active_conds, func_map, const_map, param_types=param_types,
                                      fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                      unroll_const_map=unroll_const_map, proc_const=_proc_pc)
            return
        _dirty = set()
        fo4_state._PROC_DIRTY_KEYS_STACK.append(_dirty)
        try:
            walk_json_for_assignments(_p_stmt, local_map, active_conds, func_map, const_map, param_types=param_types,
                                      fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                      unroll_const_map=unroll_const_map, proc_const=_proc_pc)
        finally:
            fo4_state._PROC_DIRTY_KEYS_STACK.pop()
            if fo4_state._PROC_DIRTY_KEYS_STACK and _dirty:
                fo4_state._PROC_DIRTY_KEYS_STACK[-1].update(_dirty)
        _sel_hit_cache = {}
        for _ak in _dirty:
            _av = local_map.get(_ak)
            if not isinstance(_av, dict):
                continue
            _stack = [_av]
            _seen = set()
            while _stack:
                _cur = _stack.pop()
                _cid = id(_cur)
                if _cid in _seen:
                    continue
                _seen.add(_cid)
                if _cur.get("kind") == "ArtificialMux":
                    _sels = _cur.get("selects") or ()
                    if _has_task_call:
                        _cur["__reassigned_select"] = True
                    else:
                        for _sel in _sels:
                            _sid = id(_sel)
                            _hit = _sel_hit_cache.get(_sid)
                            if _hit is None:
                                _hit = _ast_mentions_any_ident(_sel, _reassigned)
                                _sel_hit_cache[_sid] = _hit
                            if _hit:
                                _cur["__reassigned_select"] = True
                                break
                    for _br in _cur.get("branches") or ():
                        if isinstance(_br, dict):
                            _stack.append(_br)
                    for _sel in _sels:
                        if isinstance(_sel, dict):
                            _stack.append(_sel)
                else:
                    for _kk, _vv in _cur.items():
                        if _kk in _SUBST_SKIP_KEYS:
                            continue
                        if isinstance(_vv, dict):
                            _stack.append(_vv)
                        elif isinstance(_vv, list):
                            for _it in _vv:
                                if isinstance(_it, dict):
                                    _stack.append(_it)
        return

    # Conditional: predicate is fanin of THEN body's mux. ELSE body inherits
    # parent active_conds *without* the predicate (the implicit !pred is
    # captured by register_assignment merging). We therefore split walks per
    # branch and skip the generic child walk.
    # CaseStatement: model as a single decoded MUX (log2(N) layers) rather than
    # decomposing into nested priority chains. Inner if-else inside a branch
    # contributes its assignments as additional branches, but no nested mux
    # levels -- case branches are mutually exclusive in synthesis.
    if kind == "CaseStatement":
        case_expr = json_node.get("expr") or json_node.get("expression") or {}
        if isinstance(case_expr, dict):
            case_expr = _fold_const_selects(case_expr, const_map, param_types)
            _record_param_sym_reads(case_expr, const_map, unroll_const_map)
        items = json_node.get("items", []) or []
        uop = json_node.get("uniqueOrPriority", {})
        uop_text = (uop.get("text", "") if isinstance(uop, dict) else "").strip().lower()
        case_qualifier = (
            "priority" if uop_text == "priority"
            else "unique"  if uop_text in ("unique", "unique0")
            else None
        )

        lvalue_branches = {}  # lvalue -> [rhs, ...]
        extra_select_signals = []
        arm_records = []  # [(is_default_bool, arm_uncond_set), ...]
        _case_base_pc = dict(proc_const) if proc_const is not None else None
        _case_arm_pcs = []

        def _update_case_pc(expr_node, cur_cm, arm_pc, in_cond):
            if arm_pc is None or not isinstance(expr_node, dict):
                return
            ek = expr_node.get("kind", "")
            if in_cond or ek == "NonblockingAssignmentExpression" or ek in _COMPOUND_ASSIGN_OPS:
                _poison_proc_const(expr_node, arm_pc, func_map=func_map)
                return
            if ek == "AssignmentExpression":
                lhs_n = extract_single_name(expr_node.get("left"))
                rhs_n = expr_node.get("right")
                if lhs_n and "[" not in lhs_n and "." not in lhs_n and isinstance(rhs_n, dict):
                    _poison_proc_const(rhs_n, arm_pc, func_map=func_map)
                    _pc_cm = dict(cur_cm or {})
                    for _pk, _pv in arm_pc.items():
                        if isinstance(_pv, int) and not isinstance(_pv, bool):
                            _pc_cm[_pk] = _pv
                        else:
                            _pc_cm.pop(_pk, None)
                    _cv = _eval_const_int(rhs_n, _pc_cm)
                    arm_pc[lhs_n] = _cv if (isinstance(_cv, int) and not isinstance(_cv, bool)) else None
                else:
                    _poison_proc_const(expr_node, arm_pc, func_map=func_map)

        def _collect_case_assigns(clause, cur_cm, cur_pt, cur_ucm=None, arm_uncond=None,
                                  in_cond=False, arm_pc=None, arm_state=None):
            if isinstance(clause, list):
                for it in clause:
                    _collect_case_assigns(it, cur_cm, cur_pt, cur_ucm, arm_uncond=arm_uncond,
                                          in_cond=in_cond, arm_pc=arm_pc, arm_state=arm_state)
                return
            if not isinstance(clause, dict): return
            ck = clause.get("kind", "")
            if ck == "SequentialBlockStatement":
                _blk_items = clause.get("items") or ()
                _blk_imp_v, _blk_non_imp = _resolve_block_pkg_import_params(_blk_items)
                _blk_lp_vals = {}
                _blk_lp_types = {}
                _blk_tds = []
                seq_cm = cur_cm
                seq_pt = cur_pt
                seq_ucm = cur_ucm
                _c_pc_saved = {} if arm_pc is not None else None
                try:
                    for _sit in _blk_items:
                        if isinstance(_sit, dict):
                            if _sit.get("kind") == "PackageImportDeclaration":
                                seq_cm, seq_pt, seq_ucm, _, _ = _apply_seq_pkg_import(
                                    _sit, _blk_imp_v, _blk_non_imp, _blk_lp_vals, _blk_lp_types,
                                    seq_cm, seq_pt, seq_ucm, arm_pc, _c_pc_saved,
                                )
                                continue
                            _dn = _direct_block_decl_names(_sit)
                            if _dn:
                                seq_cm = _strip_shadow(seq_cm, _dn) or {}
                                seq_pt = _strip_shadow(seq_pt, _dn)
                                seq_ucm = _strip_shadow_unroll(seq_ucm, _dn)
                                if arm_pc is not None:
                                    for _dnm in _dn:
                                        if _dnm != "*" and _dnm not in _c_pc_saved:
                                            _c_pc_saved[_dnm] = (_dnm in arm_pc, arm_pc.get(_dnm))
                                        if _dnm != "*":
                                            arm_pc.pop(_dnm, None)
                            if _sit.get("kind") == "TypedefDeclaration":
                                _tn = ((_sit.get("name") or {}).get("text")) or ""
                                _ty = _sit.get("type")
                                if _tn and isinstance(_ty, dict):
                                    _blk_tds.append((_tn, _ty, len(_sit.get("dimensions") or [])))
                                _td_bits = _block_typedef_bits_map(_blk_tds, seq_cm)
                                if _td_bits:
                                    seq_cm = {**(seq_cm or {}), **_td_bits}
                                    if seq_ucm is not None:
                                        seq_ucm = _merge_unroll_dict(seq_ucm, _td_bits)
                                continue
                            if _sit.get("kind") == "ParameterDeclarationStatement":
                                _lp_pt = {}
                                _lp_v, _ = _eval_block_lps_with_bits(
                                    _w31_scope_lps_typed([_sit]), _blk_tds, seq_cm,
                                    out_types=_lp_pt, param_types=seq_pt,
                                )
                                if _lp_v:
                                    _blk_lp_vals.update(_lp_v)
                                    seq_cm = dict(seq_cm or {})
                                    seq_cm.update(_lp_v)
                                    if seq_ucm is not None:
                                        seq_ucm = _merge_unroll_dict(seq_ucm, _lp_v)
                                    if _lp_pt:
                                        _blk_lp_types.update(_lp_pt)
                                        seq_pt = dict(seq_pt or {})
                                        seq_pt.update(_lp_pt)
                        if _blk_tds:
                            fo4_state._ENCL_TYPEDEF_STACK.append((_blk_tds, seq_cm))
                        try:
                            _collect_case_assigns(_sit, seq_cm, seq_pt, seq_ucm, arm_uncond=arm_uncond,
                                                  in_cond=in_cond, arm_pc=arm_pc, arm_state=arm_state)
                        finally:
                            if _blk_tds:
                                fo4_state._ENCL_TYPEDEF_STACK.pop()
                finally:
                    if arm_pc is not None and _c_pc_saved:
                        for _pnm, (_had_p, _old_p) in _c_pc_saved.items():
                            if _had_p:
                                arm_pc[_pnm] = _old_p
                            else:
                                arm_pc.pop(_pnm, None)
                return
            if ck in ("LoopStatement", "DoWhileStatement"):
                if arm_state is not None and arm_state[0] is None:
                    _cs_memo = {}
                    _arm_loc = {
                        _sk: _snapshot_mux_for_ssa(_sv, _cs_memo)
                        for _sk, _sv in local_map.items()
                        if isinstance(_sv, dict) and not _sv.get("__uninit_decl")
                    }
                    for _ak, _av in arm_state[1]:
                        _arm_loc[_ak] = _av
                    arm_state[0] = _arm_loc
                _arm_loc = arm_state[0] if arm_state is not None else {}
                _before_arm = {
                    _bk: (id(_bv), len(_bv.get("branches") or ()) if isinstance(_bv, dict) and _bv.get("kind") == "ArtificialMux" else -1)
                    for _bk, _bv in _arm_loc.items()
                }
                _saved_c_ow = fo4_state._OPT_WRITE_OUT[0]
                fo4_state._OPT_WRITE_OUT[0] = None
                try:
                    walk_json_for_assignments(
                        clause, _arm_loc, [], func_map, cur_cm, param_types=cur_pt,
                        fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                        unroll_const_map=cur_ucm, fn_unroll_const_map=fn_unroll_const_map,
                        proc_const=arm_pc,
                    )
                finally:
                    fo4_state._OPT_WRITE_OUT[0] = _saved_c_ow
                for _lk, _lv_node in _arm_loc.items():
                    _l_len = len(_lv_node.get("branches") or ()) if isinstance(_lv_node, dict) and _lv_node.get("kind") == "ArtificialMux" else -1
                    if _before_arm.get(_lk) != (id(_lv_node), _l_len):
                        lvalue_branches.setdefault(_lk, []).append(_lv_node)
                return
            if ck == "ForLoopStatement":
                _poison_proc_const(clause, arm_pc, func_map=func_map)
                _sh = _for_header_decl_names(clause) | _loop_body_decl_names(clause.get("statement", {}))
                _l_cm = _strip_shadow(cur_cm, _sh) or {}
                _l_pt = _strip_shadow(cur_pt, _sh)
                _l_ucm = _strip_shadow_unroll(cur_ucm, _sh)
                for kk, vv in clause.items():
                    if kk in ("kind", "operator", "operatorToken", "type", "attributes"): continue
                    if isinstance(vv, (dict, list)):
                        _collect_case_assigns(vv, _l_cm, _l_pt, _l_ucm, arm_uncond=arm_uncond,
                                              in_cond=True, arm_pc=arm_pc, arm_state=arm_state)
                return
            if ck == "ConditionalStatement":
                pred = clause.get("predicate", {})
                if isinstance(pred, dict):
                    _poison_proc_const(pred, arm_pc, func_map=func_map)
                    for c in pred.get("conditions", []) or []:
                        e = c.get("expr") if isinstance(c, dict) else None
                        if isinstance(e, dict):
                            _fe = _fold_const_selects(e, cur_cm, cur_pt)
                            _record_param_sym_reads(_fe, cur_cm, cur_ucm)
                            extra_select_signals.append(_fe)
                _sub_base_pc = dict(arm_pc) if arm_pc is not None else None
                _sub_then_pc = dict(_sub_base_pc) if _sub_base_pc is not None else None
                _sub_else_pc = dict(_sub_base_pc) if _sub_base_pc is not None else None
                if "statement" in clause:
                    _collect_case_assigns(clause["statement"], cur_cm, cur_pt, cur_ucm, arm_uncond=arm_uncond,
                                          in_cond=True, arm_pc=_sub_then_pc, arm_state=arm_state)
                if "elseClause" in clause:
                    _collect_case_assigns(clause["elseClause"], cur_cm, cur_pt, cur_ucm, arm_uncond=arm_uncond,
                                          in_cond=True, arm_pc=_sub_else_pc, arm_state=arm_state)
                if arm_pc is not None:
                    _merge_proc_const(arm_pc, [_sub_then_pc, _sub_else_pc])
                return
            if ck == "ExpressionStatement":
                expr = clause.get("expr", {})
                if isinstance(expr, dict) and expr.get("kind") in ("AssignmentExpression", "NonblockingAssignmentExpression"):
                    lhs_f = _fold_const_selects(expr.get("left", {}), cur_cm, cur_pt)
                    rhs_f = _fold_const_selects(expr.get("right", {}), cur_cm, cur_pt)
                    _update_case_pc(expr, cur_cm, arm_pc, in_cond)
                    rhs = inline_calls_in_tree(
                        rhs_f, func_map, caller_cm=cur_cm, caller_pt=cur_pt,
                        fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                        caller_ucm=cur_ucm, fn_unroll_const_map=fn_unroll_const_map,
                    )
                    _is_ff = expr.get("kind") == "NonblockingAssignmentExpression"
                    _lhs_sigs = extract_signals(lhs_f)
                    _lhs_u = _unwrap_prop_seq(lhs_f)
                    while isinstance(_lhs_u, dict) and _lhs_u.get("kind") == "ParenthesizedExpression":
                        _lhs_u = _unwrap_prop_seq(_lhs_u.get("expression") or _lhs_u.get("expr"))
                    _rhs_reg = ({**rhs, "__concat_lhs": True}
                                if (isinstance(_lhs_u, dict) and _lhs_u.get("kind") == "ConcatenationExpression"
                                    and len(_lhs_sigs) > 1 and isinstance(rhs, dict))
                                else rhs)
                    for lhs_name in _lhs_sigs:
                        _record_param_sym_lhs(lhs_name, _rhs_reg, cur_cm, cur_ucm, is_ff=_is_ff, lhs_node=lhs_f)
                        lvalue_branches.setdefault(lhs_name, []).append(_rhs_reg)
                        if not in_cond:
                            if arm_uncond is not None:
                                arm_uncond.add(lhs_name)
                            if arm_state is not None and not _is_ff:
                                if arm_state[0] is not None:
                                    arm_state[0][lhs_name] = _rhs_reg
                                else:
                                    arm_state[1].append((lhs_name, _rhs_reg))
                elif isinstance(expr, dict) and expr.get("kind") in _CONST_FOR_INC_DEC_KINDS and arm_pc is not None:
                    _poison_proc_const(expr.get("operand"), arm_pc, func_map=func_map)
                elif isinstance(expr, dict) and expr.get("kind") in _COMPOUND_ASSIGN_OPS:
                    _poison_proc_const(expr, arm_pc, func_map=func_map)
                return
            if ck in ("AssignmentExpression", "NonblockingAssignmentExpression"):
                lhs_f = _fold_const_selects(clause.get("left", {}), cur_cm, cur_pt)
                rhs_f = _fold_const_selects(clause.get("right", {}), cur_cm, cur_pt)
                _update_case_pc(clause, cur_cm, arm_pc, in_cond)
                rhs = inline_calls_in_tree(
                    rhs_f, func_map, caller_cm=cur_cm, caller_pt=cur_pt,
                    fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                    caller_ucm=cur_ucm, fn_unroll_const_map=fn_unroll_const_map,
                )
                _is_ff = ck == "NonblockingAssignmentExpression"
                _lhs_sigs = extract_signals(lhs_f)
                _lhs_u = _unwrap_prop_seq(lhs_f)
                while isinstance(_lhs_u, dict) and _lhs_u.get("kind") == "ParenthesizedExpression":
                    _lhs_u = _unwrap_prop_seq(_lhs_u.get("expression") or _lhs_u.get("expr"))
                _rhs_reg = ({**rhs, "__concat_lhs": True}
                            if (isinstance(_lhs_u, dict) and _lhs_u.get("kind") == "ConcatenationExpression"
                                and len(_lhs_sigs) > 1 and isinstance(rhs, dict))
                            else rhs)
                for lhs_name in _lhs_sigs:
                    _record_param_sym_lhs(lhs_name, _rhs_reg, cur_cm, cur_ucm, is_ff=_is_ff, lhs_node=lhs_f)
                    lvalue_branches.setdefault(lhs_name, []).append(_rhs_reg)
                    if not in_cond:
                        if arm_uncond is not None:
                            arm_uncond.add(lhs_name)
                        if arm_state is not None and not _is_ff:
                            if arm_state[0] is not None:
                                arm_state[0][lhs_name] = _rhs_reg
                            else:
                                arm_state[1].append((lhs_name, _rhs_reg))
                return
            if ck == "CaseStatement":
                # Nested case -- mark writes optional inside outer case arm.
                _poison_proc_const(clause, arm_pc, func_map=func_map)
                fo4_state._OPTIONAL_WRITE_DEPTH[0] += 1
                try:
                    walk_json_for_assignments(clause, local_map, active_conds, func_map, cur_cm, param_types=cur_pt,
                                              fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                              unroll_const_map=cur_ucm,
                                              fn_unroll_const_map=fn_unroll_const_map)
                finally:
                    fo4_state._OPTIONAL_WRITE_DEPTH[0] -= 1
                return
            for kk, vv in clause.items():
                if kk in ("kind", "operator", "operatorToken", "type", "attributes"): continue
                if isinstance(vv, (dict, list)):
                    _collect_case_assigns(vv, cur_cm, cur_pt, cur_ucm, arm_uncond=arm_uncond,
                                          in_cond=True, arm_pc=arm_pc, arm_state=arm_state)

        for item in items:
            if not isinstance(item, dict): continue
            arm_uncond = set()
            arm_pc = dict(_case_base_pc) if _case_base_pc is not None else None
            arm_state = [None, []]
            clause = item.get("clause") or item.get("statement") or item.get("body")
            if isinstance(clause, dict):
                _collect_case_assigns(clause, const_map, param_types, unroll_const_map,
                                      arm_uncond=arm_uncond, in_cond=False, arm_pc=arm_pc, arm_state=arm_state)
            arm_records.append((item.get("kind") == "DefaultCaseItem", arm_uncond))
            if arm_pc is not None:
                _case_arm_pcs.append(arm_pc)

        has_default = any(is_def for is_def, _ in arm_records)
        if proc_const is not None:
            if not has_default:
                _case_arm_pcs.append(_case_base_pc)
            _merge_proc_const(proc_const, _case_arm_pcs)
        for lv, rhses in lvalue_branches.items():
            selects = []
            if isinstance(case_expr, dict): selects.append(case_expr)
            selects.extend(extra_select_signals)
            case_mux = {"kind": "ArtificialMux", "branches": rhses,
                        "selects": selects, "is_case": True,
                        "case_qualifier": case_qualifier}
            provably_all_arms = has_default and bool(arm_records) and all(lv in au for _, au in arm_records)
            if not provably_all_arms and ('[' in lv or '.' in lv):
                fo4_state._OPTIONAL_WRITE_DEPTH[0] += 1
                try:
                    register_assignment(lv, case_mux, local_map, active_conds)
                finally:
                    fo4_state._OPTIONAL_WRITE_DEPTH[0] -= 1
            else:
                register_assignment(lv, case_mux, local_map, active_conds)
        return

    # Behavioral for-loop (inside always_*) -- unroll if bounds are statically known.
    # Generate-for is a different node (LoopGenerate) and untouched here.
    if kind == "ForLoopStatement":
        _hdr_decls = _for_header_decl_names(json_node)
        for_cm = _strip_shadow(const_map, _hdr_decls) or {}
        for_pt = _strip_shadow(param_types, _hdr_decls)
        for_ucm = _strip_shadow_unroll(unroll_const_map, _hdr_decls)
        _pc_hdr_saved = {} if proc_const is not None else None
        if proc_const is not None:
            for _dn in _hdr_decls:
                _pc_hdr_saved[_dn] = (_dn in proc_const, proc_const.get(_dn))
                proc_const.pop(_dn, None)
        try:
            loop_var, init_val, bound, cmp_op, step, _lf_reason, _ov_iters, _opt_info = _resolve_covering_loop_iters(
                _extract_for_bounds, json_node, for_cm, for_ucm
            )
            _opt_iters = _opt_info[0] if _opt_info is not None else frozenset()
            if (loop_var is not None and init_val is not None and bound is not None
                    and _lf_reason is not None):
                _warn_loopform_unrecognised("behavioral-for", loop_var, json_node, _lf_reason)
            if (loop_var is not None and init_val is not None and bound is not None
                    and cmp_op is not None and step is not None):
                popcount_info = _detect_popcount_for(json_node) if not active_conds else None
                if popcount_info is not None:
                    _pc_acc = popcount_info["acc_name"]
                    if (not _is_bare_any_const_int(local_map.get(_pc_acc), const_map)
                            or any(_mk.startswith(_pc_acc + "[") or _mk.startswith(_pc_acc + ".")
                                   for _mk in local_map)):
                        popcount_info = None
                if popcount_info is not None:
                    _poison_proc_const(json_node, proc_const, func_map=func_map)
                    acc = popcount_info["acc_name"]
                    pred = popcount_info["pred_template"]
                    terms = []
                    _pop_site = None
                    if _ov_iters is not None:
                        _pc_vals, _pc_capped = _ov_iters
                        terms = [_substitute_idents(pred, {loop_var: _int_literal_node(_iv)}) for _iv in _pc_vals]
                        n = len(_pc_vals)
                    else:
                        i = init_val; n = 0
                        while n < fo4_state._UNROLL_CAP and _loop_continues(i, bound, cmp_op):
                            terms.append(_substitute_idents(pred, {loop_var: _int_literal_node(i)}))
                            i += step; n += 1
                        _pc_capped = bool(n >= fo4_state._UNROLL_CAP and _loop_continues(i, bound, cmp_op))
                    if _pc_capped:
                        _pop_site = _report_unroll_cap("popcount", loop_var, init_val,
                                           json_node.get("stopExpr", {}).get("right"),
                                           bound, cmp_op, step, n, [acc])
                        _psig_warn_once(("unroll-cap", "popcount", loop_var),
                                        "popcount unroll hit the %d cap -- terms "
                                        "beyond the cap DROPPED (under-count)"
                                        % fo4_state._UNROLL_CAP)
                    if terms:
                        synth = {
                            "kind": "ArtificialPopcount",
                            "lhs_ref": {"kind": "IdentifierName",
                                        "identifier": {"text": acc}},
                            "operands": terms,
                        }
                        if _pop_site:
                            synth["__capped"] = _pop_site
                        _mark_proc_dirty(acc)
                        local_map[acc] = synth
                        return

                if _ov_iters is not None:
                    _sf_vals, _sf_capped = _ov_iters
                else:
                    _sf_vals = []
                    _sf_i = init_val
                    _sf_n = 0
                    while _sf_n < fo4_state._UNROLL_CAP and _loop_continues(_sf_i, bound, cmp_op):
                        _sf_vals.append(_sf_i)
                        _sf_i += step
                        _sf_n += 1
                    _sf_capped = _loop_continues(_sf_i, bound, cmp_op)
                if _lf_reason is None and len(_sf_vals) >= 2 and not _sf_capped:
                    sticky_info = _detect_sticky_first_hit_for(
                        json_node, local_map, loop_var, active_conds=active_conds, const_map=for_cm,
                    )
                    if sticky_info is not None:
                        _poison_proc_const(json_node, proc_const, func_map=func_map)
                        synth_if = {
                            "kind": "ConditionalStatement",
                            "predicate": {
                                "kind": "ConditionalPredicate",
                                "conditions": [{
                                    "kind": "ConditionalPattern",
                                    "expr": sticky_info["inner_pred"],
                                }],
                            },
                            "statement": sticky_info["body_stmt"],
                        }
                        fo4_state._LOOP_LOCAL_FRAMES.append(set())
                        try:
                            for _sv in reversed(_sf_vals):
                                substituted = _substitute_idents(synth_if, {loop_var: _int_literal_node(_sv)})
                                _is_opt = _sv in _opt_iters
                                fo4_state._FOR_LOOP_DEPTH[0] += 1
                                if _is_opt:
                                    fo4_state._OPTIONAL_WRITE_DEPTH[0] += 1
                                try:
                                    walk_json_for_assignments(substituted, local_map, active_conds, func_map, for_cm, param_types=for_pt,
                                                              fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                                              unroll_const_map=for_ucm,
                                                              fn_unroll_const_map=fn_unroll_const_map)
                                finally:
                                    if _is_opt:
                                        fo4_state._OPTIONAL_WRITE_DEPTH[0] -= 1
                                    fo4_state._FOR_LOOP_DEPTH[0] -= 1
                        finally:
                            fo4_state._LOOP_LOCAL_FRAMES.pop()
                        return

                body = json_node.get("statement", {})
                loop_locals = _loop_body_decl_names(body)
                fo4_state._LOOP_LOCAL_FRAMES.append(loop_locals)
                fo4_state._LOOP_ACC_FLAGS_STACK.append(_analyze_loop_body_accum(body))
                fo4_state._LOOP_JUMP_STACK.append([[], []])
                try:
                    max_iter = fo4_state._UNROLL_CAP
                    if _ov_iters is not None:
                        _run_vals, _run_capped = _ov_iters
                    else:
                        _run_vals = []
                        _tmp_i = init_val
                        _tmp_n = 0
                        while _tmp_n < max_iter and _loop_continues(_tmp_i, bound, cmp_op):
                            _run_vals.append(_tmp_i)
                            _tmp_i += step
                            _tmp_n += 1
                        _run_capped = bool(_tmp_n >= max_iter and _loop_continues(_tmp_i, bound, cmp_op))
                    n = 0
                    _dbg = logging.getLogger(__name__)
                    _loop_nf = {}
                    for i in _run_vals:
                        fo4_state._LOOP_JUMP_STACK[-1][0].clear()
                        substituted = _substitute_idents(
                            body, {loop_var: _int_literal_node(i)},
                            nonfold_ids=_loop_nf, _has_brk_keys=False, cow=True,
                        )
                        if _dbg.isEnabledFor(logging.DEBUG):
                            sample_lhs = []
                            def _collect_lhs(n_):
                                if not isinstance(n_, dict): return
                                if n_.get("kind") in ("AssignmentExpression", "NonblockingAssignmentExpression",
                                                      "ContinuousAssign"):
                                    for nm in extract_signals(n_.get("left", {})):
                                        sample_lhs.append(nm)
                                for v in n_.values():
                                    if isinstance(v, dict): _collect_lhs(v)
                                    elif isinstance(v, list):
                                        for it in v:
                                            if isinstance(it, dict): _collect_lhs(it)
                            _collect_lhs(substituted)
                            _dbg.debug("BEHAVIORAL FOR: %s=%d, lhs after subst: %s",
                                       loop_var, i, sample_lhs[:4])
                        _is_opt = i in _opt_iters
                        _pre_opt_pc = dict(proc_const) if (_is_opt and proc_const is not None) else None
                        fo4_state._FOR_LOOP_DEPTH[0] += 1
                        if _is_opt:
                            fo4_state._OPTIONAL_WRITE_DEPTH[0] += 1
                        try:
                            walk_json_for_assignments(substituted, local_map, active_conds, func_map, for_cm, param_types=for_pt,
                                                      fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                                      unroll_const_map=for_ucm,
                                                      fn_unroll_const_map=fn_unroll_const_map,
                                                      proc_const=proc_const)
                            if (isinstance(substituted, dict)
                                    and substituted.get("kind") in ("ConditionalStatement", "CaseStatement")):
                                _, _bp = _extract_jump_preds(substituted, for_cm, for_pt)
                                if _bp:
                                    fo4_state._LOOP_JUMP_STACK[-1][1].extend(_bp)
                        finally:
                            if _is_opt:
                                fo4_state._OPTIONAL_WRITE_DEPTH[0] -= 1
                            fo4_state._FOR_LOOP_DEPTH[0] -= 1
                            if _pre_opt_pc is not None:
                                _merge_proc_const(proc_const, [_pre_opt_pc, proc_const])
                        n += 1
                    if proc_const is not None and loop_var not in _hdr_decls:
                        proc_const[loop_var] = None
                    if _run_capped:
                        _lhs_names = _loop_body_lhs_names(body)
                        _site = _report_unroll_cap("behavioral-for", loop_var, init_val,
                                                   json_node.get("stopExpr", {}).get("right"),
                                                   bound, cmp_op, step, n, _lhs_names)
                        _base_names = {_nm.split('[', 1)[0] for _nm in _lhs_names}
                        for _mk, _mv in local_map.items():
                            if isinstance(_mv, dict) and _mk.split('[', 1)[0] in _base_names:
                                _mark_proc_dirty(_mk)
                                local_map[_mk] = {**_mv, "__capped": _site}
                        _psig_warn_once(("unroll-cap", "behavioral-for", loop_var),
                                        "behavioral for-loop unroll hit the %d cap "
                                        "-- iterations beyond the cap DROPPED (under-count)"
                                        % fo4_state._UNROLL_CAP)
                finally:
                    fo4_state._LOOP_JUMP_STACK.pop()
                    fo4_state._LOOP_ACC_FLAGS_STACK.pop()
                    fo4_state._LOOP_LOCAL_FRAMES.pop()
                return
            _for_body = json_node.get("statement", {})
            _for_wl_cm = (
                {**for_ucm, **(for_cm or {})}
                if isinstance(for_ucm, dict) and for_ucm
                else for_cm
            )
            _for_stop = json_node.get("stopExpr")
            _for_steps = json_node.get("steps") or ()
            _for_stop_c = _eval_const_int(_for_stop, _for_wl_cm) if isinstance(_for_stop, dict) else None
            _for_is_inf = (
                not _for_steps
                and (
                    _for_stop is None
                    or _for_stop == {}
                    or (isinstance(_for_stop, dict) and _for_stop.get("kind") == "EmptyExpression")
                    or (_for_stop_c is not None and _for_stop_c != 0)
                )
            )
            _for_init_overrides = {}
            _for_init_names = set()
            for _fini in (json_node.get("initializers") or ()):
                if not isinstance(_fini, dict):
                    continue
                _fik = _fini.get("kind", "")
                if _fik == "ForVariableDeclaration":
                    _fd = _fini.get("declarator") or _fini.get("declarators")
                    _fds = _fd if isinstance(_fd, list) else ([_fd] if isinstance(_fd, dict) else [])
                    for _d in _fds:
                        if isinstance(_d, dict) and _d.get("kind") != "Comma":
                            _fnm = get_text_safe(_d.get("name"))
                            if _fnm:
                                _for_init_names.add(_fnm)
                                _iv = _d.get("initializer")
                                if isinstance(_iv, dict) and _iv.get("kind") == "EqualsValueClause":
                                    _iv = _iv.get("expr", {})
                                _ivc = _eval_const_int(_iv, _for_wl_cm) if isinstance(_iv, dict) else None
                                if _ivc is not None:
                                    _for_init_overrides[_fnm] = _ivc
                elif _fik == "AssignmentExpression":
                    _fnm = extract_single_name(_fini.get("left", {}))
                    if _fnm:
                        _for_init_names.add(_fnm)
                        _ivc = _eval_const_int(_fini.get("right"), _for_wl_cm)
                        if _ivc is not None:
                            _for_init_overrides[_fnm] = _ivc
            if _for_is_inf and isinstance(_for_body, dict):
                def _for_init_lookup(lv):
                    if lv in _for_init_overrides:
                        return _for_init_overrides[lv]
                    if lv in _for_init_names:
                        return None
                    if proc_const is not None and lv in proc_const:
                        _pv = proc_const[lv]
                        return _pv if isinstance(_pv, int) and not isinstance(_pv, bool) else None
                    _lv_v = local_map.get(lv)
                    if not isinstance(_lv_v, dict) or _lv_v.get("__uninit_decl"):
                        return None
                    if _lv_v.get("kind") in ("ArtificialMux", "ArtificialCoverMax", "LoopBreak"):
                        return None
                    return _eval_const_int(_lv_v, _for_wl_cm)
                _bidx, _exit_cond, _stripped_body = _extract_while1_leading_break(_for_body)
                if _exit_cond is not None:
                    _inv_cond = _invert_while_exit_cond(_exit_cond)
                    if _inv_cond is not None:
                        _syn_while = {"kind": "LoopStatement", "expr": _inv_cond, "statement": _stripped_body}
                        _wlv, _winit, _wbnd, _wcmp, _wstep, _wsi, _wrsn = _extract_while_bounds(
                            _syn_while, _for_init_lookup, _for_wl_cm, is_do_while=False,
                        )
                        if _wlv is not None and _winit is not None and _wbnd is not None and _wstep is not None and _wrsn is None:
                            _wvals, _wcapped, _wfinal = _compute_while_run_vals(
                                _winit, _wbnd, _wcmp, _wstep, fo4_state._UNROLL_CAP, is_do_while=False,
                            )
                            _b_decls = _loop_body_decl_names(_stripped_body)
                            if _stmt_can_use_while_ssa(_stripped_body):
                                _iter_stmts = [
                                    _build_while_iter_stmt(_stripped_body, _wlv, _wi, _wstep, _wsi)
                                    for _wi in _wvals
                                ]
                                _ssa_ok = _unroll_while_via_ssa(
                                    _iter_stmts, local_map, active_conds, func_map,
                                    for_cm, for_pt, for_ucm,
                                    fn_const_map, fn_param_types, fn_unroll_const_map,
                                    _b_decls, loop_var=_wlv,
                                )
                                if _ssa_ok:
                                    _poison_proc_const(_stripped_body, proc_const, func_map=func_map)
                                    if _wlv not in _hdr_decls:
                                        if not _wcapped and "break" not in _stmt_jump_kinds(_stripped_body):
                                            if proc_const is not None:
                                                proc_const[_wlv] = _wfinal
                                            if not active_conds and fo4_state._COND_ELSE_DEPTH[0] == 0:
                                                local_map[_wlv] = _int_literal_node(_wfinal)
                                            else:
                                                register_assignment(_wlv, _int_literal_node(_wfinal), local_map, active_conds)
                                        elif proc_const is not None:
                                            proc_const[_wlv] = None
                                    if _wcapped:
                                        _lhs_names = _loop_body_lhs_names(_stripped_body)
                                        _site = _report_unroll_cap("behavioral-for", _wlv, _winit,
                                                                   _inv_cond, _wbnd, _wcmp, _wstep, len(_wvals), _lhs_names)
                                        _base_names = {_nm.split("[", 1)[0] for _nm in _lhs_names}
                                        for _mk, _mv in local_map.items():
                                            if isinstance(_mv, dict) and _mk.split("[", 1)[0] in _base_names:
                                                _mark_proc_dirty(_mk)
                                                local_map[_mk] = {**_mv, "__capped": _site}
                                    return
                            _saw_brk = False
                            fo4_state._LOOP_LOCAL_FRAMES.append(_b_decls)
                            fo4_state._LOOP_ACC_FLAGS_STACK.append(_analyze_loop_body_accum(_stripped_body))
                            fo4_state._LOOP_JUMP_STACK.append([[], []])
                            try:
                                for _wi in _wvals:
                                    fo4_state._LOOP_JUMP_STACK[-1][0].clear()
                                    _wb_sub = _build_while_iter_stmt(_stripped_body, _wlv, _wi, _wstep, _wsi)
                                    fo4_state._FOR_LOOP_DEPTH[0] += 1
                                    try:
                                        walk_json_for_assignments(
                                            _wb_sub, local_map, active_conds, func_map, for_cm,
                                            param_types=for_pt, fn_const_map=fn_const_map,
                                            fn_param_types=fn_param_types, unroll_const_map=for_ucm,
                                            fn_unroll_const_map=fn_unroll_const_map,
                                            proc_const=proc_const,
                                        )
                                    finally:
                                        fo4_state._FOR_LOOP_DEPTH[0] -= 1
                                    if fo4_state._LOOP_JUMP_STACK[-1][1]:
                                        _saw_brk = True
                                _poison_proc_const(_stripped_body, proc_const, func_map=func_map)
                                if _wlv not in _hdr_decls:
                                    if not _saw_brk and not _wcapped:
                                        if proc_const is not None:
                                            proc_const[_wlv] = _wfinal
                                        if not active_conds and fo4_state._COND_ELSE_DEPTH[0] == 0:
                                            local_map[_wlv] = _int_literal_node(_wfinal)
                                        else:
                                            register_assignment(_wlv, _int_literal_node(_wfinal), local_map, active_conds)
                                    elif proc_const is not None:
                                        proc_const[_wlv] = None
                                if _wcapped:
                                    _lhs_names = _loop_body_lhs_names(_stripped_body)
                                    _site = _report_unroll_cap("behavioral-for", _wlv, _winit,
                                                               _inv_cond, _wbnd, _wcmp, _wstep, len(_wvals), _lhs_names)
                                    _base_names = {_nm.split("[", 1)[0] for _nm in _lhs_names}
                                    for _mk, _mv in local_map.items():
                                        if isinstance(_mv, dict) and _mk.split("[", 1)[0] in _base_names:
                                            _mark_proc_dirty(_mk)
                                            local_map[_mk] = {**_mv, "__capped": _site}
                            finally:
                                fo4_state._LOOP_JUMP_STACK.pop()
                                fo4_state._LOOP_ACC_FLAGS_STACK.pop()
                                fo4_state._LOOP_LOCAL_FRAMES.pop()
                            return
            _can_for_fb = (
                fo4_state._WHILE_FB_DEPTH[0] < 2
                and not _body_has_fb_hard_blocker(_for_body)
            )
            if _can_for_fb:
                _for_step_stmts = [
                    {"kind": "ExpressionStatement", "expr": _st}
                    for _st in _for_steps if isinstance(_st, dict)
                ]
                _run_unresolved_loop_fallback(
                    json_node, _for_body, _for_stop, loop_var, _for_wl_cm,
                    local_map, active_conds, func_map, for_cm, for_pt,
                    fn_const_map, fn_param_types, fn_unroll_const_map,
                    for_ucm, proc_const, is_repeat=False,
                    step_stmts=_for_step_stmts,
                    init_const_names=set(_for_init_overrides.keys()),
                    hdr_decls=_hdr_decls,
                )
                _poison_proc_const(json_node, proc_const, func_map=func_map)
                return
            _poison_proc_const(json_node, proc_const, func_map=func_map)
            fo4_state._LOOP_LOCAL_FRAMES.append(_loop_body_decl_names(_for_body))
            try:
                for k, v in json_node.items():
                    if k not in ("kind", "operator", "operatorToken", "attributes", "type"):
                        walk_json_for_assignments(v, local_map, active_conds, func_map, for_cm, param_types=for_pt,
                                                  fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                                  unroll_const_map=for_ucm, proc_const=proc_const)
            finally:
                fo4_state._LOOP_LOCAL_FRAMES.pop()
            return
        finally:
            if proc_const is not None and _pc_hdr_saved:
                for _pnm, (_had_p, _old_p) in _pc_hdr_saved.items():
                    if _had_p:
                        proc_const[_pnm] = _old_p
                    else:
                        proc_const.pop(_pnm, None)

    if kind in ("LoopStatement", "DoWhileStatement"):
        _is_dw = (kind == "DoWhileStatement")
        _rw_tok = json_node.get("repeatOrWhile")
        _rw_txt = (_rw_tok.get("text", "") if isinstance(_rw_tok, dict) else "").lower()
        _is_repeat = (not _is_dw and _rw_txt == "repeat")
        _lbody = json_node.get("statement", {})
        _wl_cm = (
            {**unroll_const_map, **(const_map or {})}
            if isinstance(unroll_const_map, dict) and unroll_const_map
            else const_map
        )
        _wlv = None
        if _is_repeat:
            _cnt_v = _eval_const_int(json_node.get("expr"), _wl_cm)
            if _cnt_v is not None and _cnt_v >= 0:
                _limit = min(_cnt_v, fo4_state._UNROLL_CAP)
                _run_capped = _cnt_v > fo4_state._UNROLL_CAP
                _b_decls = _loop_body_decl_names(_lbody)
                if _stmt_can_use_while_ssa(_lbody):
                    _ssa_ok = _unroll_while_via_ssa(
                        [_lbody] * _limit, local_map, active_conds, func_map,
                        const_map, param_types, unroll_const_map,
                        fn_const_map, fn_param_types, fn_unroll_const_map,
                        _b_decls,
                    )
                    if _ssa_ok:
                        _poison_proc_const(_lbody, proc_const, func_map=func_map)
                        if _run_capped:
                            _lhs_names = _loop_body_lhs_names(_lbody)
                            _site = _report_unroll_cap("behavioral-repeat", "repeat", 0,
                                                       json_node.get("expr"), _cnt_v, "<", 1, _limit, _lhs_names)
                            _base_names = {_nm.split("[", 1)[0] for _nm in _lhs_names}
                            for _mk, _mv in local_map.items():
                                if isinstance(_mv, dict) and _mk.split("[", 1)[0] in _base_names:
                                    _mark_proc_dirty(_mk)
                                    local_map[_mk] = {**_mv, "__capped": _site}
                        return
                fo4_state._LOOP_LOCAL_FRAMES.append(_b_decls)
                fo4_state._LOOP_ACC_FLAGS_STACK.append(_analyze_loop_body_accum(_lbody))
                fo4_state._LOOP_JUMP_STACK.append([[], []])
                try:
                    for _ in range(_limit):
                        fo4_state._LOOP_JUMP_STACK[-1][0].clear()
                        fo4_state._FOR_LOOP_DEPTH[0] += 1
                        try:
                            walk_json_for_assignments(
                                _lbody, local_map, active_conds, func_map, const_map,
                                param_types=param_types, fn_const_map=fn_const_map,
                                fn_param_types=fn_param_types, unroll_const_map=unroll_const_map,
                                fn_unroll_const_map=fn_unroll_const_map,
                                proc_const=proc_const,
                            )
                        finally:
                            fo4_state._FOR_LOOP_DEPTH[0] -= 1
                    _poison_proc_const(_lbody, proc_const, func_map=func_map)
                    if _run_capped:
                        _lhs_names = _loop_body_lhs_names(_lbody)
                        _site = _report_unroll_cap("behavioral-repeat", "repeat", 0,
                                                   json_node.get("expr"), _cnt_v, "<", 1, _limit, _lhs_names)
                        _base_names = {_nm.split("[", 1)[0] for _nm in _lhs_names}
                        for _mk, _mv in local_map.items():
                            if isinstance(_mv, dict) and _mk.split("[", 1)[0] in _base_names:
                                _mark_proc_dirty(_mk)
                                local_map[_mk] = {**_mv, "__capped": _site}
                finally:
                    fo4_state._LOOP_JUMP_STACK.pop()
                    fo4_state._LOOP_ACC_FLAGS_STACK.pop()
                    fo4_state._LOOP_LOCAL_FRAMES.pop()
                return
            _can_fb = (
                fo4_state._WHILE_FB_DEPTH[0] < 2
                and not _body_has_fb_hard_blocker(_lbody)
            )
            _fb_iters = _unresolved_loop_fb_iters(json_node.get("expr"), _lbody, _wl_cm, is_repeat=True) if _can_fb else 1
            _psig_warn_once(
                ("unroll-cap", "behavioral-repeat", "repeat"),
                "behavioral repeat-loop count unresolved -- %s"
                % (("using conservative %d-iteration walk" % _fb_iters) if _can_fb else "walking body once"),
            )
        else:
            def _wl_init(lv):
                if proc_const is not None and lv in proc_const:
                    _pv = proc_const[lv]
                    return _pv if isinstance(_pv, int) and not isinstance(_pv, bool) else None
                _lv_v = local_map.get(lv)
                if not isinstance(_lv_v, dict) or _lv_v.get("__uninit_decl"):
                    return None
                if _lv_v.get("kind") in ("ArtificialMux", "ArtificialCoverMax", "LoopBreak"):
                    return None
                return _eval_const_int(_lv_v, _wl_cm)
            _eff_while_node = json_node
            _eff_lbody = _lbody
            if not _is_dw:
                _c_cond = _eval_const_int(json_node.get("expr"), _wl_cm)
                if _c_cond is not None and _c_cond != 0:
                    _bidx, _exit_cond, _stripped_body = _extract_while1_leading_break(_lbody)
                    if _exit_cond is not None:
                        _inv_cond = _invert_while_exit_cond(_exit_cond)
                        if _inv_cond is not None:
                            _eff_while_node = {**json_node, "expr": _inv_cond, "statement": _stripped_body}
                            _eff_lbody = _stripped_body
            _wlv, _winit, _wbnd, _wcmp, _wstep, _wsi, _wrsn = _extract_while_bounds(
                _eff_while_node, _wl_init, _wl_cm, is_do_while=_is_dw,
            )
            if _wlv is not None and _winit is not None and _wbnd is not None and _wstep is not None and _wrsn is None:
                _wvals, _wcapped, _wfinal = _compute_while_run_vals(
                    _winit, _wbnd, _wcmp, _wstep, fo4_state._UNROLL_CAP, is_do_while=_is_dw,
                )
                _b_decls = _loop_body_decl_names(_eff_lbody)
                if _stmt_can_use_while_ssa(_eff_lbody):
                    _iter_stmts = [
                        _build_while_iter_stmt(_eff_lbody, _wlv, _wi, _wstep, _wsi)
                        for _wi in _wvals
                    ]
                    _ssa_ok = _unroll_while_via_ssa(
                        _iter_stmts, local_map, active_conds, func_map,
                        const_map, param_types, unroll_const_map,
                        fn_const_map, fn_param_types, fn_unroll_const_map,
                        _b_decls, loop_var=_wlv,
                    )
                    if _ssa_ok:
                        _poison_proc_const(_eff_lbody, proc_const, func_map=func_map)
                        if not _wcapped and "break" not in _stmt_jump_kinds(_eff_lbody):
                            if proc_const is not None:
                                proc_const[_wlv] = _wfinal
                            if not active_conds and fo4_state._COND_ELSE_DEPTH[0] == 0:
                                local_map[_wlv] = _int_literal_node(_wfinal)
                            else:
                                register_assignment(_wlv, _int_literal_node(_wfinal), local_map, active_conds)
                        else:
                            if proc_const is not None:
                                proc_const[_wlv] = None
                            if _wcapped:
                                _lhs_names = _loop_body_lhs_names(_eff_lbody)
                                _site = _report_unroll_cap("behavioral-while", _wlv, _winit,
                                                           _eff_while_node.get("expr"), _wbnd, _wcmp, _wstep, len(_wvals), _lhs_names)
                                _base_names = {_nm.split("[", 1)[0] for _nm in _lhs_names}
                                for _mk, _mv in local_map.items():
                                    if isinstance(_mv, dict) and _mk.split("[", 1)[0] in _base_names:
                                        _mark_proc_dirty(_mk)
                                        local_map[_mk] = {**_mv, "__capped": _site}
                        return
                _saw_brk = False
                fo4_state._LOOP_LOCAL_FRAMES.append(_b_decls)
                fo4_state._LOOP_ACC_FLAGS_STACK.append(_analyze_loop_body_accum(_eff_lbody))
                fo4_state._LOOP_JUMP_STACK.append([[], []])
                try:
                    for _wi in _wvals:
                        fo4_state._LOOP_JUMP_STACK[-1][0].clear()
                        _wb_sub = _build_while_iter_stmt(_eff_lbody, _wlv, _wi, _wstep, _wsi)
                        fo4_state._FOR_LOOP_DEPTH[0] += 1
                        try:
                            walk_json_for_assignments(
                                _wb_sub, local_map, active_conds, func_map, const_map,
                                param_types=param_types, fn_const_map=fn_const_map,
                                fn_param_types=fn_param_types, unroll_const_map=unroll_const_map,
                                fn_unroll_const_map=fn_unroll_const_map,
                                proc_const=proc_const,
                            )
                        finally:
                            fo4_state._FOR_LOOP_DEPTH[0] -= 1
                        if fo4_state._LOOP_JUMP_STACK[-1][1]:
                            _saw_brk = True
                    _poison_proc_const(_eff_lbody, proc_const, func_map=func_map)
                    if not _saw_brk and not _wcapped:
                        if proc_const is not None:
                            proc_const[_wlv] = _wfinal
                        if not active_conds and fo4_state._COND_ELSE_DEPTH[0] == 0:
                            local_map[_wlv] = _int_literal_node(_wfinal)
                        else:
                            register_assignment(_wlv, _int_literal_node(_wfinal), local_map, active_conds)
                    elif proc_const is not None:
                        proc_const[_wlv] = None
                    if _wcapped:
                        _lhs_names = _loop_body_lhs_names(_eff_lbody)
                        _site = _report_unroll_cap("behavioral-while", _wlv, _winit,
                                                   _eff_while_node.get("expr"), _wbnd, _wcmp, _wstep, len(_wvals), _lhs_names)
                        _base_names = {_nm.split("[", 1)[0] for _nm in _lhs_names}
                        for _mk, _mv in local_map.items():
                            if isinstance(_mv, dict) and _mk.split("[", 1)[0] in _base_names:
                                _mark_proc_dirty(_mk)
                                local_map[_mk] = {**_mv, "__capped": _site}
                finally:
                    fo4_state._LOOP_JUMP_STACK.pop()
                    fo4_state._LOOP_ACC_FLAGS_STACK.pop()
                    fo4_state._LOOP_LOCAL_FRAMES.pop()
                return
            if _wrsn == "unrecognised-step":
                _ms = _extract_while_bounded_multistep(_eff_while_node, _wl_init, _wl_cm, is_do_while=_is_dw)
                if _ms is not None and _stmt_can_use_while_ssa(_eff_lbody):
                    _ms_lv, _, _, _, _ms_trips = _ms
                    _ms_body = _strip_var_writes(_eff_lbody, _ms_lv)
                    _ms_ok = _unroll_while_via_ssa(
                        [_ms_body] * _ms_trips, local_map, active_conds, func_map,
                        const_map, param_types, unroll_const_map,
                        fn_const_map, fn_param_types, fn_unroll_const_map,
                        _loop_body_decl_names(_eff_lbody), loop_var=None,
                        extra_skip_names={_ms_lv},
                    )
                    if _ms_ok:
                        _poison_proc_const(_eff_lbody, proc_const, func_map=func_map)
                        if proc_const is not None:
                            proc_const[_ms_lv] = None
                        return
            _can_fb = (
                fo4_state._WHILE_FB_DEPTH[0] < 2
                and not _body_has_fb_hard_blocker(_lbody)
            )
            _fb_iters = _unresolved_loop_fb_iters(json_node.get("expr"), _lbody, _wl_cm, is_repeat=False) if _can_fb else 1
            _psig_warn_once(
                ("unroll-cap", "behavioral-while", _wlv or "?"),
                "behavioral %s-loop bounds unresolved -- %s"
                % (
                    "do-while" if _is_dw else "while",
                    ("using conservative %d-iteration walk" % _fb_iters) if _can_fb else "walking body once",
                ),
            )
        if _can_fb:
            _run_unresolved_loop_fallback(
                json_node, _lbody, json_node.get("expr"), _wlv, _wl_cm,
                local_map, active_conds, func_map, const_map, param_types,
                fn_const_map, fn_param_types, fn_unroll_const_map,
                unroll_const_map, proc_const, is_repeat=_is_repeat,
            )
        else:
            fo4_state._LOOP_LOCAL_FRAMES.append(_loop_body_decl_names(_lbody))
            try:
                for k, v in json_node.items():
                    if k not in ("kind", "operator", "operatorToken", "attributes", "type"):
                        walk_json_for_assignments(v, local_map, active_conds, func_map, const_map,
                                                  param_types=param_types, fn_const_map=fn_const_map,
                                                  fn_param_types=fn_param_types,
                                                  fn_unroll_const_map=fn_unroll_const_map,
                                                  unroll_const_map=unroll_const_map,
                                                  proc_const=proc_const)
            finally:
                fo4_state._LOOP_LOCAL_FRAMES.pop()
        _poison_proc_const(json_node, proc_const, func_map=func_map)
        return

    # Generate-for (LoopGenerate): unroll the SAME way as a behavioral
    # for-loop, substituting the genvar with each literal iteration value, so
    # the block's indexed assignments register/read under literal keys
    # (sig[0], sig[1], ...) that match behavioral-unroll writes -- instead of a
    # symbolic genvar index that resolves to the always_comb init '0 (Bug-3).
    # Reuses _substitute_idents (the behavioral branch is untouched).
    # L1: bare param-conditional IfGenerate. ONLY active during a per-psig
    # walk (fo4_state._PSIG_CTX set); the plain per-def walk falls through to the
    # generic descent below -- byte-identical to the pre-L1 behavior.
    def _walk_gen_arm(arm, force_scope=False):
        if not isinstance(arm, dict):
            return
        if arm.get("kind") == "ElseClause":
            _walk_gen_arm(arm.get("clause"), force_scope=force_scope)
            return
        if force_scope or arm.get("kind") not in ("GenerateBlock", "IfGenerate"):
            fo4_state._GEN_ANON_SEQ[0] += 1
            _pfx = "K" if force_scope else "C"
            fo4_state._GEN_SCOPE_STACK.append((f"{_pfx}{fo4_state._GEN_ANON_SEQ[0]}", 0))
            try:
                walk_json_for_assignments(arm, local_map, active_conds, func_map, const_map, param_types=param_types,
                                          fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                          unroll_const_map=unroll_const_map)
            finally:
                fo4_state._GEN_SCOPE_STACK.pop()
            return
        walk_json_for_assignments(arm, local_map, active_conds, func_map, const_map, param_types=param_types,
                                  fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                  unroll_const_map=unroll_const_map)

    if kind == "IfGenerate":
        if fo4_state._PSIG_CTX[0] is not None:
            if _walk_ifgen_psig(json_node, local_map, active_conds, func_map, const_map, param_types=param_types,
                                fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                unroll_const_map=unroll_const_map):
                return
        if fo4_state._PSIG_IN_LOOP[0] > 0:
            _ig_cv = eval_const_sv_cond(json_node.get("condition"), const_map, param_types)
            if _ig_cv is not None:
                if _ig_cv != 0:
                    _walk_gen_arm(json_node.get("block"))
                elif "elseClause" in json_node:
                    _walk_gen_arm(json_node.get("elseClause"))
                return
        _walk_gen_arm(json_node.get("block"), force_scope=True)
        if "elseClause" in json_node:
            _walk_gen_arm(json_node.get("elseClause"), force_scope=True)
        return

    if kind == "CaseGenerate":
        _cg_items = json_node.get("items", []) or []
        if fo4_state._PSIG_IN_LOOP[0] > 0:
            _cg_sel_node = json_node.get("condition")
            _cg_sel = eval_const_sv_cond(_cg_sel_node, const_map, param_types)
            if _cg_sel is not None:
                _cg_all_const = True
                _cg_matched = None
                _cg_default = None
                _cg_has_neg = (_cg_sel < 0)
                _cg_item_exprs = []
                for _cit in _cg_items:
                    if not isinstance(_cit, dict):
                        continue
                    _ck = _cit.get("kind", "")
                    _arm = _cit.get("clause") or _cit.get("block") or _cit.get("statement")
                    if _ck == "DefaultCaseItem":
                        _cg_default = _arm
                        continue
                    _exprs = [
                        _e for _e in (_cit.get("expressions") or [])
                        if isinstance(_e, dict) and _e.get("kind") not in ("Comma", "Token")
                    ]
                    if not _exprs:
                        _cg_all_const = False
                        break
                    for _e in _exprs:
                        _ev = eval_const_sv_cond(_e, const_map, param_types)
                        if _ev is None:
                            _cg_all_const = False
                            break
                        if _ev < 0:
                            _cg_has_neg = True
                        _cg_item_exprs.append((_e, _ev, _arm))
                    if not _cg_all_const:
                        break
                if _cg_all_const and _cg_has_neg:
                    _cg_all_const = False
                if _cg_all_const:
                    for _e, _ev, _arm in _cg_item_exprs:
                        _eq_node = {
                            "kind": "BinaryExpression",
                            "left": _cg_sel_node,
                            "operatorToken": {"text": "=="},
                            "right": _e,
                        }
                        _eq_v = eval_const_sv_cond(_eq_node, const_map, param_types)
                        if _eq_v is None:
                            _cg_all_const = False
                            break
                        if _cg_matched is None and _eq_v != 0:
                            _cg_matched = _arm
                if _cg_all_const:
                    _cg_target = _cg_matched if _cg_matched is not None else _cg_default
                    if _cg_target is not None:
                        _walk_gen_arm(_cg_target, force_scope=True)
                    return
        for _cit in _cg_items:
            if isinstance(_cit, dict):
                _walk_gen_arm(
                    _cit.get("clause") or _cit.get("block") or _cit.get("statement"),
                    force_scope=True,
                )
        return

    # W31(b): a non-loop generate scope (an if-generate arm, a plain named
    # block) evaluates its own localparams and substitutes them into its
    # members (a loop body's are evaluated per iteration below; a body
    # walked symbolically is left as today). Always push its scope tag so
    # nested LoopGenerate locals in sibling arms cannot collide.
    if kind == "GenerateBlock":
        _gb_lbl = _genblock_label(json_node)
        if _gb_lbl:
            _gb_tag = f"B{len(_gb_lbl)}_{_gb_lbl}"
        else:
            fo4_state._GEN_ANON_SEQ[0] += 1
            _gb_tag = f"C{fo4_state._GEN_ANON_SEQ[0]}"
        fo4_state._GEN_SCOPE_STACK.append((_gb_tag, 0))
        try:
            _gb_mems = json_node.get("members")
            _gb_lps = _w31_scope_lps(_gb_mems) if isinstance(_gb_mems, list) else ()
            _gb_tds = _collect_block_typedefs(_gb_mems) if isinstance(_gb_mems, list) else []
            _gb_direct = _gen_direct_decl_names(_gb_mems) if isinstance(_gb_mems, list) else set()
            _gb_imp_v, _ = _resolve_block_pkg_import_params(_gb_mems) if isinstance(_gb_mems, list) else ({}, set())
            _gb_local_sigs = []
            _gb_scope_tag = ""
            _gb_subst = {}
            _gb_local_names = frozenset()
            if fo4_state._PSIG_IN_LOOP[0] > 0 and isinstance(_gb_mems, list):
                _gb_has_local_decl = any(
                    isinstance(m, dict) and m.get("kind") in ("DataDeclaration", "NetDeclaration")
                    for m in _gb_mems
                )
                if _gb_has_local_decl:
                    _gb_cand_sigs, _gb_can_mangle = _collect_gen_local_signals(_gb_mems, json_node)
                    if _gb_cand_sigs and _gb_can_mangle:
                        _gb_local_sigs = _gb_cand_sigs
                        _gb_segs = fo4_state._GEN_SCOPE_STACK
                        _gb_scope_tag = f"S{len(_gb_segs)}_" + "_".join(
                            f"{lbl}_{'m' + str(-idx) if idx < 0 else idx}"
                            for lbl, idx in _gb_segs
                        )
                        _gb_subst = {
                            sig: {"kind": "IdentifierName", "identifier": {"text": f"{_gb_scope_tag}_{sig}"}}
                            for sig in _gb_local_sigs
                        }
                        _gb_local_names = frozenset(_gb_local_sigs)
            if _W31_B_ON and id(json_node) not in _W31_SYM_BODIES:
                _w31m = _gb_mems
                _w31l = _gb_lps
                _w31_eval_cm = _strip_shadow(_w31_scope_cm(_w31l, const_map), _gb_direct)
                if _gb_imp_v:
                    _w31_eval_cm = dict(_w31_eval_cm or {})
                    _w31_eval_cm.update(_gb_imp_v)
                if _w31l and _w31_needs_lps(_w31m, _w31l, _w31_eval_cm):
                    _w31t = {}
                    _w31_eval_pt = _strip_shadow(param_types, _gb_direct)
                    _w31v, _w31u = _eval_block_lps_with_bits(
                        _w31_scope_lps_typed(_w31m), _gb_tds, _w31_eval_cm,
                        out_types=_w31t, param_types=_w31_eval_pt,
                    )
                    if _w31v:
                        _gb_base_sh = _gb_direct | {nm for nm, _ in _gb_lps if nm not in _w31v}
                        _w31cm_in = _strip_shadow(const_map, _gb_base_sh) or {}
                        if _gb_imp_v:
                            _w31cm_in = dict(_w31cm_in)
                            _w31cm_in.update(_gb_imp_v)
                        _w31ucm_in = _eval_block_lps_unroll(
                            unroll_const_map, _w31m, _w31l, _gb_direct, extra_cm=_gb_imp_v
                        )
                        _w31pt = dict(_strip_shadow(param_types, _gb_base_sh) or {})
                        _w31pt.update(_w31t)
                        _w31b4 = dict(local_map)
                        _gb_psym = fo4_state._PARAM_SYM_OUT[0]
                        if _gb_psym is not None and unroll_const_map is not None:
                            _saved_clpe = _gb_psym[2]
                            _gb_psym[2] = _compute_block_const_lp_env(
                                _saved_clpe, _w31m, _w31l, _gb_direct, const_map,
                                resolved_in_cm=_w31v.keys(), extra_cm=_gb_imp_v,
                            )
                        if _gb_local_sigs:
                            _register_gen_mangled_r3(
                                _gb_local_sigs, _gb_scope_tag, _w31m,
                                {**_w31cm_in, **_w31v}, fo4_state._CUR_MODULE[0], _gb_tds,
                            )
                        if _gb_tds:
                            _gb_td_bits = _block_typedef_bits_map(_gb_tds, {**_w31cm_in, **_w31v})
                            if _gb_td_bits:
                                _w31cm_in = {**_w31cm_in, **_gb_td_bits}
                                if _w31ucm_in is not None:
                                    _w31ucm_in = _merge_unroll_dict(_w31ucm_in, _gb_td_bits)
                            fo4_state._ENCL_TYPEDEF_STACK.append((_gb_tds, {**_w31cm_in, **_w31v}))
                        try:
                            _w31um = _w31_lp_walk(_w31m, _w31v, _gb_subst, local_map, active_conds,
                                                  func_map, _w31cm_in, skip_decls=bool(_gb_local_sigs),
                                                  local_names=_gb_local_names, param_types=_w31pt, lps_types=_w31t,
                                                  fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                                  unroll_const_map=_w31ucm_in)
                        finally:
                            if _gb_tds:
                                fo4_state._ENCL_TYPEDEF_STACK.pop()
                            if _gb_psym is not None and unroll_const_map is not None:
                                _gb_psym[2] = _saved_clpe
                        _w31_stamp(_w31b4, local_map, "%s:%s" % (
                            _cur_module_name(), _gb_lbl or "-"),
                            _w31um)
                        return
            _gb_lp_vals = {}
            _gb_lp_types = {}
            if _gb_lps and id(json_node) not in _W31_SYM_BODIES:
                _gb_eval_cm = dict(_strip_shadow(_w31_scope_cm(_gb_lps, const_map), _gb_direct) or {})
                if _gb_imp_v:
                    _gb_eval_cm.update(_gb_imp_v)
                _gb_eval_pt = _strip_shadow(param_types, _gb_direct)
                _gb_lp_vals, _ = _eval_block_lps_with_bits(
                    _w31_scope_lps_typed(_gb_mems), _gb_tds, _gb_eval_cm,
                    out_types=_gb_lp_types, param_types=_gb_eval_pt,
                )
            _gb_sh = _gb_direct | {nm for nm, _ in _gb_lps}
            _gb_cm = _strip_shadow(const_map, _gb_sh) or {}
            if _gb_imp_v:
                _gb_cm = dict(_gb_cm)
                _gb_cm.update(_gb_imp_v)
            if _gb_lp_vals:
                _gb_cm = dict(_gb_cm)
                _gb_cm.update(_gb_lp_vals)
            _gb_ucm = (
                _eval_block_lps_unroll(unroll_const_map, _gb_mems, _gb_lps, _gb_direct, extra_cm=_gb_imp_v)
                if _gb_lps else _strip_shadow_unroll(unroll_const_map, _gb_sh)
            )
            if not _gb_lps and _gb_imp_v and _gb_ucm is not None:
                _gb_ucm = _merge_unroll_dict(_gb_ucm, _gb_imp_v)
            _gb_pt = _strip_shadow(param_types, _gb_sh)
            if _gb_lp_types:
                _gb_pt = dict(_gb_pt or {})
                _gb_pt.update(_gb_lp_types)
            _gb_psym = fo4_state._PARAM_SYM_OUT[0]
            if _gb_psym is not None and unroll_const_map is not None:
                _saved_clpe = _gb_psym[2]
                _gb_psym[2] = _compute_block_const_lp_env(
                    _saved_clpe, _gb_mems, _gb_lps, _gb_direct, const_map,
                    resolved_in_cm=(_gb_lp_vals.keys() if _gb_lp_vals else None), extra_cm=_gb_imp_v,
                )
            if _gb_local_sigs:
                _register_gen_mangled_r3(
                    _gb_local_sigs, _gb_scope_tag, _gb_mems,
                    _gb_cm, fo4_state._CUR_MODULE[0], _gb_tds,
                )
            if _gb_tds:
                _gb_td_bits = _block_typedef_bits_map(_gb_tds, _gb_cm)
                if _gb_td_bits:
                    _gb_cm = {**_gb_cm, **_gb_td_bits}
                    if _gb_ucm is not None:
                        _gb_ucm = _merge_unroll_dict(_gb_ucm, _gb_td_bits)
                fo4_state._ENCL_TYPEDEF_STACK.append((_gb_tds, _gb_cm))
            try:
                if _gb_local_sigs:
                    for m in _gb_mems:
                        if not isinstance(m, dict):
                            continue
                        if m.get("kind") in ("DataDeclaration", "NetDeclaration"):
                            continue
                        if m.get("kind") == "HierarchyInstantiation":
                            walk_json_for_assignments(m, local_map, active_conds, func_map, _gb_cm, param_types=_gb_pt,
                                                      fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                                      unroll_const_map=_gb_ucm)
                            continue
                        _sub_m = _fold_const_selects(
                            _gen_subst_locals(m, _gb_subst, _gb_local_names, cow=True),
                            _gb_cm, _gb_pt,
                        )
                        walk_json_for_assignments(_sub_m, local_map, active_conds, func_map, _gb_cm, param_types=_gb_pt,
                                                  fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                                  unroll_const_map=_gb_ucm)
                else:
                    for _gk, _gv in json_node.items():
                        if _gk not in ("kind", "operator", "operatorToken", "attributes", "type"):
                            walk_json_for_assignments(_gv, local_map, active_conds, func_map, _gb_cm, param_types=_gb_pt,
                                                      fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                                      unroll_const_map=_gb_ucm)
            finally:
                if _gb_tds:
                    fo4_state._ENCL_TYPEDEF_STACK.pop()
                if _gb_psym is not None and unroll_const_map is not None:
                    _gb_psym[2] = _saved_clpe
            return
        finally:
            fo4_state._GEN_SCOPE_STACK.pop()

    if kind == "LoopGenerate":
        _SINGLE_GEN_KINDS = (
            "ContinuousAssign", "ProceduralBlock",
            "LoopGenerate", "IfGenerate", "CaseGenerate",
        )
        gv, init_val, bound, cmp_op, step, _lf_reason, _ov_iters, _opt_info = _resolve_covering_loop_iters(
            _extract_genvar_bounds, json_node, const_map, unroll_const_map
        )
        _opt_iters = _opt_info[0] if _opt_info is not None else frozenset()
        block = json_node.get("block", {})
        if isinstance(block, dict) and "members" in block:
            members = block.get("members", [])
        elif isinstance(block, dict) and block.get("kind") in _SINGLE_GEN_KINDS:
            members = [block]
        else:
            members = []
        _dbg = logging.getLogger(__name__)
        # W23-LOOPFORM: bounds resolved but the comparison/step form is
        # unrecognised -- never a silent '<'/+1 default. PER-SITE, no dedup.
        if (gv is not None and init_val is not None and bound is not None
                and _lf_reason is not None):
            _warn_loopform_unrecognised("loop-generate", gv, json_node, _lf_reason,
                                        step_field="iterationExpr")
        has_local_decl = any(
            isinstance(m, dict) and m.get("kind") in ("DataDeclaration", "NetDeclaration")
            for m in (members if isinstance(members, list) else [])
        )
        local_sigs, can_mangle = _collect_gen_local_signals(members, block) if has_local_decl else ([], False)
        unrollable = (gv is not None and init_val is not None and bound is not None
                      and cmp_op is not None and step is not None
                      and (not has_local_decl or can_mangle))
        if (unrollable and isinstance(block, dict)
                and block.get("kind") not in ("GenerateBlock", "HierarchyInstantiation") + _SINGLE_GEN_KINDS):
            # P-2 (ledger 50.36): a body that is a single statement without
            # begin/end has no `members`, so the unroll below walks nothing.
            _gen_noblock_warn(gv)
        if unrollable:
            if isinstance(block, dict) and block.get("kind") == "HierarchyInstantiation":
                _lg_psym_b = fo4_state._PARAM_SYM_OUT[0]
                if _lg_psym_b is not None and gv:
                    _saved_b_clpe = _lg_psym_b[2]
                    _lg_psym_b[2] = _strip_shadow(_saved_b_clpe, {gv}) or {}
                try:
                    _record_param_sym_inst(
                        block,
                        _strip_shadow(const_map, {gv}) or {},
                        _strip_shadow_unroll(unroll_const_map, {gv}),
                    )
                finally:
                    if _lg_psym_b is not None and gv:
                        _lg_psym_b[2] = _saved_b_clpe
            max_iter = fo4_state._UNROLL_CAP
            if _ov_iters is not None:
                _run_vals, _run_capped = _ov_iters
            else:
                _run_vals = []
                _tmp_i = init_val
                _tmp_n = 0
                while _tmp_n < max_iter and _loop_continues(_tmp_i, bound, cmp_op):
                    _run_vals.append(_tmp_i)
                    _tmp_i += step
                    _tmp_n += 1
                _run_capped = bool(_tmp_n >= max_iter and _loop_continues(_tmp_i, bound, cmp_op))
            # W31(b): evaluate loop-body localparams unconditionally per iteration
            # so index localparams (e.g. Idx0/Idx1) resolve alongside nested bounds.
            _w31l = _w31_scope_lps(members) if _W31_B_ON else ()
            _lg_direct = _gen_direct_decl_names(members) if isinstance(members, list) else set()
            _w31_do_stamp = bool(
                _w31l and _w31_needs_lps(members, _w31l, _strip_shadow(_w31_scope_cm(_w31l, const_map), _lg_direct))
            )
            _w31b4 = dict(local_map) if _w31_do_stamp else None
            _w31any = False
            _w31um = set()
            _raw_lbl = _genblock_label(block)
            if _raw_lbl:
                blk_label = f"N{len(_raw_lbl)}_{_raw_lbl}"
            else:
                fo4_state._GEN_ANON_SEQ[0] += 1
                blk_label = f"A{fo4_state._GEN_ANON_SEQ[0]}"
            local_names = frozenset(local_sigs)
            # L1/C3: an IfGenerate inside this loop body is (potentially)
            # genvar-conditional; the per-(def,psig) selection table cannot
            # represent per-slot arms -- the psig handler declines while the
            # flag is up and the generic all-arms behavior is preserved.
            fo4_state._PSIG_IN_LOOP[0] += 1
            n = 0
            _loop_nf = {}
            _lg_lpn = frozenset(nm for nm, _ in _w31l) if _w31l else frozenset()
            _lg_shadow_info = {}
            _lg_raw_nonsimple = {}
            _lg_tids = {}
            if _w31l and isinstance(members, list):
                _lg_subst_names = {gv} | local_names | _lg_lpn
                for _sm in members:
                    if isinstance(_sm, dict) and _sm.get("kind") not in ("HierarchyInstantiation", "DataDeclaration", "NetDeclaration"):
                        _lg_shadow_info[id(_sm)] = (
                            bool(_lg_lpn and _w31_shadows(_sm, _lg_lpn)),
                            bool(local_names and _gen_shadows_locals(_sm, local_names)),
                        )
                        _rlhs = _loop_body_lhs_names(_sm)
                        _lg_raw_nonsimple[id(_sm)] = (
                            len(_rlhs) >= 256
                            or any(_w31_merge_base(_ln) is not None for _ln in _rlhs)
                        )
                        if len(_run_vals) > 1:
                            _lg_tids[id(_sm)] = _collect_var_subtree_ids(_sm, _lg_subst_names, nonfold_ids=_loop_nf)
            try:
                for i in _run_vals:
                    _is_opt = i in _opt_iters
                    fo4_state._GEN_SCOPE_STACK.append((blk_label, i))
                    if _is_opt:
                        fo4_state._OPTIONAL_WRITE_DEPTH[0] += 1
                    try:
                        subst = {gv: _int_literal_node(i)}
                        iter_cm = dict(const_map or {})
                        iter_cm[gv] = i
                        iter_ucm = _bind_unroll_var(unroll_const_map, gv, i)
                        iter_pt = dict(param_types or {})
                        iter_pt[gv] = (32, True)
                        scope_tag = ""
                        cur_mod = fo4_state._CUR_MODULE[0]
                        if local_sigs:
                            _segs = fo4_state._GEN_SCOPE_STACK
                            scope_tag = f"S{len(_segs)}_" + "_".join(
                                f"{lbl}_{'m' + str(-idx) if idx < 0 else idx}"
                                for lbl, idx in _segs
                            )
                            for sig in local_sigs:
                                mangled = f"{scope_tag}_{sig}"
                                subst[sig] = {"kind": "IdentifierName", "identifier": {"text": mangled}}
                        _lg_tds = _collect_block_typedefs(members)
                        _w31v = None
                        _w31t = {}
                        if _w31l:
                            _w31cm = dict(_strip_shadow(_w31_scope_cm(_w31l, iter_cm), _lg_direct) or {})
                            _w31cm[gv] = i
                            _w31_eval_pt = _strip_shadow(iter_pt, _lg_direct)
                            _w31v, _w31u = _eval_block_lps_with_bits(
                                _w31_scope_lps_typed(members),
                                _lg_tds, _w31cm,
                                out_types=_w31t, param_types=_w31_eval_pt,
                            )
                        _lg_unres = _lg_direct | (
                            {nm for nm, _ in _w31l if not _w31v or nm not in _w31v}
                            if _w31l else set()
                        )
                        _eff_iter_cm = dict(_strip_shadow(iter_cm, _lg_unres) or {})
                        if _w31v:
                            _eff_iter_cm.update(_w31v)
                        if local_sigs:
                            _register_gen_mangled_r3(
                                local_sigs, scope_tag, members, _eff_iter_cm, cur_mod, _lg_tds,
                            )
                        if _w31v:
                            _w31any = True
                            _w31cm_in = _strip_shadow(iter_cm, _lg_unres) or {}
                            _w31ucm_in = _eval_block_lps_unroll(iter_ucm, members, _w31l, _lg_direct)
                            _w31pt = dict(_strip_shadow(iter_pt, _lg_unres) or {})
                            _w31pt.update(_w31t)
                            _lg_psym = fo4_state._PARAM_SYM_OUT[0]
                            if _lg_psym is not None and unroll_const_map is not None:
                                _saved_clpe = _lg_psym[2]
                                _prev_iter = _strip_shadow(_saved_clpe, {gv}) or {}
                                _lg_psym[2] = _compute_block_const_lp_env(
                                    _prev_iter, members, _w31l, _lg_direct, iter_cm,
                                    resolved_in_cm=_w31v.keys(),
                                )
                            if _lg_tds:
                                _lg_td_bits = _block_typedef_bits_map(_lg_tds, _eff_iter_cm)
                                if _lg_td_bits:
                                    _w31cm_in = {**_w31cm_in, **_lg_td_bits}
                                    if _w31ucm_in is not None:
                                        _w31ucm_in = _merge_unroll_dict(_w31ucm_in, _lg_td_bits)
                                fo4_state._ENCL_TYPEDEF_STACK.append((_lg_tds, _eff_iter_cm))
                            try:
                                _w31um |= _w31_lp_walk(
                                    members, _w31v, subst, local_map,
                                    active_conds, func_map, _w31cm_in,
                                    skip_inst=True, skip_decls=bool(local_sigs),
                                    local_names=local_names, param_types=_w31pt, lps_types=_w31t,
                                    fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                    unroll_const_map=_w31ucm_in,
                                    fn_unroll_const_map=fn_unroll_const_map,
                                    nonfold_ids=_loop_nf, cow=True,
                                    shadow_info=_lg_shadow_info,
                                    raw_lhs_has_nonsimple=_lg_raw_nonsimple,
                                    target_ids_map=(_lg_tids or None),
                                )
                            finally:
                                if _lg_tds:
                                    fo4_state._ENCL_TYPEDEF_STACK.pop()
                                if _lg_psym is not None and unroll_const_map is not None:
                                    _lg_psym[2] = _saved_clpe
                        else:
                            _lp_sh = _lg_direct | ({nm for nm, _ in _w31l} if _w31l else set())
                            _m_cm = _strip_shadow(iter_cm, _lp_sh) or {}
                            _m_ucm = (
                                _eval_block_lps_unroll(iter_ucm, members, _w31l, _lg_direct)
                                if _w31l else _strip_shadow_unroll(iter_ucm, _lg_direct)
                            )
                            _m_pt = _strip_shadow(iter_pt, _lp_sh)
                            _lg_psym = fo4_state._PARAM_SYM_OUT[0]
                            if _lg_psym is not None and unroll_const_map is not None:
                                _saved_clpe = _lg_psym[2]
                                _prev_iter = _strip_shadow(_saved_clpe, {gv}) or {}
                                _lg_psym[2] = _compute_block_const_lp_env(
                                    _prev_iter, members, _w31l, _lg_direct, iter_cm
                                )
                            if _lg_tds:
                                _lg_td_bits = _block_typedef_bits_map(_lg_tds, _m_cm)
                                if _lg_td_bits:
                                    _m_cm = {**_m_cm, **_lg_td_bits}
                                    if _m_ucm is not None:
                                        _m_ucm = _merge_unroll_dict(_m_ucm, _lg_td_bits)
                                fo4_state._ENCL_TYPEDEF_STACK.append((_lg_tds, _m_cm))
                            try:
                                for m in (members if isinstance(members, list) else []):
                                    if not isinstance(m, dict): continue
                                    # Instances stay symbolic for the existing elaborator path;
                                    # don't unroll them (avoids double-registering instance signals).
                                    if m.get("kind") == "HierarchyInstantiation":
                                        _record_param_sym_inst(m, _m_cm, _m_ucm)
                                        continue
                                    if local_sigs and m.get("kind") in ("DataDeclaration", "NetDeclaration"):
                                        continue
                                    _sub_node = (_gen_subst_locals(m, subst, local_names, nonfold_ids=_loop_nf, cow=True)
                                                 if local_names else _substitute_idents(
                                                     m, subst, nonfold_ids=_loop_nf,
                                                     _has_brk_keys=False, cow=True,
                                                 ))
                                    _sub_m = _fold_const_selects(_sub_node, _m_cm, _m_pt)
                                    walk_json_for_assignments(_sub_m,
                                                              local_map, active_conds, func_map, _m_cm,
                                                              param_types=_m_pt,
                                                              fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                                              unroll_const_map=_m_ucm,
                                                              fn_unroll_const_map=fn_unroll_const_map)
                            finally:
                                if _lg_tds:
                                    fo4_state._ENCL_TYPEDEF_STACK.pop()
                                if _lg_psym is not None and unroll_const_map is not None:
                                    _lg_psym[2] = _saved_clpe
                    finally:
                        if _is_opt:
                            fo4_state._OPTIONAL_WRITE_DEPTH[0] -= 1
                        fo4_state._GEN_SCOPE_STACK.pop()
                    n += 1
                if _w31any and _w31_do_stamp:
                    _w31_stamp(_w31b4, local_map, "%s:%s" % (_cur_module_name(), gv),
                               _w31um)
                if _run_capped:
                    # m3: cap hit -> generate slots beyond it are DROPPED (under-count)
                    _lhs_names = _loop_body_lhs_names(members)
                    _site = _report_unroll_cap("loop-generate", gv, init_val,
                                               json_node.get("stopExpr", {}).get("right"),
                                               bound, cmp_op, step, n, _lhs_names)
                    # W23-LOOPFORM round-4 fix 2 (MAJOR, same as the
                    # behavioral-for site above): stamp by BASE NAME across
                    # ALL of local_map, not a direct (pre-substitution) key
                    # lookup restricted to ArtificialMux.
                    _base_names = {_nm.split('[', 1)[0] for _nm in _lhs_names}
                    for _mk, _mv in local_map.items():
                        if isinstance(_mv, dict) and _mk.split('[', 1)[0] in _base_names:
                            _mark_proc_dirty(_mk)
                            local_map[_mk] = {**_mv, "__capped": _site}
                    _psig_warn_once(("unroll-cap", "loop-generate", gv),
                                    "generate-for unroll hit the %d cap -- "
                                    "slots beyond the cap DROPPED (under-count)"
                                    % fo4_state._UNROLL_CAP)
            finally:
                fo4_state._PSIG_IN_LOOP[0] -= 1
            return
        # Not unrollable -> keep today's behavior (generic, symbolic walk).
        # The generate-scope-local skip decision above (has_local_decl ->
        # fallback) is UNCHANGED. Route B: push a loop-local frame symmetrically
        # with the behavioral path so a plain-'=' loop-local scalar is
        # skip-from-mux protected here too. This does not alter the
        # generate-scope-local behavior: the body is walked once (symbolically),
        # so a single registration sees no cross-iteration merge with or without
        # the frame. Popped in the `finally`, before any sibling statement.
        if _dbg.isEnabledFor(logging.DEBUG):
            why = ("generate-scope local not unrolled (Bug-3 limitation)"
                   if has_local_decl else "genvar bound unresolved -> skip unroll")
            _dbg.debug("LOOPGENERATE skip: %s (genvar=%r init=%r bound=%r)",
                       why, gv, init_val, bound)
        # W31(b): a bound that still does not resolve is LOUD (consumed
        # sites, printed by cli.py); the body stays a symbolic walk.
        if (_W31_B_ON and not has_local_decl and gv is not None
                and (init_val is None or bound is None)):
            _w31_bound_unresolved(json_node, gv)
        fo4_state._LOOP_LOCAL_FRAMES.append(_loop_body_decl_names(block))
        fo4_state._PSIG_IN_LOOP[0] += 1   # L1/C3: see the unrolled branch above
        _w31sb = id(block) if (_W31_B_ON and isinstance(block, dict)) else None
        if _w31sb is not None:
            _W31_SYM_BODIES.add(_w31sb)
        try:
            _lg_sh = ({gv} if gv else set()) | (
                (_gen_direct_decl_names(members) | {nm for nm, _ in _w31_scope_lps(members)})
                if isinstance(members, list) else set()
            )
            _lg_cm = _strip_shadow(const_map, _lg_sh) or {}
            _lg_ucm = _strip_shadow_unroll(unroll_const_map, _lg_sh)
            _lg_pt = _strip_shadow(param_types, _lg_sh)
            _lg_psym_f = fo4_state._PARAM_SYM_OUT[0]
            _saved_f_clpe = _lg_psym_f[2] if _lg_psym_f is not None else None
            _stripped_f_clpe = (_strip_shadow(_saved_f_clpe, _lg_sh) or {}) if _lg_psym_f is not None else None
            try:
                for k, v in json_node.items():
                    if k not in ("kind", "operator", "operatorToken", "attributes", "type"):
                        _k_cm = const_map if k == "initialExpr" else _lg_cm
                        _k_ucm = unroll_const_map if k == "initialExpr" else _lg_ucm
                        _k_pt = param_types if k == "initialExpr" else _lg_pt
                        if _lg_psym_f is not None:
                            _lg_psym_f[2] = _saved_f_clpe if k == "initialExpr" else _stripped_f_clpe
                        walk_json_for_assignments(v, local_map, active_conds, func_map, _k_cm, param_types=_k_pt,
                                                  fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                                  unroll_const_map=_k_ucm)
            finally:
                if _lg_psym_f is not None:
                    _lg_psym_f[2] = _saved_f_clpe
        finally:
            if _w31sb is not None:
                _W31_SYM_BODIES.discard(_w31sb)
            fo4_state._PSIG_IN_LOOP[0] -= 1
            fo4_state._LOOP_LOCAL_FRAMES.pop()
        return

    if kind == "ConditionalStatement":
        def _cond_uncond_targets(stmt_n):
            if not isinstance(stmt_n, dict):
                return set()
            sk = stmt_n.get("kind", "")
            if sk == "SequentialBlockStatement":
                res = set()
                for it in stmt_n.get("items") or ():
                    res.update(_cond_uncond_targets(it))
                return res
            if sk == "ElseClause":
                return _cond_uncond_targets(stmt_n.get("clause") or stmt_n.get("statement"))
            if sk == "ExpressionStatement":
                return _cond_uncond_targets(stmt_n.get("expr"))
            if sk in ("AssignmentExpression", "NonblockingAssignmentExpression") or sk in _COMPOUND_ASSIGN_OPS:
                return set(extract_signals(_fold_const_selects(stmt_n.get("left", {}), const_map, param_types)))
            if sk == "ConditionalStatement":
                if "statement" in stmt_n and "elseClause" in stmt_n:
                    return _cond_uncond_targets(stmt_n["statement"]) & _cond_uncond_targets(stmt_n["elseClause"])
                return set()
            return set()

        pred_conds = list(active_conds)
        pred = json_node.get("predicate", {})
        if isinstance(pred, dict):
            for cond in pred.get("conditions", []):
                if isinstance(cond, dict):
                    expr = cond.get("expr", {})
                    if expr:
                        _fe = _fold_const_selects(expr, const_map, param_types)
                        _record_param_sym_reads(_fe, const_map, unroll_const_map)
                        pred_conds.append(_fe)
        if isinstance(pred, dict):
            if proc_const is not None:
                _poison_proc_const(pred, proc_const, func_map=func_map)
            if _has_side_effect_expr(pred):
                walk_json_for_assignments(pred, local_map, active_conds, func_map, const_map, param_types=param_types,
                                          fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                          unroll_const_map=unroll_const_map)
        _base_pc = dict(proc_const) if proc_const is not None else None
        _then_pc = dict(_base_pc) if _base_pc is not None else None
        _else_pc = dict(_base_pc) if _base_pc is not None else None
        if "statement" in json_node:
            walk_json_for_assignments(json_node["statement"], local_map, pred_conds, func_map, const_map, param_types=param_types,
                                      fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                      unroll_const_map=unroll_const_map, proc_const=_then_pc)
        if "elseClause" in json_node:
            fo4_state._COND_ELSE_DEPTH[0] += 1
            try:
                walk_json_for_assignments(json_node["elseClause"], local_map, pred_conds, func_map, const_map, param_types=param_types,
                                          fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                          unroll_const_map=unroll_const_map, proc_const=_else_pc)
            finally:
                fo4_state._COND_ELSE_DEPTH[0] -= 1
        if proc_const is not None:
            _merge_proc_const(proc_const, [_then_pc, _else_pc])
        _opt_set = fo4_state._OPT_WRITE_OUT[0]
        if (_opt_set is not None and not active_conds
                and fo4_state._OPTIONAL_WRITE_DEPTH[0] == 0
                and fo4_state._COND_ELSE_DEPTH[0] == 0
                and "statement" in json_node and "elseClause" in json_node):
            _both_uncond = _cond_uncond_targets(json_node["statement"]) & _cond_uncond_targets(json_node["elseClause"])
            for _nm_bu in _both_uncond:
                _opt_set.discard(_nm_bu)
        return

    if kind == "ContinuousAssign":
        for assign in json_node.get("assignments", []):
            if isinstance(assign, dict):
                lhs_f = _fold_const_selects(assign.get("left", {}), const_map, param_types)
                rhs_f = _fold_const_selects(assign.get("right", {}), const_map, param_types)
                rhs = inline_calls_in_tree(
                    rhs_f, func_map, caller_cm=const_map, caller_pt=param_types,
                    fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                    caller_ucm=unroll_const_map, fn_unroll_const_map=fn_unroll_const_map,
                )
                _lhs_sigs = extract_signals(lhs_f)
                _lhs_u = _unwrap_prop_seq(lhs_f)
                while isinstance(_lhs_u, dict) and _lhs_u.get("kind") == "ParenthesizedExpression":
                    _lhs_u = _unwrap_prop_seq(_lhs_u.get("expression") or _lhs_u.get("expr"))
                _is_concat_lhs = (
                    isinstance(_lhs_u, dict) and _lhs_u.get("kind") == "ConcatenationExpression"
                    and len(_lhs_sigs) > 1 and isinstance(rhs, dict)
                )
                _rhs_reg = {**rhs, "__concat_lhs": True} if _is_concat_lhs else rhs
                for lhs_name in _lhs_sigs:
                    _rhs_eff = _rhs_reg if _is_concat_lhs else _wrap_dyn_write_rhs(_rhs_reg, lhs_f, lhs_name, const_map)
                    _record_param_sym_lhs(lhs_name, _rhs_eff, const_map, unroll_const_map, is_ff=False, lhs_node=lhs_f)
                    _register_assignment_expand(lhs_name, _rhs_eff, local_map, active_conds)
        return

    # Compound assignments (`|=`, `&=`, `+=`, ...) have their own AST kind
    # in slang -- `OrAssignmentExpression`, `AndAssignmentExpression`, etc.
    # Without this mapping the walker silently dropped every `|=` in a
    # behavioral for-loop body, leaving the lhs stuck at its init value.
    # Rewrite `lhs op= rhs` to `lhs = lhs op rhs` so the rest of the
    # assignment flow (function inlining, register_assignment, mux merge)
    # handles them as plain blocking assigns.
    if kind in _COMPOUND_ASSIGN_OPS:
        _poison_proc_const(json_node, proc_const, func_map=func_map)
        bin_op = _COMPOUND_ASSIGN_OPS[kind]
        lhs_node = _fold_const_selects(json_node.get("left", {}), const_map, param_types)
        rhs_node = _fold_const_selects(json_node.get("right", {}), const_map, param_types)
        synth_rhs = {
            "kind": "BinaryExpression",
            "left": copy.deepcopy(lhs_node),
            "operatorToken": {"kind": "Punct", "text": bin_op},
            "right": rhs_node,
            # Marker -- register_assignment promotes this onto the
            # ArtificialMux so the dispatcher can route a loop-origin
            # `|=` chain to the AOI / parallel-OR delay model instead
            # of the priority chain. `&=` follows the same pattern.
            "__compound_op": bin_op,
        }
        rhs = inline_calls_in_tree(
            synth_rhs, func_map, caller_cm=const_map, caller_pt=param_types,
            fn_const_map=fn_const_map, fn_param_types=fn_param_types,
            caller_ucm=unroll_const_map, fn_unroll_const_map=fn_unroll_const_map,
        )
        for lhs_name in extract_signals(lhs_node):
            _rhs_eff = _wrap_dyn_write_rhs(rhs, lhs_node, lhs_name, const_map)
            _record_param_sym_lhs(lhs_name, _rhs_eff, const_map, unroll_const_map, is_ff=False, lhs_node=lhs_node)
            register_assignment(lhs_name, _rhs_eff, local_map, active_conds)
        return

    if kind in ("AssignmentExpression", "NonblockingAssignmentExpression"):
        op = json_node.get("operator", "")
        op_tok = json_node.get("operatorToken", {})
        if isinstance(op_tok, dict):
            op_text = op_tok.get("text", "")
            if op_text: op = op_text

        is_ff = (op == "<=" or "Nonblocking" in op or "Nonblocking" in kind)
        lhs_f = _fold_const_selects(json_node.get("left", {}), const_map, param_types)
        rhs_f = _fold_const_selects(json_node.get("right", {}), const_map, param_types)
        if proc_const is not None:
            if is_ff:
                _poison_proc_const(json_node, proc_const, func_map=func_map)
            else:
                _pc_lhs = extract_single_name(lhs_f)
                if _pc_lhs and "[" not in _pc_lhs and "." not in _pc_lhs:
                    _poison_proc_const(rhs_f, proc_const, func_map=func_map)
                    _pc_cm = dict(const_map or {})
                    for _pk, _pv in proc_const.items():
                        if isinstance(_pv, int) and not isinstance(_pv, bool):
                            _pc_cm[_pk] = _pv
                        else:
                            _pc_cm.pop(_pk, None)
                    _pc_val = _eval_const_int(rhs_f, _pc_cm)
                    proc_const[_pc_lhs] = _pc_val if (isinstance(_pc_val, int) and not isinstance(_pc_val, bool)) else None
                else:
                    _poison_proc_const(json_node, proc_const, func_map=func_map)
        rhs = inline_calls_in_tree(
            rhs_f, func_map, caller_cm=const_map, caller_pt=param_types,
            fn_const_map=fn_const_map, fn_param_types=fn_param_types,
            caller_ucm=unroll_const_map, fn_unroll_const_map=fn_unroll_const_map,
        )

        _lhs_sigs = extract_signals(lhs_f)
        _lhs_u = _unwrap_prop_seq(lhs_f)
        while isinstance(_lhs_u, dict) and _lhs_u.get("kind") == "ParenthesizedExpression":
            _lhs_u = _unwrap_prop_seq(_lhs_u.get("expression") or _lhs_u.get("expr"))
        _is_concat_lhs = (
            isinstance(_lhs_u, dict) and _lhs_u.get("kind") == "ConcatenationExpression"
            and len(_lhs_sigs) > 1 and isinstance(rhs, dict)
        )
        _rhs_reg = {**rhs, "__concat_lhs": True} if _is_concat_lhs else rhs
        for lhs_name in _lhs_sigs:
            _rhs_eff = (_rhs_reg if (is_ff or _is_concat_lhs)
                        else _wrap_dyn_write_rhs(_rhs_reg, lhs_f, lhs_name, const_map))
            _record_param_sym_lhs(lhs_name, _rhs_eff, const_map, unroll_const_map, is_ff=is_ff, lhs_node=lhs_f)
            _register_assignment_expand(lhs_name, _rhs_eff, local_map, active_conds, is_ff=is_ff)
        return

    if kind == "VariableDeclarator":
        name_node = json_node.get("name", {})
        lhs_name = get_text_safe(name_node)
        init = json_node.get("initializer")
        if init and isinstance(init, dict):
            if init.get("kind") == "EqualsValueClause":
                init = init.get("expr", {})
            if lhs_name and isinstance(init, dict):
                init_f = _fold_const_selects(init, const_map, param_types)
                if proc_const is not None:
                    _poison_proc_const(init_f, proc_const, func_map=func_map)
                    _pc_cm = dict(const_map or {})
                    for _pk, _pv in proc_const.items():
                        if isinstance(_pv, int) and not isinstance(_pv, bool):
                            _pc_cm[_pk] = _pv
                        else:
                            _pc_cm.pop(_pk, None)
                    _pc_val = _eval_const_int(init_f, _pc_cm)
                    proc_const[lhs_name] = _pc_val if (isinstance(_pc_val, int) and not isinstance(_pc_val, bool)) else None
                rhs = inline_calls_in_tree(
                    init_f, func_map, caller_cm=const_map, caller_pt=param_types,
                    fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                    caller_ucm=unroll_const_map, fn_unroll_const_map=fn_unroll_const_map,
                )
                _record_param_sym_lhs(lhs_name, rhs, const_map, unroll_const_map, is_ff=False)
                register_assignment(lhs_name, rhs, local_map, active_conds)
        elif proc_const is not None and lhs_name:
            proc_const[lhs_name] = None
        return

    if kind in _CONST_FOR_INC_DEC_KINDS and proc_const is not None:
        _inc_nm = extract_single_name(json_node.get("operand"))
        if _inc_nm and "[" not in _inc_nm and "." not in _inc_nm:
            _cur_pc = proc_const.get(_inc_nm)
            if isinstance(_cur_pc, int) and not isinstance(_cur_pc, bool):
                proc_const[_inc_nm] = _cur_pc + (1 if "increment" in kind else -1)
            else:
                proc_const[_inc_nm] = None
        else:
            _poison_proc_const(json_node.get("operand"), proc_const, func_map=func_map)

    for k, v in json_node.items():
        if k not in ("kind", "operator", "attributes", "type") and k not in _SUBST_SKIP_KEYS and isinstance(v, (dict, list)):
            walk_json_for_assignments(v, local_map, active_conds, func_map, const_map, param_types=param_types,
                                      fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                      unroll_const_map=unroll_const_map,
                                      fn_unroll_const_map=fn_unroll_const_map,
                                      proc_const=proc_const)


def extract_function_decls(mod_json):
    """Walk a ModuleDeclaration JSON and collect FunctionDeclaration nodes."""
    funcs = {}
    def walk(n):
        if isinstance(n, dict):
            if n.get("kind") == "FunctionDeclaration":
                proto = n.get("prototype", {}) or {}
                # Function name is in proto.name (an IdentifierName)
                name_node = proto.get("name", {})
                fname = ""
                if isinstance(name_node, dict):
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
                for p in ports.get("ports", []) if isinstance(ports, dict) else []:
                    if isinstance(p, dict):
                        _dir = get_text_safe(p.get("direction", "")).strip().lower()
                        _dt = p.get("dataType")
                        _is_explicit_dt = isinstance(_dt, dict) and not (
                            _dt.get("kind") == "ImplicitType" and not (_dt.get("dimensions") or [])
                        )
                        if _dir:
                            cur_dir = _dir
                            cur_dt = _dt if _is_explicit_dt else None
                        elif _is_explicit_dt:
                            cur_dt = _dt
                        _eff_dt = _dt if _is_explicit_dt else cur_dt
                        decl = p.get("declarator", {})
                        if isinstance(decl, dict):
                            nm = get_text_safe(decl.get("name"))
                            if nm:
                                formals.append(nm)
                                if cur_dir in ("output", "inout", "ref"):
                                    has_mut_port = True
                                if (
                                    cur_dir == "input"
                                    and not decl.get("dimensions")
                                    and isinstance(_eff_dt, dict)
                                ):
                                    formal_types[nm] = _eff_dt
                                _ini = decl.get("initializer")
                                if isinstance(_ini, dict) and _ini.get("kind") == "EqualsValueClause":
                                    _ini = _ini.get("expr", {})
                                if isinstance(_ini, dict) and _ini.get("kind"):
                                    defaults[nm] = _ini
                # Body items + return expression. The return may be wrapped in
                # a begin...end block, or use the implicit `fname = expr;`
                # idiom -- pass fname so _find_func_return can recover both.
                items = n.get("items", [])
                for _it in items if isinstance(items, list) else ():
                    if isinstance(_it, dict) and _it.get("kind") == "PortDeclaration":
                        _hdr = _it.get("header")
                        _ndir = get_text_safe(
                            (_hdr.get("direction") if isinstance(_hdr, dict) else None)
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


def _param_unresolved_reason(init):
    """W23-C (ledger 45.0 part C): short, greppable classifier for WHY
    _eval_const_int could not fold a parameter initializer -- feeds the
    end-of-run [PARAM-UNRESOLVED-CENSUS] survivor lines. Best-effort text
    classification only; never influences billing or resolution."""
    txt = _syntax_text(init)
    m = re.search(r'\$[A-Za-z_]\w*', txt)
    if m:
        return f"sysfunc:{m.group(0)}"
    if "::" in txt:
        return "package-scoped-ref"
    if isinstance(init, dict) and init.get("kind") == "InvocationExpression":
        return "function-call"
    return "unresolvable-expression"


def _param_decl_type_info(type_node, const_map=None):
    """Return (bit_width, is_signed) for a parameter/localparam/int scalar type node, else None."""
    if not isinstance(type_node, dict):
        return None
    tk = type_node.get("kind", "")
    dims = type_node.get("dimensions") or []
    builtin_widths = {
        "IntType": (32, True),
        "IntegerType": (32, True),
        "ShortIntType": (16, True),
        "LongIntType": (64, True),
        "ByteType": (8, True),
    }
    if tk in builtin_widths:
        if dims:
            return None
        bw, def_signed = builtin_widths[tk]
        signing = type_node.get("signing", {})
        stxt = (signing.get("text", "") if isinstance(signing, dict) else str(signing)).strip().lower()
        is_signed = (stxt == "signed") if stxt in ("signed", "unsigned") else def_signed
        return (bw, is_signed)
    if tk in ("LogicType", "BitType", "RegType", "ImplicitType"):
        if tk == "ImplicitType" and not dims:
            return None
        signing = type_node.get("signing", {})
        stxt = (signing.get("text", "") if isinstance(signing, dict) else str(signing)).strip().lower()
        is_signed = (stxt == "signed")
        if not dims:
            bw = 1
        elif len(dims) == 1 and isinstance(dims[0], dict):
            spec = dims[0].get("specifier")
            sel = spec.get("selector") if isinstance(spec, dict) and spec.get("kind") == "RangeDimensionSpecifier" else None
            if not isinstance(sel, dict) or sel.get("kind") != "SimpleRangeSelect":
                return None
            hi = _eval_const_int(sel.get("left"), const_map)
            lo = _eval_const_int(sel.get("right"), const_map)
            if hi is None or lo is None:
                return None
            bw = abs(hi - lo) + 1
        else:
            return None
        if bw <= 0 or bw > 1024:
            return None
        return (bw, is_signed)
    return None


def _apply_param_decl_type(val, type_node, const_map=None):
    """Apply IEEE 1800-2017 sec. 6.20.2 declared parameter type truncation, else fail closed (None)."""
    if val is None:
        return None
    if not isinstance(type_node, dict):
        return val
    tk = type_node.get("kind", "")
    dims = type_node.get("dimensions") or []
    if tk == "ImplicitType" and not dims:
        return val
    info = _param_decl_type_info(type_node, const_map)
    if info is None:
        return None
    bw, is_signed = info
    masked = val & ((1 << bw) - 1)
    if not is_signed:
        return masked
    return masked - (1 << bw) if masked >= (1 << (bw - 1)) else masked


_PARAM_WALK_SKIP_KINDS = frozenset((
    "ContinuousAssign", "DataDeclaration", "NetDeclaration", "PortDeclaration",
    "HierarchyInstantiation", "FunctionDeclaration", "TaskDeclaration",
    "TypedefDeclaration", "GenvarDeclaration", "AnsiPortList", "NonAnsiPortList",
    "EmptyMember", "ModportDeclaration", "ClockingDeclaration",
    "ConcurrentAssertionMember", "ModportPort", "TimeUnitsDeclaration",
    "DPIImport", "DPIExport", "AssertionItemPortList",
))


def extract_param_types(mod_json, const_map=None):
    """Collect module-scope parameter/localparam (width, is_signed) metadata."""
    out = {}
    _skip = _PARAM_WALK_SKIP_KINDS | frozenset((
        "LoopGenerate", "GenerateBlock", "IfGenerate", "CaseGenerate",
    ))

    def walk(n):
        if isinstance(n, dict):
            k = n.get("kind", "")
            if k in _skip:
                return
            if k == "ParameterDeclarationStatement":
                pd = n.get("parameter")
                if isinstance(pd, dict):
                    walk(pd)
                return
            if k == "ParameterDeclaration":
                ptype = n.get("type")
                kw = get_text_safe(n.get("keyword", "")).strip().lower()
                tinfo = _param_decl_type_info(ptype, const_map)
                is_implicit = (
                    isinstance(ptype, dict)
                    and ptype.get("kind") == "ImplicitType"
                    and not (ptype.get("dimensions") or [])
                )
                for d in n.get("declarators") or []:
                    if not isinstance(d, dict):
                        continue
                    nm = get_text_safe(d.get("name"))
                    if not nm:
                        continue
                    dt = tinfo
                    if dt is None and kw == "localparam" and is_implicit:
                        init = d.get("initializer")
                        if isinstance(init, dict) and init.get("kind") == "EqualsValueClause":
                            init = init.get("expr")
                        if isinstance(init, dict):
                            dt = infer_const_expr_type(init, const_map, out)
                    if dt is not None:
                        out[nm] = dt
                return
            for kk, v in n.items():
                if kk != "trivia" and isinstance(v, (dict, list)):
                    walk(v)
        elif isinstance(n, list):
            for it in n:
                if isinstance(it, (dict, list)):
                    walk(it)

    walk(mod_json)
    return out


def _collect_module_local_nonparam_names(mod_json):
    """Collect direct non-parameter declaration names in a ModuleDeclaration JSON."""
    names = set()
    if not isinstance(mod_json, dict):
        return names
    hdr = mod_json.get("header")
    if isinstance(hdr, dict):
        plist = hdr.get("ports")
        if isinstance(plist, dict):
            pk = plist.get("kind", "")
            for p in (plist.get("ports") or ()):
                if not isinstance(p, dict) or p.get("kind") == "Comma":
                    continue
                ppk = p.get("kind", "")
                if pk == "AnsiPortList":
                    if ppk in ("ImplicitAnsiPort", "ExplicitAnsiPort", "InterfacePort"):
                        dcl = p.get("declarator")
                        nm = get_text_safe(dcl.get("name")) if isinstance(dcl, dict) else ""
                        if not nm:
                            nm = get_text_safe(p.get("name"))
                        if nm:
                            names.add(nm)
                elif pk == "NonAnsiPortList":
                    ex = p.get("expr") if ppk == "NonAnsiPort" else p
                    if isinstance(ex, dict):
                        nm = get_text_safe(ex.get("identifier") if ex.get("kind") == "IdentifierName" else ex.get("name"))
                        if nm:
                            names.add(nm)
    for m in (mod_json.get("members") or ()):
        if not isinstance(m, dict):
            continue
        mk = m.get("kind", "")
        if mk in ("DataDeclaration", "NetDeclaration", "PortDeclaration", "GenvarDeclaration"):
            ty = (m.get("header") or {}).get("dataType") if mk == "PortDeclaration" else m.get("type")
            names.update(_collect_enum_member_names(ty))
            for d in (m.get("declarators") or ()):
                if isinstance(d, dict) and d.get("kind") != "Comma":
                    nm = get_text_safe(d.get("name"))
                    if nm:
                        names.add(nm)
        elif mk == "TypedefDeclaration":
            nm = get_text_safe(m.get("name"))
            if nm:
                names.add(nm)
            names.update(_collect_enum_member_names(m.get("type")))
        elif mk in ("FunctionDeclaration", "TaskDeclaration"):
            nm = get_text_safe((m.get("prototype") or {}).get("name")) or get_text_safe(m.get("name"))
            if nm:
                names.add(nm)
    return names


def extract_param_values(mod_json, overrides=None, skip_keys=None, scope_defaults=None):
    """Walk a ModuleDeclaration and capture {param_name: int_value} for parameters
    whose default is a statically evaluable integer. Useful for unrolling loops
    whose bounds reference parameters."""
    params = dict(overrides) if overrides else {}
    override_keys = set(params.keys())
    _skip = set(skip_keys) if skip_keys else set()
    if scope_defaults:
        _own_decl_names = set()
        def _collect_own_names(n):
            if isinstance(n, dict):
                kind = n.get("kind", "")
                if kind in _PARAM_WALK_SKIP_KINDS:
                    return
                if "Parameter" in kind and "Declaration" in kind:
                    for d in n.get("declarators", []) or []:
                        if isinstance(d, dict):
                            nm = get_text_safe(d.get("name"))
                            if nm:
                                _own_decl_names.add(nm)
                    return
                for kk, v in n.items():
                    if kk != "trivia" and isinstance(v, (dict, list)):
                        _collect_own_names(v)
            elif isinstance(n, list):
                for i in n:
                    if isinstance(i, (dict, list)):
                        _collect_own_names(i)
        _collect_own_names(mod_json)
        eval_env = {k: v for k, v in scope_defaults.items() if k not in _own_decl_names}
        eval_env.update(params)
    else:
        eval_env = params
    def walk(n):
        if isinstance(n, dict):
            kind = n.get("kind", "")
            if kind in _PARAM_WALK_SKIP_KINDS:
                return
            if "Parameter" in kind and "Declaration" in kind:
                for d in n.get("declarators", []) or []:
                    if isinstance(d, dict):
                        nm = get_text_safe(d.get("name"))
                        if nm in override_keys or nm in _skip:
                            continue
                        init = d.get("initializer")
                        if isinstance(init, dict) and init.get("kind") == "EqualsValueClause":
                            init = init.get("expr", {})
                        if nm and isinstance(init, dict):
                            val = _apply_param_decl_type(_eval_const_int(init, eval_env), n.get("type"), eval_env)
                            if val is not None:
                                params[nm] = val
                                if eval_env is not params:
                                    eval_env[nm] = val
                            elif not _skip:
                                # m2 (one-shot): unresolvable parameter -> any
                                # loop bounded by it will not unroll (the
                                # slli_* known-fail family). Never silent.
                                _psig_warn_once(("param-unresolved", nm),
                                                f"parameter {nm!r} initializer is not "
                                                f"const-resolvable -> loops bounded by "
                                                f"it will NOT unroll")
                                # W23-C, keying REVISED W24-C (hygiene C.i):
                                # recorded UNCONDITIONALLY, independent of
                                # _psig_warn_once's name-only dedup above --
                                # keyed (module, name) so the census can name
                                # every module a same-named unresolvable
                                # parameter recurs in, not just the first;
                                # `events` counts every VISIT of that SAME
                                # pair (first init/reason text kept -- the
                                # declarator's text does not change between
                                # visits of the same pair).
                                _pu_key = (fo4_state._CUR_MODULE[0] or "?", nm)
                                _pu_rec = fo4_state._PARAM_UNRESOLVED.get(_pu_key)
                                if _pu_rec is None:
                                    fo4_state._PARAM_UNRESOLVED[_pu_key] = {
                                        "events": 1,
                                        "init": _syntax_text(init),
                                        "reason": _param_unresolved_reason(init),
                                        # W25-C: this walker only ever
                                        # reaches the module-HEADER
                                        # #(parameter ...) list -- see
                                        # _census_scan_wrapper_params below
                                        # for the body/package sibling.
                                        "kind": "header",
                                    }
                                else:
                                    _pu_rec["events"] += 1
                return
            for kk, v in n.items():
                if kk != "trivia" and isinstance(v, (dict, list)):
                    walk(v)
        elif isinstance(n, list):
            for i in n:
                if isinstance(i, (dict, list)):
                    walk(i)
    walk(mod_json)
    return params


def _census_scan_wrapper_params(mod_json, kind, header_pmap):
    """W25-C (ledger 47.2 part C): CENSUS-ONLY sibling of
    extract_param_values. That walker matches the ParameterDeclaration
    module-HEADER wrapper only: a module BODY `parameter`/`localparam`
    (or ANY package-level `parameter`/`localparam`) sits one level down,
    under a ParameterDeclarationStatement wrapper that carries no
    declarators of its own -- extract_param_values' `return` at the
    "Parameter" + "Declaration" substring match kills recursion into it,
    so those declarators can never become a census pair. This function
    descends the SAME wrapper node and records the same shape into
    fo4_state._PARAM_UNRESOLVED for declarators whose initializer the
    text fold ALSO cannot evaluate.

    DIAGNOSTIC ONLY, by construction: it builds its own throwaway `local`
    dict (seeded read-only from `header_pmap` -- the module/package's
    already-resolved header parameters -- so a body localparam that only
    depends on a header parameter is not reported as a false survivor),
    and that dict is never returned, never merged into the caller's
    pmap, never passed to loop-bound folding, and never written into
    fo4_state._R3_PARAMS or fo4_state._GLOBAL_PARAM_VALUES -- this
    function has no reference to any of those three, so it cannot feed
    them even by accident. `kind` is "body" when `mod_json` is a module
    tree (fo4_state._CUR_MODULE[0] names the module) or "package" when
    it is a package tree (fo4_state._CUR_MODULE[0] names the package --
    W25 fresh-context verification round item 4a: previously the shared
    reserved literal "<packages>" for every package, which merged two
    different packages' same-named unresolvable localparams into one
    census pair; cli.py now stamps the package's own name instead)."""
    local = dict(header_pmap or {})

    def scan_wrapper(wrapper):
        def walk(n):
            if isinstance(n, dict):
                if n.get("kind") == "ParameterDeclaration":
                    for d in n.get("declarators", []) or []:
                        if isinstance(d, dict):
                            nm = get_text_safe(d.get("name"))
                            init = d.get("initializer")
                            if isinstance(init, dict) and init.get("kind") == "EqualsValueClause":
                                init = init.get("expr", {})
                            if nm and isinstance(init, dict):
                                val = _eval_const_int(init, local)
                                if val is not None:
                                    local[nm] = val
                                else:
                                    _pu_key = (fo4_state._CUR_MODULE[0] or "?", nm)
                                    _pu_rec = fo4_state._PARAM_UNRESOLVED.get(_pu_key)
                                    if _pu_rec is None:
                                        fo4_state._PARAM_UNRESOLVED[_pu_key] = {
                                            "events": 1,
                                            "init": _syntax_text(init),
                                            "reason": _param_unresolved_reason(init),
                                            "kind": kind,
                                        }
                                    else:
                                        _pu_rec["events"] += 1
                    return
                for v in n.values(): walk(v)
            elif isinstance(n, list):
                for i in n: walk(i)
        walk(wrapper)

    def find_wrappers(n):
        if isinstance(n, dict):
            if n.get("kind") == "ParameterDeclarationStatement":
                scan_wrapper(n)
                return
            for v in n.values(): find_wrappers(v)
        elif isinstance(n, list):
            for i in n: find_wrappers(i)
    find_wrappers(mod_json)


def _last_assign_rhs_to(items, target):
    """RHS of the LAST assignment whose lvalue is `target`, scanning the whole
    body (descending into block wrappers). Used to recover the return value of
    a function that uses the SystemVerilog implicit-return idiom
    (`funcname = expr;`) instead of a `return` statement. Returns None if the
    name is never assigned."""
    result = [None]
    def walk(node):
        if isinstance(node, dict):
            k = node.get("kind", "")
            if k == "FunctionDeclaration":
                return  # don't cross into a nested function's body
            expr = node.get("expr") if k == "ExpressionStatement" else (
                node if (k == "AssignmentExpression" or k in _COMPOUND_ASSIGN_OPS) else None)
            if isinstance(expr, dict) and (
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
            items = [items] if isinstance(items, dict) else []
        for it in items:
            if not isinstance(it, dict): continue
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
    if not isinstance(src, dict) or not isinstance(dst, dict):
        return dst
    dunders = {k: v for k, v in src.items() if k in _PROPAGATED_DUNDERS}
    if not dunders:
        return dst
    out = dict(dst)
    out.update(dunders)
    return out


def _packed_dims_product(dims_node, const_map):
    """Return product of packed RangeDimensionSpecifier widths, or None when unresolved."""
    if not dims_node:
        return 1
    mult = 1
    for dim in dims_node:
        if not isinstance(dim, dict):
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


def _named_type_packed_selectors(type_node):
    """Return packed selector AST nodes embedded inside a NamedType's IdentifierSelectName."""
    if not isinstance(type_node, dict) or type_node.get("kind") != "NamedType":
        return []
    nm = type_node.get("name")
    while isinstance(nm, dict) and nm.get("kind") in ("ScopedName", "ClassScopedName"):
        nm = nm.get("right")
    if isinstance(nm, dict) and nm.get("kind") == "IdentifierSelectName":
        return [s for s in (nm.get("selectors") or ()) if isinstance(s, dict)]
    return []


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
    if _depth > 8 or not isinstance(type_node, dict):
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
        tname = _r3_type_name(type_node)
        mult = _packed_dims_product(dims, const_map)
        smult = _packed_selectors_product(_named_type_packed_selectors(type_node), const_map)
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
            if not isinstance(mem, dict):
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
    if not isinstance(node, dict) or not meta:
        return node
    dw, dt = meta
    if dw is None and dt is None:
        return node
    if (dw is None or node.get("__decl_width") == dw) and (dt is None or node.get("__decl_type") == dt):
        return node
    out = dict(node)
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
    return isinstance(node, dict) and (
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
                if isinstance(it, (dict, list)):
                    stack.append(it)
            continue
        if not isinstance(cur, dict):
            continue
        cid = id(cur)
        if cid in visited:
            continue
        visited.add(cid)
        ck = cur.get("kind", "")
        if ck in ("ElementSelect", "BitSelect"):
            inner = cur.get("expr") or cur.get("selector")
            if isinstance(inner, dict):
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
                if isinstance(ep, dict) and _eval_const_int(ep) is None:
                    out.append(ep)
        elif ck == "IdentifierSelectName":
            sels = cur.get("selectors")
            if isinstance(sels, list):
                stack.append(sels)
        elif ck in ("ScopedName", "ClassScopedName"):
            r = cur.get("right")
            l = cur.get("left")
            if isinstance(r, dict):
                stack.append(r)
            if isinstance(l, dict):
                stack.append(l)
        elif ck == "ElementSelectExpression":
            sel = cur.get("selector")
            if isinstance(sel, dict):
                stack.append(sel)
            base = cur.get("left") or cur.get("value") or cur.get("expr")
            if isinstance(base, dict):
                stack.append(base)
    return out


def _apply_select_to_expr(actual, subst_sels, template_node, share_refs):
    """Apply substituted selectors to `actual` when replacing an IdentifierSelectName base."""
    if not isinstance(actual, dict):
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
        _res = {"kind": "ArtificialCoverMax", "arms": new_arms}
        if actual.get("loop_conds"):
            _res["loop_conds"] = actual["loop_conds"]
        return _copy_dunders(actual, _res)
    base_val = actual if share_refs else copy.deepcopy(actual)
    return _copy_dunders(actual, {
        "kind": "ArtificialExprSelect",
        "expr": base_val,
        "selectors": subst_sels,
    })


def _extract_member_tag_and_sels(right_node):
    """Extract (dotted_member_tag, selector_list) from a member-position AST node."""
    if not isinstance(right_node, dict):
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
    if not isinstance(new_left, dict):
        return new_left
    lk = new_left.get("kind", "")
    if lk in _PLAIN_NAME_KINDS and allow_plain_scoped:
        if is_member_access:
            out = dict(template_node)
            for key in ("value", "expression", "expr", "left"):
                if key in out:
                    out[key] = new_left
                    break
            if isinstance(new_right, dict):
                out["name"] = copy.deepcopy(new_right)
            return out
        out = dict(template_node)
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
        _res = {"kind": "ArtificialCoverMax", "arms": new_arms}
        if new_left.get("loop_conds"):
            _res["loop_conds"] = new_left["loop_conds"]
        return _copy_dunders(new_left, _res)
    if lk == "InlinedStructReturn":
        m_tag, m_sels = _extract_member_tag_and_sels(new_right)
        fields = new_left.get("fields") or {}
        full_m = get_node_name(new_right) if isinstance(new_right, dict) else ""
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
                    sub_isr = {
                        "kind": "InlinedStructReturn",
                        "base": f"{new_left.get('base', '')}.{m_tag}",
                        "fields": sub_dot,
                    }
                    if isinstance(base_e, dict):
                        sub_isr["base_expr"] = _project_dotted_member(base_e, m_tag, share_refs)
                    out_sub = _copy_dunders(new_left, sub_isr)
                    if out_sub is sub_isr:
                        out_sub = dict(sub_isr)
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
                        if isinstance(base_e, dict):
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
        if (m_tag and "." not in m_tag and isinstance(pat, dict)
                and pat.get("kind") == "StructuredAssignmentPattern"):
            for item in (pat.get("items") or ()):
                if not isinstance(item, dict) or item.get("kind") != "AssignmentPatternItem":
                    continue
                k_node = item.get("key")
                k_txt = get_text_safe(k_node.get("identifier", {})) if isinstance(k_node, dict) else ""
                if k_txt == m_tag and isinstance(item.get("expr"), dict):
                    fval = item["expr"]
                    if m_sels:
                        return _copy_dunders(new_left, _apply_select_to_expr(fval, m_sels, new_right, share_refs))
                    return _copy_dunders(new_left, fval if share_refs else copy.deepcopy(fval))
    m_tag, m_sels = _extract_member_tag_and_sels(new_right)
    if lk == "ArtificialExprMember" and not new_left.get("selectors"):
        prev_tag = (new_left.get("member_tag") or {}).get("text", "")
        combined_tag = f"{prev_tag}.{m_tag}" if (prev_tag and m_tag) else (prev_tag or m_tag)
        inner_e = new_left.get("expr")
        res = {
            "kind": "ArtificialExprMember",
            "expr": inner_e if share_refs else copy.deepcopy(inner_e),
            "member_tag": {"kind": "ArtificialTag", "text": combined_tag},
        }
        if m_sels:
            res["selectors"] = m_sels
        return _copy_dunders(new_left, res)
    base_val = new_left if share_refs else copy.deepcopy(new_left)
    res = {
        "kind": "ArtificialExprMember",
        "expr": base_val,
        "member_tag": {"kind": "ArtificialTag", "text": m_tag},
    }
    if m_sels:
        res["selectors"] = m_sels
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
    if not isinstance(node, dict): return node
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
        if isinstance(cur, dict):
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
                if isinstance(v, (dict, list)):
                    stack.append(v)
        elif isinstance(cur, list):
            seen.add(cid)
            for it in cur:
                if isinstance(it, (dict, list)):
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
    if not isinstance(node, dict):
        return False
    if id(node) in nc_set:
        return True
    frames = [(0, node)]
    res_stack = []
    seen = set()
    while frames:
        st, cur = frames.pop()
        if st == 0:
            if not isinstance(cur, dict):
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
                if len(conds) == 1 and isinstance(conds[0], dict):
                    frames.append((1, (cur, cid, "any", 1)))
                    frames.append((0, conds[0]))
                else:
                    res_stack.append(False)
            elif k == "ConditionalExpression":
                frames.append((1, (cur, cid, "cond", 3)))
                frames.append((0, cur.get("right")))
                frames.append((0, cur.get("left")))
                frames.append((0, cur.get("predicate")))
            elif isinstance(cur.get("operand"), dict) and cur.get("left") is None and cur.get("right") is None:
                frames.append((1, (cur, cid, "any", 1)))
                frames.append((0, cur.get("operand")))
            elif isinstance(cur.get("left"), dict) and isinstance(cur.get("right"), dict):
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
    if not isinstance(lhs, dict):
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
        if isinstance(lhs.get("left"), dict):
            out["left"] = _resolve_lhs_target(lhs["left"], var_map, share_refs=share_refs, nonfold_ids=nonfold_ids)
        if isinstance(lhs.get("right"), dict):
            out["right"] = _member_position_guard(lhs["right"], var_map, share_refs=share_refs, nonfold_ids=nonfold_ids)
        return out
    if lk == "MemberAccessExpression":
        out = dict(lhs)
        for key in ("value", "expression", "expr", "left"):
            if key in out and isinstance(out[key], dict):
                out[key] = _resolve_lhs_target(out[key], var_map, share_refs=share_refs, nonfold_ids=nonfold_ids)
                break
        return out
    if lk == "ConcatenationExpression":
        out = dict(lhs)
        out["expressions"] = [
            _resolve_lhs_target(e, var_map, share_refs=share_refs, nonfold_ids=nonfold_ids)
            if isinstance(e, dict) else e
            for e in (lhs.get("expressions") or ())
        ]
        return out
    if lk == "ParenthesizedExpression":
        out = dict(lhs)
        for key in ("expression", "expr"):
            if key in out and isinstance(out[key], dict):
                out[key] = _resolve_lhs_target(out[key], var_map, share_refs=share_refs, nonfold_ids=nonfold_ids)
                break
        return out
    return lhs


def _extract_lhs_targets(lhs_sub):
    """Return ordered unique assignment target names for simple or concatenated LHS."""
    out = []
    seen = set()

    def _walk(cur):
        if not isinstance(cur, dict):
            return
        ck = cur.get("kind", "")
        if ck == "Comma":
            return
        if ck == "ParenthesizedExpression":
            inner = cur.get("expression") or cur.get("expr")
            if isinstance(inner, dict):
                _walk(inner)
            return
        if ck == "ConcatenationExpression":
            for el in cur.get("expressions") or ():
                if isinstance(el, dict):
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
        if not isinstance(s, dict):
            continue
        inner = s.get("selector", s) if s.get("kind") == "ElementSelect" else s
        if isinstance(inner, dict) and inner.get("kind", "") in _RANGE_SELECT_KINDS:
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
    out = dict(node)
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
        if share_refs or not isinstance(val, dict):
            return val
        vk = val.get("kind")
        if vk == "IdentifierName" and len(val) == 2 and isinstance(val.get("identifier"), dict):
            return {"kind": "IdentifierName", "identifier": dict(val["identifier"])}
        if vk in ("IntegerLiteralExpression", "IntegerVectorExpression") and len(val) <= 3:
            if all(not isinstance(fv, list) for fv in val.values()):
                return {fk: (dict(fv) if isinstance(fv, dict) else fv) for fk, fv in val.items()}
        return copy.deepcopy(val)
    _mem_meta = None
    if isinstance(val, dict) and val.get("kind") == "ArtificialExprMember" and not val.get("selectors"):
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
        isr = {"kind": "InlinedStructReturn", "base": key, "fields": fields}
        if isinstance(val, dict) and not val.get("__uninit_decl"):
            isr["base_expr"] = val if share_refs else copy.deepcopy(val)
        res = _copy_dunders(val, isr)
        return _replace_decl_dunders(res, *_mem_meta) if _mem_meta is not None else res
    sub_vals = [
        var_map[sk] if share_refs else copy.deepcopy(var_map[sk])
        for sk in sorted(dot_keys + brk_keys)
    ]
    if isinstance(val, dict) and val.get("__uninit_decl"):
        if len(sub_vals) == 1:
            return _copy_dunders(val, sub_vals[0])
        res = _copy_dunders(val, {"kind": "ArtificialCoverMax", "arms": sub_vals})
        return _replace_decl_dunders(res, *_mem_meta) if _mem_meta is not None else res
    base = val if share_refs else copy.deepcopy(val)
    res = _copy_dunders(val, {"kind": "ArtificialCoverMax", "arms": [base] + sub_vals})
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
    for p_nm in _parent_prefixes(full_key):
        if p_nm not in var_map:
            continue
        if not (full_key.startswith(p_nm + ".") or full_key.startswith(p_nm + "[")):
            continue
        p_val = var_map[p_nm]
        if not isinstance(p_val, dict):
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
    return _copy_dunders(val, {
        "kind": "ArtificialCoverMax",
        "arms": [base_expr] + sib_vals,
        # Distinct tag per read key so c[0]^c[1] does not GF(2)-cancel while c[0]^c[0] still does.
        "slot_tag": {"kind": "ArtificialTag", "text": cand},
    })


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
            return _copy_dunders(val, {
                "kind": "ArtificialCoverMax",
                "arms": [base_expr] + sib_vals,
                "slot_tag": {"kind": "ArtificialTag", "text": full_key},
            })
    return base_expr


def _is_nonfold(n, nonfold_ids):
    return isinstance(n, dict) and (
        n.get("kind", "") in _NEVER_FOLD_KINDS
        or (nonfold_ids is not None and id(n) in nonfold_ids)
    )


def _collect_var_subtree_ids(node, var_names, nonfold_ids=None):
    """Collect ids of subtrees containing any ident in `var_names` or pending constant folds."""
    if not isinstance(node, (dict, list)) or not var_names:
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
            if isinstance(cur, dict):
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
                    if isinstance(expr, dict) and not _is_canon_int_lit(expr) and not _is_nonfold(cur, nonfold_ids):
                        hit = True
                elif ck in _RANGE_SELECT_KINDS:
                    if not _is_nonfold(cur, nonfold_ids):
                        for side in ("left", "right"):
                            ep = cur.get(side)
                            if isinstance(ep, dict) and not _is_canon_int_lit(ep):
                                hit = True
                                break
                elif (ck != "CastExpression"
                      and isinstance(cur.get("left"), dict)
                      and isinstance(cur.get("right"), dict)
                      and not _is_nonfold(cur, nonfold_ids)
                      and _eval_const_int(cur) is not None):
                    hit = True
                elif (ck in ("ParenthesizedExpression", "UnaryExpression", "ConditionalPredicate")
                      and not _is_nonfold(cur, nonfold_ids)
                      and _eval_const_int(cur) is not None):
                    hit = True
                ch = [
                    vv for kk, vv in cur.items()
                    if kk not in _SUBST_SKIP_KEYS and isinstance(vv, (dict, list))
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
                ch = [it for it in cur if isinstance(it, (dict, list))]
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
    if not isinstance(node, dict): return node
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
            isinstance(sep_node, dict) and (
                sep_node.get("text") == "::" or sep_node.get("kind") == "DoubleColon"
            )
        )
        if not is_scope_res and isinstance(node.get("left"), dict) and isinstance(node.get("right"), dict):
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
            if isinstance(sub_right, dict) and sub_right.get("kind") == "IdentifierSelectName":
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
                            cover = _copy_dunders(b_val, {"kind": "ArtificialCoverMax", "arms": [base_v] + sub_vals})
                            res = _apply_select_to_expr(cover, r_sels, sub_right, share_refs)
                            if isinstance(res, dict):
                                mux_w, arr_dims = _array_select_mux_info(sub_keys, r_sels, b_val.get("__decl_dims") or () if isinstance(b_val, dict) else ())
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
                                cover = _copy_dunders(b_val, {"kind": "ArtificialCoverMax", "arms": [base_v] + sub_vals})
                                return _apply_select_to_expr(cover, r_sels, sub_right, share_refs)
                        return _apply_select_to_expr(b_val, r_sels, sub_right, share_refs)
            _base_isel = lhs_view
            _prefix_tags = []
            while isinstance(_base_isel, dict) and _base_isel.get("kind") == "ScopedName":
                _bl = _base_isel.get("left")
                _br = _base_isel.get("right")
                _pt, _ps = _extract_member_tag_and_sels(_br)
                if _ps:
                    _base_isel = None
                    break
                if _pt:
                    _prefix_tags.append(_pt)
                _base_isel = _bl
            if isinstance(_base_isel, dict) and _base_isel.get("kind") == "IdentifierSelectName":
                b_nm = get_text_safe(_base_isel.get("identifier", {}))
                b_sels = list(_base_isel.get("selectors") or ())
                b_val = var_map.get(b_nm)
                if (b_nm and isinstance(b_val, dict) and b_val.get("__uninit_decl")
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
                        cover = arms[0] if len(arms) == 1 else {"kind": "ArtificialCoverMax", "arms": arms}
                        res = _copy_dunders(b_val, {
                            "kind": "ArtificialExprSelect",
                            "expr": cover,
                            "selectors": b_sels,
                        })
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
                            _mnode = {
                                "kind": "ArtificialExprMember",
                                "expr": res,
                                "member_tag": {"kind": "Identifier", "text": full_r_tag},
                                "__decl_type": _elem_t,
                            }
                            if r_sels:
                                _mnode["selectors"] = list(r_sels)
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
                for p_nm in _parent_prefixes(full_key):
                    if p_nm not in var_map:
                        continue
                    p_val = var_map[p_nm]
                    if isinstance(p_val, dict) and p_val.get("__uninit_decl"):
                        if isinstance(sub_right, dict) and sub_right.get("kind") == "IdentifierSelectName" and left_key:
                            r_ident = get_text_safe(sub_right.get("identifier", {}))
                            r_sels = list(sub_right.get("selectors") or ())
                            if r_ident and (_extract_nonconst_sel_exprs(r_sels) or _selector_has_range(r_sels)):
                                base_mem = f"{left_key}.{r_ident}"
                                mem_brks = sorted(k for k in var_map if k.startswith(base_mem + "["))
                                if mem_brks:
                                    arms = [var_map[sk] if share_refs else copy.deepcopy(var_map[sk]) for sk in mem_brks]
                                    cover = arms[0] if len(arms) == 1 else {"kind": "ArtificialCoverMax", "arms": arms}
                                    res = _copy_dunders(p_val, {
                                        "kind": "ArtificialExprSelect",
                                        "expr": cover,
                                        "selectors": r_sels,
                                    })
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
                            res_isr = _copy_dunders(p_val, {"kind": "InlinedStructReturn", "base": full_key, "fields": fields})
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
                            return _copy_dunders(p_val, arms[0] if len(arms) == 1 else {"kind": "ArtificialCoverMax", "arms": arms})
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
                        if isinstance(sub_right, dict) and sub_right.get("kind") == "IdentifierSelectName":
                            r_ident = get_text_safe(sub_right.get("identifier", {}))
                            r_sels = list(sub_right.get("selectors") or ())
                            if r_ident:
                                base_mem = f"{left_key}.{r_ident}"
                                sub_keys = sorted(k for k in var_map if k.startswith(base_mem + "["))
                                if sub_keys:
                                    if _extract_nonconst_sel_exprs(r_sels):
                                        sub_vals = [var_map[sk] if share_refs else copy.deepcopy(var_map[sk]) for sk in sub_keys]
                                        cover = _copy_dunders(p_val, {"kind": "ArtificialCoverMax", "arms": [mem_expr] + sub_vals})
                                        return _with_newer_sub_keys(full_key, cover, var_map, share_refs)
                                    ov_keys = _overlapping_local_sub_keys(full_key, sub_keys) if full_key else []
                                    if ov_keys:
                                        sub_vals = [var_map[sk] if share_refs else copy.deepcopy(var_map[sk]) for sk in ov_keys]
                                        cover = _copy_dunders(p_val, {"kind": "ArtificialCoverMax", "arms": [mem_expr] + sub_vals})
                                        return _with_newer_sub_keys(full_key, cover, var_map, share_refs)
                        return _merge_scoped_local_siblings(full_key, left_key, mem_expr, var_map, share_refs)
                    else:
                        break
        out = None if cow else {}
        for k, v in node.items():
            if k == "right":
                nv = _member_position_guard(v, var_map, share_refs=share_refs, nonfold_ids=nonfold_ids) if isinstance(v, dict) else v
            elif is_scope_res and k == "left":
                nv = v if cow else (copy.deepcopy(v) if isinstance(v, dict) else v)
            elif cow and k in _SUBST_SKIP_KEYS:
                nv = v
            elif isinstance(v, dict):
                nv = _substitute_idents(v, var_map, share_refs=share_refs, nonfold_ids=nonfold_ids, _has_brk_keys=_has_brk_keys, cow=cow, target_ids=target_ids, _has_sub_keys=_has_sub_keys)
            elif isinstance(v, list):
                _nl = None
                for _li, _it in enumerate(v):
                    if isinstance(_it, dict):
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
                out = dict(node)
            if out is not None:
                out[k] = nv
        if out is None:
            return node
        if not is_scope_res:
            new_left = out.get("left")
            if isinstance(new_left, dict) and (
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
            elif isinstance(v, dict):
                if k in ("value", "expression", "expr", "left") and base_key is None:
                    base_key = k
                nv = _substitute_idents(v, var_map, share_refs=share_refs, nonfold_ids=nonfold_ids, _has_brk_keys=_has_brk_keys, cow=cow, target_ids=target_ids, _has_sub_keys=_has_sub_keys)
            elif isinstance(v, list):
                _nl = None
                for _li, _it in enumerate(v):
                    if isinstance(_it, dict):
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
                out = dict(node)
            if out is not None:
                out[k] = nv
        if out is None:
            return node
        if base_key is not None:
            new_base = out.get(base_key)
            if isinstance(new_base, dict) and (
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
                if share_refs or not isinstance(val, dict):
                    return val
                vk = val.get("kind")
                if vk == "IdentifierName" and len(val) == 2 and isinstance(val.get("identifier"), dict):
                    return {"kind": "IdentifierName", "identifier": dict(val["identifier"])}
                if vk in ("IntegerLiteralExpression", "IntegerVectorExpression") and len(val) <= 3:
                    if all(not isinstance(fv, list) for fv in val.values()):
                        return {fk: (dict(fv) if isinstance(fv, dict) else fv) for fk, fv in val.items()}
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
                        merged = {"kind": "ArtificialCoverMax", "arms": [base_v] + sub_vals}
                        if sib_keys:
                            merged["slot_tag"] = {"kind": "ArtificialTag", "text": cand}
                        return _apply_select_to_expr(merged, tail_sels, node, share_refs)
                    return _apply_select_to_expr(v, tail_sels, node, share_refs)
        if nm in var_map:
            val = var_map[nm]
            if isinstance(val, dict) and val.get("__uninit_decl"):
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
                            return _copy_dunders(val, {"kind": "InlinedStructReturn", "base": full_cand, "fields": fields})
                        if dot_subs or brk_subs:
                            arms = [
                                var_map[sk] if share_refs else copy.deepcopy(var_map[sk])
                                for sk in sorted(dot_subs + brk_subs)
                            ]
                            return _copy_dunders(val, arms[0] if len(arms) == 1 else {"kind": "ArtificialCoverMax", "arms": arms})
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
                    cover = arms[0] if len(arms) == 1 else {"kind": "ArtificialCoverMax", "arms": arms}
                    res = _copy_dunders(val, {
                        "kind": "ArtificialExprSelect",
                        "expr": cover,
                        "selectors": subst_sels,
                    })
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
                    cover = _copy_dunders(val, {"kind": "ArtificialCoverMax", "arms": [base_v] + sub_vals})
                    res = _apply_select_to_expr(cover, subst_sels, node, share_refs)
                    if sub_keys and isinstance(res, dict):
                        mux_w, arr_dims = _array_select_mux_info(sub_keys, subst_sels, val.get("__decl_dims") or () if isinstance(val, dict) else ())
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
                    cover = _copy_dunders(val, {"kind": "ArtificialCoverMax", "arms": [base_v] + sub_vals})
                    return _apply_select_to_expr(cover, subst_sels, node, share_refs)
            return _apply_select_to_expr(val, subst_sels, node, share_refs)
        return node if (cow and not _sels_changed) else {**node, "selectors": subst_sels}
    out = None if cow else {}
    changed = False
    for k, v in node.items():
        if cow and k in _SUBST_SKIP_KEYS:
            if out is not None:
                out[k] = v
        elif isinstance(v, dict):
            nv = _substitute_idents(v, var_map, share_refs=share_refs, nonfold_ids=nonfold_ids, _has_brk_keys=_has_brk_keys, cow=cow, target_ids=target_ids, _has_sub_keys=_has_sub_keys)
            if nv is not v:
                changed = True
                if out is None:
                    out = dict(node)
            if out is not None:
                out[k] = nv
        elif isinstance(v, list):
            nl = None
            for _li, _it in enumerate(v):
                if isinstance(_it, dict):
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
                    out = dict(node)
                out[k] = nl
            elif out is not None:
                out[k] = v
        else:
            if out is not None:
                out[k] = v
    if kind == "BitSelect":
        if out is None:
            _expr = node.get("expr")
            if not isinstance(_expr, dict) or _is_canon_int_lit(_expr) or _is_nonfold(node, nonfold_ids):
                return node
            _fpi = _fast_plain_lit_info(_expr) if ("__orig_src" not in _expr and "__folded_sym" not in _expr) else None
            _folded = _fpi[0] if _fpi is not None else eval_const_sv_cond(_expr)
            if _folded is None:
                if nonfold_ids is not None:
                    nonfold_ids[id(node)] = node
                return node
            _lit = _int_literal_node(_folded)
            for _dk, _dv in _expr.items():
                if _dk.startswith("__"):
                    _lit[_dk] = _dv
            out = dict(node)
            out["expr"] = _lit
            return out
        _expr = out.get("expr")
        if isinstance(_expr, dict):
            _orig = node.get("expr")
            if _is_canon_int_lit(_expr) and "__folded_sym" not in _expr:
                return out
            _fpi = _fast_plain_lit_info(_expr) if ("__orig_src" not in _expr and "__folded_sym" not in _expr) else None
            _folded = _fpi[0] if _fpi is not None else eval_const_sv_cond(_expr)
            if _folded is not None:
                _has_meta = ("__orig_src" in _expr or "__folded_sym" in _expr)
                _changed = _has_meta and (_expr is not _orig) and (
                    _expr.get("kind") != _orig.get("kind") or _canonical_ast(_expr) != _canonical_ast(_orig)
                )
                _lit = _int_literal_node(_folded)
                for _dk, _dv in _expr.items():
                    if _dk.startswith("__") and not (_changed and _dk in ("__orig_src", "__folded_sym")):
                        _lit[_dk] = _dv
                out["expr"] = _lit
        return out
    if kind in _RANGE_SELECT_KINDS:
        if out is None:
            if _is_nonfold(node, nonfold_ids):
                return node
            for _side in ("left", "right"):
                _ep = node.get(_side)
                if isinstance(_ep, dict) and not _is_canon_int_lit(_ep):
                    _fpi = _fast_plain_lit_info(_ep) if ("__orig_src" not in _ep and "__folded_sym" not in _ep) else None
                    _folded = _fpi[0] if _fpi is not None else eval_const_sv_cond(_ep)
                    if _folded is not None:
                        _lit = _int_literal_node(_folded)
                        for _dk, _dv in _ep.items():
                            if _dk.startswith("__"):
                                _lit[_dk] = _dv
                        if out is None:
                            out = dict(node)
                        out[_side] = _lit
            if out is None:
                if nonfold_ids is not None:
                    nonfold_ids[id(node)] = node
                return node
            return out
        for _side in ("left", "right"):
            _ep = out.get(_side)
            if isinstance(_ep, dict):
                _orig = node.get(_side)
                if _is_canon_int_lit(_ep) and "__folded_sym" not in _ep:
                    continue
                _fpi = _fast_plain_lit_info(_ep) if ("__orig_src" not in _ep and "__folded_sym" not in _ep) else None
                _folded = _fpi[0] if _fpi is not None else eval_const_sv_cond(_ep)
                if _folded is not None:
                    _has_meta = ("__orig_src" in _ep or "__folded_sym" in _ep)
                    _changed = _has_meta and (_ep is not _orig) and (
                        _ep.get("kind") != _orig.get("kind") or _canonical_ast(_ep) != _canonical_ast(_orig)
                    )
                    _lit = _int_literal_node(_folded)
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
        if (isinstance(_bexpr, dict)
                and isinstance(_sels, list) and len(_sels) == 1
                and isinstance(_sels[0], dict) and _sels[0].get("kind") == "ElementSelect"):
            _sel = _sels[0].get("selector")
            if isinstance(_sel, dict) and _sel.get("kind") == "BitSelect":
                _sexpr = _sel.get("expr")
                if (isinstance(_sexpr, dict)
                        and "__orig_src" not in _bexpr and "__folded_sym" not in _bexpr
                        and "__orig_src" not in _sexpr and "__folded_sym" not in _sexpr):
                    _bi = _fast_plain_lit_info(_bexpr)
                    _ii = _fast_plain_lit_info(_sexpr)
                    if _bi is not None and _ii is not None:
                        _bval, _bw, _ = _bi
                        _idx = _ii[0]
                        if _idx >= 0 and (_bw is None or _idx < _bw):
                            _bu = (_bval & ((1 << _bw) - 1)) if _bval < 0 else _bval
                            return _typed_int_literal_node((_bu >> _idx) & 1, (1, False))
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
                        return _typed_int_literal_node(1, (1, False))
                    if _ltxt == "1'd1":
                        return _typed_int_literal_node(0, (1, False))
        elif _okind in ("LogicalAndExpression", "BinaryExpression"):
            _ot = _tgt.get("operatorToken")
            if isinstance(_ot, dict) and _ot.get("text") == "&&":
                _al = _tgt.get("left")
                _ar = _tgt.get("right")
                if isinstance(_al, dict) and isinstance(_ar, dict):
                    if (_ar.get("kind") == "IntegerLiteralExpression"
                            and "__orig_src" not in _ar and "__folded_sym" not in _ar
                            and isinstance(_ar.get("literal"), dict) and _ar["literal"].get("text") == "1'd1"
                            and _al.get("kind") in _ONE_BIT_LOGICAL_KINDS):
                        return _al
                    if (_al.get("kind") == "IntegerLiteralExpression"
                            and "__orig_src" not in _al and "__folded_sym" not in _al
                            and isinstance(_al.get("literal"), dict) and _al["literal"].get("text") == "1'd1"
                            and _ar.get("kind") in _ONE_BIT_LOGICAL_KINDS):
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
            and isinstance(_oleft, dict)
            and isinstance(_oright, dict)):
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
            _lit = _int_literal_node(_folded)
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
        elif isinstance(_tgt.get("operand"), dict) and _oleft is None and _oright is None:
            if _is_nonfold(_tgt.get("operand"), nonfold_ids):
                nonfold_ids[id(_tgt)] = _tgt
        elif _okind == "ConditionalPredicate":
            _conds = _tgt.get("conditions") or ()
            if len(_conds) == 1 and _is_nonfold(_conds[0], nonfold_ids):
                nonfold_ids[id(_tgt)] = _tgt
    return _tgt


def _extract_step_value(step_node, loop_var, const_map=None):
    """W23-LOOPFORM: read ONE for-loop step expression's signed per-iteration
    delta for `loop_var`. Live pyslang JSON kinds (probed on `lane--`,
    `k -= 2`, `j++`, `m += 3`, `p = p - 1`, `q = q + 2`; report has the raw
    dumps): PostincrementExpression / UnaryPreincrementExpression -> +1;
    PostdecrementExpression / UnaryPredecrementExpression -> -1;
    AddAssignmentExpression (`+= k`) -> +k; SubtractAssignmentExpression
    (`-= k`) -> -k (k via _eval_const_int); a plain AssignmentExpression
    whose rhs is `loop_var + k` / `loop_var - k` -> +/-k. Returns None for
    anything else (unrecognised kind, operand isn't `loop_var`, or k doesn't
    resolve) -- the caller must NOT unroll on a None.
    Uses get_base_name (a plain bare-IdentifierName reader), NOT
    extract_single_name/extract_signals: a for-loop induction variable is
    always a scalar identifier in the recognised forms, and extract_signals
    is one of refactor_gate.py's HOTSPOT_PIN call-count labels -- an
    indexed/struct step target (unsupported; falls through to None below,
    same as any other unrecognised form) must not silently inflate that
    pinned count."""
    if not isinstance(step_node, dict):
        return None
    sk = step_node.get("kind", "")
    if sk in ("PostincrementExpression", "UnaryPreincrementExpression"):
        return 1 if get_base_name(step_node.get("operand", {})) == loop_var else None
    if sk in ("PostdecrementExpression", "UnaryPredecrementExpression"):
        return -1 if get_base_name(step_node.get("operand", {})) == loop_var else None
    if sk in ("AddAssignmentExpression", "SubtractAssignmentExpression"):
        if get_base_name(step_node.get("left", {})) != loop_var:
            return None
        k = _eval_const_int(step_node.get("right"), const_map)
        if k is None: return None
        return k if sk == "AddAssignmentExpression" else -k
    if sk == "AssignmentExpression":
        if get_base_name(step_node.get("left", {})) != loop_var:
            return None
        rhs = step_node.get("right", {})
        if not isinstance(rhs, dict): return None
        rk = rhs.get("kind", "")
        if rk not in ("AddExpression", "SubtractExpression"): return None
        if get_base_name(rhs.get("left", {})) != loop_var: return None
        k = _eval_const_int(rhs.get("right"), const_map)
        if k is None: return None
        return k if rk == "AddExpression" else -k
    return None


def _extract_loop_step(steps_field, loop_var, const_map=None):
    """W23-LOOPFORM: resolve the per-iteration step for `loop_var` from a
    ForLoopStatement's `steps` LIST or a LoopGenerate's `iterationExpr`
    SINGLE node (both shapes accepted -- probed: ForLoopStatement carries a
    list because C-style for allows comma-separated steps; LoopGenerate
    allows only one genvar, so it is a bare node). Returns (step, note):
      steps_field absent/empty (`for(;cond;)`) -> (1, "empty-step"): the
        LEGACY hard-coded `i += 1` is kept EXACTLY as before (V1c, no golden
        may change) -- "empty-step" is a LOUD marker, not a decline.
      a resolved step of exactly 0 (e.g. `i += 0`) -> (0, "step-zero").
      no entry resolves a step for `loop_var` -> (None, "unrecognised-step").
      otherwise -> (step, None)."""
    if not steps_field:
        return 1, "empty-step"
    items = steps_field if isinstance(steps_field, list) else [steps_field]
    for it in items:
        if isinstance(it, dict):
            v = _extract_step_value(it, loop_var, const_map)
            if v is not None:
                return (v, None) if v != 0 else (0, "step-zero")
    return None, "unrecognised-step"


def _step_reaches_bound(step, init_val, bound, cmp_op):
    """W23-LOOPFORM (V1a fix): validity of a RESOLVED, NONZERO `step` against
    `cmp_op`/`init_val`/`bound`. Returns None when reachable (safe to
    unroll), else a decline reason: 'wrong-direction' (the step's SIGN
    cannot move `init_val` toward `bound` -- the silent-ascending-default
    bug: a `>=`/`>` loop advanced with a hard-coded +1 runs to the cap
    instead of the true descending trip count) or 'unreachable-bound'
    (only for `!=`: the right DIRECTION but `(bound - init_val) % step`
    is nonzero, so `i` steps past `bound` and never equals it --
    `for (int i=1; i!=4; i+=2)` is 1,3,5,7,...: never 4). A zero-trip loop
    (`init_val == bound`, ANY comparison) is always reachable -- 0 minted
    arms, the pre-loop value stands, exactly like `for(i=4;i<4;i++)`
    already does for the ordinary comparisons. Defensive only: callers
    filter step is None/0 and cmp_op is None via _extract_loop_step's
    `note` / the cmp_op resolution before ever reaching here.

    Round-3 fix: a header FALSE AT ENTRY (`i=3; i<=0; i--` or
    `i=0; i>3; i++`) is ALSO always reachable -- 0 iterations -- regardless
    of the step's sign. The old code only special-cased `init_val==bound`
    and otherwise ran the direction check unconditionally, so a step whose
    sign happened to disagree with the comparison operator (but which would
    never actually execute the body, because the header is false the very
    first time it is evaluated) was wrongly declined as 'wrong-direction'
    and billed a phantom Mux2:1. `_loop_continues` is the SAME predicate
    the four unrollers already use to decide whether to mint another
    iteration -- reusing it here keeps the accept/decline call and the
    unroll loop's own termination test byte-for-byte consistent."""
    if step is None or step == 0:
        return "step-zero"
    if cmp_op is None:
        return "unrecognised-cmp"
    if init_val == bound or not _loop_continues(init_val, bound, cmp_op):
        return None                    # zero-trip / header false at entry
    if cmp_op in ("<", "<="):
        return None if step > 0 else "wrong-direction"
    if cmp_op in (">", ">="):
        return None if step < 0 else "wrong-direction"
    if cmp_op == "!=":
        if step > 0:
            if bound < init_val: return "wrong-direction"
        else:
            if bound > init_val: return "wrong-direction"
        return None if (bound - init_val) % step == 0 else "unreachable-bound"
    return "wrong-direction"


def _cur_module_name():
    """W23-LOOPFORM: best-effort current-module name for cap/warning
    diagnostics -- the active per-psig walk's own module if one is running
    (_PSIG_CTX carries (module, psig)), else the unconditional per-module
    stamp the cli.py extraction loop sets for every module (fo4_state.
    _CUR_MODULE)."""
    _ctx = fo4_state._PSIG_CTX[0]
    if _ctx is not None and _ctx[0]:
        return _ctx[0]
    return fo4_state._CUR_MODULE[0] or "?"


def _loop_body_lhs_names(body_json, limit=256):
    """W23-LOOPFORM: LHS names assigned anywhere in a (pre-substitution)
    for-loop/generate body, in first-appearance order, capped at `limit`
    (a generous ceiling, not the 6-name DISPLAY cap -- every name here gets
    the `__capped` ArtificialMux stamp, so truncating this list would leave
    later signals' report rows untagged even though they came from the same
    capped loop). Diagnostic only -- never consulted for billing.
    `_report_unroll_cap` truncates to 6 names for the printed [UNROLL-CAP]
    line, per the field-log format; the caller stamps/registers the FULL
    list this function returns."""
    out = []
    seen = set()
    def walk(n):
        if len(out) >= limit: return
        if isinstance(n, dict):
            k = n.get("kind", "")
            if k in ("AssignmentExpression", "NonblockingAssignmentExpression") or k in _COMPOUND_ASSIGN_OPS:
                for nm in extract_signals(n.get("left", {})):
                    if nm not in seen:
                        seen.add(nm); out.append(nm)
                        if len(out) >= limit: return
            for v in n.values():
                if len(out) >= limit: return
                walk(v)
        elif isinstance(n, list):
            for it in n:
                if len(out) >= limit: return
                walk(it)
    walk(body_json)
    return out


# P-2 (ledger 50.36): cli hands the run's syntax trees here before the
# module walks; the AST JSON carries no source locations, so a dropped
# generate-for body is located on the syntax tree, only when one occurs.
_GEN_NOBLOCK_TREES = [()]
_GEN_NOBLOCK_QUIET = [False]


def _gen_noblock_sites(module, gv):
    """file:line of every generate-for over `gv` in module `module` whose
    body is not a begin/end block (the syntax trees, one visit each)."""
    try:
        from pyslang.syntax import SyntaxKind
    except Exception:
        return []
    out = []
    for tree in _GEN_NOBLOCK_TREES[0]:
        sm = tree.sourceManager

        def _on_lg(n):
            try:
                if (n.identifier.valueText != gv
                        or n.block.kind in (SyntaxKind.GenerateBlock,
                                            SyntaxKind.HierarchyInstantiation)):
                    return
                p = n.parent
                while p is not None and p.kind != SyntaxKind.ModuleDeclaration:
                    p = p.parent
                if p is not None and p.header.name.valueText == module:
                    loc = n.sourceRange.start
                    out.append("%s:%d" % (sm.getFullPath(loc.buffer),
                                          sm.getLineNumber(loc)))
            except Exception:
                return
        tree.root.visit(lookup_table={SyntaxKind.LoopGenerate: _on_lg})
    return out


def _gen_noblock_warn(gv):
    """One ERROR line per dropped site (the module's walks are deduped; a
    --shard-out worker records the site but leaves the line to the merge)."""
    mod = _cur_module_name()
    if (mod, gv) in fo4_state._GEN_NOBLOCK_SEEN:
        return
    fo4_state._GEN_NOBLOCK_SEEN.add((mod, gv))
    for loc in _gen_noblock_sites(mod, gv) or ["<location unknown>"]:
        fo4_state._DIAG_GEN_NOBLOCK.append((mod, gv, loc))
        if _GEN_NOBLOCK_QUIET[0]:
            continue
        logging.getLogger(__name__).error(
            "[GEN-NOBLOCK] module=%s loop=%s %s -- generate-for body without "
            "begin/end is NOT extracted (bills 0; ledger 50.36 P-2)", mod, gv, loc)


# W31-UNDER item (b), D-LOOPLOCALPARAM (ledger 50.40 (b)): a generate-for
# whose bound is a localparam declared in an enclosing generate scope never
# resolved -- the module walks substitute only the genvar, and no walk ever
# evaluated a generate-scope localparam -- so the loop was walked ONCE,
# symbolically. Now each generate scope's own localparams are evaluated in
# declaration order (per iteration inside a generate-for, with the genvar's
# value) by a separate constant evaluator ($clog2, **, SV truncating
# division -- _eval_const_int is deliberately left untouched: it feeds the
# mux classifier) and substituted as literals into the scope's members, a
# nested scope that redeclares a name keeping its own (the shadow guard).
# The keys such a walk registers are stamped `__w31lp` (the walk tags their
# readers "<W31-LOOPLP>"). A bound that STILL does not resolve is recorded
# for the LOUD [GEN-BOUND-UNRESOLVED] line (cli.py, consumed sites only).
_W31_SYM_BODIES = set()     # ids of loop bodies walked symbolically now
def _w31_scope_lps(members):
    """[(name, initializer expr), ...] of the localparams a generate scope
    declares DIRECTLY (a `parameter` there is a localparam), in order."""
    out = []
    for m in members if isinstance(members, list) else ():
        if not isinstance(m, dict) or m.get("kind") != "ParameterDeclarationStatement":
            continue
        pd = m.get("parameter")
        if not isinstance(pd, dict) or pd.get("kind") != "ParameterDeclaration":
            continue
        for d in pd.get("declarators", []) or []:
            if not isinstance(d, dict):
                continue
            nm = get_text_safe(d.get("name"))
            init = d.get("initializer")
            if isinstance(init, dict) and init.get("kind") == "EqualsValueClause":
                init = init.get("expr", {})
            if nm and isinstance(init, dict):
                out.append((nm, init))
    return out


def _w31_scope_lps_typed(members):
    """[(name, initializer expr, type_node), ...] for generate-scope localparams."""
    out = []
    for m in members if isinstance(members, list) else ():
        if not isinstance(m, dict) or m.get("kind") != "ParameterDeclarationStatement":
            continue
        pd = m.get("parameter")
        if not isinstance(pd, dict) or pd.get("kind") != "ParameterDeclaration":
            continue
        ptype = pd.get("type")
        for d in pd.get("declarators", []) or []:
            if not isinstance(d, dict):
                continue
            nm = get_text_safe(d.get("name"))
            init = d.get("initializer")
            if isinstance(init, dict) and init.get("kind") == "EqualsValueClause":
                init = init.get("expr", {})
            if nm and isinstance(init, dict):
                out.append((nm, init, ptype))
    return out


def _w31_eval_lps(lps, cm, out_types=None, param_types=None):
    """Evaluate a scope's localparams in order over `cm` (each resolved one
    visible to the next) -> ({name: int}, [unresolved names])."""
    cm = dict(cm or {})
    pt = dict(param_types or {})
    vals, unres = {}, []
    for entry in lps:
        nm, init = entry[0], entry[1]
        ptype = entry[2] if len(entry) >= 3 else None
        v = _apply_param_decl_type(_eval_const_int(init, cm), ptype, cm)
        if v is None:
            unres.append(nm)
            cm.pop(nm, None)
            pt.pop(nm, None)
            continue
        vals[nm] = v
        cm[nm] = v
        tinfo = _param_decl_type_info(ptype, cm)
        if (tinfo is None and isinstance(ptype, dict)
                and ptype.get("kind") == "ImplicitType"
                and not (ptype.get("dimensions") or [])):
            tinfo = infer_const_expr_type(init, cm, pt)
        if tinfo is not None:
            pt[nm] = tinfo
            if out_types is not None:
                out_types[nm] = tinfo
    return vals, unres


def _w31_shadows(node, names):
    """True iff a generate scope inside `node` redeclares one of `names`."""
    stack = [node]
    while stack:
        n = stack.pop()
        if isinstance(n, dict):
            if n.get("kind") == "GenerateBlock" and any(
                    nm in names for nm, _i in _w31_scope_lps(n.get("members"))):
                return True
            stack.extend(v for v in n.values() if isinstance(v, (dict, list)))
        elif isinstance(n, list):
            stack.extend(v for v in n if isinstance(v, (dict, list)))
    return False


def _w31_subst(node, subst, lpn, local_names=frozenset(), nonfold_ids=None, cow=False,
               has_lp_shadow=None, has_loc_shadow=None, target_ids=None):
    """_substitute_idents with the shadow guard: inside a nested generate
    scope that redeclares a substituted localparam (a name of `lpn`) or a
    generate-local signal (`local_names`), that name keeps the scope's own
    declaration."""
    if cow and target_ids is not None and isinstance(node, dict) and id(node) not in target_ids:
        return node
    if isinstance(node, list):
        if cow:
            out_l = None
            for idx, i in enumerate(node):
                if isinstance(i, (dict, list)):
                    ni = _w31_subst(i, subst, lpn, local_names, nonfold_ids=nonfold_ids, cow=True, target_ids=target_ids)
                    if ni is not i:
                        if out_l is None:
                            out_l = list(node[:idx])
                        out_l.append(ni)
                    elif out_l is not None:
                        out_l.append(i)
                elif out_l is not None:
                    out_l.append(i)
            return node if out_l is None else out_l
        return [_w31_subst(i, subst, lpn, local_names, nonfold_ids=nonfold_ids, cow=False) if isinstance(i, (dict, list)) else i
                for i in node]
    if has_lp_shadow is None:
        has_lp_shadow = bool(lpn and _w31_shadows(node, lpn))
    if has_loc_shadow is None:
        has_loc_shadow = bool(local_names and _gen_shadows_locals(node, local_names))
    if not has_lp_shadow and not has_loc_shadow:
        return _substitute_idents(node, subst, nonfold_ids=nonfold_ids, _has_brk_keys=False, cow=cow, target_ids=target_ids)
    if node.get("kind") == "GenerateBlock":
        mems = node.get("members")
        own_lp = ({nm for nm, _i in _w31_scope_lps(mems)} & lpn) if lpn else set()
        own_loc = (_gen_direct_decl_names(mems) & local_names) if local_names else set()
        own = own_lp | own_loc
        if own:
            subst = {k: v for k, v in subst.items() if k not in own}
            if own_lp:
                lpn = lpn - own_lp
            if own_loc:
                local_names = local_names - own_loc
    if cow:
        out = None
        for k, v in node.items():
            if isinstance(v, (dict, list)):
                nv = _w31_subst(v, subst, lpn, local_names, nonfold_ids=nonfold_ids, cow=True, target_ids=target_ids)
                if nv is not v:
                    if out is None:
                        out = dict(node)
                    out[k] = nv
        return node if out is None else out
    out = {}
    for k, v in node.items():
        out[k] = (_w31_subst(v, subst, lpn, local_names, nonfold_ids=nonfold_ids, cow=False)
                  if isinstance(v, (dict, list)) else v)
    return out


def _w31_needs_lps(members, lps, const_map):
    """Item (b)'s scope rule (ledger 50.43: loop bounds, not every member of
    every generate scope): a generate scope acts only when a generate-for
    nested in its members has a bound (or initial value) that does NOT
    resolve today and names one of the scope's localparams -- the charter's
    defect A. A bound that resolves today (even through a shadowed outer
    name) is left exactly as today."""
    names = {nm for nm, _i in lps}
    stack = [members]
    while stack:
        n = stack.pop()
        if isinstance(n, dict):
            if n.get("kind") == "LoopGenerate":
                stop = n.get("stopExpr")
                right = stop.get("right") if isinstance(stop, dict) else None
                for e in (right, n.get("initialExpr")):
                    if (isinstance(e, dict) and _eval_const_int(e, const_map) is None
                            and set(_W31_IDENT_TXT.findall(_syntax_text(e))) & names):
                        return True
            stack.extend(v for v in n.values() if isinstance(v, (dict, list)))
        elif isinstance(n, list):
            stack.extend(v for v in n if isinstance(v, (dict, list)))
    return False


_W31_IDENT_TXT = re.compile(r"[A-Za-z_][A-Za-z0-9_$]*")


def _w31_merge_base(lhs_name):
    """The base register_assignment would merge for `lhs_name` (a write
    whose first select is not 'simple'), else None -- its own rule."""
    if '[' not in lhs_name:
        return None
    b_open = lhs_name.index('[')
    depth, b_close = 0, -1
    for i in range(b_open, len(lhs_name)):
        if lhs_name[i] == '[':
            depth += 1
        elif lhs_name[i] == ']':
            depth -= 1
            if depth == 0:
                b_close = i
                break
    if b_close >= 0:
        base = lhs_name[:b_open] + lhs_name[b_close + 1:]
        content = lhs_name[b_open + 1:b_close].strip()
    else:
        base, content = lhs_name[:b_open], lhs_name[b_open + 1:].strip()
    simple = (not content or bool(_SIMPLE_INDEX_RE1.match(content))
              or bool(_SIMPLE_INDEX_RE2.match(content))
              or bool(_SIMPLE_INDEX_RE3.match(content)))
    return None if simple else base


def _w31_lp_walk(members, lps_vals, subst, local_map, active_conds, func_map,
                 cm, skip_inst=False, skip_decls=False, local_names=frozenset(),
                 param_types=None, lps_types=None,
                 fn_const_map=None, fn_param_types=None, unroll_const_map=None,
                 fn_unroll_const_map=None, nonfold_ids=None, cow=True, shadow_info=None,
                 raw_lhs_has_nonsimple=None, target_ids_map=None):
    """Walk an acting scope's members with its evaluated localparams
    substituted as literals (plus `subst`, e.g. the genvar's) over `cm`
    extended by them, the shadow guard applied. Returns the bases today's
    walk (genvar substituted only) would have BASE-MERGED that this walk
    does not -- reads of them lose today's merged driver (the P-4 class)."""
    sub = dict(subst)
    for nm, v in lps_vals.items():
        sub[nm] = _typed_int_literal_node(v, (lps_types or {}).get(nm))
    icm = dict(cm or {})
    icm.update(lps_vals)
    iucm = _merge_unroll_dict(unroll_const_map, lps_vals)
    ipt = dict(param_types or {})
    if lps_types:
        ipt.update(lps_types)
    lpn = frozenset(lps_vals)
    _lp_nf = nonfold_ids if nonfold_ids is not None else {}
    _all_subst_simple = (
        raw_lhs_has_nonsimple is not None
        and all(
            isinstance(_sv, dict) and (
                (_sv.get("kind") == "IntegerLiteralExpression"
                 and isinstance(_sv.get("literal"), dict)
                 and str(_sv["literal"].get("text", "")).isdigit())
                or (_sv.get("kind") == "IdentifierName"
                    and isinstance(_sv.get("identifier"), dict)
                    and bool(_SIMPLE_INDEX_RE1.match(str(_sv["identifier"].get("text", "")))))
            )
            for _sv in subst.values()
        )
    )
    merged = set()
    _W31_INJECTED.append(lpn)
    try:
        for m in members if isinstance(members, list) else ():
            if not isinstance(m, dict):
                continue
            if m.get("kind") == "HierarchyInstantiation":
                _record_param_sym_inst(m, icm, iucm)
                if skip_inst:
                    continue
            if skip_decls and m.get("kind") in ("DataDeclaration", "NetDeclaration"):
                continue
            _m_tids = target_ids_map.get(id(m)) if target_ids_map is not None else None
            if not (_all_subst_simple and not raw_lhs_has_nonsimple.get(id(m), True)):
                _m_sub = _substitute_idents(m, subst, nonfold_ids=_lp_nf, _has_brk_keys=False, cow=cow, target_ids=_m_tids)
                for lhs in _loop_body_lhs_names(_m_sub):
                    b = _w31_merge_base(lhs)
                    if b:
                        merged.add(b)
            _sh_lp = _sh_loc = None
            if shadow_info is not None:
                _si = shadow_info.get(id(m))
                if _si is not None:
                    _sh_lp, _sh_loc = _si
            _sub_m = _fold_const_selects(
                _w31_subst(m, sub, lpn, local_names, nonfold_ids=_lp_nf, cow=cow,
                           has_lp_shadow=_sh_lp, has_loc_shadow=_sh_loc, target_ids=_m_tids),
                icm, ipt,
            )
            walk_json_for_assignments(_sub_m, local_map,
                                      active_conds, func_map, icm, param_types=ipt,
                                      fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                      unroll_const_map=iucm,
                                      fn_unroll_const_map=fn_unroll_const_map)
    finally:
        _W31_INJECTED.pop()
    return {b for b in merged if b not in local_map}


# The localparam names an enclosing acting walk put into the const map (one
# frozenset per _w31_lp_walk on the stack): a nested scope that redeclares
# one must not see the outer value -- through the const map, a bound that
# names it would resolve to the OUTER scope's localparam (the shadow guard
# keeps it out of the substituted text; this keeps it out of the map).
_W31_INJECTED = []


def _w31_scope_cm(lps, const_map):
    """`const_map` for a generate scope declaring `lps`: without the names it
    redeclares that an enclosing acting walk injected (today's module-scope
    names are left exactly as today)."""
    if not _W31_INJECTED or not const_map:
        return const_map
    inj = frozenset().union(*_W31_INJECTED)
    shadow = {nm for nm, _i in lps if nm in inj}
    if not shadow:
        return const_map
    return {k: v for k, v in const_map.items() if k not in shadow}


def _w31_stamp(before, local_map, site, unmerged=()):
    """Stamp `__w31lp` on every key an acting walk wrote (new, or a new
    value object), `__w31um` on those of an un-merged base, and count the
    site for [W31-LOOPLP]."""
    stamped = 0
    for k, v in local_map.items():
        if before.get(k) is not v and isinstance(v, dict):
            nv = dict(v)
            nv["__w31lp"] = True
            if unmerged and k.split('[', 1)[0] in unmerged:
                nv["__w31um"] = True
            _mark_proc_dirty(k)
            local_map[k] = nv
            stamped += 1
    s = fo4_state._DIAG_W31["looplp_sites"]
    s[site] = max(s.get(site, 0), stamped)


def _w31_bound_unresolved(json_node, gv):
    """Item (b)'s LOUD line, recorded: a generate-for bound that still does
    not resolve (module, genvar, the bound's text, the walk -- per-psig or
    per-def -- and file:line; cli.py prints the consumed ones)."""
    mod = _cur_module_name()
    stop = json_node.get("stopExpr", {}) if isinstance(json_node, dict) else {}
    btxt = _syntax_text(stop.get("right") if isinstance(stop, dict) else None)
    key = (mod, gv or "?", btxt)
    rec = fo4_state._DIAG_GEN_BOUND.get(key)
    if rec is None:
        rec = fo4_state._DIAG_GEN_BOUND[key] = {
            "modes": set(), "locs": _w31_bound_sites(mod, gv, btxt)}
    rec["modes"].add("per-psig" if fo4_state._PSIG_CTX[0] is not None
                     else "per-def")


def _w31_bound_sites(module, gv, btxt):
    """file:line of the generate-fors over `gv` in `module` whose bound text
    is `btxt` (whitespace-blind), on the run's syntax trees."""
    try:
        from pyslang.syntax import SyntaxKind
    except Exception:
        return []
    want = "".join(btxt.split())
    out = []
    for tree in _GEN_NOBLOCK_TREES[0]:
        sm = tree.sourceManager

        def _on_lg(n):
            try:
                if n.identifier.valueText != gv:
                    return
                rt = "".join(str(n.stopExpr.right).split())
                if rt != want:
                    return
                q = n.parent
                while q is not None and q.kind != SyntaxKind.ModuleDeclaration:
                    q = q.parent
                if q is not None and q.header.name.valueText == module:
                    loc = n.sourceRange.start
                    out.append("%s:%d" % (sm.getFullPath(loc.buffer),
                                          sm.getLineNumber(loc)))
            except Exception:
                return
        tree.root.visit(lookup_table={SyntaxKind.LoopGenerate: _on_lg})
    return out


def _warn_loopform_unrecognised(kind_name, loop_var, stmt, reason, step_field="steps"):
    """W23-LOOPFORM section A + verifier fix V1b/V1c: PER-SITE, NO DEDUP
    (the exact dedup-by-(kind,var) defect B fixed for the cap -- a second
    module reusing the same induction-variable name must not swallow its
    own warning). `reason` is one of: unrecognised-step, unrecognised-cmp,
    step-zero, wrong-direction, unreachable-bound, empty-step. Every hit is
    both logged AND registered into fo4_state._LOOPFORM_DECLINED (consumed
    by the end-of-run [LOOPFORM-CENSUS] line). `step_field` is "steps" for
    a ForLoopStatement (list) or "iterationExpr" for a LoopGenerate (single
    node). empty-step is NOT a decline (the legacy +1 is kept, V1c) -- the
    tail wording reflects that; every other reason means the caller falls
    back to the generic symbolic walk EXCEPT for kind_name="fn-inline-for",
    where there is no symbolic walk to fall back to -- the inliner simply
    stops descending into the loop body, so every local the loop would
    have written keeps its PRE-LOOP value (round-3 fix: the tail wording
    says so explicitly instead of the generic, and here inaccurate,
    'symbolic walk')."""
    mod = _cur_module_name()
    stop = stmt.get("stopExpr", {}) if isinstance(stmt, dict) else {}
    cmp_kind = stop.get("kind", "?") if isinstance(stop, dict) else "?"
    raw_steps = stmt.get(step_field) if isinstance(stmt, dict) else None
    if isinstance(raw_steps, list):
        step_kind = ",".join(s.get("kind", "?") for s in raw_steps if isinstance(s, dict)) or "-"
    elif isinstance(raw_steps, dict):
        step_kind = raw_steps.get("kind", "?")
    else:
        step_kind = "-"
    fo4_state._LOOPFORM_DECLINED.append(
        {"module": mod, "kind": kind_name, "var": loop_var, "reason": reason})
    if reason == "empty-step":
        tail = "legacy +1 kept (never a silent default, V1c)"
    elif kind_name == "fn-inline-for":
        tail = "conservative single walk by the inliner (loop form unrecognised)"
    else:
        tail = "NOT unrolled (symbolic walk)"
    logging.getLogger(__name__).warning(
        "[LOOPFORM] kind=%s module=%s var=%s reason=%s cmp-kind=%s "
        "step-kind=%s -- %s",
        kind_name, mod, loop_var, reason, cmp_kind, step_kind, tail)


def _report_unroll_cap(kind, loop_var, init_val, bound_node, bound, cmp_op, step,
                       minted, lhs_names, cap_val=None):
    """W23-LOOPFORM section B: fire once per SITE HIT (no dedup) at every
    unroll-cap trip across all four unrollers. Logs the full-field
    [UNROLL-CAP] line at WARNING (lhs= truncated to the first 6 names, the
    field-log format) and registers the site in fo4_state._CAPPED_LOOPS
    (module/kind/var/bound/init/step/lhs, lhs UNTRUNCATED) for the
    end-of-run census + reported-path attribution. Returns the site id
    ("module:var") for stamping onto any ArtificialMux the loop fed --
    callers must stamp using their OWN full `lhs_names`, not this
    function's truncated log display. Callers additionally keep their OWN
    legacy deduped [PSIG] ('unroll-cap', kind, var) line unchanged (the
    runner's `unroll_cap` health-field grep)."""
    mod = _cur_module_name()
    site_id = "%s:%s" % (mod, loop_var)
    bound_text = _syntax_text(bound_node) or "?"
    lhs_names = list(lhs_names)
    _eff_cap = fo4_state._UNROLL_CAP if cap_val is None else cap_val
    fo4_state._CAPPED_LOOPS.append({
        "module": mod, "kind": kind, "var": loop_var, "bound_text": bound_text,
        "resolved": bound, "init": init_val, "step": step, "lhs": lhs_names,
        "minted": minted,
    })
    _step_s = (
        f"{step:+d}" if isinstance(step, int)
        else (f"{step[1]:+d}" if isinstance(step, tuple) and len(step) == 2 and step[0] == "+" and isinstance(step[1], int)
              else str(step))
    )
    logging.getLogger(__name__).warning(
        "[UNROLL-CAP] kind=%s module=%s var=%s init=%s bound=%s resolved=%s "
        "cmp=%s step=%s minted=%d cap=%d lhs=%s -- iterations beyond the "
        "cap DROPPED (under-count)",
        kind, mod, loop_var,
        init_val if init_val is not None else "UNRESOLVED", bound_text,
        bound if bound is not None else "UNRESOLVED", cmp_op, _step_s, minted,
        _eff_cap,
        (",".join(str(x) for x in lhs_names[:6])
         + (",..." if len(lhs_names) > 6 else "")) or "-")
    return site_id


def _resolve_step_and_reason(steps_field, loop_var, const_map, init_val, bound, cmp_op):
    """W23-LOOPFORM verifier fixes V1a/V1b/V1c: shared step/reason resolver
    used by both _extract_for_bounds and _extract_genvar_bounds. Returns
    (step, reason): `step` is the value the unroller should use (None means
    'do not unroll'), `reason` is None (fully valid, no warning) or one of
    unrecognised-step / step-zero / unrecognised-cmp / wrong-direction /
    unreachable-bound / empty-step (the last one keeps step usable -- V1c,
    the legacy +1 is NOT a decline). Never called with init_val/bound
    unresolved by the caller (that path stays the pre-existing SILENT
    fallback, unrelated to this reason system)."""
    step, note = _extract_loop_step(steps_field, loop_var, const_map)
    if note == "empty-step":
        return step, "empty-step"          # legacy +1, ungated (V1c: no golden may change)
    if note is not None:                   # "unrecognised-step" or "step-zero"
        return None, note
    if cmp_op is None:
        return None, "unrecognised-cmp"
    if init_val is None or bound is None:
        return step, None                  # bound unresolved: pre-existing silent path
    _dr = _step_reaches_bound(step, init_val, bound, cmp_op)
    if _dr is not None:
        return None, _dr
    return step, None


def _extract_for_bounds(stmt, const_map=None, record_census=True):
    """Extract (loop_var_name, init_int, bound_int, cmp_op, step, reason)
    from a ForLoopStatement. cmp_op is one of '<','<=','>','>=','!=' or None
    when the comparison kind is unrecognised (NEVER a silent '<' default --
    W23-LOOPFORM); step is the signed per-iteration delta (see
    _extract_loop_step/_extract_step_value) or None when the step is
    unrecognised, zero, or its sign/divisibility cannot reach `bound` under
    `cmp_op` (_resolve_step_and_reason/_step_reaches_bound). `reason` names
    WHY (see _resolve_step_and_reason) or is None when fully valid; a
    resolved-but-empty step clause (`for(;cond;)`) reports reason=
    "empty-step" while KEEPING step=1 (legacy, V1c -- not a decline).
    Returns (None, None, None, None, None, None) when the init/bound are
    not statically resolvable. `const_map` resolves IdentifierName
    references (typically module parameters)."""
    loop_var, init_val = None, None
    for ini in stmt.get("initializers", []) or []:
        if not isinstance(ini, dict): continue
        ik = ini.get("kind", "")
        if ik == "ForVariableDeclaration":
            decl = ini.get("declarator") or ini.get("declarators")
            decls = decl if isinstance(decl, list) else [decl] if isinstance(decl, dict) else []
            for d in decls:
                if isinstance(d, dict):
                    loop_var = get_text_safe(d.get("name"))
                    ival = d.get("initializer")
                    if isinstance(ival, dict) and ival.get("kind") == "EqualsValueClause":
                        ival = ival.get("expr", {})
                    init_val = _eval_const_int(ival, const_map)
                    if loop_var: break
        elif ik == "AssignmentExpression":
            loop_var = extract_single_name(ini.get("left", {}))
            init_val = _eval_const_int(ini.get("right"), const_map)
        if loop_var: break
    stop = stmt.get("stopExpr", {})
    bound = None
    cmp_op = None
    if isinstance(stop, dict):
        sk = stop.get("kind", "")
        if "LessThanEqual" in sk: cmp_op = "<="
        elif "Less" in sk: cmp_op = "<"
        elif "GreaterThanEqual" in sk: cmp_op = ">="
        elif "Greater" in sk: cmp_op = ">"
        elif "Inequality" in sk: cmp_op = "!="
        bound = _eval_const_int(stop.get("right"), const_map)
        # W25-C (ledger 47.2 part C): record the loop-bound reference --
        # this site has no compensating layer downstream (unlike the
        # decl-dim width site), so a genuine census survivor referenced
        # here always also fails the fold here.
        if record_census:
            fo4_state._census_record_ref(
                fo4_state._PARAM_REF_LOOP, "loop-bound", _cur_module_name(),
                _syntax_text(stop.get("right")), bound is None)
    step, reason = None, None
    if loop_var:
        step, reason = _resolve_step_and_reason(
            stmt.get("steps"), loop_var, const_map, init_val, bound, cmp_op)
    # W21b: record the induction NAME even when bounds are unresolvable --
    # the symbolic-walk fallback is exactly the path that leaks the index
    # into composed RHS trees (the field top-of-ranking pollution).
    if loop_var and record_census:
        fo4_state._LOOPVAR_LEAVES.add(loop_var)
    return loop_var, init_val, bound, cmp_op, step, reason


def _extract_genvar_bounds(node, const_map=None, record_census=True):
    """(genvar_name, init_int, bound_int, cmp_op, step, reason) from a
    LoopGenerate header `for (genvar g = INIT; g <cmp> BOUND; ITER)`.
    Mirrors _extract_for_bounds but reads the flat genvar header
    (identifier + initialExpr) instead of a ForVariableDeclaration list,
    and the single `iterationExpr` node instead of a `steps` list; the
    stopExpr/step resolution rules (incl. `reason`) are identical -- see
    _extract_for_bounds / _resolve_step_and_reason. Returns
    (None, None, None, None, None, None) when the bounds are not
    statically resolvable, so the caller can fall back to the generic
    (symbolic) walk."""
    gv = get_text_safe(node.get("identifier")) or None
    init_val = _eval_const_int(node.get("initialExpr"), const_map)
    stop = node.get("stopExpr", {})
    bound = None
    cmp_op = None
    if isinstance(stop, dict):
        sk = stop.get("kind", "")
        if "LessThanEqual" in sk: cmp_op = "<="
        elif "Less" in sk: cmp_op = "<"
        elif "GreaterThanEqual" in sk: cmp_op = ">="
        elif "Greater" in sk: cmp_op = ">"
        elif "Inequality" in sk: cmp_op = "!="
        bound = _eval_const_int(stop.get("right"), const_map)
        # W25-C (ledger 47.2 part C): see _extract_for_bounds -- same
        # loop-bound reference recording, no compensating layer.
        if record_census:
            fo4_state._census_record_ref(
                fo4_state._PARAM_REF_LOOP, "loop-bound", _cur_module_name(),
                _syntax_text(stop.get("right")), bound is None)
    step, reason = None, None
    if gv:
        step, reason = _resolve_step_and_reason(
            node.get("iterationExpr"), gv, const_map, init_val, bound, cmp_op)
    if gv and record_census:
        fo4_state._LOOPVAR_LEAVES.add(gv)   # W21b: see _extract_for_bounds
    return gv, init_val, bound, cmp_op, step, reason


def _loop_continues(i, bound, cmp_op):
    if cmp_op == "<":  return i < bound
    if cmp_op == "<=": return i <= bound
    if cmp_op == ">":  return i > bound
    if cmp_op == ">=": return i >= bound
    if cmp_op == "!=": return i != bound
    return False


def _int_literal_node(i):
    return {"kind": "IntegerLiteralExpression",
            "literal": {"kind": "IntegerLiteral", "text": str(i)}}


def _typed_int_literal_node(val, type_info=None):
    """Emit a sized/signed literal node when type_info differs from 32-bit signed int."""
    if (isinstance(type_info, tuple) and len(type_info) == 2
            and isinstance(type_info[0], int) and not isinstance(type_info[0], bool)
            and 1 <= type_info[0] <= 1024 and isinstance(type_info[1], bool)
            and type_info != (32, True)):
        bw, is_signed = type_info
        mag = val & ((1 << bw) - 1)
        suf = "sd" if is_signed else "d"
        return {"kind": "IntegerLiteralExpression",
                "literal": {"kind": "IntegerLiteral", "text": f"{bw}'{suf}{mag}"}}
    return _int_literal_node(val)


def _stmt_writes_var(node, var_name):
    """True iff AST subtree `node` mutates identifier `var_name` (assign, compound-assign, ++/--)."""
    if not isinstance(node, (dict, list)) or not var_name:
        return False
    stack = [node]
    while stack:
        cur = stack.pop()
        if isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
            continue
        if not isinstance(cur, dict):
            continue
        ck = cur.get("kind", "")
        if ck in ("AssignmentExpression", "NonblockingAssignmentExpression") or ck in _COMPOUND_ASSIGN_OPS:
            lhs = cur.get("left")
            if isinstance(lhs, dict):
                base_nm = _scalar_base_name(extract_single_name(lhs))
                if base_nm == var_name or any(_scalar_base_name(s) == var_name for s in extract_signals(lhs)):
                    return True
        elif ck in (
            "PostincrementExpression", "UnaryPreincrementExpression",
            "PostdecrementExpression", "UnaryPredecrementExpression",
        ):
            op = cur.get("operand")
            if isinstance(op, dict) and get_base_name(op) == var_name:
                return True
        for kk, vv in cur.items():
            if kk not in ("trivia", "operatorToken", "identifier", "literal") and isinstance(vv, (dict, list)):
                stack.append(vv)
    return False


def _poison_proc_const(node, proc_const, func_map=None):
    """Mark all base names written inside `node` as unknown (None) in `proc_const`."""
    if proc_const is None or node is None:
        return
    for bn in _collect_proc_written_bases(node, func_map=func_map):
        proc_const[bn] = None


def _merge_proc_const(dst, branch_pcs):
    """Intersect per-branch `proc_const` maps into `dst`; disagreements become None."""
    if dst is None or not branch_pcs:
        return
    keys = set(dst.keys())
    for bp in branch_pcs:
        keys.update(bp.keys())
    for k in keys:
        vals = []
        ok = True
        for bp in branch_pcs:
            if k not in bp:
                ok = False
                break
            v = bp[k]
            if not isinstance(v, int) or isinstance(v, bool):
                ok = False
                break
            vals.append(v)
        if ok and vals and all(v == vals[0] for v in vals[1:]):
            dst[k] = vals[0]
        else:
            dst[k] = None


def _snapshot_mux_for_ssa(root, _memo=None):
    """Iterative post-order clone of ArtificialMux nodes and ancestor spine to avoid cycles."""
    if not isinstance(root, (dict, list)):
        return root
    if _memo is None:
        _memo = {}
    in_progress = set()
    cycle_flags = []
    frames = [(0, root)]
    results = []
    while frames:
        st, cur = frames.pop()
        if st == 0:
            if not isinstance(cur, (dict, list)):
                results.append((cur, False))
                continue
            if isinstance(cur, dict) and cur.get("__snap_frozen"):
                results.append((cur, False))
                continue
            cid = id(cur)
            if cid in _memo:
                results.append(_memo[cid])
                continue
            if cid in in_progress:
                if cycle_flags:
                    cycle_flags[-1] = True
                results.append((cur, False))
                continue
            in_progress.add(cid)
            cycle_flags.append(False)
            if isinstance(cur, dict):
                items = [(k, v) for k, v in cur.items() if isinstance(v, (dict, list))]
                frames.append((1, (cid, cur, items, True)))
                for _k, v in reversed(items):
                    frames.append((0, v))
            else:
                items = [(i, v) for i, v in enumerate(cur) if isinstance(v, (dict, list))]
                frames.append((1, (cid, cur, items, False)))
                for _i, v in reversed(items):
                    frames.append((0, v))
        else:
            cid, cur, items, is_dict = cur
            in_progress.discard(cid)
            hit_cycle = cycle_flags.pop()
            if hit_cycle and cycle_flags:
                cycle_flags[-1] = True
            n = len(items)
            child_res = results[len(results) - n:]
            if n:
                del results[len(results) - n:]
            any_chg = any(chg for _nv, chg in child_res)
            if is_dict:
                is_mux = cur.get("kind") == "ArtificialMux"
                if is_mux or any_chg:
                    nd = dict(cur)
                    for (k, _ov), (nv, chg) in zip(items, child_res):
                        if chg:
                            nd[k] = nv
                    if is_mux:
                        for lk in ("branches", "selects", "branch_origins", "__loop_jump_conds", "__seq_non_else"):
                            if isinstance(nd.get(lk), list):
                                nd[lk] = list(nd[lk])
                    if not hit_cycle:
                        nd["__snap_frozen"] = True
                    res = (nd, True)
                else:
                    res = (cur, False)
            else:
                if any_chg:
                    nl = list(cur)
                    for (idx, _ov), (nv, chg) in zip(items, child_res):
                        if chg:
                            nl[idx] = nv
                    res = (nl, True)
                else:
                    res = (cur, False)
            if not hit_cycle:
                _memo[cid] = res
            results.append(res)
    return results[-1][0] if results else root


def _extract_while_step(step_node, loop_var, const_map=None):
    """Extract an additive, multiplicative, shift, or division step tuple (op, k) for `loop_var`."""
    if not isinstance(step_node, dict):
        return None
    add_v = _extract_step_value(step_node, loop_var, const_map)
    if add_v is not None:
        return ("+", add_v) if add_v != 0 else None
    sk = step_node.get("kind", "")
    if get_base_name(step_node.get("left", {})) != loop_var:
        return None
    rhs = step_node.get("right")
    while isinstance(rhs, dict) and rhs.get("kind") == "ParenthesizedExpression":
        nxt = rhs.get("expression") or rhs.get("expr")
        if not isinstance(nxt, dict):
            break
        rhs = nxt
    if not isinstance(rhs, dict):
        return None
    if sk == "MultiplyAssignmentExpression":
        k = _eval_const_int(rhs, const_map)
        return ("*", k) if isinstance(k, int) and not isinstance(k, bool) and k >= 2 else None
    if sk in ("LogicalLeftShiftAssignmentExpression", "ArithmeticLeftShiftAssignmentExpression"):
        k = _eval_const_int(rhs, const_map)
        return ("<<", k) if isinstance(k, int) and not isinstance(k, bool) and 1 <= k <= 62 else None
    if sk == "DivideAssignmentExpression":
        k = _eval_const_int(rhs, const_map)
        return ("/", k) if isinstance(k, int) and not isinstance(k, bool) and k >= 2 else None
    if sk in ("LogicalRightShiftAssignmentExpression", "ArithmeticRightShiftAssignmentExpression"):
        k = _eval_const_int(rhs, const_map)
        return (">>", k) if isinstance(k, int) and not isinstance(k, bool) and 1 <= k <= 62 else None
    if sk == "AssignmentExpression":
        rk = rhs.get("kind", "")
        rleft = rhs.get("left")
        rright = rhs.get("right")
        while isinstance(rleft, dict) and rleft.get("kind") == "ParenthesizedExpression":
            nxt = rleft.get("expression") or rleft.get("expr")
            if not isinstance(nxt, dict):
                break
            rleft = nxt
        while isinstance(rright, dict) and rright.get("kind") == "ParenthesizedExpression":
            nxt = rright.get("expression") or rright.get("expr")
            if not isinstance(nxt, dict):
                break
            rright = nxt
        if not isinstance(rleft, dict) or not isinstance(rright, dict):
            return None
        if rk == "AddExpression" and get_base_name(rright) == loop_var:
            k = _eval_const_int(rleft, const_map)
            return ("+", k) if isinstance(k, int) and not isinstance(k, bool) and k != 0 else None
        if rk == "MultiplyExpression":
            if get_base_name(rleft) == loop_var:
                k = _eval_const_int(rright, const_map)
                return ("*", k) if isinstance(k, int) and not isinstance(k, bool) and k >= 2 else None
            if get_base_name(rright) == loop_var:
                k = _eval_const_int(rleft, const_map)
                return ("*", k) if isinstance(k, int) and not isinstance(k, bool) and k >= 2 else None
        if rk in ("LogicalShiftLeftExpression", "ArithmeticShiftLeftExpression") and get_base_name(rleft) == loop_var:
            k = _eval_const_int(rright, const_map)
            return ("<<", k) if isinstance(k, int) and not isinstance(k, bool) and 1 <= k <= 62 else None
        if rk == "DivideExpression" and get_base_name(rleft) == loop_var:
            k = _eval_const_int(rright, const_map)
            return ("/", k) if isinstance(k, int) and not isinstance(k, bool) and k >= 2 else None
        if rk in ("LogicalShiftRightExpression", "ArithmeticShiftRightExpression") and get_base_name(rleft) == loop_var:
            k = _eval_const_int(rright, const_map)
            return (">>", k) if isinstance(k, int) and not isinstance(k, bool) and 1 <= k <= 62 else None
    return None


def _advance_while_step(cur_i, step):
    """Advance induction variable `cur_i` by an int or (op, k) while-step."""
    if isinstance(step, int):
        return cur_i + step
    op, k = step
    if op == "+":
        return cur_i + k
    if op == "*":
        return cur_i * k
    if op == "<<":
        return cur_i << k
    if op == "/":
        return _trunc_div(cur_i, k)
    if op == ">>":
        return cur_i >> k
    raise ValueError(f"unsupported while step: {step!r}")


def _while_step_reaches_bound(step, init_val, bound, cmp_op):
    """Validate that a while-step (int or (op, k)) terminates toward `bound` under `cmp_op`."""
    if isinstance(step, int):
        return _step_reaches_bound(step, init_val, bound, cmp_op)
    if not isinstance(step, tuple) or len(step) != 2:
        return "unrecognised-step"
    op, k = step
    if op == "+":
        return _step_reaches_bound(k, init_val, bound, cmp_op)
    if cmp_op is None:
        return "unrecognised-cmp"
    if not _loop_continues(init_val, bound, cmp_op):
        return None
    if op in ("*", "<<"):
        if init_val == 0 or k < 2 and op == "*" or k < 1 and op == "<<":
            return "wrong-direction"
        if init_val > 0:
            if cmp_op in ("<", "<="):
                return None
            if cmp_op == "!=":
                cur = init_val
                for _ in range(fo4_state._UNROLL_CAP):
                    if cur == bound:
                        return None
                    if cur > bound:
                        return "unreachable-bound"
                    cur = _advance_while_step(cur, step)
                return None if cur <= bound else "unreachable-bound"
            return "wrong-direction"
        # init_val < 0
        if cmp_op in (">", ">="):
            return None
        if cmp_op == "!=":
            cur = init_val
            for _ in range(fo4_state._UNROLL_CAP):
                if cur == bound:
                    return None
                if cur < bound:
                    return "unreachable-bound"
                cur = _advance_while_step(cur, step)
            return None if cur >= bound else "unreachable-bound"
        return "wrong-direction"
    if op in ("/", ">>"):
        if init_val <= 0:
            return "wrong-direction"
        if cmp_op == ">" and bound >= 0:
            return None
        if cmp_op == ">=" and bound >= 1:
            return None
        if cmp_op == "!=":
            if bound < 0:
                return "wrong-direction"
            cur = init_val
            for _ in range(fo4_state._UNROLL_CAP):
                if cur == bound:
                    return None
                if cur < bound or cur == 0:
                    return "unreachable-bound"
                cur = _advance_while_step(cur, step)
            return None if cur >= bound else "unreachable-bound"
        return "wrong-direction"
    return "unrecognised-step"


def _extract_while_bounds(stmt, init_lookup, const_map=None, record_census=True, is_do_while=False):
    """Extract (loop_var, init_val, bound, cmp_op, step, step_idx, reason) for a bounded while/do-while loop."""
    if not isinstance(stmt, dict):
        return (None, None, None, None, None, None, None)
    cond = stmt.get("expr")
    while isinstance(cond, dict) and cond.get("kind") == "ParenthesizedExpression":
        nxt = cond.get("expression") or cond.get("expr")
        if not isinstance(nxt, dict):
            break
        cond = nxt
    if not isinstance(cond, dict):
        return (None, None, None, None, None, None, None)
    ck = cond.get("kind", "")
    cmp_op = None
    if "LessThanEqual" in ck:
        cmp_op = "<="
    elif "Less" in ck:
        cmp_op = "<"
    elif "GreaterThanEqual" in ck:
        cmp_op = ">="
    elif "Greater" in ck:
        cmp_op = ">"
    elif "Inequality" in ck:
        cmp_op = "!="
    if cmp_op is None:
        return (None, None, None, None, None, None, None)
    left = cond.get("left")
    right = cond.get("right")
    while isinstance(left, dict) and left.get("kind") == "ParenthesizedExpression":
        left = left.get("expression") or left.get("expr")
    while isinstance(right, dict) and right.get("kind") == "ParenthesizedExpression":
        right = right.get("expression") or right.get("expr")
    _flip = {"<": ">", "<=": ">=", ">": "<", ">=": "<=", "!=": "!="}
    loop_var = get_base_name(left) if isinstance(left, dict) else None
    if loop_var and _eval_const_int(left, const_map) is not None and _eval_const_int(right, const_map) is None:
        loop_var = None
    bound_node = right
    if not loop_var:
        r_var = get_base_name(right) if isinstance(right, dict) else None
        if r_var and _eval_const_int(left, const_map) is not None:
            loop_var = r_var
            bound_node = left
            cmp_op = _flip[cmp_op]
    if not loop_var:
        return (None, None, None, None, None, None, None)
    if record_census:
        fo4_state._LOOPVAR_LEAVES.add(loop_var)
    bound = _eval_const_int(bound_node, const_map)
    if bound is None:
        return (loop_var, None, None, cmp_op, None, None, None)
    init_val = init_lookup(loop_var) if callable(init_lookup) else None
    if init_val is None or not isinstance(init_val, int) or isinstance(init_val, bool):
        return (loop_var, None, bound, cmp_op, None, None, None)
    body = stmt.get("statement", {})
    if not isinstance(body, dict):
        return (loop_var, init_val, bound, cmp_op, None, None, None)
    items = body.get("items") or () if body.get("kind") == "SequentialBlockStatement" else (body,)
    step_hits = []
    for idx, it in enumerate(items):
        if not isinstance(it, dict):
            continue
        if it.get("kind") == "ExpressionStatement" and isinstance(it.get("expr"), dict):
            ex = it["expr"]
            if _stmt_writes_var(ex, loop_var):
                sv = _extract_while_step(ex, loop_var, const_map)
                if sv is None:
                    return (loop_var, init_val, bound, cmp_op, None, None, "unrecognised-step")
                step_hits.append((idx, sv))
        elif _stmt_writes_var(it, loop_var):
            return (loop_var, init_val, bound, cmp_op, None, None, "unrecognised-step")
    if len(step_hits) != 1:
        return (loop_var, init_val, bound, cmp_op, None, None, "unrecognised-step")
    step_idx, step = step_hits[0]
    if is_do_while:
        nxt_i = _advance_while_step(init_val, step)
        if _loop_continues(nxt_i, bound, cmp_op):
            reason = _while_step_reaches_bound(step, nxt_i, bound, cmp_op)
        else:
            reason = None
    else:
        reason = _while_step_reaches_bound(step, init_val, bound, cmp_op)
    if reason is not None:
        return (loop_var, init_val, bound, cmp_op, None, None, reason)
    return (loop_var, init_val, bound, cmp_op, step, step_idx, None)


def _build_while_iter_stmt(body, loop_var, i_val, step, step_idx, lv_type=None):
    """Build one unrolled while/do-while iteration substituting loop_var before/after step_idx."""
    if not isinstance(body, dict):
        return body
    lit_before = _typed_int_literal_node(i_val, lv_type)
    next_i = _advance_while_step(i_val, step)
    lit_after = _typed_int_literal_node(next_i, lv_type)
    if body.get("kind") == "SequentialBlockStatement":
        new_items = []
        for idx, it in enumerate(body.get("items") or ()):
            if idx == step_idx:
                continue
            if idx < step_idx:
                new_items.append(_substitute_idents(it, {loop_var: lit_before}))
            else:
                new_items.append(_substitute_idents(it, {loop_var: lit_after}))
        return {"kind": "SequentialBlockStatement", "items": new_items}
    return {"kind": "SequentialBlockStatement", "items": []}


def _compute_while_run_vals(init_val, bound, cmp_op, step, max_iter, is_do_while=False):
    """Return (run_vals, run_capped, final_i) for a validated while/do-while loop."""
    vals = []
    cur_i = init_val
    n = 0
    if is_do_while:
        while n < max_iter:
            vals.append(cur_i)
            cur_i = _advance_while_step(cur_i, step)
            n += 1
            if not _loop_continues(cur_i, bound, cmp_op):
                break
        capped = bool(n >= max_iter and _loop_continues(cur_i, bound, cmp_op))
    else:
        while n < max_iter and _loop_continues(cur_i, bound, cmp_op):
            vals.append(cur_i)
            cur_i = _advance_while_step(cur_i, step)
            n += 1
        capped = bool(n >= max_iter and _loop_continues(cur_i, bound, cmp_op))
    return vals, capped, cur_i


_WHILE_SSA_BLOCKER_KINDS = frozenset((
    "ReturnStatement",
    "NonblockingAssignmentExpression", "LoopStatement", "DoWhileStatement",
    "ForeachLoopStatement", "ForeverStatement",
))


def _jump_stmt_kind(stmt):
    """Return 'brk', 'cont', or None for a direct break/continue jump statement."""
    if not isinstance(stmt, dict):
        return None
    ck = stmt.get("kind", "")
    if ck == "BreakStatement":
        return "brk"
    if ck == "ContinueStatement":
        return "cont"
    if ck == "JumpStatement":
        boc = stmt.get("breakOrContinue")
        btxt = (boc.get("text", "") if isinstance(boc, dict) else "").strip().lower()
        if btxt == "break":
            return "brk"
        if btxt == "continue":
            return "cont"
    return None

_WHILE_DECL_ONLY_KINDS = frozenset((
    "DataDeclaration", "ParameterDeclarationStatement",
    "TypedefDeclaration", "PackageImportDeclaration", "EmptyStatement",
))

_WHILE_FB_HARD_BLOCKER_KINDS = frozenset((
    "ReturnStatement", "NonblockingAssignmentExpression",
))


def _unwrap_while_expr(node):
    cur = node
    while isinstance(cur, dict):
        cur = _unwrap_prop_seq(cur)
        if isinstance(cur, dict) and cur.get("kind") == "ParenthesizedExpression":
            nxt = cur.get("expression") or cur.get("expr")
            if isinstance(nxt, dict):
                cur = nxt
                continue
        break
    return cur


def _invert_while_exit_cond(cond_node):
    """Invert a simple exit guard from `if (<exit>) break;` into a while condition."""
    cur = _unwrap_while_expr(cond_node)
    if not isinstance(cur, dict):
        return None
    ck = cur.get("kind", "")
    if ck == "UnaryLogicalNotExpression":
        opnd = cur.get("operand") or cur.get("expr")
        return _unwrap_while_expr(opnd) if isinstance(opnd, dict) else None
    inv_map = {
        "GreaterThanEqualExpression": ("LessThanExpression", "<"),
        "GreaterThanExpression": ("LessThanEqualExpression", "<="),
        "LessThanEqualExpression": ("GreaterThanExpression", ">"),
        "LessThanExpression": ("GreaterThanEqualExpression", ">="),
        "EqualityExpression": ("InequalityExpression", "!="),
    }
    inv = inv_map.get(ck)
    if inv is None:
        return None
    inv_kind, inv_txt = inv
    left = cur.get("left")
    right = cur.get("right")
    if not isinstance(left, dict) or not isinstance(right, dict):
        return None
    return {
        "kind": inv_kind,
        "left": left,
        "operatorToken": {"kind": "Punct", "text": inv_txt},
        "right": right,
    }


def _is_pure_break_stmt(st):
    cur = st
    while isinstance(cur, dict) and cur.get("kind") == "SequentialBlockStatement":
        non_empty = [
            it for it in (cur.get("items") or ())
            if isinstance(it, dict) and it.get("kind") != "EmptyStatement"
        ]
        if len(non_empty) != 1:
            return False
        cur = non_empty[0]
    if not isinstance(cur, dict):
        return False
    ck = cur.get("kind", "")
    if ck == "BreakStatement":
        return True
    if ck == "JumpStatement":
        boc = cur.get("breakOrContinue")
        btxt = (boc.get("text", "") if isinstance(boc, dict) else "").strip().lower()
        return btxt == "break"
    return False


def _extract_while1_leading_break(body):
    """For `while (1) begin if (exit_cond) break; ... end`, return (idx, exit_cond, stripped_body)."""
    if not isinstance(body, dict) or body.get("kind") != "SequentialBlockStatement":
        return (None, None, None)
    items = body.get("items") or ()
    first_idx = None
    for idx, it in enumerate(items):
        if not isinstance(it, dict):
            continue
        if it.get("kind", "") in _WHILE_DECL_ONLY_KINDS:
            continue
        first_idx = idx
        break
    if first_idx is None:
        return (None, None, None)
    head = items[first_idx]
    if head.get("kind") != "ConditionalStatement" or head.get("elseClause"):
        return (None, None, None)
    if not _is_pure_break_stmt(head.get("statement")):
        return (None, None, None)
    conds = (head.get("predicate") or {}).get("conditions") or ()
    if len(conds) != 1 or not isinstance(conds[0], dict):
        return (None, None, None)
    exit_cond = conds[0].get("expr")
    if not isinstance(exit_cond, dict):
        return (None, None, None)
    for idx, it in enumerate(items):
        if idx == first_idx or not isinstance(it, dict):
            continue
        if _stmt_jump_kinds(it):
            return (None, None, None)
    stripped = {
        "kind": "SequentialBlockStatement",
        "items": [it for idx, it in enumerate(items) if idx != first_idx],
    }
    return (first_idx, exit_cond, stripped)


def _collect_while_break_conds(body):
    """Collect guard expressions from direct `if (cond) break/continue;` statements in `body`."""
    out = []
    if not isinstance(body, dict):
        return out
    stack = [body]
    seen = set()
    while stack:
        cur = stack.pop()
        if not isinstance(cur, dict):
            continue
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        ck = cur.get("kind", "")
        if ck in _LOOP_STMT_KINDS or ck == "FunctionDeclaration":
            continue
        if ck == "ConditionalStatement":
            if _stmt_jump_kinds(cur.get("statement")) or _stmt_jump_kinds(cur.get("elseClause")):
                for c in ((cur.get("predicate") or {}).get("conditions") or ()):
                    if isinstance(c, dict) and isinstance(c.get("expr"), dict):
                        out.append(c["expr"])
            if isinstance(cur.get("statement"), dict):
                stack.append(cur["statement"])
            if isinstance(cur.get("elseClause"), dict):
                stack.append(cur["elseClause"])
        elif ck == "ElseClause":
            inner = cur.get("clause") or cur.get("statement")
            if isinstance(inner, dict):
                stack.append(inner)
        elif ck == "SequentialBlockStatement":
            for it in (cur.get("items") or ()):
                if isinstance(it, dict):
                    stack.append(it)
        elif ck == "CaseStatement":
            for it in (cur.get("items") or ()):
                if isinstance(it, dict):
                    b = it.get("clause") or it.get("statement") or it.get("body")
                    if isinstance(b, dict):
                        stack.append(b)
    return out


def _body_has_fb_hard_blocker(body):
    """True iff `body` has nonblocking assigns, return, or task-call statements."""
    if not isinstance(body, dict):
        return True
    stack = [body]
    seen = set()
    while stack:
        cur = stack.pop()
        if isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
            continue
        if not isinstance(cur, dict):
            continue
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        ck = cur.get("kind", "")
        if ck == "FunctionDeclaration":
            continue
        if ck in _WHILE_FB_HARD_BLOCKER_KINDS:
            return True
        if ck == "ExpressionStatement":
            ex = cur.get("expr")
            if isinstance(ex, dict) and ex.get("kind") == "InvocationExpression":
                return True
        for kk, vv in cur.items():
            if kk not in ("trivia", "operatorToken", "identifier", "literal") and isinstance(vv, (dict, list)):
                stack.append(vv)
    return False


def _strip_jumps_for_fb(body):
    """Shallow-copy `body` replacing direct break/continue jumps with EmptyStatement."""
    if not isinstance(body, dict):
        return body

    def _rw(n):
        if isinstance(n, dict):
            nk = n.get("kind", "")
            if nk in _LOOP_STMT_KINDS or nk == "FunctionDeclaration":
                return n
            if nk in ("BreakStatement", "ContinueStatement"):
                return {"kind": "EmptyStatement"}
            if nk == "JumpStatement":
                boc = n.get("breakOrContinue")
                btxt = (boc.get("text", "") if isinstance(boc, dict) else "").strip().lower()
                if btxt in ("break", "continue"):
                    return {"kind": "EmptyStatement"}
                return n
            changed = False
            out = {}
            for k, v in n.items():
                if k in ("trivia", "operatorToken", "identifier", "literal"):
                    out[k] = v
                elif isinstance(v, (dict, list)):
                    nv = _rw(v)
                    if nv is not v:
                        changed = True
                    out[k] = nv
                else:
                    out[k] = v
            return out if changed else n
        if isinstance(n, list):
            changed = False
            out = []
            for it in n:
                if isinstance(it, (dict, list)):
                    nit = _rw(it)
                    if nit is not it:
                        changed = True
                    out.append(nit)
                else:
                    out.append(it)
            return out if changed else n
        return n

    return _rw(body)


def _collect_selector_idents(body):
    """Collect identifier names referenced inside array/part-select expressions in `body`."""
    out = set()
    if not isinstance(body, dict):
        return out
    stack = [body]
    seen = set()
    while stack:
        cur = stack.pop()
        if isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
            continue
        if not isinstance(cur, dict):
            continue
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        ck = cur.get("kind", "")
        if ck == "FunctionDeclaration":
            continue
        if ck in ("IdentifierSelectName", "ArtificialExprSelect"):
            for sel in (cur.get("selectors") or ()):
                if isinstance(sel, dict):
                    out.update(_collect_all_idents(sel))
            continue
        if ck in ("ElementSelectExpression", "ElementSelect"):
            sel = cur.get("select") or cur.get("selector")
            if isinstance(sel, dict):
                out.update(_collect_all_idents(sel))
        if ck in ("SimpleRangeSelect", "RangeSelect", "AscendingRangeSelect", "DescendingRangeSelect"):
            out.update(_collect_all_idents(cur))
            continue
        for kk, vv in cur.items():
            if kk not in ("trivia", "operatorToken", "identifier", "literal") and isinstance(vv, (dict, list)):
                stack.append(vv)
    return out


def _while_fb_counter_vars(lbody, wcond, break_conds, wlv, pre_snap, const_map,
                           step_stmts=None, init_const_names=None):
    """Return const-seeded condition/break/selector vars written only by pure constant steps in `lbody`/`step_stmts`."""
    _scan_roots = [lbody] + list(step_stmts or ())
    cands = set()
    if wlv:
        cands.add(wlv)
    if isinstance(wcond, dict):
        cands.update(_collect_all_idents(wcond))
    for bc in (break_conds or ()):
        if isinstance(bc, dict):
            cands.update(_collect_all_idents(bc))
    for _sr in _scan_roots:
        cands.update(_collect_selector_idents(_sr))
    def _seed_is_const_int(seed):
        if not isinstance(seed, dict):
            return False
        if _eval_const_int(seed, const_map) is not None:
            return True
        if seed.get("kind") == "ArtificialMux":
            brs = seed.get("branches") or ()
            return bool(brs) and all(
                isinstance(b, dict) and _eval_const_int(b, const_map) is not None
                for b in brs
            )
        return False

    counters = set()
    for v in cands:
        seed = pre_snap.get(v)
        _has_const_seed = (
            _seed_is_const_int(seed)
            or (init_const_names is not None and v in init_const_names)
        )
        if not _has_const_seed:
            continue
        step_hits = 0
        bad_write = False
        stack = list(_scan_roots)
        seen = set()
        while stack and not bad_write:
            cur = stack.pop()
            if isinstance(cur, list):
                for it in cur:
                    if isinstance(it, (dict, list)):
                        stack.append(it)
                continue
            if not isinstance(cur, dict):
                continue
            cid = id(cur)
            if cid in seen:
                continue
            seen.add(cid)
            ck = cur.get("kind", "")
            if ck == "FunctionDeclaration":
                continue
            is_write_node = (
                ck in ("AssignmentExpression", "NonblockingAssignmentExpression")
                or ck in _COMPOUND_ASSIGN_OPS
                or ck in ("PostincrementExpression", "UnaryPreincrementExpression",
                          "PostdecrementExpression", "UnaryPredecrementExpression")
            )
            if is_write_node and _stmt_writes_var(cur, v):
                if ck == "NonblockingAssignmentExpression":
                    bad_write = True
                    break
                if _extract_while_step(cur, v, const_map) is None:
                    bad_write = True
                    break
                step_hits += 1
                continue
            for kk, vv in cur.items():
                if kk not in ("trivia", "operatorToken", "identifier", "literal") and isinstance(vv, (dict, list)):
                    stack.append(vv)
        if not bad_write and step_hits >= 1:
            counters.add(v)
    if counters:
        written = set()
        for _sr in _scan_roots:
            written.update(_collect_proc_written_bases(_sr))
        if written and written <= counters:
            return set()
    return counters


def _static_bound_bitwidth(expr, const_map=None):
    """Return statically known bit-width of a loop-bound signal/slice expression, or None."""
    cur = _unwrap_while_expr(expr)
    if not isinstance(cur, dict):
        return None
    ck = cur.get("kind", "")
    sels = None
    if ck in ("IdentifierSelectName", "ArtificialExprSelect"):
        sels = cur.get("selectors") or ()
    elif ck == "ElementSelectExpression":
        s = cur.get("select") or cur.get("selector")
        sels = (s,) if isinstance(s, dict) else ()
    if sels:
        last = sels[-1]
        if isinstance(last, dict):
            inner = last.get("selector", last) if last.get("kind") == "ElementSelect" else last
            if isinstance(inner, dict):
                ik = inner.get("kind", "")
                if ik in ("SimpleRangeSelect", "RangeSelect"):
                    l = _eval_const_int(inner.get("left"), const_map)
                    r = _eval_const_int(inner.get("right"), const_map)
                    if l is not None and r is not None:
                        return abs(l - r) + 1
                elif ik in ("AscendingRangeSelect", "DescendingRangeSelect"):
                    w = _eval_const_int(inner.get("right"), const_map)
                    if w is not None and w > 0:
                        return w
                elif ik == "BitSelect":
                    return 1
        return None
    if ck == "IdentifierName":
        nm = get_text_safe(cur.get("identifier"))
        cur_mod = fo4_state._CUR_MODULE[0] or ""
        ent = (fo4_state._R3_DECL.get(cur_mod) or {}).get(nm) if (cur_mod and nm) else None
        if isinstance(ent, tuple) and len(ent) == 3:
            dims, upd, _tname = ent
            if upd == 0 and dims:
                prod = 1
                for dm in dims:
                    if not isinstance(dm, int) or dm <= 0:
                        return None
                    prod *= dm
                return prod
    return None


def _body_has_nested_loop(body):
    """True iff `body` contains a nested procedural loop statement."""
    if not isinstance(body, dict):
        return False
    stack = [body]
    seen = set()
    while stack:
        cur = stack.pop()
        if isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
            continue
        if not isinstance(cur, dict):
            continue
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        ck = cur.get("kind", "")
        if ck == "FunctionDeclaration":
            continue
        if ck in ("ForLoopStatement", "LoopStatement", "DoWhileStatement",
                  "ForeachLoopStatement", "ForeverStatement"):
            return True
        for kk, vv in cur.items():
            if kk not in ("trivia", "operatorToken", "identifier", "literal") and isinstance(vv, (dict, list)):
                stack.append(vv)
    return False


def _extract_bound_expr(wcond, wl_cm=None, is_repeat=False):
    if is_repeat:
        return wcond
    cur = _unwrap_while_expr(wcond)
    if not isinstance(cur, dict):
        return None
    ck = cur.get("kind", "")
    if "Less" in ck or "Greater" in ck or "Inequality" in ck:
        left = _unwrap_while_expr(cur.get("left"))
        right = _unwrap_while_expr(cur.get("right"))
        if isinstance(left, dict) and left.get("kind") == "IdentifierName" and _eval_const_int(right, wl_cm) is None:
            return right
        if isinstance(right, dict) and right.get("kind") == "IdentifierName" and _eval_const_int(left, wl_cm) is None:
            return left
    return None


def _unresolved_loop_fb_iters(wcond, lbody, wl_cm=None, is_repeat=False):
    """Return conservative fallback iteration count (2 default; 4 nested/3-bit-jump; 8 non-nested >=4-bit)."""
    if fo4_state._WHILE_FB_DEPTH[0] == 0 and fo4_state._FOR_LOOP_DEPTH[0] == 0:
        bexpr = _extract_bound_expr(wcond, wl_cm, is_repeat=is_repeat)
        bw = _static_bound_bitwidth(bexpr, wl_cm)
        has_nested = _body_has_nested_loop(lbody)
        if bw is not None and bw >= 4:
            return 4 if has_nested else 8
        if bw == 3 and (bool(_stmt_jump_kinds(lbody)) or has_nested):
            return 4
    return 2


def _strip_var_writes(stmt, var):
    """Shallow-copy `stmt` replacing direct ExpressionStatement writes to `var` with EmptyStatement."""
    if not isinstance(stmt, dict) or not var:
        return stmt

    def _is_var_write_expr(ex):
        if not isinstance(ex, dict):
            return False
        ek = ex.get("kind", "")
        if (ek in ("AssignmentExpression", "NonblockingAssignmentExpression")
                or ek in _COMPOUND_ASSIGN_OPS
                or ek in ("PostincrementExpression", "UnaryPreincrementExpression",
                          "PostdecrementExpression", "UnaryPredecrementExpression")):
            return _stmt_writes_var(ex, var)
        return False

    def _rw(n):
        if isinstance(n, dict):
            nk = n.get("kind", "")
            if nk in _LOOP_STMT_KINDS or nk == "FunctionDeclaration":
                return n
            if nk == "ExpressionStatement" and _is_var_write_expr(n.get("expr")):
                return {"kind": "EmptyStatement"}
            changed = False
            out = {}
            for k, v in n.items():
                if k in ("trivia", "operatorToken", "identifier", "literal"):
                    out[k] = v
                elif isinstance(v, (dict, list)):
                    nv = _rw(v)
                    if nv is not v:
                        changed = True
                    out[k] = nv
                else:
                    out[k] = v
            return out if changed else n
        if isinstance(n, list):
            changed = False
            out = []
            for it in n:
                if isinstance(it, (dict, list)):
                    nit = _rw(it)
                    if nit is not it:
                        changed = True
                    out.append(nit)
                else:
                    out.append(it)
            return out if changed else n
        return n

    return _rw(stmt)


def _stmt_must_step_var(stmt, var):
    """True iff every non-breaking control-flow path through `stmt` steps `var`."""
    if not isinstance(stmt, dict):
        return False
    sk = stmt.get("kind", "")
    if sk == "SequentialBlockStatement":
        return any(_stmt_must_step_var(it, var) for it in (stmt.get("items") or ()))
    if sk == "ElseClause":
        inner = stmt.get("clause") or stmt.get("statement")
        return _stmt_must_step_var(inner, var)
    if sk == "ExpressionStatement":
        ex = stmt.get("expr")
        return isinstance(ex, dict) and _stmt_writes_var(ex, var)
    if sk == "ConditionalStatement":
        t_st = stmt.get("statement")
        e_st = stmt.get("elseClause")
        if not isinstance(e_st, dict):
            return False
        e_inner = (e_st.get("clause") or e_st.get("statement")) if e_st.get("kind") == "ElseClause" else e_st
        t_ok = _stmt_must_step_var(t_st, var) or _is_pure_break_stmt(t_st)
        e_ok = _stmt_must_step_var(e_st, var) or _is_pure_break_stmt(e_inner)
        return t_ok and e_ok and (_stmt_must_step_var(t_st, var) or _stmt_must_step_var(e_st, var))
    if sk == "CaseStatement":
        items = stmt.get("items") or ()
        has_def = False
        any_step = False
        for it in items:
            if not isinstance(it, dict):
                return False
            if it.get("kind") == "DefaultCaseItem":
                has_def = True
            body = it.get("clause") or it.get("statement") or it.get("body")
            b_step = _stmt_must_step_var(body, var)
            if not (b_step or _is_pure_break_stmt(body)):
                return False
            if b_step:
                any_step = True
        return has_def and any_step
    return False


def _extract_while_bounded_multistep(stmt, init_lookup, const_map=None, is_do_while=False):
    """For bounded while/do-while whose counter steps in every arm, return (loop_var, init, bound, cmp, worst_trips)."""
    wlv, winit, wbnd, wcmp, _wstep, _wsi, wrsn = _extract_while_bounds(
        stmt, init_lookup, const_map, record_census=False, is_do_while=is_do_while,
    )
    if wrsn != "unrecognised-step" or wlv is None or winit is None or wbnd is None or wcmp is None:
        return None
    body = stmt.get("statement", {})
    if not isinstance(body, dict) or not _stmt_must_step_var(body, wlv):
        return None
    steps = []
    stack = [body]
    seen = set()
    while stack:
        cur = stack.pop()
        if isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
            continue
        if not isinstance(cur, dict):
            continue
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        ck = cur.get("kind", "")
        if ck in _LOOP_STMT_KINDS or ck == "FunctionDeclaration":
            continue
        is_write = (
            ck in ("AssignmentExpression", "NonblockingAssignmentExpression")
            or ck in _COMPOUND_ASSIGN_OPS
            or ck in ("PostincrementExpression", "UnaryPreincrementExpression",
                      "PostdecrementExpression", "UnaryPredecrementExpression")
        )
        if is_write and _stmt_writes_var(cur, wlv):
            if ck == "NonblockingAssignmentExpression":
                return None
            sv = _extract_while_step(cur, wlv, const_map)
            if sv is None:
                return None
            if is_do_while:
                nxt_i = _advance_while_step(winit, sv)
                if _loop_continues(nxt_i, wbnd, wcmp) and _while_step_reaches_bound(sv, nxt_i, wbnd, wcmp) is not None:
                    return None
            elif _while_step_reaches_bound(sv, winit, wbnd, wcmp) is not None:
                return None
            steps.append(sv)
            continue
        for kk, vv in cur.items():
            if kk not in ("trivia", "operatorToken", "identifier", "literal") and isinstance(vv, (dict, list)):
                stack.append(vv)
    if not steps:
        return None
    worst_trips = 0
    for sv in steps:
        vals, capped, _ = _compute_while_run_vals(
            winit, wbnd, wcmp, sv, fo4_state._UNROLL_CAP, is_do_while=is_do_while,
        )
        if capped:
            return None
        if len(vals) > worst_trips:
            worst_trips = len(vals)
    if worst_trips < 1 or worst_trips > fo4_state._UNROLL_CAP:
        return None
    return (wlv, winit, wbnd, wcmp, worst_trips)


def _stmt_can_use_while_ssa(body):
    """Iterative check: True iff loop body is safe for loop-carried SSA unrolling."""
    if not isinstance(body, dict):
        return False
    stack = [body]
    seen = set()
    while stack:
        cur = stack.pop()
        if isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
            continue
        if not isinstance(cur, dict):
            continue
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        ck = cur.get("kind", "")
        if ck == "FunctionDeclaration":
            continue
        if ck in _WHILE_SSA_BLOCKER_KINDS:
            return False
        if ck == "ForLoopStatement" and _stmt_jump_kinds(cur.get("statement")):
            return False
        if ck == "ExpressionStatement":
            ex = cur.get("expr")
            if isinstance(ex, dict) and ex.get("kind") == "InvocationExpression":
                return False
        for kk, vv in cur.items():
            if kk not in ("trivia", "operatorToken", "identifier", "literal") and isinstance(vv, (dict, list)):
                stack.append(vv)
    return True


def _while_ssa_decl_meta(lhs_bases):
    """Build decl_meta dict from module-level _R3_DECL entries for `lhs_bases`."""
    cur_mod = fo4_state._CUR_MODULE[0] or ""
    r3_tab = fo4_state._R3_DECL.get(cur_mod, {}) if cur_mod else {}
    out = {}
    for bn in lhs_bases:
        ent = r3_tab.get(bn)
        if not (isinstance(ent, tuple) and len(ent) == 3):
            continue
        dims, upd, tname = ent
        if upd != 0 or dims is None:
            continue
        prod = 1
        ok = True
        for dm in dims:
            if not (isinstance(dm, int) and dm > 0):
                ok = False
                break
            prod *= dm
        if not ok:
            continue
        if tname:
            out[bn] = (None, (cur_mod, tname, prod))
        elif dims:
            out[bn] = (prod, None)
    return out


def _negate_any_guard(guards, dag_budget=None, ssa_bindings=None,
                      nonfold_ids=None, no_inv_ids=None):
    """Return !(g0 || g1 || ...) checkpointed into ssa_bindings, or None if guards is empty."""
    if not guards:
        return None
    acc = guards[0]
    for g in guards[1:]:
        acc = {
            "kind": "BinaryExpression",
            "left": acc,
            "operatorToken": {"kind": "Punct", "text": "||"},
            "right": g,
        }
        if dag_budget is not None and dag_budget[2] is None:
            _dag_budget_account(acc, dag_budget)
    node = {"kind": "UnaryLogicalNotExpression", "operand": acc}
    if dag_budget is not None and dag_budget[2] is None:
        _dag_budget_account(node, dag_budget)
    return _maybe_checkpoint_ssa(
        node, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
    )


def _combine_jump_guard(outer_p, inner_p, dag_budget=None, ssa_bindings=None,
                        nonfold_ids=None, no_inv_ids=None):
    """Combine outer branch predicate with inner jump exit guard."""
    node = {
        "kind": "BinaryExpression",
        "left": outer_p,
        "operatorToken": {"kind": "Punct", "text": "&&"},
        "right": inner_p,
    }
    if dag_budget is not None and dag_budget[2] is None:
        _dag_budget_account(node, dag_budget)
    return _maybe_checkpoint_ssa(
        node, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
    )


def _mux_jump_snaps(cur_vars, exits, skip_names, lhs_bases, decl_meta=None,
                    dag_budget=None, ssa_bindings=None, nonfold_ids=None, no_inv_ids=None):
    """Overlay guarded (guard_expr, snap_vars) jump snapshots onto cur_vars in reverse priority order."""
    zero = {"kind": "IntegerLiteralExpression",
            "literal": {"kind": "IntegerLiteral", "text": "0"}}
    for guard_expr, snap_vars in reversed(exits):
        cand_keys = set()
        for nm, sv in snap_vars.items():
            if nm in skip_names:
                continue
            if lhs_bases is not None and nm.split("[", 1)[0].split(".", 1)[0] not in lhs_bases:
                continue
            if cur_vars.get(nm) is not sv:
                cand_keys.add(nm)
        for nm in cur_vars:
            if nm in skip_names or nm in snap_vars:
                continue
            if lhs_bases is not None and nm.split("[", 1)[0].split(".", 1)[0] not in lhs_bases:
                continue
            cand_keys.add(nm)
        for nm in sorted(cand_keys):
            s_val = snap_vars.get(nm, zero)
            c_val = cur_vars.get(nm, zero)
            if s_val is c_val:
                continue
            cond_node = {
                "kind": "ConditionalExpression",
                "predicate": guard_expr,
                "left": s_val,
                "right": c_val,
            }
            if decl_meta is not None and nm in decl_meta:
                cond_node = _stamp_decl_meta_on_node(
                    cond_node, decl_meta[nm],
                    nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, dag_budget=dag_budget,
                )
            if dag_budget is not None and dag_budget[2] is None and _dag_budget_account(cond_node, dag_budget):
                _dag_budget_trip(dag_budget, nm, [nm], cur_vars, nonfold_ids, no_inv_ids)
            if dag_budget is not None and dag_budget[2] is not None:
                return False
            cur_vars[nm] = _maybe_checkpoint_ssa(
                cond_node, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
            )
    return True


def _apply_inline_iter_jumps(cur_vars, iter_jctx, all_brk_exits, skip_names, decl_meta,
                             dag_budget, ssa_bindings, nonfold_ids, no_inv_ids):
    """Apply per-iteration break/continue exits for exact-unrolled loops.

    Returns (ok, stop_loop).
    """
    cont_exits = iter_jctx["cont"]
    brk_exits = iter_jctx["brk"]
    stopped = iter_jctx["stopped"]
    stop_emitted = bool(iter_jctx.get("stop_emitted"))
    if stopped == "brk":
        if cont_exits:
            all_brk_exits.extend(brk_exits)
            cur_vars.clear()
            cur_vars.update(cont_exits[-1][1])
            if len(cont_exits) > 1:
                if not _mux_jump_snaps(
                    cur_vars, cont_exits[:-1], skip_names, None,
                    decl_meta=decl_meta, dag_budget=dag_budget,
                    ssa_bindings=ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                ):
                    return False, False
            return True, False
        if stop_emitted and brk_exits:
            cur_vars.clear()
            cur_vars.update(brk_exits[-1][1])
            all_brk_exits.extend(brk_exits[:-1])
        else:
            all_brk_exits.extend(brk_exits)
        return True, True
    if brk_exits:
        all_brk_exits.extend(brk_exits)
    if stopped == "cont" and stop_emitted and cont_exits:
        cur_vars.clear()
        cur_vars.update(cont_exits[-1][1])
        if len(cont_exits) > 1:
            if not _mux_jump_snaps(
                cur_vars, cont_exits[:-1], skip_names, None,
                decl_meta=decl_meta, dag_budget=dag_budget,
                ssa_bindings=ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
            ):
                return False, False
    elif cont_exits:
        if not _mux_jump_snaps(
            cur_vars, cont_exits, skip_names, None,
            decl_meta=decl_meta, dag_budget=dag_budget,
            ssa_bindings=ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
        ):
            return False, False
    return True, False


def _unroll_while_via_ssa(iter_stmts, local_map, active_conds, func_map, const_map,
                          param_types, unroll_const_map, fn_const_map, fn_param_types,
                          fn_unroll_const_map, body_decls, loop_var=None,
                          wrap_conds=None, force_overwrite_scalars=False,
                          extra_skip_names=None, step_stmts=None):
    """Unroll bounded while/do-while/repeat iterations via _process_stmt_inline + _wrap_ssa_graph.

    Returns True on success, or False to fail closed to the multi-driver loop walker.
    """
    if not iter_stmts:
        return True
    _skip_names = set(body_decls or ())
    if loop_var:
        _skip_names.add(loop_var)
    if extra_skip_names:
        _skip_names.update(extra_skip_names)
    _all_stmts = list(iter_stmts) + list(step_stmts or ())
    _lhs_bases = {
        _nm.split("[", 1)[0].split(".", 1)[0]
        for _s in _all_stmts
        for _nm in _loop_body_lhs_names(_s)
    }
    for _s in _all_stmts:
        _lhs_bases.update(_collect_proc_written_bases(_s))
    _lhs_bases -= _skip_names
    _scope = [dict(const_map or {}), dict(param_types or {}), unroll_const_map]
    _size_memo = {}
    _nonfold_ids = {}
    _no_inv_ids = {}
    _nonconst_memo = {}
    _dag_budget = _make_dag_budget()
    _ssa_bindings = []
    _decl_meta = _while_ssa_decl_meta(_lhs_bases)
    _trivial_seed_kinds = (
        "IdentifierName", "IntegerLiteralExpression", "IntegerVectorExpression", "ArtificialSsaSlot",
    )
    ssa_vars = {}
    _init_slots = {}
    seeded_scalars = set()
    _snap_memo = {}
    for _k, _v in local_map.items():
        if not isinstance(_v, dict) or _k in _skip_names or _v.get("__uninit_decl"):
            continue
        if _k.split("[", 1)[0].split(".", 1)[0] in _lhs_bases:
            _sv = _snapshot_mux_for_ssa(_v, _snap_memo)
            if _sv.get("kind", "") not in _trivial_seed_kinds:
                fo4_state._SSA_NEXT_ID[0] += 1
                _sid = f"s{fo4_state._SSA_NEXT_ID[0]}"
                _bind_rec = _copy_dunders(_sv, {
                    "kind": "ArtificialSsaBind",
                    "slot_tag": {"kind": "ArtificialTag", "text": _sid},
                    "expr": _sv,
                })
                _ssa_bindings.append(_bind_rec)
                _slot = _copy_dunders(_sv, {
                    "kind": "ArtificialSsaSlot",
                    "slot_tag": {"kind": "ArtificialTag", "text": _sid},
                })
                _nonfold_ids[id(_slot)] = _slot
                _no_inv_ids[id(_slot)] = _slot
                _dag_budget[4][id(_slot)] = (_slot, 0, 0)
                ssa_vars[_k] = _slot
                _init_slots[_k] = _slot
            else:
                ssa_vars[_k] = _sv
                _init_slots[_k] = _sv
            if not active_conds and fo4_state._COND_ELSE_DEPTH[0] == 0 and "[" not in _k and "." not in _k:
                seeded_scalars.add(_k)
    _before_ids = {_k: id(_v) for _k, _v in ssa_vars.items()}
    _all_brk_exits = []
    for _istmt in iter_stmts:
        _folded = _fold_const_selects(_istmt, _scope[0], _scope[1])
        _iter_jctx = {"cont": [], "brk": [], "stopped": None}
        _process_stmt_inline(
            _folded, ssa_vars, func_map, depth=1,
            fn_const_map=fn_const_map, fn_param_types=fn_param_types,
            fn_unroll_const_map=fn_unroll_const_map, scope=_scope,
            size_memo=_size_memo, nonfold_ids=_nonfold_ids,
            no_inv_ids=_no_inv_ids, nonconst_memo=_nonconst_memo,
            dag_budget=_dag_budget, ssa_bindings=_ssa_bindings,
            decl_meta=_decl_meta, jump_ctx=_iter_jctx,
        )
        if _dag_budget[2] is not None:
            return False
        if _iter_jctx["stopped"] == "brk" and _iter_jctx["cont"]:
            return False
        if _iter_jctx["cont"]:
            if not _mux_jump_snaps(
                ssa_vars, _iter_jctx["cont"], _skip_names, _lhs_bases,
                decl_meta=_decl_meta, dag_budget=_dag_budget,
                ssa_bindings=_ssa_bindings, nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids,
            ):
                return False
        if _iter_jctx["brk"]:
            _all_brk_exits.extend(_iter_jctx["brk"])
        if _iter_jctx["stopped"] == "brk":
            break
        if step_stmts:
            for _ss in step_stmts:
                _process_stmt_inline(
                    _fold_const_selects(_ss, _scope[0], _scope[1]), ssa_vars, func_map, depth=1,
                    fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                    fn_unroll_const_map=fn_unroll_const_map, scope=_scope,
                    size_memo=_size_memo, nonfold_ids=_nonfold_ids,
                    no_inv_ids=_no_inv_ids, nonconst_memo=_nonconst_memo,
                    dag_budget=_dag_budget, ssa_bindings=_ssa_bindings,
                    decl_meta=_decl_meta, jump_ctx=None,
                )
                if _dag_budget[2] is not None:
                    return False
    if _all_brk_exits:
        if not _mux_jump_snaps(
            ssa_vars, _all_brk_exits, _skip_names, _lhs_bases,
            decl_meta=_decl_meta, dag_budget=_dag_budget,
            ssa_bindings=_ssa_bindings, nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids,
        ):
            return False
    _changed = [
        (_k, _v) for _k, _v in ssa_vars.items()
        if (isinstance(_v, dict)
            and id(_v) != _before_ids.get(_k)
            and _k not in _skip_names
            and not _v.get("__uninit_decl"))
    ]
    if not _changed:
        return False
    _slot_memo = {}
    for _k, _v in _changed:
        _res_v = _v
        if wrap_conds and _k in _init_slots:
            _init_v = _init_slots[_k]
            for _wc in wrap_conds:
                _res_v = {
                    "kind": "ConditionalExpression",
                    "predicate": _wc,
                    "left": _res_v,
                    "right": _init_v,
                }
                if _k in _decl_meta:
                    _res_v = _stamp_decl_meta_on_node(
                        _res_v, _decl_meta[_k],
                        nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids, dag_budget=_dag_budget,
                    )
                _res_v = _maybe_checkpoint_ssa(
                    _res_v, _dag_budget, _ssa_bindings,
                    nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids,
                )
        _wrapped = _wrap_ssa_graph(_res_v, _ssa_bindings, _slot_memo=_slot_memo)
        if isinstance(_wrapped, dict) and _wrapped.get("kind") == "ArtificialSeqGraph":
            _wrapped["__snap_frozen"] = True
        _prev_v = local_map.get(_k)
        _mark_mw = (
            fo4_state._FOR_LOOP_DEPTH[0] > 0
            or (isinstance(_prev_v, dict) and not _prev_v.get("__uninit_decl"))
        )
        _store_v = (
            {**_wrapped, "__multi_write": True}
            if (_mark_mw and isinstance(_wrapped, dict))
            else _wrapped
        )
        if (force_overwrite_scalars and fo4_state._COND_ELSE_DEPTH[0] == 0
                and "[" not in _k and "." not in _k
                and _k in _init_slots and not _is_loop_local_name(_k)):
            _mark_proc_dirty(_k)
            local_map[_k] = _store_v
        elif (not active_conds and fo4_state._COND_ELSE_DEPTH[0] == 0
                and _k in seeded_scalars and not _is_loop_local_name(_k)):
            _mark_proc_dirty(_k)
            local_map[_k] = _store_v
        else:
            register_assignment(_k, _wrapped, local_map, wrap_conds if (wrap_conds and _k not in _init_slots) else active_conds)
    return True


def _run_unresolved_loop_fallback(full_node, lbody, wcond, wlv, wl_cm,
                                  local_map, active_conds, func_map,
                                  const_map, param_types, fn_const_map,
                                  fn_param_types, fn_unroll_const_map,
                                  unroll_const_map, proc_const,
                                  is_repeat=False, step_stmts=None,
                                  init_const_names=None, hdr_decls=None):
    """Conservative fallback walk for unresolved while/do-while/repeat/for loops."""
    _brk_conds = _collect_while_break_conds(lbody)
    _b_decls = _loop_body_decl_names(lbody) | set(hdr_decls or ())
    _fb_iters = _unresolved_loop_fb_iters(wcond, lbody, wl_cm, is_repeat=is_repeat)
    _fb_conds = list(active_conds)
    if (isinstance(wcond, dict) and wcond
            and wcond.get("kind") != "EmptyExpression"
            and _eval_const_int(wcond, wl_cm) is None):
        _fb_conds.append(wcond)
    for _bc in _brk_conds:
        if isinstance(_bc, dict) and _eval_const_int(_bc, wl_cm) is None:
            _fb_conds.append(_bc)

    _did_for_init = False
    if isinstance(full_node, dict) and full_node.get("kind") == "ForLoopStatement":
        _for_inits = full_node.get("initializers")
        if _for_inits:
            fo4_state._LOOP_LOCAL_FRAMES.append(_b_decls)
            try:
                walk_json_for_assignments(
                    _for_inits, local_map, active_conds, func_map, const_map,
                    param_types=param_types, fn_const_map=fn_const_map,
                    fn_param_types=fn_param_types,
                    fn_unroll_const_map=fn_unroll_const_map,
                    unroll_const_map=unroll_const_map,
                    proc_const=proc_const,
                )
            finally:
                fo4_state._LOOP_LOCAL_FRAMES.pop()
            _did_for_init = True

    # Fast linear SSA path inside an outer static loop (KEEP-61-b): avoids
    # growing ArtificialMux trees across outer iterations.
    if (fo4_state._FOR_LOOP_DEPTH[0] > 0
            and fo4_state._COND_ELSE_DEPTH[0] == 0
            and _stmt_can_use_while_ssa(lbody)):
        _fast_ctrs = _while_fb_counter_vars(
            lbody, wcond, _brk_conds, wlv, local_map, wl_cm,
            step_stmts=step_stmts, init_const_names=init_const_names,
        )
        _saved_fb_ow = fo4_state._OPT_WRITE_OUT[0]
        fo4_state._OPT_WRITE_OUT[0] = None
        fo4_state._WHILE_FB_DEPTH[0] += 1
        _fast_ok = False
        try:
            _fast_ok = _unroll_while_via_ssa(
                [lbody] * _fb_iters, local_map, active_conds, func_map,
                const_map, param_types, unroll_const_map,
                fn_const_map, fn_param_types, fn_unroll_const_map,
                _b_decls, loop_var=None, wrap_conds=_fb_conds,
                force_overwrite_scalars=True, extra_skip_names=_fast_ctrs,
                step_stmts=step_stmts,
            )
        finally:
            fo4_state._WHILE_FB_DEPTH[0] -= 1
            fo4_state._OPT_WRITE_OUT[0] = _saved_fb_ow
        if _fast_ok:
            return True

    _fb_snap_memo = {}
    _pre_snap = {
        _sk: _snapshot_mux_for_ssa(_sv, _fb_snap_memo)
        for _sk, _sv in local_map.items()
        if isinstance(_sv, dict) and not _sv.get("__uninit_decl")
    }
    fo4_state._LOOP_LOCAL_FRAMES.append(_b_decls)
    try:
        for k, v in full_node.items():
            if k in ("kind", "operator", "operatorToken", "attributes", "type"):
                continue
            if _did_for_init and k == "initializers":
                continue
            walk_json_for_assignments(v, local_map, active_conds, func_map, const_map,
                                      param_types=param_types, fn_const_map=fn_const_map,
                                      fn_param_types=fn_param_types,
                                      fn_unroll_const_map=fn_unroll_const_map,
                                      unroll_const_map=unroll_const_map,
                                      proc_const=proc_const)
    finally:
        fo4_state._LOOP_LOCAL_FRAMES.pop()

    _counter_vars = _while_fb_counter_vars(
        lbody, wcond, _brk_conds, wlv, _pre_snap, wl_cm,
        step_stmts=step_stmts, init_const_names=init_const_names,
    )
    _tmp_map = {
        _tk: _tv for _tk, _tv in _pre_snap.items()
        if _tk.split("[", 1)[0].split(".", 1)[0] not in _counter_vars
    }
    _tmp_before = {
        _tk: (
            id(_tv),
            len(_tv.get("branches") or ()) if isinstance(_tv, dict) and _tv.get("kind") == "ArtificialMux" else -1,
        )
        for _tk, _tv in _tmp_map.items()
    }
    _saved_fb_ow = fo4_state._OPT_WRITE_OUT[0]
    _saved_fb_else = fo4_state._COND_ELSE_DEPTH[0]
    fo4_state._OPT_WRITE_OUT[0] = None
    fo4_state._COND_ELSE_DEPTH[0] = 0
    fo4_state._WHILE_FB_DEPTH[0] += 1
    _fb_ok = False
    try:
        if _stmt_can_use_while_ssa(lbody):
            _fb_ok = _unroll_while_via_ssa(
                [lbody] * _fb_iters, _tmp_map, [], func_map,
                const_map, param_types, unroll_const_map,
                fn_const_map, fn_param_types, fn_unroll_const_map,
                _b_decls, loop_var=None, extra_skip_names=_counter_vars,
                step_stmts=step_stmts,
            )
        if not _fb_ok:
            _fb_body = _strip_jumps_for_fb(lbody)
            _tmp_pc = {}
            _pop_keys = _counter_vars | _b_decls
            for _iter_idx in range(_fb_iters):
                if _iter_idx >= 1 and _pop_keys:
                    for _tk in list(_tmp_map.keys()):
                        if _tk.split("[", 1)[0].split(".", 1)[0] in _pop_keys:
                            _tmp_map.pop(_tk, None)
                    for _pk in _pop_keys:
                        _tmp_pc.pop(_pk, None)
                fo4_state._LOOP_LOCAL_FRAMES.append(_b_decls)
                try:
                    walk_json_for_assignments(
                        _fb_body, _tmp_map, [], func_map, const_map,
                        param_types=param_types, fn_const_map=fn_const_map,
                        fn_param_types=fn_param_types,
                        fn_unroll_const_map=fn_unroll_const_map,
                        unroll_const_map=unroll_const_map,
                        proc_const=_tmp_pc,
                    )
                    if step_stmts:
                        for _ss in step_stmts:
                            walk_json_for_assignments(
                                _ss, _tmp_map, [], func_map, const_map,
                                param_types=param_types, fn_const_map=fn_const_map,
                                fn_param_types=fn_param_types,
                                fn_unroll_const_map=fn_unroll_const_map,
                                unroll_const_map=unroll_const_map,
                                proc_const=_tmp_pc,
                            )
                finally:
                    fo4_state._LOOP_LOCAL_FRAMES.pop()
            _fb_ok = True
    finally:
        fo4_state._WHILE_FB_DEPTH[0] -= 1
        fo4_state._COND_ELSE_DEPTH[0] = _saved_fb_else
        fo4_state._OPT_WRITE_OUT[0] = _saved_fb_ow
    if _fb_ok:
        for _tk, _tv in _tmp_map.items():
            _base_k = _tk.split("[", 1)[0].split(".", 1)[0]
            _cur_sig = (
                id(_tv),
                len(_tv.get("branches") or ()) if isinstance(_tv, dict) and _tv.get("kind") == "ArtificialMux" else -1,
            )
            if (_base_k not in _counter_vars and _base_k not in _b_decls
                    and isinstance(_tv, dict) and _cur_sig != _tmp_before.get(_tk)):
                register_assignment(_tk, _tv, local_map, _fb_conds)
    return _fb_ok



def _loop_body_decl_names(body_json):
    # Names declared (DataDeclaration / Declarator) directly inside a
    # behavioural for-loop body. Each unrolled iteration re-assigns these
    # per-iteration temporaries. register_assignment treats them as plain
    # last-write-wins assignments instead of merging successive writes into
    # an ArtificialMux: a loop-local temp is not a real N-way mux, and
    # merging fabricates a priority chain synth never builds. Keeping a
    # single (last-iteration) signal-map entry under the original name also
    # lets a downstream `|=` AOI accumulation that references the temp trace
    # through it instead of hitting a lookup miss.
    #
    # Nested ForLoopStatement subtrees are skipped: the inner loop's own
    # unroll frame collects its locals.
    out = set()
    def walk(n):
        if isinstance(n, dict):
            k = n.get("kind", "")
            if k == "ForLoopStatement":
                return  # inner loop's unroll frame handles its own locals
            if k in ("Declarator", "VariableDeclarator"):
                nm = get_text_safe(n.get("name", {}))
                if nm:
                    out.add(nm)
            for v in n.values(): walk(v)
        elif isinstance(n, list):
            for it in n: walk(it)
    walk(body_json)
    return out


_LOOP_STMT_KINDS = frozenset((
    "ForLoopStatement", "LoopStatement", "DoWhileStatement",
    "ForeachLoopStatement", "ForeverStatement", "FunctionDeclaration",
))


def _stmt_jump_kinds(stmt):
    """Return subset of {'continue', 'break'} reachable in stmt without entering nested loops."""
    if not isinstance(stmt, dict):
        return set()
    found = set()
    stack = [stmt]
    while stack:
        cur = stack.pop()
        if not isinstance(cur, dict):
            continue
        ck = cur.get("kind", "")
        if ck in _LOOP_STMT_KINDS:
            continue
        if ck == "ContinueStatement":
            found.add("continue")
            continue
        if ck == "BreakStatement":
            found.add("break")
            continue
        if ck == "JumpStatement":
            boc = cur.get("breakOrContinue")
            btxt = (boc.get("text", "") if isinstance(boc, dict) else "").strip().lower()
            if btxt in ("continue", "break"):
                found.add(btxt)
            continue
        if ck == "SequentialBlockStatement":
            for it in (cur.get("items") or ()):
                if isinstance(it, dict):
                    stack.append(it)
        elif ck == "ConditionalStatement":
            if isinstance(cur.get("statement"), dict):
                stack.append(cur["statement"])
            if isinstance(cur.get("elseClause"), dict):
                stack.append(cur["elseClause"])
        elif ck == "ElseClause":
            inner = cur.get("clause") or cur.get("statement")
            if isinstance(inner, dict):
                stack.append(inner)
        elif ck == "CaseStatement":
            for it in (cur.get("items") or ()):
                if isinstance(it, dict):
                    body = it.get("clause") or it.get("statement") or it.get("body")
                    if isinstance(body, dict):
                        stack.append(body)
    return found


def _extract_jump_preds(stmt, eff_cm, eff_pt):
    """Return (cont_preds, brk_preds) for runtime ConditionalStatement/CaseStatement loop jumps."""
    if not isinstance(stmt, dict):
        return ((), ())
    cont_preds = []
    brk_preds = []
    seen_c = set()
    seen_b = set()

    def _emit(expr, jumps):
        if not isinstance(expr, dict) or not jumps:
            return
        if _eval_const_int(expr, eff_cm) is not None:
            return
        fe = _fold_const_selects(expr, eff_cm, eff_pt)
        if not isinstance(fe, dict):
            return
        fid = id(fe)
        if "continue" in jumps and fid not in seen_c:
            seen_c.add(fid)
            cont_preds.append(fe)
        if "break" in jumps and fid not in seen_b:
            seen_b.add(fid)
            brk_preds.append(fe)

    def _walk(node):
        if not isinstance(node, dict):
            return
        nk = node.get("kind", "")
        if nk in _LOOP_STMT_KINDS or nk == "FunctionDeclaration":
            return
        if nk == "SequentialBlockStatement":
            for it in (node.get("items") or ()):
                _walk(it)
            return
        if nk == "ElseClause":
            _walk(node.get("clause") or node.get("statement"))
            return
        if nk == "ConditionalStatement":
            then_st = node.get("statement")
            else_st = node.get("elseClause")
            cv = _eval_const_cond_stmt(node, eff_cm, eff_pt)
            if cv == 1:
                _walk(then_st)
                return
            if cv == 0:
                _walk(else_st)
                return
            then_j = _stmt_jump_kinds(then_st)
            else_j = _stmt_jump_kinds(else_st)
            all_j = then_j | else_j
            if all_j:
                _emit(_extract_predicate_expr(node.get("predicate")), all_j)
            if then_j:
                _walk(then_st)
            if else_j:
                _walk(else_st)
            return
        if nk == "CaseStatement":
            sel = node.get("expr") or node.get("expression")
            kw = ((node.get("caseKeyword") or {}).get("text", "") or "").strip().lower()
            items = node.get("items") or ()
            if kw == "case" and not node.get("matchesOrInside") and isinstance(sel, dict):
                sel_cv = _eval_const_int(sel, eff_cm)
                if sel_cv is not None and sel_cv >= 0:
                    default_body = None
                    matched_body = None
                    all_const = True
                    for it in items:
                        if not isinstance(it, dict):
                            continue
                        body = it.get("clause") or it.get("statement") or it.get("body")
                        if it.get("kind") == "DefaultCaseItem":
                            if default_body is None:
                                default_body = body
                            continue
                        exprs = [
                            ex for ex in (it.get("expressions") or ())
                            if isinstance(ex, dict) and ex.get("kind") != "Comma"
                        ]
                        if not exprs:
                            all_const = False
                            break
                        for ex in exprs:
                            ecv = _eval_const_int(ex, eff_cm)
                            if ecv is None or ecv < 0:
                                all_const = False
                                break
                            if matched_body is None and ecv == sel_cv:
                                matched_body = body
                        if not all_const:
                            break
                    if all_const:
                        _walk(matched_body if matched_body is not None else default_body)
                        return
            arm_info = []
            case_jumps = set()
            default_jumps = set()
            for it in items:
                if not isinstance(it, dict):
                    continue
                is_def = it.get("kind") == "DefaultCaseItem"
                body = it.get("clause") or it.get("statement") or it.get("body")
                arm_j = _stmt_jump_kinds(body)
                arm_info.append((it, is_def, body, arm_j))
                if arm_j:
                    case_jumps |= arm_j
                    if is_def:
                        default_jumps |= arm_j
            if case_jumps:
                _emit(sel, case_jumps)
                arm_gate = [set() for _ in arm_info]
                later_explicit = set()
                for idx in range(len(arm_info) - 1, -1, -1):
                    _, is_def, _, arm_j = arm_info[idx]
                    if not is_def:
                        arm_gate[idx] = arm_j | later_explicit | default_jumps
                        if arm_j:
                            later_explicit |= arm_j
                for idx, (it, _, body, arm_j) in enumerate(arm_info):
                    if arm_gate[idx]:
                        for ex in (it.get("expressions") or ()):
                            if isinstance(ex, dict) and ex.get("kind") != "Comma":
                                _emit(ex, arm_gate[idx])
                    if arm_j:
                        _walk(body)

    _walk(stmt)
    return (cont_preds, brk_preds)


_ACC_BINOP_KINDS = frozenset((
    "BinaryExpression",
    "AddExpression", "SubtractExpression", "MultiplyExpression",
    "BinaryOrExpression", "BinaryAndExpression", "BinaryXorExpression",
))


def _analyze_loop_body_accum(body_stmt):
    """Return (all_accs, observed_accs, reader_accs) for a behavioral loop body."""
    arith_accs = set()
    bit_accs = set()
    stmts = []
    cond_exprs = []
    stack = [body_stmt]
    while stack:
        cur = stack.pop()
        if not isinstance(cur, dict):
            continue
        ck = cur.get("kind", "")
        if ck == "FunctionDeclaration":
            continue
        if ck in ("AssignmentExpression", "NonblockingAssignmentExpression") or ck in _COMPOUND_ASSIGN_OPS:
            stmts.append(cur)
            continue
        if ck == "ConditionalStatement":
            p = _extract_predicate_expr(cur.get("predicate"))
            if isinstance(p, dict):
                cond_exprs.append(p)
            if isinstance(cur.get("statement"), dict):
                stack.append(cur["statement"])
            if isinstance(cur.get("elseClause"), dict):
                stack.append(cur["elseClause"])
            continue
        if ck == "CaseStatement":
            sel = cur.get("expr") or cur.get("expression")
            if isinstance(sel, dict):
                cond_exprs.append(sel)
            for it in (cur.get("items") or ()):
                if isinstance(it, dict):
                    body = it.get("clause") or it.get("statement") or it.get("body")
                    if isinstance(body, dict):
                        stack.append(body)
            continue
        if ck == "ExpressionStatement":
            ex = cur.get("expr")
            if isinstance(ex, dict):
                stack.append(ex)
            continue
        for v in cur.values():
            if isinstance(v, dict):
                stack.append(v)
            elif isinstance(v, list):
                for it in v:
                    if isinstance(it, dict):
                        stack.append(it)

    def _lhs_base_name(lhs_node):
        nm = extract_single_name(lhs_node)
        if not nm:
            return ""
        return nm.split("[", 1)[0].split(".", 1)[0]

    def _self_acc_info(stmt):
        sk = stmt.get("kind", "")
        lhs = stmt.get("left")
        rhs = stmt.get("right")
        if not isinstance(lhs, dict) or not isinstance(rhs, dict):
            return ("", "", None)
        lbase = _lhs_base_name(lhs)
        if not lbase:
            return ("", "", None)
        if sk in _COMPOUND_ASSIGN_OPS:
            bop = _COMPOUND_ASSIGN_OPS[sk]
            if bop in ("+", "-", "*", "|", "&", "^"):
                return (lbase, bop, rhs)
            return ("", "", None)
        ru = _unwrap_prop_seq(rhs)
        while isinstance(ru, dict) and ru.get("kind") == "ParenthesizedExpression":
            nxt = ru.get("expression") or ru.get("expr")
            if isinstance(nxt, dict):
                ru = _unwrap_prop_seq(nxt)
            else:
                break
        if isinstance(ru, dict) and ru.get("kind") in _ACC_BINOP_KINDS:
            ot = ru.get("operatorToken")
            bop = ((ot.get("text", "") if isinstance(ot, dict) else "") or (ru.get("operator", "") or "")).strip()
            if bop in ("+", "-", "*", "|", "&", "^"):
                for sd, ot_k in (("left", "right"), ("right", "left")):
                    sn = _unwrap_prop_seq(ru.get(sd))
                    while isinstance(sn, dict) and sn.get("kind") == "ParenthesizedExpression":
                        nxt = sn.get("expression") or sn.get("expr")
                        if isinstance(nxt, dict):
                            sn = _unwrap_prop_seq(nxt)
                        else:
                            break
                    if (isinstance(sn, dict)
                            and sn.get("kind") in ("IdentifierName", "MemberAccessExpression", "ScopedName")
                            and _lhs_base_name(sn) == lbase):
                        return (lbase, bop, ru.get(ot_k))
        return ("", "", None)

    parsed = []
    for st in stmts:
        lb, bop, side = _self_acc_info(st)
        parsed.append((st, lb, bop, side))
        if lb:
            if bop in ("+", "-", "*"):
                arith_accs.add(lb)
            else:
                bit_accs.add(lb)
    all_accs = arith_accs | bit_accs
    observed_accs = set()
    reader_accs = set()
    if arith_accs:
        for ce in cond_exprs:
            for r in _collect_all_idents(ce):
                rb = r.split("[", 1)[0].split(".", 1)[0]
                if rb in arith_accs:
                    observed_accs.add(rb)
        for st, lb, bop, side in parsed:
            stmt_lbase = _lhs_base_name(st.get("left"))
            if lb and bop in ("+", "-", "*"):
                read_nodes = [side]
            else:
                read_nodes = [st.get("right")]
            lhs_n = st.get("left")
            if isinstance(lhs_n, dict) and lhs_n.get("selectors"):
                for sel in lhs_n["selectors"]:
                    if isinstance(sel, dict):
                        read_nodes.append(sel)
            for rn in read_nodes:
                if not isinstance(rn, dict):
                    continue
                for r in _collect_all_idents(rn):
                    rb = r.split("[", 1)[0].split(".", 1)[0]
                    if rb in arith_accs:
                        observed_accs.add(rb)
                        if stmt_lbase in arith_accs and stmt_lbase != rb:
                            reader_accs.add(stmt_lbase)
    return (frozenset(all_accs), frozenset(observed_accs), frozenset(reader_accs))




def _detect_popcount_for(stmt):
    """Recognise the popcount-accumulator pattern in a behavioural for-loop:
        for (int i = LO; i < HI; i++) begin
            if (cond_expr_using_i)
                ACC = ACC + CONST;
        end
    Returns dict {acc_name, pred_template, const_val} or None.
    The body may be wrapped in SequentialBlockStatement / ExpressionStatement;
    we strip those. Pattern is matched on a SINGLE conditional inside the loop."""
    body = stmt.get("statement", {})
    if not isinstance(body, dict): return None
    # unwrap SequentialBlockStatement with one statement
    if body.get("kind") == "SequentialBlockStatement":
        items = [it for it in body.get("items", []) or [] if isinstance(it, dict)]
        if len(items) != 1: return None
        body = items[0]
    if body.get("kind") != "ConditionalStatement": return None

    pred = body.get("predicate", {})
    pred_expr = None
    if isinstance(pred, dict):
        if pred.get("kind") == "ConditionalPredicate":
            conds = pred.get("conditions", []) or []
            if not conds or not isinstance(conds[0], dict): return None
            pred_expr = conds[0].get("expr")
        else:
            pred_expr = pred
    if not isinstance(pred_expr, dict): return None
    if _has_side_effect_expr(pred_expr): return None

    then_stmt = body.get("statement", {})
    if not isinstance(then_stmt, dict): return None
    if then_stmt.get("kind") == "SequentialBlockStatement":
        items = [it for it in then_stmt.get("items", []) or [] if isinstance(it, dict)]
        if len(items) != 1: return None
        then_stmt = items[0]
    if then_stmt.get("kind") == "ExpressionStatement":
        then_stmt = then_stmt.get("expr", {})
    if not isinstance(then_stmt, dict): return None
    if then_stmt.get("kind") != "AssignmentExpression": return None

    lhs = then_stmt.get("left", {})
    rhs = then_stmt.get("right", {})
    lhs_name = extract_single_name(lhs)
    if not lhs_name: return None
    _acc_base = _scalar_base_name(lhs_name)
    if _acc_base and _acc_base in _collect_all_idents(pred_expr):
        return None
    if not isinstance(rhs, dict) or rhs.get("kind") != "AddExpression": return None

    rhs_l = rhs.get("left", {}); rhs_r = rhs.get("right", {})
    l_name = extract_single_name(rhs_l)
    r_name = extract_single_name(rhs_r)
    l_c = _eval_const_int(rhs_l)
    r_c = _eval_const_int(rhs_r)
    if l_name == lhs_name and r_c is not None:
        const_val = r_c
    elif r_name == lhs_name and l_c is not None:
        const_val = l_c
    else:
        return None

    # also reject elseClause -- pattern requires a bare 'if' (no else)
    if isinstance(body.get("elseClause"), dict):
        return None

    return {"acc_name": lhs_name, "pred_template": pred_expr, "const_val": const_val}


def _unwrap_parens_expr(node):
    cur = node
    while isinstance(cur, dict) and cur.get("kind") == "ParenthesizedExpression":
        inner = cur.get("expression") or cur.get("expr")
        if not isinstance(inner, dict):
            break
        cur = inner
    return cur


def _is_bare_const_int(node, target_val, const_map=None):
    if not isinstance(node, dict) or node.get("kind") == "ArtificialMux":
        return False
    if extract_signals(node) or _has_side_effect_expr(node):
        return False
    return _eval_const_int(node, const_map) == target_val


def _is_bare_any_const_int(node, const_map=None):
    if not isinstance(node, dict) or node.get("kind") == "ArtificialMux":
        return False
    if extract_signals(node) or _has_side_effect_expr(node):
        return False
    return _eval_const_int(node, const_map) is not None


def _strict_bare_ident(node):
    if not isinstance(node, dict) or node.get("kind") != "IdentifierName":
        return ""
    return get_text_safe(node.get("identifier", ""))


def _bare_ident_name(node):
    cur = _unwrap_parens_expr(node)
    if not isinstance(cur, dict) or cur.get("kind") != "IdentifierName":
        return ""
    return get_text_safe(cur.get("identifier", ""))


def _extract_logical_zero_ident(node, const_map=None):
    """Return bare identifier name iff node is `!flag` or `flag == 0` / `0 == flag`."""
    cur = _unwrap_parens_expr(node)
    if not isinstance(cur, dict):
        return ""
    ck = cur.get("kind", "")
    op_tok = cur.get("operatorToken", {})
    op_txt = (op_tok.get("text", "") if isinstance(op_tok, dict) else "").strip()
    if ck == "UnaryLogicalNotExpression" or (op_txt == "!" and cur.get("operand") is not None):
        return _bare_ident_name(cur.get("operand"))
    if ck == "EqualityExpression" or (op_txt == "==" and cur.get("left") is not None and cur.get("right") is not None):
        lhs = cur.get("left")
        rhs = cur.get("right")
        ln = _bare_ident_name(lhs)
        if ln and _is_bare_const_int(rhs, 0, const_map):
            return ln
        rn = _bare_ident_name(rhs)
        if rn and _is_bare_const_int(lhs, 0, const_map):
            return rn
    return ""


def _flatten_logical_and(node):
    cur = _unwrap_parens_expr(node)
    if not isinstance(cur, dict):
        return []
    ck = cur.get("kind", "")
    op_tok = cur.get("operatorToken", {})
    op_txt = (op_tok.get("text", "") if isinstance(op_tok, dict) else "").strip()
    if ck == "LogicalAndExpression" or (ck == "BinaryExpression" and op_txt == "&&"):
        left = cur.get("left")
        right = cur.get("right")
        if isinstance(left, dict) and isinstance(right, dict):
            return _flatten_logical_and(left) + _flatten_logical_and(right)
    return [cur]


def _rebuild_logical_and(parts):
    if not parts:
        return None
    cur = parts[0]
    for nxt in parts[1:]:
        cur = {
            "kind": "LogicalAndExpression",
            "left": cur,
            "right": nxt,
            "operatorToken": {"kind": "DoubleAmpersand", "text": "&&"},
        }
    return cur


def _contains_ast_kind(root, target_kinds):
    visited = set()
    stack = [root]
    while stack:
        cur = stack.pop()
        cid = id(cur)
        if cid in visited:
            continue
        visited.add(cid)
        if isinstance(cur, dict):
            if cur.get("kind", "") in target_kinds:
                return True
            for vv in cur.values():
                if isinstance(vv, (dict, list)):
                    stack.append(vv)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
    return False


def _collect_all_idents(root):
    """Collect every identifier/base name referenced anywhere in an AST subtree."""
    out = set()
    if root is None:
        return out
    visited = set()
    stack = [root]
    while stack:
        cur = stack.pop()
        cid = id(cur)
        if cid in visited:
            continue
        visited.add(cid)
        if isinstance(cur, dict):
            ck = cur.get("kind", "")
            if ck in _SUBST_LEAF_KINDS or "text" in cur:
                continue
            if ck in ("IdentifierName", "IdentifierSelectName"):
                nm = get_text_safe(cur.get("identifier", ""))
                if nm:
                    out.add(nm)
            if ck == "ScopedName":
                left_nm = _bare_ident_name(cur.get("left"))
                if left_nm:
                    out.add(left_nm)
            for kk, vv in cur.items():
                if kk in _SUBST_SKIP_KEYS:
                    continue
                if isinstance(vv, (dict, list)):
                    stack.append(vv)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
    for sig in extract_signals(root) if isinstance(root, dict) else ():
        base = sig.split("[", 1)[0].split(".", 1)[0]
        if base:
            out.add(base)
    return out


def _ast_mentions_any_ident(root, target_set):
    """Return True as soon as any identifier or ScopedName base in subtree is in target_set."""
    if root is None or not target_set:
        return False
    visited = set()
    stack = [root]
    while stack:
        cur = stack.pop()
        cid = id(cur)
        if cid in visited:
            continue
        visited.add(cid)
        if isinstance(cur, dict):
            ck = cur.get("kind", "")
            if ck in _SUBST_LEAF_KINDS or not ck or "text" in cur:
                continue
            if ck in ("IdentifierName", "IdentifierSelectName"):
                nm = get_text_safe(cur.get("identifier", ""))
                if nm in target_set:
                    return True
            elif ck == "ScopedName":
                left_nm = _bare_ident_name(cur.get("left"))
                if left_nm in target_set:
                    return True
            for kk, vv in cur.items():
                if kk in _SUBST_SKIP_KEYS:
                    continue
                if isinstance(vv, (dict, list)):
                    stack.append(vv)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
    return False


_SIDE_EFFECT_KINDS = frozenset((
    "InvocationExpression",
    "PostincrementExpression",
    "UnaryPreincrementExpression",
    "PostdecrementExpression",
    "UnaryPredecrementExpression",
))


def _has_side_effect_expr(root):
    """True iff subtree contains any assignment, compound-assign, inc/dec, or call."""
    if root is None:
        return False
    visited = set()
    stack = [root]
    while stack:
        cur = stack.pop()
        cid = id(cur)
        if cid in visited:
            continue
        visited.add(cid)
        if isinstance(cur, dict):
            ck = cur.get("kind", "")
            if not ck or ck == "IdentifierName" or ck in _SUBST_LEAF_KINDS or "text" in cur:
                continue
            if ck in _SIDE_EFFECT_KINDS or ck.endswith("AssignmentExpression"):
                return True
            for kk, vv in cur.items():
                if kk in _SUBST_SKIP_KEYS:
                    continue
                if isinstance(vv, (dict, list)):
                    stack.append(vv)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
    return False


def _extract_single_plain_predicate(pred):
    """Return bare expr only for a single plain ConditionalPattern (rejects &&& / matches)."""
    if not isinstance(pred, dict):
        return None
    if pred.get("kind") == "ConditionalPredicate":
        conds = pred.get("conditions") or []
        if len(conds) != 1 or not isinstance(conds[0], dict):
            return None
        c0 = conds[0]
        if c0.get("kind") != "ConditionalPattern":
            return None
        if c0.get("matchesClause") is not None or not (set(c0.keys()) <= {"kind", "expr"}):
            return None
        inner = c0.get("expr")
        return inner if isinstance(inner, dict) else None
    return pred


def _detect_sticky_first_hit_for(stmt, local_map, loop_var, active_conds=None, const_map=None):
    """Strictly fail-closed detector for pure sticky-flag first-hit priority loops.

    Recognises only:
      Shape A: for (...) if (!flag && P) { flag = 1; payload = expr; ... }
      Shape B: for (...) if (!flag) if (P) { flag = 1; payload = expr; ... }
    (where `!flag` may also be `flag == 0` / `0 == flag`). Rejects bitwise `~`/`&`,
    multi-init/multi-step/empty-step/foreign-stopExpr headers, `&&&` / `matches` predicates,
    loop-varying LHS, carried payload dependencies, expression-level assignments,
    compound assigns, inc/dec, function calls, break/continue/return/case/nested-loops,
    and uninitialized/non-zero flags.
    Returns {"flag_name": str, "inner_pred": dict, "body_stmt": dict} or None.
    """
    # KEEP-2 & NOTE-2: strictly validate for-loop header (single init, single non-empty step,
    # and stopExpr.left == bare loop_var, with no side-effecting expressions in header).
    inits = stmt.get("initializers")
    if not isinstance(inits, list) or len(inits) != 1 or not isinstance(inits[0], dict):
        return None
    init0 = inits[0]
    ik0 = init0.get("kind", "")
    if ik0 == "AssignmentExpression":
        op_tok = init0.get("operatorToken", {})
        op_txt = (op_tok.get("text", "") if isinstance(op_tok, dict) else "").strip()
        if op_txt not in ("", "="):
            return None
        if _strict_bare_ident(init0.get("left")) != loop_var:
            return None
        if _has_side_effect_expr(init0.get("right")):
            return None
        if _eval_const_int(init0.get("right"), const_map) is None:
            return None
    elif ik0 == "ForVariableDeclaration":
        if isinstance(init0.get("declarators"), list) and len(init0["declarators"]) != 1:
            return None
        decl0 = init0.get("declarator")
        if decl0 is None and isinstance(init0.get("declarators"), list):
            decl0 = init0["declarators"][0]
        if not isinstance(decl0, dict) or get_text_safe(decl0.get("name", "")) != loop_var:
            return None
        ival = decl0.get("initializer")
        if _has_side_effect_expr(ival):
            return None
        ival_expr = ival.get("expr") if isinstance(ival, dict) and ival.get("kind") == "EqualsValueClause" else ival
        if _eval_const_int(ival_expr, const_map) is None:
            return None
    else:
        return None

    stop_expr = stmt.get("stopExpr")
    if not isinstance(stop_expr, dict):
        return None
    if stop_expr.get("kind") not in (
        "LessThanExpression",
        "LessThanEqualExpression",
        "GreaterThanExpression",
        "GreaterThanEqualExpression",
        "InequalityExpression",
    ):
        return None
    if _bare_ident_name(stop_expr.get("left")) != loop_var:
        return None
    if _has_side_effect_expr(stop_expr):
        return None
    if _eval_const_int(stop_expr.get("right"), const_map) is None:
        return None

    steps = stmt.get("steps")
    if not isinstance(steps, list) or len(steps) != 1 or not isinstance(steps[0], dict):
        return None
    step0 = steps[0]
    sk0 = step0.get("kind", "")
    if sk0 in (
        "PostincrementExpression",
        "UnaryPreincrementExpression",
        "PostdecrementExpression",
        "UnaryPredecrementExpression",
    ):
        if _strict_bare_ident(step0.get("operand")) != loop_var:
            return None
    elif sk0 in ("AddAssignmentExpression", "SubtractAssignmentExpression"):
        if _strict_bare_ident(step0.get("left")) != loop_var:
            return None
        if _has_side_effect_expr(step0.get("right")):
            return None
    elif sk0 == "AssignmentExpression":
        op_tok = step0.get("operatorToken", {})
        op_txt = (op_tok.get("text", "") if isinstance(op_tok, dict) else "").strip()
        if op_txt not in ("", "="):
            return None
        if _strict_bare_ident(step0.get("left")) != loop_var:
            return None
        rhs = step0.get("right")
        if not isinstance(rhs, dict) or rhs.get("kind") not in ("AddExpression", "SubtractExpression"):
            return None
        if _strict_bare_ident(rhs.get("left")) != loop_var:
            return None
        if _has_side_effect_expr(rhs):
            return None
    else:
        return None
    if _extract_step_value(step0, loop_var, const_map) in (None, 0):
        return None

    body = stmt.get("statement", {})
    if not isinstance(body, dict):
        return None
    forbidden_body_kinds = frozenset((
        "BreakStatement", "ContinueStatement", "ReturnStatement",
        "ForLoopStatement", "CaseStatement", "NonblockingAssignmentExpression",
        "DataDeclaration", "Declarator", "VariableDeclarator",
    ))
    if _contains_ast_kind(body, forbidden_body_kinds):
        return None

    def _unwrap_single_stmt(node):
        cur = node
        while isinstance(cur, dict) and cur.get("kind") == "SequentialBlockStatement":
            items = [it for it in (cur.get("items") or []) if isinstance(it, dict)]
            if len(items) != 1:
                return None
            cur = items[0]
        return cur if isinstance(cur, dict) else None

    outer_cond = _unwrap_single_stmt(body)
    if outer_cond is None or outer_cond.get("kind") != "ConditionalStatement":
        return None
    if isinstance(outer_cond.get("elseClause"), dict):
        return None
    outer_pred = _extract_single_plain_predicate(outer_cond.get("predicate"))
    if not isinstance(outer_pred, dict) or _has_side_effect_expr(outer_pred):
        return None

    candidates = []
    # Shape A: top-level logical && conjunction containing !flag / flag == 0.
    conj = _flatten_logical_and(outer_pred)
    if len(conj) >= 2:
        for idx, part in enumerate(conj):
            nm = _extract_logical_zero_ident(part, const_map)
            if nm and nm != loop_var and _is_bare_const_int(local_map.get(nm), 0, const_map):
                rest = conj[:idx] + conj[idx + 1:]
                inner_p = _rebuild_logical_and(rest)
                if inner_p is not None:
                    candidates.append((nm, inner_p, outer_cond.get("statement")))

    # Shape B: nested `if (!flag) if (P) { ... }` with no else on either if.
    outer_flag = _extract_logical_zero_ident(outer_pred, const_map)
    if (outer_flag and outer_flag != loop_var
            and _is_bare_const_int(local_map.get(outer_flag), 0, const_map)):
        inner_cond = _unwrap_single_stmt(outer_cond.get("statement"))
        if (inner_cond is not None
                and inner_cond.get("kind") == "ConditionalStatement"
                and not isinstance(inner_cond.get("elseClause"), dict)):
            inner_p = _extract_single_plain_predicate(inner_cond.get("predicate"))
            if isinstance(inner_p, dict):
                candidates.append((outer_flag, inner_p, inner_cond.get("statement")))

    if not candidates:
        return None

    active_idents = set()
    for ac in (active_conds or ()):
        active_idents.update(_collect_all_idents(ac))

    def _collect_assigns(bnode):
        if not isinstance(bnode, dict):
            return None
        bk = bnode.get("kind", "")
        if bk == "ExpressionStatement":
            raw_items = [bnode]
        elif bk == "SequentialBlockStatement":
            raw_items = [it for it in (bnode.get("items") or []) if isinstance(it, dict)]
        else:
            return None
        if not raw_items:
            return None
        out = []
        for it in raw_items:
            if it.get("kind") != "ExpressionStatement":
                return None
            ex = it.get("expr")
            if not isinstance(ex, dict) or ex.get("kind") != "AssignmentExpression":
                return None
            op_tok = ex.get("operatorToken", {})
            op_txt = (op_tok.get("text", "") if isinstance(op_tok, dict) else "").strip()
            if op_txt not in ("", "="):
                return None
            lhs = ex.get("left")
            rhs = ex.get("right")
            if not isinstance(lhs, dict) or not isinstance(rhs, dict):
                return None
            out.append((lhs, rhs))
        return out

    def _lhs_selector_nodes(lhs_node):
        if not isinstance(lhs_node, dict):
            return []
        if lhs_node.get("kind") == "IdentifierName":
            return []
        sels = []
        for kk, vv in lhs_node.items():
            if kk in ("kind", "identifier", "operator", "operatorToken", "type", "attributes"):
                continue
            if isinstance(vv, (dict, list)):
                sels.append(vv)
        return sels

    qualifying = []
    seen_flags = set()
    for flag_name, inner_pred, raw_body in candidates:
        if flag_name in seen_flags:
            continue
        if flag_name in active_idents:
            continue
        if any(k.startswith(flag_name + "[") or k.startswith(flag_name + ".") for k in local_map):
            continue
        assigns = _collect_assigns(raw_body)
        if not assigns:
            continue

        seen_lhs = set()
        written_bases = set()
        read_idents = _collect_all_idents(inner_pred)
        if _has_side_effect_expr(inner_pred):
            continue
        flag_set_seen = False
        ok = True
        for lhs, rhs in assigns:
            if lhs.get("kind") not in ("IdentifierName", "IdentifierSelectName"):
                ok = False
                break
            lhs_sigs = extract_signals(lhs)
            if len(lhs_sigs) != 1:
                ok = False
                break
            lhs_key = lhs_sigs[0]
            if lhs_key in seen_lhs:
                ok = False
                break
            seen_lhs.add(lhs_key)
            lhs_base = lhs_key.split("[", 1)[0].split(".", 1)[0]
            if not lhs_base:
                ok = False
                break
            if lhs_base in written_bases:
                ok = False
                break
            # Reject loop-varying LHS (e.g. out[i] = d[i]).
            if loop_var in _collect_all_idents(lhs):
                ok = False
                break
            if lhs_base == flag_name:
                if _bare_ident_name(lhs) != flag_name or not _is_bare_const_int(rhs, 1, const_map):
                    ok = False
                    break
                flag_set_seen = True
            written_bases.add(lhs_base)
            if _has_side_effect_expr(rhs):
                ok = False
                break
            read_idents.update(_collect_all_idents(rhs))
            for sel_node in _lhs_selector_nodes(lhs):
                if _has_side_effect_expr(sel_node):
                    ok = False
                    break
                read_idents.update(_collect_all_idents(sel_node))
            if not ok:
                break

        if not ok or not flag_set_seen:
            continue
        if read_idents & written_bases:
            continue
        seen_flags.add(flag_name)
        qualifying.append({
            "flag_name": flag_name,
            "inner_pred": inner_pred,
            "body_stmt": raw_body,
        })

    if len(qualifying) != 1:
        return None
    return qualifying[0]


def _extract_predicate_expr(pred):
    """Return the bare predicate expression from a ConditionalStatement's
    `predicate` field. Slang wraps it in a `ConditionalPredicate` whose
    `conditions[0].expr` carries the actual test; bare expressions are
    returned untouched. Returns None when neither shape matches."""
    if not isinstance(pred, dict): return None
    if pred.get("kind") == "ConditionalPredicate":
        conds = pred.get("conditions", []) or []
        if conds and isinstance(conds[0], dict):
            inner = conds[0].get("expr") or conds[0]
            return inner if isinstance(inner, dict) else None
        return None
    return pred



_FN_INLINE_DAG_CAP = 32768
_FN_INLINE_DAG_DEPTH_CAP = 384
_FN_INLINE_CALL_CAP = 512
_SSA_CHUNK_DEPTH = 48
_SSA_RAW_DEPTH = 1536
_DAG_DEPTH_SKIP_KEYS = frozenset((
    "trivia", "operatorToken", "identifier", "literal",
    "openBrace", "closeBrace", "comma", "member_tag", "slot_tag",
))


def _make_dag_budget(cap=_FN_INLINE_DAG_CAP, depth_cap=_FN_INLINE_DAG_DEPTH_CAP):
    """Per-inline DAG budget: [seen_dicts, seen_lists, cons_mode, cap, depth_memo, depth_cap, trip_info, call_cnt, is_loop, inner_trips]."""
    return [{}, set(), None, cap, {}, depth_cap, None, 0, False, 0]


def _fork_loop_budget(parent_budget):
    """Fresh per-loop budget so one tripping loop does not taint sibling or outer loops."""
    cap = parent_budget[3] if parent_budget is not None else _FN_INLINE_DAG_CAP
    depth_cap = parent_budget[5] if parent_budget is not None else _FN_INLINE_DAG_DEPTH_CAP
    return [{}, set(), None, cap, {}, depth_cap, None, 0, True, 0]


def _make_conservative_budget(parent_budget, trip_kind="fn-inline-cons", cap=None, share_depth_memo=False):
    """Conservative child budget forcing nested loops to single-walk without argument covers."""
    c = (parent_budget[3] if parent_budget is not None else _FN_INLINE_DAG_CAP) if cap is None else cap
    dc = parent_budget[5] if parent_budget is not None else _FN_INLINE_DAG_DEPTH_CAP
    dm = dict(parent_budget[4]) if (share_depth_memo and parent_budget is not None) else {}
    ti = parent_budget[6] if parent_budget is not None else None
    return [{}, set(), (trip_kind, c), c, dm, dc, ti, 0, False, 0]


def _is_cons_budget(dag_budget):
    """True iff already inside a conservative single-walk budget."""
    return (
        dag_budget is not None
        and dag_budget[2] is not None
        and dag_budget[2][0] == "fn-inline-cons"
    )


def _dag_node_op(node):
    if not isinstance(node, dict):
        return ""
    ot = node.get("operatorToken")
    return (ot.get("text", "") if isinstance(ot, dict) else "") or (node.get("operator", "") or "")


def _dag_depths(node, dag_budget):
    """Return `(non_flat_depth, raw_depth)` for `node` with identity-validated caching in `dag_budget[4]`."""
    if not isinstance(node, (dict, list)):
        return (0, 0)
    if isinstance(node, dict) and node.get("kind") == "ArtificialSsaSlot":
        return (0, 0)
    depth_memo = dag_budget[4] if dag_budget is not None else {}
    memo_ent = depth_memo.get(id(node))
    if memo_ent is not None and memo_ent[0] is node:
        return (memo_ent[1], memo_ent[2])
    _ADD_SUB = ("+", "-")
    _SAME_FLAT = ("&&", "||", "&", "|", "^")
    in_progress = set()
    frames = [(0, node)]
    val_stack = []
    cycle_flags = []
    while frames:
        st, cur = frames.pop()
        if st == 0:
            if not isinstance(cur, (dict, list)):
                val_stack.append((0, 0))
                continue
            if isinstance(cur, dict) and cur.get("kind") == "ArtificialSsaSlot":
                val_stack.append((0, 0))
                continue
            cid = id(cur)
            if cid in in_progress:
                val_stack.append((0, 0))
                if cycle_flags:
                    cycle_flags[-1] = True
                continue
            ent = depth_memo.get(cid)
            if ent is not None and ent[0] is cur:
                val_stack.append((ent[1], ent[2]))
                continue
            if isinstance(cur, dict):
                l = cur.get("left")
                r = cur.get("right")
                op = _dag_node_op(cur)
                if isinstance(l, dict) and isinstance(r, dict) and op in _ADD_SUB:
                    l_op = _dag_node_op(l)
                    r_op = _dag_node_op(r)
                    children = [l, r]
                    costs = [
                        0 if (l_op in _ADD_SUB and l.get("left") and l.get("right")) else 1,
                        0 if (r_op in _ADD_SUB and r.get("left") and r.get("right")) else 1,
                    ]
                elif isinstance(l, dict) and isinstance(r, dict) and op in _SAME_FLAT:
                    children = [l, r]
                    costs = [0 if _dag_node_op(l) == op else 1, 0 if _dag_node_op(r) == op else 1]
                else:
                    children = []
                    costs = []
                    for kk, vv in cur.items():
                        if kk in _DAG_DEPTH_SKIP_KEYS:
                            continue
                        if isinstance(vv, (dict, list)):
                            children.append(vv)
                            costs.append(1)
                if not children:
                    depth_memo[cid] = (cur, 0, 0)
                    val_stack.append((0, 0))
                    continue
                in_progress.add(cid)
                cycle_flags.append(False)
                frames.append((1, (cid, cur, True, costs, len(children))))
                for ch in reversed(children):
                    frames.append((0, ch))
            else:
                children = [it for it in cur if isinstance(it, (dict, list))]
                if not children:
                    depth_memo[cid] = (cur, 0, 0)
                    val_stack.append((0, 0))
                    continue
                in_progress.add(cid)
                cycle_flags.append(False)
                frames.append((1, (cid, cur, False, None, len(children))))
                for ch in reversed(children):
                    frames.append((0, ch))
        else:
            cid, cur, is_dict, costs, n_ch = cur
            in_progress.discard(cid)
            hit_cycle = cycle_flags.pop()
            if hit_cycle and cycle_flags:
                cycle_flags[-1] = True
            vals = val_stack[len(val_stack) - n_ch:]
            del val_stack[len(val_stack) - n_ch:]
            if is_dict:
                best_nf = 0
                best_raw = 0
                for (cn, cr), cost in zip(vals, costs):
                    if cn + cost > best_nf:
                        best_nf = cn + cost
                    if cr + 1 > best_raw:
                        best_raw = cr + 1
            else:
                best_nf = max(cn for cn, _ in vals)
                best_raw = max(cr for _, cr in vals)
            if not hit_cycle:
                depth_memo[cid] = (cur, best_nf, best_raw)
            val_stack.append((best_nf, best_raw))
    return val_stack[-1] if val_stack else (0, 0)


def _maybe_checkpoint_ssa(node, dag_budget, ssa_bindings, nonfold_ids=None, no_inv_ids=None):
    """Bind deep AST chunks into `ssa_bindings` and return a shallow `ArtificialSsaSlot`."""
    if ssa_bindings is None or not isinstance(node, dict):
        return node
    if node.get("kind") == "ArtificialSsaSlot":
        return node
    nf_d, raw_d = _dag_depths(node, dag_budget)
    if nf_d < _SSA_CHUNK_DEPTH and raw_d < _SSA_RAW_DEPTH:
        return node
    fo4_state._SSA_NEXT_ID[0] += 1
    sid = f"s{fo4_state._SSA_NEXT_ID[0]}"
    bind_rec = _copy_dunders(node, {
        "kind": "ArtificialSsaBind",
        "slot_tag": {"kind": "ArtificialTag", "text": sid},
        "expr": node,
    })
    ssa_bindings.append(bind_rec)
    slot = _copy_dunders(node, {
        "kind": "ArtificialSsaSlot",
        "slot_tag": {"kind": "ArtificialTag", "text": sid},
    })
    if nonfold_ids is not None:
        nonfold_ids[id(slot)] = slot
    if no_inv_ids is not None:
        no_inv_ids[id(slot)] = slot
    if dag_budget is not None:
        dag_budget[4][id(slot)] = (slot, 0, 0)
    return slot


def _collect_ssa_slot_ids(node, out_ids, seen):
    """Iterative DFS collecting all ArtificialSsaSlot tag strings reachable from `node`."""
    if not isinstance(node, (dict, list)):
        return
    stack = [node]
    while stack:
        cur = stack.pop()
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        if isinstance(cur, dict):
            if cur.get("kind") == "ArtificialSsaSlot":
                sid = (cur.get("slot_tag") or {}).get("text", "")
                if sid:
                    out_ids.add(sid)
                continue
            for kk, vv in cur.items():
                if kk in _DAG_DEPTH_SKIP_KEYS:
                    continue
                if isinstance(vv, (dict, list)):
                    stack.append(vv)
        else:
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)


def _wrap_ssa_graph(expr, ssa_bindings, _slot_memo=None):
    """Wrap `expr` with reachable bindings from `ssa_bindings` in an `ArtificialSeqGraph`."""
    if not ssa_bindings or not isinstance(expr, dict):
        return expr
    by_id = {}
    for b in ssa_bindings:
        sid = (b.get("slot_tag") or {}).get("text", "")
        if sid:
            by_id[sid] = b
    needed = set()
    seen = set()
    _collect_ssa_slot_ids(expr, needed, seen)
    if not (needed & by_id.keys()):
        return expr
    work = [sid for sid in needed if sid in by_id]
    keep = set(work)
    while work:
        sid = work.pop()
        b_expr = by_id[sid].get("expr")
        if _slot_memo is not None and isinstance(b_expr, dict):
            bid = id(b_expr)
            ent = _slot_memo.get(bid)
            if ent is not None and ent[0] is b_expr:
                sub = ent[1]
            else:
                tmp = set()
                _collect_ssa_slot_ids(b_expr, tmp, set())
                sub = frozenset(tmp)
                _slot_memo[bid] = (b_expr, sub)
        else:
            sub = set()
            _collect_ssa_slot_ids(b_expr, sub, seen)
        for dep in sub:
            if dep in by_id and dep not in keep:
                keep.add(dep)
                work.append(dep)
    ordered = [b for b in ssa_bindings if (b.get("slot_tag") or {}).get("text", "") in keep]
    if not ordered:
        return expr
    return _copy_dunders(expr, {
        "kind": "ArtificialSeqGraph",
        "bindings": ordered,
        "result": expr,
    })


def _cached_dag_depth(node, dag_budget):
    """Cached shared-DAG non-flat depth for `node`, returning 0 when unknown."""
    if not isinstance(node, (dict, list)) or dag_budget is None:
        return 0
    ent = dag_budget[4].get(id(node))
    if ent is not None and ent[0] is node:
        return ent[1]
    return 0


def _ensure_cached_depth(node, dag_budget):
    """Ensure dict `node` has an up-to-date depth entry in `dag_budget[4]`."""
    if dag_budget is None or not isinstance(node, dict):
        return 0
    return _dag_depths(node, dag_budget)[0]


def _eval_cond_expr_inline(raw_expr, local_vars, func_map, scope,
                           fn_const_map, fn_param_types, fn_unroll_const_map,
                           size_memo, nonfold_ids, no_inv_ids, nonconst_memo,
                           dag_budget, var_label="cond", ssa_bindings=None):
    """Evaluate a conditional predicate or case selector with SSA checkpointing."""
    _was_tripped = dag_budget[2] is not None
    res = inline_calls_in_tree(
        _substitute_idents(raw_expr, local_vars, share_refs=True, nonfold_ids=nonfold_ids),
        func_map,
        caller_cm=scope[0], caller_pt=scope[1],
        fn_const_map=fn_const_map, fn_param_types=fn_param_types,
        caller_ucm=scope[2], fn_unroll_const_map=fn_unroll_const_map,
        size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
        nonconst_memo=nonconst_memo, dag_budget=dag_budget,
    )
    if (not _was_tripped and dag_budget[2] is not None) or (
        dag_budget[2] is None and _dag_budget_account(res, dag_budget)
    ):
        _dag_budget_trip(dag_budget, var_label, [], local_vars, nonfold_ids, no_inv_ids)
    res = _maybe_checkpoint_ssa(
        res, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
    )
    return res, []


def _dag_budget_account(node, dag_budget, depth_only=False):
    """Account unique dict/list nodes against `cap`. Returns True iff node cap is exceeded."""
    if dag_budget is None or depth_only or not isinstance(node, (dict, list)):
        return False
    seen_d, seen_l, _, cap, _, _, _, _, _, _ = dag_budget
    stack = [node]
    while stack:
        cur = stack.pop()
        if not isinstance(cur, (dict, list)):
            continue
        cid = id(cur)
        if isinstance(cur, dict):
            if cur.get("kind") == "ArtificialSsaSlot":
                continue
            if cid in seen_d:
                continue
            seen_d[cid] = cur
            if len(seen_d) > cap:
                dag_budget[6] = ("fn-inline-size", cap)
                return True
            for kk, vv in cur.items():
                if kk in _DAG_DEPTH_SKIP_KEYS:
                    continue
                if isinstance(vv, (dict, list)):
                    stack.append(vv)
        else:
            if cid in seen_l:
                continue
            seen_l.add(cid)
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
    return False


def _stamp_var_dict(local_vars, nm, site, nonfold_ids=None, no_inv_ids=None):
    """Non-mutatingly stamp `__capped=site` on `local_vars[nm]` preserving memo sets."""
    cur = local_vars.get(nm)
    if isinstance(cur, dict):
        prev_id = id(cur)
        stamped = {**cur, "__capped": site}
        if nonfold_ids is not None and prev_id in nonfold_ids:
            nonfold_ids[id(stamped)] = stamped
        if no_inv_ids is not None and prev_id in no_inv_ids:
            no_inv_ids[id(stamped)] = stamped
        local_vars[nm] = stamped


def _stamp_lhs_family(local_vars, lhs_names, site, nonfold_ids=None, no_inv_ids=None):
    """Stamp `site` on all local_vars keys matching `lhs_names` or their sub-fields/elements."""
    bases = set()
    for nm in lhs_names:
        bases.add(nm)
        bases.add(_base_ident(nm))
    for k in list(local_vars.keys()):
        if k in lhs_names or _base_ident(k) in bases:
            _stamp_var_dict(local_vars, k, site, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids)


def _dag_budget_trip(dag_budget, var_label, lhs_names, local_vars=None,
                     nonfold_ids=None, no_inv_ids=None, loop_info=None):
    """Record first DAG-budget trip as conservative mode (warning only, rc=0)."""
    if dag_budget[2] is None:
        trip = dag_budget[6]
        if trip is not None:
            trip_kind, trip_cap = trip
        else:
            trip_kind, trip_cap = "fn-inline-size", dag_budget[3]
        if loop_info is not None:
            _, loop_var, _, _, _, _, _, _ = loop_info
            warn_var = loop_var or "?"
        else:
            warn_var = var_label or "?"
        dag_budget[2] = (trip_kind, trip_cap)
        if trip_kind == "fn-inline-size":
            _psig_warn_once(
                ("unroll-cap", "fn-inline-size", warn_var),
                "function-inline hit DAG-node cap (%d nodes, kind=fn-inline-size, cap=%d) "
                "-- switching remaining loops to conservative single walk"
                % (trip_cap, trip_cap),
            )
        else:
            _psig_warn_once(
                ("unroll-cap", trip_kind, warn_var),
                "function-inline hit cap (kind=%s, cap=%d) "
                "-- switching remaining loops to conservative single walk"
                % (trip_kind, trip_cap),
            )
    return dag_budget[2]


def _clear_sub_keys(var_map, base_name):
    """Remove stale field/element sub-keys when a local variable or prefix is overwritten."""
    p_dot = base_name + "."
    p_brk = base_name + "["
    for dk in [k for k in var_map if k.startswith(p_dot) or k.startswith(p_brk)]:
        var_map.pop(dk, None)


def _parent_prefixes(nm):
    """Yield dotted/bracketed prefixes of `nm` from most-specific to least-specific."""
    cuts = []
    for idx, ch in enumerate(nm):
        if ch in (".", "[") and idx > 0:
            cuts.append(idx)
    for idx in reversed(cuts):
        yield nm[:idx]


def _branch_var_val(branch_vars, nm, prior, zero):
    """Resolve branch value for `nm`, checking enclosing initialized prefixes before `prior`/`zero`."""
    if nm in branch_vars:
        return branch_vars[nm]
    for p_nm in _parent_prefixes(nm):
        p_val = branch_vars.get(p_nm)
        if isinstance(p_val, dict) and not p_val.get("__uninit_decl"):
            suf = nm[len(p_nm):]
            if suf.startswith(".") and "[" not in suf[1:]:
                return _project_dotted_member(p_val, suf[1:], share_refs=True)
            return p_val
    if nm in prior:
        return prior[nm]
    return zero


def _extract_for_header_exprs(stmt):
    """Extract initializer RHS and step expressions from a ForLoopStatement."""
    out = []
    if not isinstance(stmt, dict):
        return out
    for init in (stmt.get("initializers") or ()):
        if not isinstance(init, dict) or init.get("kind") == "Comma":
            continue
        if init.get("kind") == "ForVariableDeclaration":
            decl = init.get("declarator") or init.get("declarators")
            decls = decl if isinstance(decl, list) else [decl] if isinstance(decl, dict) else []
            for d in decls:
                if isinstance(d, dict):
                    ev = d.get("initializer")
                    ex = ev.get("expr") if isinstance(ev, dict) and ev.get("kind") == "EqualsValueClause" else ev
                    if isinstance(ex, dict) and ex.get("kind") != "EmptyExpression":
                        out.append(ex)
        elif init.get("kind") != "EmptyExpression":
            out.append(init)
    for st in (stmt.get("steps") or ()):
        if not isinstance(st, dict) or st.get("kind") in ("Comma", "EmptyExpression"):
            continue
        out.append(st)
    return out


def _collect_inline_loop_conds(cond_expr, body_stmt, pre_vars, skip_lvars=(), nonfold_ids=None, extra_exprs=(), post_vars=None):
    """Collect and substitute loop control/break/header conditions for inline ArtificialCoverMax."""
    raw_conds = []
    if isinstance(cond_expr, dict) and cond_expr and cond_expr.get("kind") != "EmptyExpression":
        raw_conds.append(cond_expr)
    for _ex in (extra_exprs or ()):
        if isinstance(_ex, dict) and _ex and _ex.get("kind") != "EmptyExpression":
            raw_conds.append(_ex)
    for _bc in _collect_while_break_conds(body_stmt):
        if isinstance(_bc, dict) and _bc and _bc.get("kind") != "EmptyExpression":
            raw_conds.append(_bc)
    if not raw_conds:
        return []
    skip_set = {_lv for _lv in skip_lvars if _lv}
    sub_map = dict(pre_vars or ())
    for _lv in skip_set:
        sub_map[_lv] = {"kind": "IdentifierName", "identifier": {"text": _lv}}
    res = [
        _substitute_idents(_ce, sub_map, share_refs=True, nonfold_ids=nonfold_ids)
        for _ce in raw_conds
    ]
    if post_vars:
        changed = {
            k for k, v in post_vars.items()
            if k not in skip_set and v is not (pre_vars or {}).get(k)
        }
        if changed:
            post_map = dict(post_vars)
            for _lv in skip_set:
                post_map[_lv] = {"kind": "IdentifierName", "identifier": {"text": _lv}}
            for _ce in raw_conds:
                if any(s.split("[", 1)[0].split(".", 1)[0] in changed for s in extract_signals(_ce)):
                    res.append(_substitute_idents(_ce, post_map, share_refs=True, nonfold_ids=nonfold_ids))
    return res


def _merge_fn_snapshots(local_vars, snapshots, skip_names=(), size_memo=None, decl_meta=None, loop_conds=None):
    """Merge multiple post-loop function local_vars snapshots using ArtificialCoverMax."""
    skip = set(skip_names)
    keys = []
    seen_k = set()
    for snap in snapshots:
        for nm in snap:
            if nm not in skip and nm not in seen_k:
                seen_k.add(nm)
                keys.append(nm)
    for nm in keys:
        vals = []
        seen_ids = set()
        for snap in snapshots:
            if nm not in snap:
                continue
            v = snap[nm]
            vid = id(v)
            if vid not in seen_ids:
                seen_ids.add(vid)
                vals.append(v)
        if len(vals) == 1:
            local_vars[nm] = vals[0]
        elif len(vals) > 1:
            _cov = {"kind": "ArtificialCoverMax", "arms": vals}
            if loop_conds:
                _cov["loop_conds"] = list(loop_conds)
            if decl_meta is not None and nm in decl_meta:
                _cov = _stamp_decl_meta_on_node(_cov, decl_meta[nm])
            local_vars[nm] = _cov


def _inline_single_walk_loop(body_stmt, local_vars, func_map, depth, scope,
                             fn_const_map, fn_param_types, fn_unroll_const_map,
                             size_memo, warn_key, warn_msg, loop_vars=(),
                             nonfold_ids=None, no_inv_ids=None, nonconst_memo=None,
                             dag_budget=None, ssa_bindings=None, decl_meta=None,
                             loop_cond_expr=None, loop_extra_exprs=()):
    """Conservatively walk an unresolved or non-for loop body once and merge via ArtificialCoverMax."""
    _psig_warn_once(warn_key, warn_msg)
    lvars = tuple(lv for lv in loop_vars if lv)
    saved = {lv: (lv in local_vars, local_vars.get(lv)) for lv in lvars}
    try:
        pre_vars = dict(local_vars)
        once_vars = dict(local_vars)
        for lv in lvars:
            once_vars[lv] = {"kind": "IdentifierName", "identifier": {"text": lv}}
        body_scope = [
            _strip_shadow(scope[0], lvars) or {},
            _strip_shadow(scope[1], lvars) or {},
            _strip_shadow_unroll(scope[2], lvars),
        ]
        cons_budget = _make_conservative_budget(dag_budget, share_depth_memo=True)
        _process_stmt_inline(body_stmt, once_vars, func_map, depth,
                             fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                             fn_unroll_const_map=fn_unroll_const_map, scope=body_scope,
                             size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                             nonconst_memo=nonconst_memo, dag_budget=cons_budget,
                             ssa_bindings=ssa_bindings,
                             decl_meta=(dict(decl_meta) if decl_meta is not None else None))
        _lconds = _collect_inline_loop_conds(
            loop_cond_expr, body_stmt, pre_vars, lvars,
            nonfold_ids=nonfold_ids, extra_exprs=loop_extra_exprs, post_vars=once_vars,
        )
        _merge_fn_snapshots(local_vars, (pre_vars, once_vars), skip_names=lvars,
                            size_memo=size_memo, decl_meta=decl_meta, loop_conds=_lconds)
    finally:
        for lv, (had, prev_v) in saved.items():
            if had:
                local_vars[lv] = prev_v
            else:
                local_vars.pop(lv, None)


def _stamp_fn_loop_cap(local_vars, body_stmt, kind_tag, loop_var, init_val, stop_expr,
                       bound, cmp_op, step, done_iters, size_capped, warn_key, warn_msg,
                       nonfold_ids=None, no_inv_ids=None, cap_val=None):
    """Report a loop cap hit and stamp `__capped` non-mutatingly on touched locals."""
    lhs_names = _loop_body_lhs_names(body_stmt)
    site = _report_unroll_cap(kind_tag, loop_var, init_val, stop_expr,
                              bound, cmp_op, step, done_iters, lhs_names,
                              cap_val=cap_val)
    _stamp_lhs_family(local_vars, lhs_names, site,
                      nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids)
    _psig_warn_once(warn_key, warn_msg)


def _scope_update_param_decl(stmt, scope):
    """Evaluate ParameterDeclarationStatement declarators into mutable inline scope."""
    pd = stmt.get("parameter")
    if not isinstance(pd, dict) or pd.get("kind") != "ParameterDeclaration":
        return
    ptype_node = pd.get("type")
    decls = pd.get("declarators") or ()
    cur_cm, cur_pt, cur_ucm = scope
    for d in decls:
        if not isinstance(d, dict) or d.get("kind") == "Comma":
            continue
        nm = get_text_safe(d.get("name"))
        if not nm:
            continue
        init = d.get("initializer")
        if isinstance(init, dict) and init.get("kind") == "EqualsValueClause":
            init = init.get("expr")
        pt_info = _param_decl_type_info(ptype_node, cur_cm)
        val = None
        if isinstance(init, dict):
            raw_v = _eval_select_index(init, cur_cm, cur_pt)
            val = _apply_param_decl_type(raw_v, ptype_node, cur_cm)
        if val is not None:
            cur_cm[nm] = val
            if pt_info is not None:
                cur_pt[nm] = pt_info
            else:
                cur_pt.pop(nm, None)
        else:
            cur_cm.pop(nm, None)
            cur_pt.pop(nm, None)
        if cur_ucm is not None:
            is_single = isinstance(cur_ucm, dict)
            cands = (cur_ucm,) if is_single else cur_ucm
            new_cands = []
            for cm in cands:
                if cm is None:
                    new_cands.append(None)
                    continue
                nxt = _strip_shadow(cm, (nm,)) or {}
                if isinstance(init, dict):
                    rv = _eval_select_index(init, cm, None)
                    tv = _apply_param_decl_type(rv, ptype_node, cm)
                    if tv is not None:
                        nxt[nm] = tv
                new_cands.append(nxt)
            cur_ucm = new_cands[0] if is_single else tuple(new_cands)
            scope[2] = cur_ucm


def _process_stmt_inline(stmt, local_vars, func_map, depth=0, fn_const_map=None, fn_param_types=None,
                         fn_unroll_const_map=None, scope=None, size_memo=None,
                         nonfold_ids=None, no_inv_ids=None, nonconst_memo=None,
                         dag_budget=None, ssa_bindings=None, decl_meta=None,
                         jump_ctx=None):
    if depth > 32: return
    if not isinstance(stmt, dict): return
    if scope is None:
        scope = [dict(fn_const_map or {}), dict(fn_param_types or {}), fn_unroll_const_map]
    if size_memo is None:
        size_memo = {}
    if nonfold_ids is None:
        nonfold_ids = {}
    if no_inv_ids is None:
        no_inv_ids = {}
    if nonconst_memo is None:
        nonconst_memo = {}
    if dag_budget is None:
        dag_budget = _make_dag_budget()
    k = stmt.get("kind", "")
    if jump_ctx is not None:
        _jk = _jump_stmt_kind(stmt)
        if _jk is not None:
            jump_ctx["stopped"] = _jk
            return
    if k == "DataDeclaration":
        _decl_type_node = stmt.get("type") or stmt.get("dataType")
        for d in stmt.get("declarators", []):
            if isinstance(d, dict):
                name = get_text_safe(d.get("name"))
                init = d.get("initializer")
                if isinstance(init, dict) and init.get("kind") == "EqualsValueClause":
                    init = init.get("expr", {})
                if name:
                    _clear_sub_keys(local_vars, name)
                    _decl_dims = []
                    for _dim in (d.get("dimensions") or ()):
                        if not isinstance(_dim, dict) or _dim.get("kind") != "VariableDimension":
                            continue
                        _spec = _dim.get("specifier")
                        if not isinstance(_spec, dict) or _spec.get("kind") != "RangeDimensionSpecifier":
                            continue
                        _sel = _spec.get("selector")
                        _dv = None
                        if isinstance(_sel, dict):
                            _sk = _sel.get("kind", "")
                            if _sk == "BitSelect":
                                _dv = _eval_select_index(_sel.get("expr"), scope[0], scope[1])
                            elif _sk in ("SimpleRangeSelect", "RangeSelect"):
                                _lv = _eval_select_index(_sel.get("left"), scope[0], scope[1])
                                _rv = _eval_select_index(_sel.get("right"), scope[0], scope[1])
                                if isinstance(_lv, int) and isinstance(_rv, int):
                                    _dv = abs(_lv - _rv) + 1
                        _decl_dims.append(_dv if (isinstance(_dv, int) and _dv > 0) else None)
                    _dmeta = None
                    _is_decl_union = False
                    _decl_elem_type = None
                    if isinstance(_decl_type_node, dict):
                        _dtk = _decl_type_node.get("kind", "")
                        if _dtk == "UnionType":
                            _is_decl_union = True
                        elif _decl_dims and _dtk == "NamedType":
                            _tn_u = _r3_type_name(_decl_type_node)
                            if _tn_u:
                                _cand_ut = (fo4_state._CUR_MODULE[0] or "", _tn_u, 1)
                                _is_decl_union = _r3_type_is_union(_cand_ut)
                                if _is_decl_union:
                                    _decl_elem_type = _cand_ut
                    if not _decl_dims:
                        _dm_cand = _extract_decl_packed_meta(_decl_type_node, scope[0])
                        if _dm_cand[0] is not None or _dm_cand[1] is not None:
                            _dmeta = _dm_cand
                            if decl_meta is not None:
                                decl_meta[name] = _dmeta
                        elif isinstance(_decl_type_node, dict) and _decl_type_node.get("kind") in ("StructType", "UnionType"):
                            _cur_mod = fo4_state._CUR_MODULE[0] or ""
                            _anon_key = f"<anon:{_cur_mod}.{name}>"
                            if _anon_key in fo4_state._R3_TYPES.get(_cur_mod, {}):
                                _amult = _packed_dims_product(_decl_type_node.get("dimensions") or [], scope[0]) or 1
                                _dmeta = (None, (_cur_mod, _anon_key, _amult))
                                if decl_meta is not None:
                                    decl_meta[name] = _dmeta
                            elif decl_meta is not None:
                                decl_meta.pop(name, None)
                        elif decl_meta is not None:
                            decl_meta.pop(name, None)
                        if _dmeta is not None and not _is_decl_union and _r3_type_is_union(_dmeta[1]):
                            _is_decl_union = True
                    elif decl_meta is not None:
                        decl_meta.pop(name, None)
                    if isinstance(init, dict):
                        _was_tripped_d = dag_budget[2] is not None
                        _new_d = inline_calls_in_tree(
                            _substitute_idents(init, local_vars, share_refs=True, nonfold_ids=nonfold_ids), func_map,
                            caller_cm=scope[0], caller_pt=scope[1],
                            fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                            caller_ucm=scope[2], fn_unroll_const_map=fn_unroll_const_map,
                            size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                            nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                        )
                        _just_tripped_d = (not _was_tripped_d and dag_budget[2] is not None)
                        if _just_tripped_d or (dag_budget[2] is None and _dag_budget_account(_new_d, dag_budget)):
                            _dag_budget_trip(dag_budget, name, [name], local_vars, nonfold_ids, no_inv_ids)
                        if _dmeta is not None:
                            _new_d = _stamp_decl_meta_on_node(
                                _new_d, _dmeta,
                                nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, dag_budget=dag_budget,
                            )
                        _new_d = _maybe_checkpoint_ssa(
                            _new_d, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
                        )
                        if (_decl_dims or _is_decl_union) and isinstance(_new_d, dict):
                            _old_d = _new_d
                            _new_d = dict(_old_d)
                            if _decl_dims:
                                _new_d["__decl_dims"] = tuple(_decl_dims)
                            if _is_decl_union:
                                _new_d["__decl_is_union"] = True
                            if _decl_elem_type is not None:
                                _new_d["__decl_elem_type"] = _decl_elem_type
                            _old_id = id(_old_d)
                            if _old_id in nonfold_ids:
                                nonfold_ids[id(_new_d)] = _new_d
                            if _old_id in no_inv_ids:
                                no_inv_ids[id(_new_d)] = _new_d
                            _old_dm = dag_budget[4].get(_old_id)
                            if _old_dm is not None and _old_dm[0] is _old_d:
                                dag_budget[4][id(_new_d)] = (_new_d, _old_dm[1], _old_dm[2])
                        local_vars[name] = _new_d
                    else:
                        _uninit_d = {
                            "kind": "IntegerLiteralExpression",
                            "literal": {"kind": "IntegerLiteral", "text": "0"},
                            "__uninit_decl": True,
                        }
                        if _dmeta is not None:
                            _uninit_d = _stamp_decl_meta_on_node(
                                _uninit_d, _dmeta,
                                nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, dag_budget=dag_budget,
                            )
                        if _decl_dims:
                            _uninit_d["__decl_dims"] = tuple(_decl_dims)
                        if _is_decl_union:
                            _uninit_d["__decl_is_union"] = True
                        if _decl_elem_type is not None:
                            _uninit_d["__decl_elem_type"] = _decl_elem_type
                        local_vars[name] = _uninit_d
        _dn = _direct_block_decl_names(stmt)
        if _dn:
            scope[0] = _strip_shadow(scope[0], _dn) or {}
            scope[1] = _strip_shadow(scope[1], _dn) or {}
            scope[2] = _strip_shadow_unroll(scope[2], _dn)
    elif k == "ParameterDeclarationStatement":
        _scope_update_param_decl(stmt, scope)
    elif k in ("TypedefDeclaration", "PackageImportDeclaration"):
        _dn = _direct_block_decl_names(stmt)
        if _dn:
            scope[0] = _strip_shadow(scope[0], _dn) or {}
            scope[1] = _strip_shadow(scope[1], _dn) or {}
            scope[2] = _strip_shadow_unroll(scope[2], _dn)
    elif k == "ExpressionStatement":
        expr = stmt.get("expr", {})
        ek = expr.get("kind", "") if isinstance(expr, dict) else ""
        if ek == "AssignmentExpression":
            lhs = expr.get("left", {})
            rhs = expr.get("right", {})
            lhs_sub = _resolve_lhs_target(lhs, local_vars, share_refs=True, nonfold_ids=nonfold_ids)
            lhs_names = _extract_lhs_targets(lhs_sub)
            if lhs_names:
                _was_tripped_a = dag_budget[2] is not None
                new_rhs = inline_calls_in_tree(
                    _substitute_idents(rhs, local_vars, share_refs=True, nonfold_ids=nonfold_ids), func_map,
                    caller_cm=scope[0], caller_pt=scope[1],
                    fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                    caller_ucm=scope[2], fn_unroll_const_map=fn_unroll_const_map,
                    size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                    nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                )
                _just_tripped_a = (not _was_tripped_a and dag_budget[2] is not None)
                if _just_tripped_a or (dag_budget[2] is None and _dag_budget_account(new_rhs, dag_budget)):
                    _dag_budget_trip(dag_budget, lhs_names[0], lhs_names, local_vars, nonfold_ids, no_inv_ids)
                if len(lhs_names) == 1:
                    _tgt0 = lhs_names[0]
                    _clear_sub_keys(local_vars, _tgt0)
                    if decl_meta is not None and _tgt0 in decl_meta:
                        new_rhs = _stamp_decl_meta_on_node(
                            new_rhs, decl_meta[_tgt0],
                            nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, dag_budget=dag_budget,
                        )
                    local_vars[_tgt0] = _maybe_checkpoint_ssa(
                        new_rhs, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
                    )
                else:
                    new_rhs = _maybe_checkpoint_ssa(
                        new_rhs, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
                    )
                    for _slot_idx, _tgt in enumerate(lhs_names):
                        _clear_sub_keys(local_vars, _tgt)
                        _slot_n = {
                            "kind": "ArtificialExprSelect",
                            "expr": new_rhs,
                            "selectors": [],
                            "slot_tag": {"kind": "ArtificialTag", "text": str(_slot_idx)},
                        }
                        if decl_meta is not None and _tgt in decl_meta:
                            _slot_n = _stamp_decl_meta_on_node(
                                _slot_n, decl_meta[_tgt],
                                nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, dag_budget=dag_budget,
                            )
                        local_vars[_tgt] = _slot_n
        elif ek in _COMPOUND_ASSIGN_OPS:
            bin_op = _COMPOUND_ASSIGN_OPS[ek]
            lhs = expr.get("left", {})
            rhs = expr.get("right", {})
            lhs_sub = _resolve_lhs_target(lhs, local_vars, share_refs=True, nonfold_ids=nonfold_ids)
            lhs_name = extract_single_name(lhs_sub)
            if lhs_name:
                synth_rhs = {
                    "kind": "BinaryExpression",
                    "left": lhs_sub,
                    "operatorToken": {"kind": "Punct", "text": bin_op},
                    "right": rhs,
                    "__compound_op": bin_op,
                }
                _was_tripped_c = dag_budget[2] is not None
                new_rhs = inline_calls_in_tree(
                    _substitute_idents(synth_rhs, local_vars, share_refs=True, nonfold_ids=nonfold_ids), func_map,
                    caller_cm=scope[0], caller_pt=scope[1],
                    fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                    caller_ucm=scope[2], fn_unroll_const_map=fn_unroll_const_map,
                    size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                    nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                )
                _just_tripped_c = (not _was_tripped_c and dag_budget[2] is not None)
                if _just_tripped_c or (dag_budget[2] is None and _dag_budget_account(new_rhs, dag_budget)):
                    _dag_budget_trip(dag_budget, lhs_name, [lhs_name], local_vars, nonfold_ids, no_inv_ids)
                _clear_sub_keys(local_vars, lhs_name)
                if decl_meta is not None and lhs_name in decl_meta:
                    new_rhs = _stamp_decl_meta_on_node(
                        new_rhs, decl_meta[lhs_name],
                        nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, dag_budget=dag_budget,
                    )
                local_vars[lhs_name] = _maybe_checkpoint_ssa(
                    new_rhs, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
                )
        elif ek in ("PostincrementExpression", "UnaryPreincrementExpression",
                    "PostdecrementExpression", "UnaryPredecrementExpression"):
            bin_op = "+" if "increment" in ek else "-"
            lhs = expr.get("operand", {})
            lhs_sub = _resolve_lhs_target(lhs, local_vars, share_refs=True, nonfold_ids=nonfold_ids)
            lhs_name = extract_single_name(lhs_sub)
            if lhs_name:
                synth_rhs = {
                    "kind": "BinaryExpression",
                    "left": lhs_sub,
                    "operatorToken": {"kind": "Punct", "text": bin_op},
                    "right": _int_literal_node(1),
                    "__compound_op": bin_op,
                }
                _was_tripped_c = dag_budget[2] is not None
                new_rhs = inline_calls_in_tree(
                    _substitute_idents(synth_rhs, local_vars, share_refs=True, nonfold_ids=nonfold_ids), func_map,
                    caller_cm=scope[0], caller_pt=scope[1],
                    fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                    caller_ucm=scope[2], fn_unroll_const_map=fn_unroll_const_map,
                    size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                    nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                )
                _just_tripped_c = (not _was_tripped_c and dag_budget[2] is not None)
                if _just_tripped_c or (dag_budget[2] is None and _dag_budget_account(new_rhs, dag_budget)):
                    _dag_budget_trip(dag_budget, lhs_name, [lhs_name], local_vars, nonfold_ids, no_inv_ids)
                _clear_sub_keys(local_vars, lhs_name)
                if decl_meta is not None and lhs_name in decl_meta:
                    new_rhs = _stamp_decl_meta_on_node(
                        new_rhs, decl_meta[lhs_name],
                        nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, dag_budget=dag_budget,
                    )
                local_vars[lhs_name] = _maybe_checkpoint_ssa(
                    new_rhs, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
                )
    elif k == "SequentialBlockStatement":
        _blk_scope = [dict(scope[0]), dict(scope[1]), scope[2]]
        _blk_decl_meta = dict(decl_meta) if decl_meta is not None else None
        for it in stmt.get("items", []):
            if jump_ctx is not None and (jump_ctx["cont"] or jump_ctx["brk"]):
                _it_jctx = {"cont": [], "brk": [], "stopped": None}
                _process_stmt_inline(it, local_vars, func_map, depth + 1,
                                     fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                     fn_unroll_const_map=fn_unroll_const_map, scope=_blk_scope,
                                     size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                     nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                                     ssa_bindings=ssa_bindings, decl_meta=_blk_decl_meta,
                                     jump_ctx=_it_jctx)
                if _it_jctx["cont"] or _it_jctx["brk"] or _it_jctx["stopped"] is not None:
                    _prev_gs = [_g for _g, _ in jump_ctx["cont"]] + [_g for _g, _ in jump_ctx["brk"]]
                    _not_prev = _negate_any_guard(
                        _prev_gs, dag_budget, ssa_bindings, nonfold_ids, no_inv_ids
                    )
                    for _jk_key in ("cont", "brk"):
                        for _g, _sn in _it_jctx[_jk_key]:
                            _cg = _combine_jump_guard(
                                _not_prev, _g, dag_budget, ssa_bindings, nonfold_ids, no_inv_ids
                            )
                            jump_ctx[_jk_key].append((_cg, _sn))
                    if _it_jctx["stopped"] is not None:
                        if not _it_jctx.get("stop_emitted"):
                            jump_ctx[_it_jctx["stopped"]].append((_not_prev, dict(local_vars)))
                        jump_ctx["stopped"] = _it_jctx["stopped"]
                        jump_ctx["stop_emitted"] = True
            else:
                _process_stmt_inline(it, local_vars, func_map, depth + 1,
                                     fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                     fn_unroll_const_map=fn_unroll_const_map, scope=_blk_scope,
                                     size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                     nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                                     ssa_bindings=ssa_bindings, decl_meta=_blk_decl_meta,
                                     jump_ctx=jump_ctx)
            if (dag_budget[8] and dag_budget[2] is not None) or (
                jump_ctx is not None and jump_ctx["stopped"] is not None
            ):
                break
    elif k == "ElseClause":
        _inner = stmt.get("clause") or stmt.get("statement")
        if isinstance(_inner, dict):
            _process_stmt_inline(_inner, local_vars, func_map, depth,
                                 fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                 fn_unroll_const_map=fn_unroll_const_map, scope=scope,
                                 size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                 nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                                 ssa_bindings=ssa_bindings, decl_meta=decl_meta,
                                 jump_ctx=jump_ctx)
    elif k == "ForLoopStatement":
        _hdr_decls = _for_header_decl_names(stmt)
        hdr_cm = _strip_shadow(scope[0], _hdr_decls) or {}
        hdr_pt = _strip_shadow(scope[1], _hdr_decls) or {}
        hdr_ucm = _strip_shadow_unroll(scope[2], _hdr_decls)
        loop_var, init_val, bound, cmp_op, step, _lf_reason, _ov_iters, _opt_info = _resolve_covering_loop_iters(
            _extract_for_bounds, stmt, hdr_cm, hdr_ucm
        )
        if (loop_var is not None and init_val is not None and bound is not None
                and _lf_reason is not None):
            _warn_loopform_unrecognised("fn-inline-for", loop_var, stmt, _lf_reason)
        body_stmt = stmt.get("statement", {})
        _sw_lvars = tuple(_hdr_decls) + ((loop_var,) if loop_var and loop_var not in _hdr_decls else ())
        if _is_cons_budget(dag_budget):
            _inline_single_walk_loop(
                body_stmt, local_vars, func_map, depth + 1, scope,
                fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
                ("fn-inline-loop", loop_var or "for"),
                "function-inline for-loop in conservative mode -- using single walk",
                loop_vars=_sw_lvars,
                nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
                dag_budget=dag_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
                loop_cond_expr=stmt.get("stopExpr"),
                loop_extra_exprs=_extract_for_header_exprs(stmt),
            )
            return
        _saved_hdr = {dn: (dn in local_vars, local_vars.get(dn)) for dn in _hdr_decls}
        loop_entry_vars = dict(local_vars)
        loop_budget = _fork_loop_budget(dag_budget)
        try:
            if (loop_var is None or init_val is None or bound is None
                    or cmp_op is None or step is None):
                if _lf_reason is None:
                    _psig_warn_once(
                        ("fn-inline-for-unres", loop_var or "?"),
                        "function-inline for-loop bound unresolved -- using conservative single walk",
                    )
                pre_vars = dict(local_vars)
                once_vars = dict(local_vars)
                if loop_var and loop_var in _hdr_decls:
                    once_vars[loop_var] = {"kind": "IdentifierName", "identifier": {"text": loop_var}}
                body_scope = [dict(hdr_cm), dict(hdr_pt), hdr_ucm]
                _unres_b = _make_conservative_budget(loop_budget, share_depth_memo=True)
                _process_stmt_inline(body_stmt, once_vars, func_map, depth + 1,
                                     fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                     fn_unroll_const_map=fn_unroll_const_map, scope=body_scope,
                                     size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                     nonconst_memo=nonconst_memo, dag_budget=_unres_b,
                                     ssa_bindings=ssa_bindings,
                                     decl_meta=(dict(decl_meta) if decl_meta is not None else None))
                _lconds = _collect_inline_loop_conds(
                    stmt.get("stopExpr"), body_stmt, pre_vars, _sw_lvars,
                    nonfold_ids=nonfold_ids, extra_exprs=_extract_for_header_exprs(stmt),
                    post_vars=once_vars,
                )
                _merge_fn_snapshots(local_vars, (pre_vars, once_vars), skip_names=_hdr_decls,
                                    size_memo=size_memo, decl_meta=decl_meta, loop_conds=_lconds)
                return

            max_iter = fo4_state._UNROLL_CAP
            if _ov_iters is not None:
                _run_vals, _run_capped = _ov_iters
            else:
                _run_vals = []
                _tmp_i = init_val
                _tmp_n = 0
                while _tmp_n < max_iter and _loop_continues(_tmp_i, bound, cmp_op):
                    _run_vals.append(_tmp_i)
                    _tmp_i += step
                    _tmp_n += 1
                _run_capped = bool(_tmp_n >= max_iter and _loop_continues(_tmp_i, bound, cmp_op))

            distinct_cands = []
            if _opt_info is not None:
                _seen_c = set()
                for _vs in _opt_info[1]:
                    if _vs not in _seen_c:
                        _seen_c.add(_vs)
                        distinct_cands.append(_vs)

            _size_capped = False
            _done_iters = 0
            _has_jumps = bool(_stmt_jump_kinds(body_stmt))
            _all_brk_exits = []
            _brk_stopped = False
            if len(distinct_cands) > 1:
                run_tuple = tuple(_run_vals)
                if all(vs == run_tuple[:len(vs)] for vs in distinct_cands):
                    snap_lens = {len(vs) for vs in distinct_cands}
                    snapshots = []
                    if 0 in snap_lens:
                        snapshots.append(dict(local_vars))
                    for idx_n, i in enumerate(_run_vals, 1):
                        pre_iter_vars = dict(local_vars)
                        local_vars[loop_var] = _int_literal_node(i)
                        iter_scope = [
                            {**hdr_cm, loop_var: i},
                            dict(hdr_pt),
                            _bind_unroll_var(hdr_ucm, loop_var, i),
                        ]
                        _iter_jctx = {"cont": [], "brk": [], "stopped": None} if _has_jumps else None
                        _process_stmt_inline(body_stmt, local_vars, func_map, depth + 1,
                                             fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                             fn_unroll_const_map=fn_unroll_const_map, scope=iter_scope,
                                             size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                             nonconst_memo=nonconst_memo, dag_budget=loop_budget,
                                             ssa_bindings=ssa_bindings,
                                             decl_meta=(dict(decl_meta) if decl_meta is not None else None),
                                             jump_ctx=_iter_jctx)
                        if loop_budget[2] is None and loop_budget[7] > _FN_INLINE_CALL_CAP:
                            loop_budget[6] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
                            loop_budget[2] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
                        elif loop_budget[2] is None and loop_budget[9] > 16:
                            loop_budget[6] = ("fn-inline-size", loop_budget[3])
                            loop_budget[2] = ("fn-inline-size", loop_budget[3])
                        if loop_budget[2] is not None:
                            if _done_iters > 0:
                                local_vars.clear()
                                local_vars.update(pre_iter_vars)
                            _size_capped = True
                            break
                        _jstop = False
                        if _has_jumps:
                            _jok, _jstop = _apply_inline_iter_jumps(
                                local_vars, _iter_jctx, _all_brk_exits, _hdr_decls, decl_meta,
                                loop_budget, ssa_bindings, nonfold_ids, no_inv_ids,
                            )
                            if not _jok:
                                if _done_iters > 0:
                                    local_vars.clear()
                                    local_vars.update(pre_iter_vars)
                                _size_capped = True
                                break
                        if idx_n in snap_lens or (_jstop and any(sl >= idx_n for sl in snap_lens)):
                            _snap_c = dict(local_vars)
                            if _has_jumps and _all_brk_exits:
                                if not _mux_jump_snaps(
                                    _snap_c, _all_brk_exits, _hdr_decls, None,
                                    decl_meta=decl_meta, dag_budget=loop_budget,
                                    ssa_bindings=ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                ):
                                    if _done_iters > 0:
                                        local_vars.clear()
                                        local_vars.update(pre_iter_vars)
                                    _size_capped = True
                                    break
                            snapshots.append(_snap_c)
                        _done_iters = idx_n
                        if _jstop:
                            _brk_stopped = True
                            _run_capped = False
                            break
                    if not (_size_capped and _done_iters == 0):
                        if _size_capped or not snapshots:
                            snapshots.append(dict(local_vars))
                        _merge_fn_snapshots(local_vars, snapshots, skip_names=_hdr_decls,
                                            size_memo=size_memo, decl_meta=decl_meta)
                else:
                    if len(distinct_cands) > 16:
                        min_c = min(distinct_cands, key=len)
                        max_c = max(distinct_cands, key=len)
                        trimmed = [min_c]
                        for vs in distinct_cands:
                            if vs != min_c and vs != max_c:
                                trimmed.append(vs)
                                if len(trimmed) >= 15:
                                    break
                        if max_c != min_c:
                            trimmed.append(max_c)
                        distinct_cands = trimmed
                    snapshots = []
                    for vs in distinct_cands:
                        cand_vars = dict(local_vars)
                        cand_done = 0
                        _cand_brk = []
                        for i in vs:
                            pre_iter_vars = dict(cand_vars)
                            cand_vars[loop_var] = _int_literal_node(i)
                            iter_scope = [
                                {**hdr_cm, loop_var: i},
                                dict(hdr_pt),
                                _bind_unroll_var(hdr_ucm, loop_var, i),
                            ]
                            _iter_jctx = {"cont": [], "brk": [], "stopped": None} if _has_jumps else None
                            _process_stmt_inline(body_stmt, cand_vars, func_map, depth + 1,
                                                 fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                                 fn_unroll_const_map=fn_unroll_const_map, scope=iter_scope,
                                                 size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                                 nonconst_memo=nonconst_memo, dag_budget=loop_budget,
                                                 ssa_bindings=ssa_bindings,
                                                 decl_meta=(dict(decl_meta) if decl_meta is not None else None),
                                                 jump_ctx=_iter_jctx)
                            if loop_budget[2] is None and loop_budget[7] > _FN_INLINE_CALL_CAP:
                                loop_budget[6] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
                                loop_budget[2] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
                            elif loop_budget[2] is None and loop_budget[9] > 16:
                                loop_budget[6] = ("fn-inline-size", loop_budget[3])
                                loop_budget[2] = ("fn-inline-size", loop_budget[3])
                            if loop_budget[2] is not None:
                                cand_vars = pre_iter_vars
                                _size_capped = True
                                break
                            _jstop = False
                            if _has_jumps:
                                _jok, _jstop = _apply_inline_iter_jumps(
                                    cand_vars, _iter_jctx, _cand_brk, _hdr_decls, decl_meta,
                                    loop_budget, ssa_bindings, nonfold_ids, no_inv_ids,
                                )
                                if not _jok:
                                    cand_vars = pre_iter_vars
                                    _size_capped = True
                                    break
                            cand_done += 1
                            if _jstop:
                                break
                        if _has_jumps and _cand_brk and not _size_capped:
                            if not _mux_jump_snaps(
                                cand_vars, _cand_brk, _hdr_decls, None,
                                decl_meta=decl_meta, dag_budget=loop_budget,
                                ssa_bindings=ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                            ):
                                _size_capped = True
                        if cand_done > _done_iters:
                            _done_iters = cand_done
                        snapshots.append(cand_vars)
                        if _size_capped:
                            break
                    if not (_size_capped and _done_iters == 0):
                        _merge_fn_snapshots(local_vars, snapshots, skip_names=_hdr_decls,
                                            size_memo=size_memo, decl_meta=decl_meta)
            else:
                for idx_n, i in enumerate(_run_vals, 1):
                    pre_iter_vars = dict(local_vars)
                    local_vars[loop_var] = _int_literal_node(i)
                    iter_scope = [
                        {**hdr_cm, loop_var: i},
                        dict(hdr_pt),
                        _bind_unroll_var(hdr_ucm, loop_var, i),
                    ]
                    _iter_jctx = {"cont": [], "brk": [], "stopped": None} if _has_jumps else None
                    _process_stmt_inline(body_stmt, local_vars, func_map, depth + 1,
                                         fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                         fn_unroll_const_map=fn_unroll_const_map, scope=iter_scope,
                                         size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                         nonconst_memo=nonconst_memo, dag_budget=loop_budget,
                                         ssa_bindings=ssa_bindings,
                                         decl_meta=(dict(decl_meta) if decl_meta is not None else None),
                                         jump_ctx=_iter_jctx)
                    if loop_budget[2] is None and loop_budget[7] > _FN_INLINE_CALL_CAP:
                        loop_budget[6] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
                        loop_budget[2] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
                    elif loop_budget[2] is None and loop_budget[9] > 16:
                        loop_budget[6] = ("fn-inline-size", loop_budget[3])
                        loop_budget[2] = ("fn-inline-size", loop_budget[3])
                    if loop_budget[2] is not None:
                        if _done_iters > 0:
                            local_vars.clear()
                            local_vars.update(pre_iter_vars)
                        _size_capped = True
                        break
                    _jstop = False
                    if _has_jumps:
                        _jok, _jstop = _apply_inline_iter_jumps(
                            local_vars, _iter_jctx, _all_brk_exits, _hdr_decls, decl_meta,
                            loop_budget, ssa_bindings, nonfold_ids, no_inv_ids,
                        )
                        if not _jok:
                            if _done_iters > 0:
                                local_vars.clear()
                                local_vars.update(pre_iter_vars)
                            _size_capped = True
                            break
                    _done_iters = idx_n
                    if _jstop:
                        _brk_stopped = True
                        _run_capped = False
                        break
                if _has_jumps and _all_brk_exits and not _size_capped:
                    if not _mux_jump_snaps(
                        local_vars, _all_brk_exits, _hdr_decls, None,
                        decl_meta=decl_meta, dag_budget=loop_budget,
                        ssa_bindings=ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                    ):
                        _size_capped = True
            if _size_capped:
                _dag_budget_trip(
                    loop_budget, loop_var or "?", _loop_body_lhs_names(body_stmt),
                    local_vars=local_vars, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                    loop_info=("fn-inline-size", loop_var, init_val,
                               stmt.get("stopExpr", {}).get("right"),
                               bound, cmp_op, step, _done_iters),
                )
                if _done_iters == 0:
                    local_vars.clear()
                    local_vars.update(loop_entry_vars)
                    _sw_msg = "function-inline for-loop tripped budget on first iter -- using single walk"
                else:
                    _sw_msg = "function-inline for-loop tripped budget -- trailing conservative single walk"
                _inline_single_walk_loop(
                    body_stmt, local_vars, func_map, depth + 1, scope,
                    fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
                    ("fn-inline-loop", loop_var or "for"),
                    _sw_msg,
                    loop_vars=_sw_lvars,
                    nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
                    dag_budget=loop_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
                    loop_cond_expr=stmt.get("stopExpr"),
                    loop_extra_exprs=_extract_for_header_exprs(stmt),
                )
            elif _run_capped:
                _inline_single_walk_loop(
                    body_stmt, local_vars, func_map, depth + 1, scope,
                    fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
                    ("unroll-cap", "fn-inline-for", loop_var),
                    "function-inline for-loop hit the %d cap -- trailing conservative single walk"
                    % fo4_state._UNROLL_CAP,
                    loop_vars=_sw_lvars,
                    nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
                    dag_budget=loop_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
                    loop_cond_expr=stmt.get("stopExpr"),
                    loop_extra_exprs=_extract_for_header_exprs(stmt),
                )
        finally:
            if dag_budget[8]:
                dag_budget[7] += loop_budget[7]
                dag_budget[9] += loop_budget[9] + (1 if loop_budget[2] is not None else 0)
            for _dn, (_had, _prev_v) in _saved_hdr.items():
                if _had:
                    local_vars[_dn] = _prev_v
                else:
                    local_vars.pop(_dn, None)
    elif k == "LoopStatement":
        row_tok = stmt.get("repeatOrWhile")
        row_txt = (row_tok.get("text", "") if isinstance(row_tok, dict) else "").lower()
        body_stmt = stmt.get("statement", {})
        if row_txt == "repeat":
            if _is_cons_budget(dag_budget):
                _inline_single_walk_loop(
                    body_stmt, local_vars, func_map, depth + 1, scope,
                    fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
                    ("fn-inline-loop", "repeat-cons"),
                    "function-inline repeat-loop in conservative mode -- using single walk",
                    nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
                    dag_budget=dag_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
                    loop_cond_expr=stmt.get("expr"),
                )
                return
            cnt_expr = stmt.get("expr")
            cnt_val = _eval_select_index(cnt_expr, scope[0], scope[1]) if isinstance(cnt_expr, dict) else None
            ucm = scope[2]
            _has_none_ucm = isinstance(ucm, tuple) and any(cm is None for cm in ucm)
            _run_counts = None
            if cnt_val is not None and cnt_val >= 0:
                _run_counts = (cnt_val,)
            elif isinstance(ucm, tuple) and ucm and not _has_none_ucm and isinstance(cnt_expr, dict):
                _cands = []
                _all_ok = True
                for _cm in ucm:
                    _cv = _eval_select_index(cnt_expr, _cm, None)
                    if _cv is None or _cv < 0:
                        _all_ok = False
                        break
                    _cands.append(_cv)
                if _all_ok and _cands:
                    _run_counts = tuple(sorted(set(_cands)))
            if _run_counts is None:
                _inline_single_walk_loop(
                    body_stmt, local_vars, func_map, depth + 1, scope,
                    fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
                    ("fn-inline-loop", "repeat-unres"),
                    "function-inline repeat-loop count unresolved -- using conservative single walk",
                    nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
                    dag_budget=dag_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
                    loop_cond_expr=stmt.get("expr"),
                )
                return
            max_iter = fo4_state._UNROLL_CAP
            _max_c = _run_counts[-1]
            _limit = min(_max_c, max_iter)
            _run_capped = _max_c > max_iter
            _size_capped = False
            _done_iters = 0
            _has_jumps = bool(_stmt_jump_kinds(body_stmt))
            _all_brk_exits = []
            _brk_stopped = False
            loop_entry_vars = dict(local_vars)
            loop_budget = _fork_loop_budget(dag_budget)
            try:
                if len(_run_counts) > 1:
                    snap_set = {c for c in _run_counts if c <= _limit}
                    snapshots = []
                    if 0 in snap_set:
                        snapshots.append(dict(local_vars))
                    for idx_n in range(1, _limit + 1):
                        pre_iter_vars = dict(local_vars)
                        iter_scope = [dict(scope[0]), dict(scope[1]), scope[2]]
                        _iter_jctx = {"cont": [], "brk": [], "stopped": None} if _has_jumps else None
                        _process_stmt_inline(body_stmt, local_vars, func_map, depth + 1,
                                             fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                             fn_unroll_const_map=fn_unroll_const_map, scope=iter_scope,
                                             size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                             nonconst_memo=nonconst_memo, dag_budget=loop_budget,
                                             ssa_bindings=ssa_bindings,
                                             decl_meta=(dict(decl_meta) if decl_meta is not None else None),
                                             jump_ctx=_iter_jctx)
                        if loop_budget[2] is None and loop_budget[7] > _FN_INLINE_CALL_CAP:
                            loop_budget[6] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
                            loop_budget[2] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
                        elif loop_budget[2] is None and loop_budget[9] > 16:
                            loop_budget[6] = ("fn-inline-size", loop_budget[3])
                            loop_budget[2] = ("fn-inline-size", loop_budget[3])
                        if loop_budget[2] is not None:
                            if _done_iters > 0:
                                local_vars.clear()
                                local_vars.update(pre_iter_vars)
                            _size_capped = True
                            break
                        _jstop = False
                        if _has_jumps:
                            _jok, _jstop = _apply_inline_iter_jumps(
                                local_vars, _iter_jctx, _all_brk_exits, (), decl_meta,
                                loop_budget, ssa_bindings, nonfold_ids, no_inv_ids,
                            )
                            if not _jok:
                                if _done_iters > 0:
                                    local_vars.clear()
                                    local_vars.update(pre_iter_vars)
                                _size_capped = True
                                break
                        if idx_n in snap_set or (_jstop and any(sl >= idx_n for sl in snap_set)):
                            _snap_c = dict(local_vars)
                            if _has_jumps and _all_brk_exits:
                                if not _mux_jump_snaps(
                                    _snap_c, _all_brk_exits, (), None,
                                    decl_meta=decl_meta, dag_budget=loop_budget,
                                    ssa_bindings=ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                ):
                                    if _done_iters > 0:
                                        local_vars.clear()
                                        local_vars.update(pre_iter_vars)
                                    _size_capped = True
                                    break
                            snapshots.append(_snap_c)
                        _done_iters = idx_n
                        if _jstop:
                            _brk_stopped = True
                            _run_capped = False
                            break
                    if not (_size_capped and _done_iters == 0):
                        if _size_capped or not snapshots:
                            snapshots.append(dict(local_vars))
                        _merge_fn_snapshots(local_vars, snapshots, size_memo=size_memo, decl_meta=decl_meta)
                else:
                    for idx_n in range(1, _limit + 1):
                        pre_iter_vars = dict(local_vars)
                        iter_scope = [dict(scope[0]), dict(scope[1]), scope[2]]
                        _iter_jctx = {"cont": [], "brk": [], "stopped": None} if _has_jumps else None
                        _process_stmt_inline(body_stmt, local_vars, func_map, depth + 1,
                                             fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                             fn_unroll_const_map=fn_unroll_const_map, scope=iter_scope,
                                             size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                             nonconst_memo=nonconst_memo, dag_budget=loop_budget,
                                             ssa_bindings=ssa_bindings,
                                             decl_meta=(dict(decl_meta) if decl_meta is not None else None),
                                             jump_ctx=_iter_jctx)
                        if loop_budget[2] is None and loop_budget[7] > _FN_INLINE_CALL_CAP:
                            loop_budget[6] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
                            loop_budget[2] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
                        elif loop_budget[2] is None and loop_budget[9] > 16:
                            loop_budget[6] = ("fn-inline-size", loop_budget[3])
                            loop_budget[2] = ("fn-inline-size", loop_budget[3])
                        if loop_budget[2] is not None:
                            if _done_iters > 0:
                                local_vars.clear()
                                local_vars.update(pre_iter_vars)
                            _size_capped = True
                            break
                        _jstop = False
                        if _has_jumps:
                            _jok, _jstop = _apply_inline_iter_jumps(
                                local_vars, _iter_jctx, _all_brk_exits, (), decl_meta,
                                loop_budget, ssa_bindings, nonfold_ids, no_inv_ids,
                            )
                            if not _jok:
                                if _done_iters > 0:
                                    local_vars.clear()
                                    local_vars.update(pre_iter_vars)
                                _size_capped = True
                                break
                        _done_iters = idx_n
                        if _jstop:
                            _brk_stopped = True
                            _run_capped = False
                            break
                    if _has_jumps and _all_brk_exits and not _size_capped:
                        if not _mux_jump_snaps(
                            local_vars, _all_brk_exits, (), None,
                            decl_meta=decl_meta, dag_budget=loop_budget,
                            ssa_bindings=ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                        ):
                            _size_capped = True
                if _size_capped:
                    _dag_budget_trip(
                        loop_budget, "repeat", _loop_body_lhs_names(body_stmt),
                        local_vars=local_vars, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                        loop_info=("fn-inline-size", "repeat", 0, cnt_expr,
                                   _max_c, "<", 1, _done_iters),
                    )
                    if _done_iters == 0:
                        local_vars.clear()
                        local_vars.update(loop_entry_vars)
                        _sw_msg = "function-inline repeat-loop tripped budget on first iter -- using single walk"
                    else:
                        _sw_msg = "function-inline repeat-loop tripped budget -- trailing conservative single walk"
                    _inline_single_walk_loop(
                        body_stmt, local_vars, func_map, depth + 1, scope,
                        fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
                        ("fn-inline-loop", "repeat-cons"),
                        _sw_msg,
                        nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
                        dag_budget=loop_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
                        loop_cond_expr=stmt.get("expr"),
                    )
                elif _run_capped:
                    _inline_single_walk_loop(
                        body_stmt, local_vars, func_map, depth + 1, scope,
                        fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
                        ("unroll-cap", "fn-inline-repeat", "repeat"),
                        "function-inline repeat-loop hit the %d cap -- trailing conservative single walk"
                        % fo4_state._UNROLL_CAP,
                        nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
                        dag_budget=loop_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
                        loop_cond_expr=stmt.get("expr"),
                    )
            finally:
                if dag_budget[8]:
                    dag_budget[7] += loop_budget[7]
                    dag_budget[9] += loop_budget[9] + (1 if loop_budget[2] is not None else 0)
        else:
            _inline_single_walk_loop(
                body_stmt, local_vars, func_map, depth + 1, scope,
                fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
                ("fn-inline-loop", "while"),
                "function-inline while-loop -- using conservative single walk",
                nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
                dag_budget=dag_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
                loop_cond_expr=stmt.get("expr"),
            )
    elif k == "DoWhileStatement":
        _inline_single_walk_loop(
            stmt.get("statement", {}), local_vars, func_map, depth + 1, scope,
            fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
            ("fn-inline-loop", "do-while"),
            "function-inline do-while loop -- using conservative single walk",
            nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
            dag_budget=dag_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
            loop_cond_expr=stmt.get("expr"),
        )
    elif k == "ForeachLoopStatement":
        _fe_vars = [
            get_text_safe(lv.get("identifier"))
            for lv in ((stmt.get("loopList") or {}).get("loopVariables") or ())
            if isinstance(lv, dict) and lv.get("kind") == "IdentifierName"
        ]
        _inline_single_walk_loop(
            stmt.get("statement", {}), local_vars, func_map, depth + 1, scope,
            fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
            ("fn-inline-loop", "foreach"),
            "function-inline foreach-loop -- using conservative single walk",
            loop_vars=_fe_vars,
            nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
            dag_budget=dag_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
        )
    elif k == "ForeverStatement":
        _inline_single_walk_loop(
            stmt.get("statement", {}), local_vars, func_map, depth + 1, scope,
            fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
            ("fn-inline-loop", "forever"),
            "function-inline forever-loop -- using conservative single walk",
            nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
            dag_budget=dag_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
        )
    elif k == "ConditionalStatement":
        # `if (p) lhs = e1; [else lhs = e2;]` inside a function body. Without
        # this branch the inliner used to silently drop the conditional --
        # the local kept its initial value and the whole function call
        # collapsed to a Const/Param. Real-world hit: hazard-detect funcs
        # of the form `h = 0; if (cond[i]) h = 1; return h;` resolved
        # to literal 0 and the entire combinational chain disappeared.
        # Build a ConditionalExpression for every local that either branch
        # touched so calculate_tree_delay walks both arms as a Mux2:1.
        pred_expr = _extract_predicate_expr(stmt.get("predicate"))
        if pred_expr is None: return
        # Substitute formals -> actuals in the predicate NOW. The final
        # _substitute_idents pass in inline_function_call only walks the
        # return expression tree once and does NOT recurse through the
        # bodies of values pulled out of local_vars (it deep-copies and
        # returns), so any formal-name reference left raw here would leak
        # out unresolved -- the walker would silently fold the comparator
        # tree to a Startpoint chain.
        pred_expr, _ = _eval_cond_expr_inline(
            pred_expr, local_vars, func_map, scope,
            fn_const_map, fn_param_types, fn_unroll_const_map,
            size_memo, nonfold_ids, no_inv_ids, nonconst_memo,
            dag_budget, var_label="if-pred", ssa_bindings=ssa_bindings,
        )
        if dag_budget[8] and dag_budget[2] is not None:
            return
        then_branch = stmt.get("statement")
        else_branch = stmt.get("elseClause")
        if jump_ctx is not None:
            _pcv = _eval_const_int(pred_expr, scope[0])
            if _pcv is not None:
                _taken = then_branch if _pcv != 0 else else_branch
                if isinstance(_taken, dict):
                    _tscope = [dict(scope[0]), dict(scope[1]), scope[2]]
                    _process_stmt_inline(_taken, local_vars, func_map, depth + 1,
                                         fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                         fn_unroll_const_map=fn_unroll_const_map, scope=_tscope,
                                         size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                         nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                                         ssa_bindings=ssa_bindings,
                                         decl_meta=(dict(decl_meta) if decl_meta is not None else None),
                                         jump_ctx=jump_ctx)
                return
        prior = dict(local_vars)
        then_vars = dict(local_vars)
        then_jctx = {"cont": [], "brk": [], "stopped": None} if jump_ctx is not None else None
        if isinstance(then_branch, dict):
            then_scope = [dict(scope[0]), dict(scope[1]), scope[2]]
            _process_stmt_inline(then_branch, then_vars, func_map, depth + 1,
                                 fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                 fn_unroll_const_map=fn_unroll_const_map, scope=then_scope,
                                 size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                 nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                                 ssa_bindings=ssa_bindings,
                                 decl_meta=(dict(decl_meta) if decl_meta is not None else None),
                                 jump_ctx=then_jctx)
            if dag_budget[8] and dag_budget[2] is not None:
                return
        else_vars = dict(local_vars)
        else_jctx = {"cont": [], "brk": [], "stopped": None} if jump_ctx is not None else None
        if isinstance(else_branch, dict):
            else_scope = [dict(scope[0]), dict(scope[1]), scope[2]]
            _process_stmt_inline(else_branch, else_vars, func_map, depth + 1,
                                 fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                 fn_unroll_const_map=fn_unroll_const_map, scope=else_scope,
                                 size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                 nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                                 ssa_bindings=ssa_bindings,
                                 decl_meta=(dict(decl_meta) if decl_meta is not None else None),
                                 jump_ctx=else_jctx)
            if dag_budget[8] and dag_budget[2] is not None:
                return
        _if_set_stop = None
        if jump_ctx is not None:
            _neg_pred = {"kind": "UnaryLogicalNotExpression", "operand": pred_expr}
            for _jk_key in ("cont", "brk"):
                for _g, _sn in then_jctx[_jk_key]:
                    _cg = _combine_jump_guard(pred_expr, _g, dag_budget, ssa_bindings, nonfold_ids, no_inv_ids)
                    jump_ctx[_jk_key].append((_cg, _sn))
                for _g, _sn in else_jctx[_jk_key]:
                    _cg = _combine_jump_guard(_neg_pred, _g, dag_budget, ssa_bindings, nonfold_ids, no_inv_ids)
                    jump_ctx[_jk_key].append((_cg, _sn))
            _t_stop = then_jctx["stopped"]
            _e_stop = else_jctx["stopped"]
            if _t_stop is not None and _e_stop is None:
                if not then_jctx.get("stop_emitted"):
                    jump_ctx[_t_stop].append((pred_expr, dict(then_vars)))
                local_vars.clear()
                local_vars.update(else_vars)
                return
            if _t_stop is None and _e_stop is not None:
                if not else_jctx.get("stop_emitted"):
                    jump_ctx[_e_stop].append((_neg_pred, dict(else_vars)))
                local_vars.clear()
                local_vars.update(then_vars)
                return
            if _t_stop is not None and _e_stop is not None:
                if _t_stop == _e_stop:
                    if then_jctx.get("stop_emitted") or else_jctx.get("stop_emitted"):
                        if not then_jctx.get("stop_emitted"):
                            jump_ctx[_t_stop].append((pred_expr, dict(then_vars)))
                        if not else_jctx.get("stop_emitted"):
                            jump_ctx[_e_stop].append((_neg_pred, dict(else_vars)))
                        jump_ctx["stopped"] = _t_stop
                        jump_ctx["stop_emitted"] = True
                        return
                    _if_set_stop = _t_stop
                elif _t_stop == "brk":
                    if not then_jctx.get("stop_emitted"):
                        jump_ctx["brk"].append((pred_expr, dict(then_vars)))
                    if not else_jctx.get("stop_emitted"):
                        jump_ctx["cont"].append((_neg_pred, dict(else_vars)))
                    jump_ctx["stopped"] = "cont"
                    jump_ctx["stop_emitted"] = True
                    return
                else:
                    if not else_jctx.get("stop_emitted"):
                        jump_ctx["brk"].append((_neg_pred, dict(else_vars)))
                    if not then_jctx.get("stop_emitted"):
                        jump_ctx["cont"].append((pred_expr, dict(then_vars)))
                    jump_ctx["stopped"] = "cont"
                    jump_ctx["stop_emitted"] = True
                    return
        # Find names whose value changed in either branch relative to
        # `prior`, then mux them. `is` identity-compare is enough because
        # _process_stmt_inline always rebinds via fresh dict entries.
        touched: set[str] = set()
        for nm, v in then_vars.items():
            if prior.get(nm) is not v: touched.add(nm)
        for nm, v in else_vars.items():
            if prior.get(nm) is not v: touched.add(nm)
        for nm in prior:
            if nm not in then_vars or nm not in else_vars:
                touched.add(nm)
        zero = {"kind": "IntegerLiteralExpression",
                "literal": {"kind": "IntegerLiteral", "text": "0"}}
        touched_sorted = sorted(touched)
        for nm in touched_sorted:
            t_val = _branch_var_val(then_vars, nm, prior, zero)
            e_val = _branch_var_val(else_vars, nm, prior, zero)
            cond_node = {
                "kind": "ConditionalExpression",
                "predicate": pred_expr,
                "left": t_val,
                "right": e_val,
            }
            if (no_inv_ids is not None and id(pred_expr) in no_inv_ids
                    and id(t_val) in no_inv_ids and id(e_val) in no_inv_ids):
                no_inv_ids[id(cond_node)] = cond_node
            if decl_meta is not None and nm in decl_meta:
                cond_node = _stamp_decl_meta_on_node(
                    cond_node, decl_meta[nm],
                    nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, dag_budget=dag_budget,
                )
            if dag_budget[2] is None and _dag_budget_account(cond_node, dag_budget):
                _dag_budget_trip(dag_budget, nm, touched_sorted, local_vars, nonfold_ids, no_inv_ids)
            local_vars[nm] = _maybe_checkpoint_ssa(
                cond_node, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
            )
        if _if_set_stop is not None:
            jump_ctx["stopped"] = _if_set_stop
    elif k == "CaseStatement":
        # case (sel) v1: lhs = e1; v2: lhs = e2; default: lhs = ed;
        # Same shape as if/else chains. Build a nested ConditionalExpression
        # using sel==v_i as each predicate -- the walker treats nested
        # ternaries as a priority Mux which matches synthesis behaviour.
        sel_expr = stmt.get("expr") or stmt.get("expression")
        if not isinstance(sel_expr, dict): return
        sel_expr, _ = _eval_cond_expr_inline(
            sel_expr, local_vars, func_map, scope,
            fn_const_map, fn_param_types, fn_unroll_const_map,
            size_memo, nonfold_ids, no_inv_ids, nonconst_memo,
            dag_budget, var_label="case-sel", ssa_bindings=ssa_bindings,
        )
        if dag_budget[8] and dag_budget[2] is not None:
            return
        prior = dict(local_vars)
        # Process the default arm first as the fallback; then iterate the
        # explicit arms in REVERSE so each iteration wraps the previous in
        # `sel==v_i ? arm_i : prev`. The result is `arm_0 ? : arm_1 ? : ... : default`.
        default_vars = dict(local_vars)
        default_jctx = {"cont": [], "brk": [], "stopped": None} if jump_ctx is not None else None
        has_default = False
        arms: list[tuple[dict, dict]] = []  # [(sel_value_expr, post_vars), ...]
        arm_jctxs = []
        for it in stmt.get("items", []) or []:
            if dag_budget[8] and dag_budget[2] is not None:
                return
            if not isinstance(it, dict): continue
            ik = it.get("kind", "")
            body = it.get("clause") or it.get("statement") or it.get("body")
            if ik == "DefaultCaseItem":
                has_default = True
                if isinstance(body, dict):
                    def_scope = [dict(scope[0]), dict(scope[1]), scope[2]]
                    _process_stmt_inline(body, default_vars, func_map, depth + 1,
                                         fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                         fn_unroll_const_map=fn_unroll_const_map, scope=def_scope,
                                         size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                         nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                                         ssa_bindings=ssa_bindings,
                                         decl_meta=(dict(decl_meta) if decl_meta is not None else None),
                                         jump_ctx=default_jctx)
            else:
                # StandardCaseItem-style: extract the first selector value
                # for the equality test. Multi-value items get folded under
                # the first selector (good enough for delay estimation; the
                # walker treats it as a Mux either way).
                sel_vals = it.get("expressions") or it.get("expressionList") or []
                if isinstance(sel_vals, dict): sel_vals = [sel_vals]
                first_sel = None
                for v in sel_vals:
                    if isinstance(v, dict):
                        first_sel = v
                        break
                if first_sel is None or not isinstance(body, dict): continue
                first_sel, _ = _eval_cond_expr_inline(
                    first_sel, local_vars, func_map, scope,
                    fn_const_map, fn_param_types, fn_unroll_const_map,
                    size_memo, nonfold_ids, no_inv_ids, nonconst_memo,
                    dag_budget, var_label="case-item", ssa_bindings=ssa_bindings,
                )
                if dag_budget[8] and dag_budget[2] is not None:
                    return
                arm_vars = dict(local_vars)
                arm_jctx = {"cont": [], "brk": [], "stopped": None} if jump_ctx is not None else None
                arm_scope = [dict(scope[0]), dict(scope[1]), scope[2]]
                _process_stmt_inline(body, arm_vars, func_map, depth + 1,
                                     fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                     fn_unroll_const_map=fn_unroll_const_map, scope=arm_scope,
                                     size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                     nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                                     ssa_bindings=ssa_bindings,
                                     decl_meta=(dict(decl_meta) if decl_meta is not None else None),
                                     jump_ctx=arm_jctx)
                arms.append((first_sel, arm_vars))
                if jump_ctx is not None:
                    arm_jctxs.append(arm_jctx)
        if dag_budget[8] and dag_budget[2] is not None:
            return
        _case_set_stop = None
        _merge_arms = arms
        _merge_default = default_vars
        if jump_ctx is not None:
            _eq_nodes = [
                {
                    "kind": "EqualityExpression",
                    "left": sel_expr,
                    "right": sv,
                    "operatorToken": {"kind": "DoubleEquals", "text": "=="},
                }
                for sv, _ in arms
            ]
            for _eq_n, _aj in zip(_eq_nodes, arm_jctxs):
                for _jk_key in ("cont", "brk"):
                    for _g, _sn in _aj[_jk_key]:
                        _cg = _combine_jump_guard(_eq_n, _g, dag_budget, ssa_bindings, nonfold_ids, no_inv_ids)
                        jump_ctx[_jk_key].append((_cg, _sn))
            if _eq_nodes:
                _any_eq = _eq_nodes[0]
                for _eq_n in _eq_nodes[1:]:
                    _any_eq = {
                        "kind": "BinaryExpression",
                        "left": _any_eq,
                        "operatorToken": {"kind": "Punct", "text": "||"},
                        "right": _eq_n,
                    }
                _def_guard = _maybe_checkpoint_ssa(
                    {"kind": "UnaryLogicalNotExpression", "operand": _any_eq},
                    dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                )
            else:
                _def_guard = _int_literal_node(1)
            for _jk_key in ("cont", "brk"):
                for _g, _sn in default_jctx[_jk_key]:
                    _cg = _combine_jump_guard(_def_guard, _g, dag_budget, ssa_bindings, nonfold_ids, no_inv_ids)
                    jump_ctx[_jk_key].append((_cg, _sn))
            _any_stopped = any(_aj["stopped"] is not None for _aj in arm_jctxs) or (
                default_jctx["stopped"] is not None
            )
            if _any_stopped:
                _surv_arms = []
                for (_sv, _av), _eq_n, _aj in zip(arms, _eq_nodes, arm_jctxs):
                    if _aj["stopped"] is not None:
                        if not _aj.get("stop_emitted"):
                            jump_ctx[_aj["stopped"]].append((_eq_n, dict(_av)))
                    else:
                        _surv_arms.append((_sv, _av))
                _def_stopped = default_jctx["stopped"] is not None
                if _def_stopped and not default_jctx.get("stop_emitted"):
                    jump_ctx[default_jctx["stopped"]].append((_def_guard, dict(default_vars)))
                if not _surv_arms and _def_stopped:
                    _stops = {_aj["stopped"] for _aj in arm_jctxs} | {default_jctx["stopped"]}
                    jump_ctx["stopped"] = next(iter(_stops)) if len(_stops) == 1 else "cont"
                    jump_ctx["stop_emitted"] = True
                    return
                _merge_arms = _surv_arms
                if _def_stopped and _surv_arms:
                    _merge_default = _surv_arms[-1][1]
                    _merge_arms = _surv_arms[:-1]
        touched = set()
        for _, av in _merge_arms:
            for nm, v in av.items():
                if prior.get(nm) is not v: touched.add(nm)
        for nm, v in _merge_default.items():
            if prior.get(nm) is not v: touched.add(nm)
        for nm in prior:
            if nm not in _merge_default or any(nm not in av for _, av in _merge_arms):
                touched.add(nm)
        zero = {"kind": "IntegerLiteralExpression",
                "literal": {"kind": "IntegerLiteral", "text": "0"}}
        touched_sorted = sorted(touched)
        for nm in touched_sorted:
            def_val = _branch_var_val(_merge_default, nm, prior, zero)
            cur = def_val
            for sel_val, av in reversed(_merge_arms):
                arm_v = _branch_var_val(av, nm, prior, zero)
                eq_pred = {
                    "kind": "EqualityExpression",
                    "left": sel_expr,
                    "right": sel_val,
                    "operatorToken": {"kind": "DoubleEquals", "text": "=="},
                }
                cur = {
                    "kind": "ConditionalExpression",
                    "predicate": eq_pred,
                    "left": arm_v,
                    "right": cur,
                }
            if decl_meta is not None and nm in decl_meta:
                cur = _stamp_decl_meta_on_node(
                    cur, decl_meta[nm],
                    nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, dag_budget=dag_budget,
                )
            if dag_budget[2] is None and _dag_budget_account(cur, dag_budget):
                _dag_budget_trip(dag_budget, nm, touched_sorted, local_vars, nonfold_ids, no_inv_ids)
            local_vars[nm] = _maybe_checkpoint_ssa(
                cur, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
            )
        if _case_set_stop is not None:
            jump_ctx["stopped"] = _case_set_stop
    # ReturnStatement is handled at the caller level (inline_function_call
    # breaks on the first ReturnStatement and uses its returnValue).

fo4_state._INLINE_DIAG = {"name_misses": 0, "lookup_misses": 0, "samples": [], "fn_probe_hits": 0, "return_miss": 0, "funcmap_miss": 0}



def _extract_call_fname(invocation):
    """Return the function name from an InvocationExpression's `left`.

    Handles:
      * `foo(...)`                -> IdentifierName(foo)
      * `pkg::foo(...)`           -> ScopedName(left=pkg, right=foo)
      * `outer::pkg::foo(...)`    -> nested ScopedName; rightmost wins
      * `cls#(...)::foo(...)`     -> ClassScopedName (same shape as ScopedName)

    The per-module func_map is keyed by bare function name only (`foo`),
    so we always return the rightmost identifier text. Returns "" when
    no name can be extracted -- the caller logs a bounded diagnostic.
    """
    if not isinstance(invocation, dict): return ""
    left = invocation.get("left", {})
    if not isinstance(left, dict): return ""

    def _leaf(n, depth=0):
        if not isinstance(n, dict) or depth > 6: return ""
        k = n.get("kind", "")
        if k == "IdentifierName":
            ident = n.get("identifier", {})
            return ident.get("text", "") if isinstance(ident, dict) else ""
        if k in ("ScopedName", "ClassScopedName"):
            # Rightmost segment is the actual function name; recurse so
            # nested scopes (a::b::c) still resolve to `c`.
            return _leaf(n.get("right", {}), depth + 1)
        if k == "MemberAccessExpression":
            # obj.method() -- method name is in `name`/`member`.
            for key in ("name", "member"):
                v = n.get(key)
                if isinstance(v, dict):
                    nm = _leaf(v, depth + 1)
                    if nm: return nm
                if isinstance(v, str): return v
            return ""
        return ""

    return _leaf(left)



def _body_has_return_stmt(items):
    """Read-only: True if a ReturnStatement appears anywhere in the function
    body (descending into block wrappers). Diagnostic helper only."""
    found = [False]
    def walk(n):
        if found[0]: return
        if isinstance(n, dict):
            k = n.get("kind", "")
            if k == "ReturnStatement": found[0] = True; return
            if k == "FunctionDeclaration": return  # skip a nested function's return
            for v in n.values(): walk(v)
        elif isinstance(n, list):
            for it in n: walk(it)
    walk(items)
    return found[0]



def _body_assigns_func_name(items, fname):
    """Read-only: True if the body assigns to the function name (the
    SystemVerilog `funcname = expr;` return idiom), descending into block
    wrappers. Diagnostic helper only."""
    found = [False]
    def walk(n):
        if found[0]: return
        if isinstance(n, dict):
            k = n.get("kind", "")
            if k == "FunctionDeclaration": return
            expr = n.get("expr") if k == "ExpressionStatement" else (n if k == "AssignmentExpression" else None)
            if isinstance(expr, dict) and expr.get("kind") == "AssignmentExpression":
                if extract_single_name(expr.get("left", {})) == fname:
                    found[0] = True; return
            for v in n.values(): walk(v)
        elif isinstance(n, list):
            for it in n: walk(it)
    walk(items)
    return found[0]



def _unwrap_prop_seq(node):
    """W18 Family D (the M1 function-inlined bare name), inline-end fix.

    slang parses call actuals through the property grammar, so every
    OrderedArgument / NamedArgument `expr` arrives wrapped as
    SimplePropertyExpr -> SimpleSequenceExpr -> <expr> (measured: every
    actual in the corpus carries exactly this two-layer chain).
    inline_function_call used to store the wrapper itself in local_vars;
    every downstream namer then saw an unknown kind, and utils
    get_node_name's ScopedName tail (`return l_name or r_name`) degraded
    the substituted `<formal>.<member>` to the BARE member name instead
    of failing loud. That bare name is the inline-end source of the M1
    family: unique/sized-literal rescues masked it in most fixtures, the
    conflicting-name class stayed at width 1 (fn_implicit_conflict).

    Unwrap the two layers at extraction so local_vars holds the real
    expression node. Only the plain single-expr forms unwrap: a
    SimpleSequenceExpr carrying a repetition is a real sequence, not an
    expression -- left alone (it cannot be a function actual anyway).
    """
    for _ in range(2):
        if not isinstance(node, dict):
            return node
        k = node.get("kind")
        if k == "SimplePropertyExpr":
            inner = node.get("expr")
            if isinstance(inner, dict):
                node = inner
                continue
        elif k == "SimpleSequenceExpr" and not node.get("repetition"):
            inner = node.get("expr")
            if isinstance(inner, dict):
                node = inner
                continue
        break
    return node


_LOOP_STMT_KINDS = frozenset((
    "ForLoopStatement", "LoopStatement", "ForeachLoopStatement",
    "RepeatLoopStatement", "DoWhileLoopStatement",
))


def _func_has_loop(items):
    """Iterative read-only check for loop statements in a function body."""
    if not items:
        return False
    stack = list(items)
    seen = set()
    while stack:
        cur = stack.pop()
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        if isinstance(cur, dict):
            k = cur.get("kind", "")
            if k == "FunctionDeclaration":
                continue
            if k in _LOOP_STMT_KINDS:
                return True
            for v in cur.values():
                if isinstance(v, (dict, list)):
                    stack.append(v)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
    return False


_SCALAR_FORMAL_KINDS = frozenset((
    "LogicType", "BitType", "RegType", "ImplicitType",
    "IntType", "IntegerType", "ShortIntType", "LongIntType", "ByteType",
))
_DISALLOWED_TPL_ACTUAL_KINDS = frozenset((
    "InlinedStructReturn", "ArtificialCoverMax",
    "IntegerLiteralExpression", "IntegerVectorExpression",
    "UnbasedUnsizedLiteralExpression", "RealLiteralExpression",
))


def inline_function_call(invocation, func_map, depth=0, caller_cm=None, caller_pt=None,
                         fn_const_map=None, fn_param_types=None,
                         caller_ucm=None, fn_unroll_const_map=None,
                         size_memo=None, nonfold_ids=None, no_inv_ids=None,
                         nonconst_memo=None, dag_budget=None):
    if depth > 8: return None
    if not isinstance(invocation, dict): return None
    fname = _extract_call_fname(invocation)
    if not fname:
        # SV system functions ($clog2, $bits, $signed, $cast, ...) appear
        # as SystemName / SystemSubroutineName. They aren't in the user
        # function map by design, so suppress them from the diag counter
        # -- otherwise they swamp it on any sizeable RTL.
        left = invocation.get("left", {}) if isinstance(invocation, dict) else {}
        left_kind = left.get("kind") if isinstance(left, dict) else None
        if left_kind in ("SystemName", "SystemSubroutineName"):
            return None
        # Bounded diagnostic: capture the first 5 misses so the operator
        # can grep [INLINE-DIAG] in logs to see what shapes are slipping
        # through. Cap is hard-coded -- 500+ calls on a real design would
        # otherwise blow the log size.
        if fo4_state._INLINE_DIAG["name_misses"] < 5:
            left = invocation.get("left", {}) if isinstance(invocation, dict) else {}
            left_kind = left.get("kind") if isinstance(left, dict) else None
            fo4_state._INLINE_DIAG["samples"].append({
                "stage": "name_extract",
                "call_kind": invocation.get("kind"),
                "left_kind": left_kind,
                "left_keys": list(left.keys())[:6] if isinstance(left, dict) else [],
            })
        fo4_state._INLINE_DIAG["name_misses"] += 1
        return None
    if fname not in func_map:
        if fo4_state._INLINE_DIAG["lookup_misses"] < 5:
            fo4_state._INLINE_DIAG["samples"].append({
                "stage": "func_map_lookup",
                "fname": fname,
                "known_funcs_sample": list(func_map.keys())[:6],
            })
        # Bounded INFO diagnostic (max 10): a call name was extracted but the
        # function isn't in func_map -- e.g. defined in a package/scope that
        # wasn't collected. Surfaces fname + a sample of known function names.
        if fo4_state._INLINE_DIAG["funcmap_miss"] < 10:
            fo4_state._INLINE_DIAG["funcmap_miss"] += 1
            logging.getLogger(__name__).info(
                "[FUNC-MAP-MISS] fname=%s known_funcs=%s",
                fname, list(func_map.keys())[:5])
        fo4_state._INLINE_DIAG["lookup_misses"] += 1
        return None
    func = func_map[fname]
    formals = func["formals"]
    return_expr = func["return_expr"]
    if return_expr is None:
        # Bounded diagnostic (max 20): a function reached inlining but no return
        # expression was extracted. Distinguish "has a ReturnStatement we
        # failed to read" from "uses the `funcname = expr` return idiom (no
        # ReturnStatement at all)". Logic-free -- the bail below is unchanged.
        if fo4_state._INLINE_DIAG["return_miss"] < 20:
            fo4_state._INLINE_DIAG["return_miss"] += 1
            _items = func.get("items", []) or []
            logging.getLogger(__name__).debug(
                "[RETURN-MISS] fname=%s body_stmts=%d has_ReturnStatement=%s "
                "has_func_name_assign=%s",
                fname, len(_items), _body_has_return_stmt(_items),
                _body_assigns_func_name(_items, fname))
        return None

    # Extract actual args. slang's `ArgumentList.parameters` interleaves
    # OrderedArgument / NamedArgument entries with `Comma` separator
    # tokens (`[OrderedArg, Comma, OrderedArg, Comma, OrderedArg]`).
    # Filter to argument-bearing kinds only -- otherwise the second
    # formal binds to a Comma node, the third formal grabs what should
    # have been the second actual, and the last actual is lost, which
    # silently breaks every multi-arg function inline.
    # W19 item 2 (ruled): NAMED arguments bind BY NAME -- slang carries
    # the formal's name on every NamedArgument/NamedPortConnection node
    # and the old flat `zip(formals, actuals)` ignored it, so
    # `f(.b(x), .a(y))` bound a<-x / b<-y (measured mis-bind, review leg
    # 3, 42.9.5a). Positional actuals still bind in declaration order;
    # legal SV puts positionals before named and they never overlap.
    positional = []
    named = {}
    args_node = invocation.get("arguments", {})
    if isinstance(args_node, dict):
        for key in ("parameters", "arguments"):
            found_any = False
            for p in args_node.get(key, []) or []:
                if not isinstance(p, dict): continue
                pk = p.get("kind", "")
                if pk in ("NamedArgument", "NamedPortConnection"):
                    _nm = p.get("name", {})
                    _nm = _nm.get("text", "") if isinstance(_nm, dict) else ""
                    _ex = _unwrap_prop_seq(p.get("expr", p))
                    if _nm:
                        named[_nm] = _ex
                    else:
                        positional.append(_ex)   # nameless: keep old order
                    found_any = True
                elif pk in ("OrderedArgument", "OrderedPortConnection"):
                    positional.append(_unwrap_prop_seq(p.get("expr", p)))
                    found_any = True
                elif pk and pk not in ("Comma", "Token"):
                    # Unknown wrapper -- still try to extract an expression.
                    inner = p.get("expr")
                    if isinstance(inner, dict):
                        positional.append(_unwrap_prop_seq(inner))
                        found_any = True
            if found_any: break

    _base_cm = func["scope_cm"] if "scope_cm" in func else fn_const_map
    _base_pt = func.get("scope_pt") if "scope_cm" in func else fn_param_types
    _base_ucm = None if "scope_cm" in func else fn_unroll_const_map
    _fn_bound = set(formals)
    if fname:
        _fn_bound.add(fname)
    _def_base_cm = _strip_shadow(_base_cm, _fn_bound) or {}
    _def_base_pt = _strip_shadow(_base_pt, _fn_bound)
    _callee_cm = dict(_def_base_cm)
    _callee_pt = dict(_def_base_pt or {})
    _callee_ucm = _strip_shadow_unroll(_base_ucm, _fn_bound)
    _formal_types = func.get("formal_types") or {}
    _fn_written_bases = _collect_proc_written_bases(func["items"], func_map=func_map)

    _size_memo = size_memo if size_memo is not None else {}
    _nonfold_ids = nonfold_ids if nonfold_ids is not None else {}
    _no_inv_ids = no_inv_ids if no_inv_ids is not None else {}
    _nonconst_memo = nonconst_memo if nonconst_memo is not None else {}
    _dag_budget = dag_budget if dag_budget is not None else _make_dag_budget()
    local_vars = {}
    _ssa_bindings = []
    _decl_meta = {}
    for _fm_n in formals:
        if _fm_n in _formal_types:
            _fm_meta = _extract_decl_packed_meta(_formal_types[_fm_n], _base_cm)
            if _fm_meta[0] is not None or _fm_meta[1] is not None:
                _decl_meta[_fm_n] = _fm_meta
    _pos_idx = 0
    _defaults = func.get("defaults", {}) or {}
    for f in formals:
        if f in named or _pos_idx < len(positional):
            if f in named:
                _raw_act = named[f]
            else:
                _raw_act = positional[_pos_idx]
                _pos_idx += 1
            _act = inline_calls_in_tree(
                _raw_act, func_map,
                caller_cm=caller_cm, caller_pt=caller_pt,
                fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                caller_ucm=caller_ucm, fn_unroll_const_map=fn_unroll_const_map,
                size_memo=_size_memo, nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids,
                nonconst_memo=_nonconst_memo, dag_budget=_dag_budget,
            )
            local_vars[f] = (
                _stamp_decl_meta_on_node(
                    _act, _decl_meta[f],
                    nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids, dag_budget=_dag_budget,
                )
                if f in _decl_meta else _act
            )
            if f not in _fn_written_bases and f in _formal_types:
                _ft_info = _param_decl_type_info(_formal_types[f], _base_cm)
                if _ft_info is not None:
                    _same_act = (_act is _raw_act)
                    _ev_cm, _ev_pt = (caller_cm, caller_pt) if _same_act else (None, None)
                    _ev_keys = frozenset(_ev_cm.keys()) if isinstance(_ev_cm, dict) and _ev_cm else frozenset()
                    if len(_nonconst_memo) > 32 and _ev_keys not in _nonconst_memo:
                        _nonconst_memo.clear()
                    _nc_set = _nonconst_memo.setdefault(_ev_keys, {})
                    if _expr_proven_nonconst(_act, _ev_keys, _nc_set):
                        _av = None
                    else:
                        _av = _eval_select_index(_act, _ev_cm, _ev_pt)
                    _tv = _apply_param_decl_type(_av, _formal_types[f], _base_cm)
                    if _tv is not None:
                        _callee_cm[f] = _tv
                        _callee_pt[f] = _ft_info
                        _callee_ucm = _merge_unroll_dict(_callee_ucm, {f: _tv})
                    elif caller_ucm is not None and _same_act:
                        _c_list = (caller_ucm,) if isinstance(caller_ucm, dict) else tuple(caller_ucm)
                        _ucm_keys = frozenset().union(*(cm.keys() for cm in _c_list if isinstance(cm, dict)))
                        if len(_nonconst_memo) > 32 and _ucm_keys not in _nonconst_memo:
                            _nonconst_memo.clear()
                        _unc_set = _nonconst_memo.setdefault(_ucm_keys, {})
                        if _expr_proven_nonconst(_raw_act, _ucm_keys, _unc_set):
                            _cand_vals = ()
                        else:
                            _cand_vals = [
                                _apply_param_decl_type(
                                    _eval_select_index(_raw_act, _cm, None),
                                    _formal_types[f], _base_cm,
                                ) if isinstance(_cm, dict) else None
                                for _cm in _c_list
                            ]
                        if any(_cv is not None for _cv in _cand_vals):
                            if _callee_ucm is None:
                                _callee_ucm = tuple(None if _cv is None else {**_def_base_cm, f: _cv} for _cv in _cand_vals)
                            elif isinstance(_callee_ucm, dict):
                                _callee_ucm = tuple(None if _cv is None else {**_callee_ucm, f: _cv} for _cv in _cand_vals)
                            elif len(_callee_ucm) == len(_cand_vals):
                                _callee_ucm = tuple(
                                    None if (_uc is None or _cv is None) else {**_uc, f: _cv}
                                    for _uc, _cv in zip(_callee_ucm, _cand_vals)
                                )
                            else:
                                _callee_ucm = tuple(None if _cv is None else {**_def_base_cm, f: _cv} for _cv in _cand_vals)
        elif f in _defaults:
            # W19 review fix (MAJOR): an omitted defaulted formal binds
            # to its DECLARATION DEFAULT -- SV semantics; leaving it
            # unbound fabricated a phantom startpoint billed at the
            # declared width (measured: +4.5 on |16'h0).
            _def_expr = _fold_const_selects(copy.deepcopy(_defaults[f]), _def_base_cm, _def_base_pt)
            local_vars[f] = (
                _stamp_decl_meta_on_node(
                    _def_expr, _decl_meta[f],
                    nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids, dag_budget=_dag_budget,
                )
                if f in _decl_meta else _def_expr
            )
            if f not in _fn_written_bases and f in _formal_types:
                _ft_info = _param_decl_type_info(_formal_types[f], _base_cm)
                if _ft_info is not None:
                    _av = _eval_select_index(_def_expr, _def_base_cm, _def_base_pt)
                    _tv = _apply_param_decl_type(_av, _formal_types[f], _base_cm)
                    if _tv is not None:
                        _callee_cm[f] = _tv
                        _callee_pt[f] = _ft_info
                        _callee_ucm = _merge_unroll_dict(_callee_ucm, {f: _tv})

    _dag_budget[7] += 1
    if _dag_budget[7] > _FN_INLINE_CALL_CAP:
        _psig_warn_once(
            ("unroll-cap", "fn-inline-calls", fname),
            "function-inline hit nested call cap (%d calls) -- switching enclosing loop to conservative mode"
            % _FN_INLINE_CALL_CAP,
        )
        if _dag_budget[2] is None:
            _dag_budget[6] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
            _dag_budget[2] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
        if depth <= 16:
            _dag_budget = _make_conservative_budget(_dag_budget, share_depth_memo=True)
        else:
            _args_list = [
                local_vars[f] for f in formals
                if f in local_vars and isinstance(local_vars[f], dict)
            ]
            if len(_args_list) == 1:
                return dict(_args_list[0])
            elif _args_list:
                return {"kind": "ArtificialCoverMax", "arms": _args_list}
            return {"kind": "IntegerLiteralExpression", "literal": {"kind": "IntegerLiteral", "text": "0"}}

    # Call #2+ SSA template reuse for loop-bearing scalar-argument functions.
    # Keeps Call #1 on the normal path and skips aliased/constant/struct/mutated
    # calls so GF(2) cancellation and const-folding stay exact.
    if (not _dag_budget[8]
            and formals
            and _base_ucm is None
            and _callee_ucm is None
            and not func.get("has_mut_port")
            and _func_has_loop(func["items"])):
        _tpl_ok = True
        for _f in formals:
            _lv = local_vars.get(_f)
            if not isinstance(_lv, dict):
                _tpl_ok = False
                break
            if _f in _callee_cm:
                _tpl_ok = False
                break
            _ft = _formal_types.get(_f)
            if not isinstance(_ft, dict) or _ft.get("kind") not in _SCALAR_FORMAL_KINDS:
                _tpl_ok = False
                break
            _dm = _decl_meta.get(_f)
            if not _dm or _dm[0] is None or _dm[0] <= 0 or _dm[1] is not None:
                _tpl_ok = False
                break
            if _lv.get("kind") in _DISALLOWED_TPL_ACTUAL_KINDS:
                _tpl_ok = False
                break
            if _eval_select_index(_lv, None, None) is not None:
                _tpl_ok = False
                break
        if _tpl_ok and len(formals) >= 2:
            _seen_act_ck = set()
            for _f in formals:
                _ack = _canonical_ast(local_vars[_f], _memo=fo4_state._NODE_CANON_CACHE)
                if _ack in _seen_act_ck:
                    _tpl_ok = False
                    break
                _seen_act_ck.add(_ack)
        _tpl_key = None
        if _tpl_ok:
            try:
                _cm_items = tuple(sorted(_def_base_cm.items()))
                _pt_items = tuple(sorted((_def_base_pt or {}).items()))
                _tpl_key = (fo4_state._CUR_MODULE[0] or "", fname, id(func), id(func_map), _cm_items, _pt_items)
                hash(_tpl_key)
            except TypeError:
                _tpl_key = None
        if _tpl_key is not None:
            _tpl_cnt = fo4_state._FN_INLINE_CALL_COUNTS.get(_tpl_key, 0) + 1
            fo4_state._FN_INLINE_CALL_COUNTS[_tpl_key] = _tpl_cnt
            if _tpl_cnt >= 2:
                _tpl_ent = fo4_state._FN_INLINE_TEMPLATE_CACHE.get(_tpl_key)
                if _tpl_ent is None or _tpl_ent[0] is not func or _tpl_ent[1] is not func_map:
                    fo4_state._SSA_NEXT_ID[0] += 1
                    _tpl_uid = fo4_state._SSA_NEXT_ID[0]
                    _arg_spec = []
                    _tpl_local_vars = {}
                    for _j, _f in enumerate(formals):
                        _tag = f"__fnarg_{_tpl_uid}_{_j}"
                        _wj = _decl_meta[_f][0]
                        _arg_spec.append((_f, _tag, _wj))
                        _slot_d = {
                            "kind": "ArtificialSsaSlot",
                            "slot_tag": {"kind": "Identifier", "text": _tag},
                            "__decl_width": _wj,
                        }
                        _ft_info = _param_decl_type_info(_formal_types.get(_f), _def_base_cm)
                        if _ft_info is not None:
                            _slot_d["__decl_signed"] = bool(_ft_info[1])
                        _tpl_local_vars[_f] = _slot_d
                    _tpl_budget = _make_dag_budget()
                    _tpl_ssa_bindings = []
                    _tpl_size_memo = {}
                    _tpl_nonfold_ids = {}
                    _tpl_no_inv_ids = {}
                    _tpl_nonconst_memo = {}
                    _tpl_folded_items = []
                    _tcm = _def_base_cm
                    _tpt = _def_base_pt
                    for _fit in func["items"]:
                        if isinstance(_fit, dict):
                            _dn = _direct_block_decl_names(_fit)
                            if _dn:
                                _tcm = _strip_shadow(_tcm, _dn) or {}
                                _tpt = _strip_shadow(_tpt, _dn)
                        _tpl_folded_items.append(_fold_const_selects(_fit, _tcm, _tpt))
                    _tpl_folded_ret = _find_func_return(_tpl_folded_items, fname)
                    if _tpl_folded_ret is None:
                        _tpl_folded_ret = _fold_const_selects(return_expr, _tcm, _tpt)
                    _tpl_scope = [dict(_def_base_cm), dict(_def_base_pt or {}), None]
                    for _it in _tpl_folded_items:
                        if isinstance(_it, dict) and _it.get("kind") == "ReturnStatement":
                            break
                        _process_stmt_inline(
                            _it, _tpl_local_vars, func_map, depth + 1,
                            fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                            fn_unroll_const_map=fn_unroll_const_map, scope=_tpl_scope,
                            size_memo=_tpl_size_memo, nonfold_ids=_tpl_nonfold_ids,
                            no_inv_ids=_tpl_no_inv_ids, nonconst_memo=_tpl_nonconst_memo,
                            dag_budget=_tpl_budget, ssa_bindings=_tpl_ssa_bindings,
                            decl_meta=_decl_meta,
                        )
                        if _tpl_budget[8] and _tpl_budget[2] is not None:
                            break
                    if not _body_has_return_stmt(_tpl_folded_items) and fname in _tpl_local_vars:
                        _tpl_subst_ret = _tpl_local_vars[fname]
                    else:
                        _tpl_subst_ret = _substitute_idents(
                            _tpl_folded_ret, _tpl_local_vars,
                            share_refs=True, nonfold_ids=_tpl_nonfold_ids,
                        )
                    _tpl_ret_base = ""
                    if isinstance(return_expr, dict) and return_expr.get("kind") == "IdentifierName":
                        _tri = return_expr.get("identifier", {})
                        _tpl_ret_base = _tri.get("text", "") if isinstance(_tri, dict) else ""
                    _tpl_is_struct_ret = bool(
                        _tpl_ret_base
                        and any(
                            _k != _tpl_ret_base
                            and (_k.startswith(_tpl_ret_base + ".") or _k.startswith(_tpl_ret_base + "["))
                            for _k in _tpl_local_vars
                        )
                    )
                    _tpl_data = None
                    if (not _tpl_is_struct_ret
                            and _tpl_budget[2] is None
                            and isinstance(_tpl_subst_ret, dict)
                            and _tpl_subst_ret.get("kind") != "InlinedStructReturn"):
                        _tpl_inlined_ret = inline_calls_in_tree(
                            _tpl_subst_ret, func_map,
                            fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                            fn_unroll_const_map=fn_unroll_const_map,
                            size_memo=_tpl_size_memo, nonfold_ids=_tpl_nonfold_ids,
                            no_inv_ids=_tpl_no_inv_ids, nonconst_memo=_tpl_nonconst_memo,
                            dag_budget=_tpl_budget,
                        )
                        _tpl_inlined_bindings = []
                        for _tb in _tpl_ssa_bindings:
                            _tbe = _tb.get("expr")
                            _tbe_new = inline_calls_in_tree(
                                _tbe, func_map,
                                fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                fn_unroll_const_map=fn_unroll_const_map,
                                size_memo=_tpl_size_memo, nonfold_ids=_tpl_nonfold_ids,
                                no_inv_ids=_tpl_no_inv_ids, nonconst_memo=_tpl_nonconst_memo,
                                dag_budget=_tpl_budget,
                            )
                            if _tbe_new is not _tbe:
                                _tb = dict(_tb)
                                _tb["expr"] = _tbe_new
                            _tpl_inlined_bindings.append(_tb)
                        if (_tpl_budget[2] is None
                                and isinstance(_tpl_inlined_ret, dict)
                                and _tpl_inlined_ret.get("kind") != "InlinedStructReturn"):
                            _wrapped = _wrap_ssa_graph(_tpl_inlined_ret, _tpl_inlined_bindings)
                            if isinstance(_wrapped, dict) and _wrapped.get("kind") == "ArtificialSeqGraph":
                                _tpl_inner_bindings = tuple(_wrapped.get("bindings") or ())
                                _tpl_result = _wrapped.get("result")
                            else:
                                _tpl_inner_bindings = ()
                                _tpl_result = _wrapped
                            _used_tags = set()
                            _seen_u = set()
                            _collect_ssa_slot_ids(_tpl_result, _used_tags, _seen_u)
                            for _tb in _tpl_inner_bindings:
                                _collect_ssa_slot_ids(_tb.get("expr"), _used_tags, _seen_u)
                            _used_arg_spec = tuple(
                                _sp for _sp in _arg_spec if _sp[1] in _used_tags
                            )
                            _ret_dunders = {
                                _dk: _dv for _dk, _dv in _wrapped.items()
                                if isinstance(_dk, str) and _dk.startswith("__")
                            }
                            _tpl_data = (_used_arg_spec, _tpl_inner_bindings, _tpl_result, _ret_dunders)
                    _tpl_ent = (func, func_map, _tpl_data)
                    fo4_state._FN_INLINE_TEMPLATE_CACHE[_tpl_key] = _tpl_ent
                _tpl_data = _tpl_ent[2]
                if _tpl_data is not None:
                    _used_arg_spec, _tpl_inner_bindings, _tpl_result, _ret_dunders = _tpl_data
                    _arg_bindings = [
                        {
                            "kind": "ArtificialSsaBind",
                            "slot_tag": {"kind": "Identifier", "text": _tag_j},
                            "expr": local_vars[_fj],
                            "__decl_width": _wj,
                        }
                        for _fj, _tag_j, _wj in _used_arg_spec
                    ]
                    _all_bindings = _arg_bindings + list(_tpl_inner_bindings)
                    if _all_bindings:
                        _out_sg = {
                            "kind": "ArtificialSeqGraph",
                            "bindings": _all_bindings,
                            "result": _tpl_result,
                        }
                    else:
                        _out_sg = dict(_tpl_result)
                    for _dk, _dv in _ret_dunders.items():
                        _out_sg[_dk] = _dv
                    if _dag_budget[2] is None and _dag_budget_account(_out_sg, _dag_budget):
                        _dag_budget_trip(_dag_budget, fname, [fname])
                    if (_no_inv_ids is not None
                            and not _tree_has_invocation(_out_sg, no_inv_ids=_no_inv_ids, func_map=func_map)):
                        _no_inv_ids[id(_out_sg)] = _out_sg
                    return _out_sg

    # Stage A: fold callee body in its own declaration scope BEFORE substituting
    # caller actual arguments so caller locals/loop vars never leak into callee.
    _folded_items = []
    _cur_cm = _callee_cm
    _cur_pt = _callee_pt
    for _fit in func["items"]:
        if isinstance(_fit, dict):
            _dn = _direct_block_decl_names(_fit)
            if _dn:
                _cur_cm = _strip_shadow(_cur_cm, _dn) or {}
                _cur_pt = _strip_shadow(_cur_pt, _dn)
        _folded_items.append(_fold_const_selects(_fit, _cur_cm, _cur_pt))
    _folded_ret = _find_func_return(_folded_items, fname)
    if _folded_ret is None:
        _folded_ret = _fold_const_selects(return_expr, _cur_cm, _cur_pt)

    # Stage B: process statements and substitute formals/locals.
    _body_scope = [dict(_callee_cm), dict(_callee_pt), _callee_ucm]
    for it in _folded_items:
        if isinstance(it, dict) and it.get("kind") == "ReturnStatement": break
        _process_stmt_inline(it, local_vars, func_map, depth + 1,
                             fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                             fn_unroll_const_map=fn_unroll_const_map, scope=_body_scope,
                             size_memo=_size_memo, nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids,
                             nonconst_memo=_nonconst_memo, dag_budget=_dag_budget,
                             ssa_bindings=_ssa_bindings, decl_meta=_decl_meta)
        if _dag_budget[8] and _dag_budget[2] is not None:
            break

    if not _body_has_return_stmt(_folded_items) and fname in local_vars:
        subst_return = local_vars[fname]
    else:
        subst_return = _substitute_idents(_folded_ret, local_vars, share_refs=True, nonfold_ids=_nonfold_ids)
    if isinstance(subst_return, dict):
        _orig_ret = subst_return
        _prev_ret_id = id(_orig_ret)
        _prev_dm = _dag_budget[4].get(_prev_ret_id)
        subst_return = dict(_orig_ret)
        if _prev_dm is not None and _prev_dm[0] is _orig_ret:
            _dag_budget[4][id(subst_return)] = (subst_return, _prev_dm[1], _prev_dm[2])
        if _prev_ret_id in _nonfold_ids:
            _nonfold_ids[id(subst_return)] = subst_return
        if _prev_ret_id in _no_inv_ids:
            _no_inv_ids[id(subst_return)] = subst_return
        if _dag_budget[2] is None and _dag_budget_account(subst_return, _dag_budget):
            _dag_budget_trip(_dag_budget, fname, [fname])
        if dag_budget is not None and _dag_budget is not dag_budget:
            _ret_dm = _dag_budget[4].get(id(subst_return))
            if _ret_dm is not None and _ret_dm[0] is subst_return:
                dag_budget[4][id(subst_return)] = _ret_dm

    # Bounded diagnostic (max 3 hits): trace the body / local / return shape of
    # the hazard / queue-check helpers under investigation. Logic-free -- it
    # only observes the same `subst_return` that is returned below.
    if (("check_queue" in fname or "check_lsq" in fname or "has_hazard" in fname)
            and fo4_state._INLINE_DIAG["fn_probe_hits"] < 3):
        fo4_state._INLINE_DIAG["fn_probe_hits"] += 1
        _ret_kind = subst_return.get("kind") if isinstance(subst_return, dict) else None
        _ret_is_const = _ret_kind in (
            "IntegerLiteral", "IntegerLiteralExpression",
            "UnbasedUnsizedLiteralExpression")
        logging.getLogger(__name__).debug(
            "[FN-PROBE] fn=%s body_stmts=%d local_vars=%d return_kind=%s "
            "return_is_const=%s",
            fname, len(_folded_items), len(local_vars), _ret_kind, _ret_is_const)

    # (B) struct field-return idiom: `localstruct.field = X; return localstruct`
    # (struct-patching helper shape). The field writes were stored in local_vars
    # under dotted/bracketed keys `<base>.<suffix>` by _process_stmt_inline,
    # but the bare-struct return doesn't carry them -- _substitute_idents finds
    # no entry for the bare base name, so a caller's `result.field` read can't
    # reconnect and the field value (e.g. payload_dat) vanishes. When the return
    # value is a bare struct identifier that has field entries in local_vars,
    # package them into an InlinedStructReturn node so the caller's field reads
    # resolve to the field RHS (handled in register-assignment expansion +
    # calculate_tree_delay). Extends the parked P1 RETURN-MISS fix; the
    # implicit `funcname.field=expr` (no `return`) form is untouched -- it bails
    # earlier with return_expr=None and stays RETURN-MISS, as before.
    _ret_base = ""
    if isinstance(return_expr, dict) and return_expr.get("kind") == "IdentifierName":
        _ri = return_expr.get("identifier", {})
        _ret_base = _ri.get("text", "") if isinstance(_ri, dict) else ""
    if _ret_base:
        # Collect field entries `<base>.<suffix>` regardless of whether the
        # bare base also has a local_vars entry -- a struct var declared with
        # no initializer registers `<base> = '0` (a placeholder) in
        # _process_stmt_inline, which must NOT block the field reconstruction
        # (else the return folds to that 0 and the whole struct vanishes).
        _fields = {}
        _wrap_slot_memo = {}
        for _k, _v in local_vars.items():
            if _k == _ret_base:
                continue
            if _k.startswith(_ret_base + ".") or _k.startswith(_ret_base + "["):
                _suffix = _k[len(_ret_base):].lstrip(".")
                if _suffix:
                    _fields[_suffix] = _wrap_ssa_graph(
                        inline_calls_in_tree(
                            _v, func_map,
                            fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                            fn_unroll_const_map=fn_unroll_const_map,
                            size_memo=_size_memo, nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids,
                            nonconst_memo=_nonconst_memo, dag_budget=_dag_budget,
                        ),
                        _ssa_bindings,
                        _slot_memo=_wrap_slot_memo,
                    )
        if _fields:
            _isr = {"kind": "InlinedStructReturn", "base": _ret_base, "fields": _fields}
            _bv = local_vars.get(_ret_base)
            if (isinstance(_bv, dict) and not _bv.get("__uninit_decl")
                    and _bv.get("kind") not in ("IntegerLiteralExpression", "UnbasedUnsizedLiteralExpression")):
                _isr["base_expr"] = _wrap_ssa_graph(
                    inline_calls_in_tree(
                        _bv, func_map,
                        fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                        fn_unroll_const_map=fn_unroll_const_map,
                        size_memo=_size_memo, nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids,
                        nonconst_memo=_nonconst_memo, dag_budget=_dag_budget,
                    ),
                    _ssa_bindings,
                    _slot_memo=_wrap_slot_memo,
                )
            if isinstance(_bv, dict):
                _isr = _copy_dunders(_bv, _isr)
            return _isr

    return _wrap_ssa_graph(
        inline_calls_in_tree(
            subst_return, func_map,
            fn_const_map=fn_const_map, fn_param_types=fn_param_types,
            fn_unroll_const_map=fn_unroll_const_map,
            size_memo=_size_memo, nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids,
            nonconst_memo=_nonconst_memo, dag_budget=_dag_budget,
        ),
        _ssa_bindings,
    )


def _tree_has_invocation(node, no_inv_ids=None, func_map=None):
    """Iterative cycle-safe check for any non-system InvocationExpression in `node`."""
    if not isinstance(node, (dict, list)):
        return False
    stack = [node]
    seen = set()
    seen_dicts = {} if no_inv_ids is not None else None
    while stack:
        cur = stack.pop()
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        if isinstance(cur, dict):
            if no_inv_ids is not None and cid in no_inv_ids:
                continue
            if seen_dicts is not None:
                seen_dicts[cid] = cur
            if cur.get("kind") == "InvocationExpression":
                left = cur.get("left")
                left_kind = left.get("kind") if isinstance(left, dict) else None
                if left_kind not in ("SystemName", "SystemSubroutineName"):
                    if func_map is None or _extract_call_fname(cur) in func_map:
                        return True
            for v in cur.values():
                if isinstance(v, (dict, list)):
                    stack.append(v)
        else:
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
    if seen_dicts:
        no_inv_ids.update(seen_dicts)
    return False


def inline_calls_in_tree(node, func_map, caller_cm=None, caller_pt=None,
                         fn_const_map=None, fn_param_types=None,
                         caller_ucm=None, fn_unroll_const_map=None,
                         size_memo=None, nonfold_ids=None, no_inv_ids=None,
                         nonconst_memo=None, dag_budget=None, _walk_memo=None):
    if not func_map: return node
    if not isinstance(node, dict): return node
    nid = id(node)
    if no_inv_ids is not None and nid in no_inv_ids:
        return node
    if _walk_memo is not None and nid in _walk_memo and _walk_memo[nid][0] is node:
        return _walk_memo[nid][1]
    if _walk_memo is None:
        _walk_memo = {}
    if not _tree_has_invocation(node, no_inv_ids=no_inv_ids, func_map=func_map):
        if no_inv_ids is not None:
            no_inv_ids[nid] = node
        _walk_memo[nid] = (node, node)
        return node
    if node.get("kind") == "InvocationExpression":
        _call_budget = dag_budget if dag_budget is not None else _make_dag_budget()
        inlined = inline_function_call(
            node, func_map,
            caller_cm=caller_cm, caller_pt=caller_pt,
            fn_const_map=fn_const_map, fn_param_types=fn_param_types,
            caller_ucm=caller_ucm, fn_unroll_const_map=fn_unroll_const_map,
            size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
            nonconst_memo=nonconst_memo, dag_budget=_call_budget,
        )
        if inlined is not None:
            res = inline_calls_in_tree(
                inlined, func_map,
                fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                fn_unroll_const_map=fn_unroll_const_map,
                size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                nonconst_memo=nonconst_memo, dag_budget=_call_budget,
            )
            _walk_memo[nid] = (node, res)
            return res
        _walk_memo[nid] = (node, node)
        return node
    changed = False
    out = {}
    for k, v in node.items():
        if isinstance(v, dict):
            nv = inline_calls_in_tree(
                v, func_map,
                caller_cm=caller_cm, caller_pt=caller_pt,
                fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                caller_ucm=caller_ucm, fn_unroll_const_map=fn_unroll_const_map,
                size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                nonconst_memo=nonconst_memo, dag_budget=dag_budget, _walk_memo=_walk_memo,
            )
            if nv is not v:
                changed = True
            out[k] = nv
        elif isinstance(v, list):
            nlist = None
            for idx, i in enumerate(v):
                if isinstance(i, dict):
                    ni = inline_calls_in_tree(
                        i, func_map,
                        caller_cm=caller_cm, caller_pt=caller_pt,
                        fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                        caller_ucm=caller_ucm, fn_unroll_const_map=fn_unroll_const_map,
                        size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                        nonconst_memo=nonconst_memo, dag_budget=dag_budget, _walk_memo=_walk_memo,
                    )
                    if ni is not i:
                        if nlist is None:
                            nlist = list(v[:idx])
                        changed = True
                    if nlist is not None:
                        nlist.append(ni)
                elif nlist is not None:
                    nlist.append(i)
            out[k] = nlist if nlist is not None else v
        else:
            out[k] = v
    res = out if changed else node
    if no_inv_ids is not None and not _tree_has_invocation(res, no_inv_ids=no_inv_ids, func_map=func_map):
        no_inv_ids[id(res)] = res
    _walk_memo[nid] = (node, res)
    return res

# ---------------------------------------------------------
# Control-Flow & AST Logic Mapper
# ---------------------------------------------------------
fo4_state._FOR_LOOP_DEPTH = [0]  # incremented by behavioral ForLoopStatement unroll;
# read by register_assignment to tag the origin of each branch so the
# mux dispatcher can distinguish a for-loop one-hot fanout (decoded)
# from a hand-written if / else-if priority chain that happens to also
# use `sel[i]` shaped conditions.
fo4_state._LOOP_LOCAL_FRAMES = []  # stack of name-sets, one per active behavioral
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
        if isinstance(cur, dict):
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
                if isinstance(v, (dict, list)):
                    stack.append(v)
        elif isinstance(cur, list):
            cid = id(cur)
            if cid in seen:
                continue
            seen.add(cid)
            for it in cur:
                if isinstance(it, (dict, list)):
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
    if not isinstance(rhs_json, dict):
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
    if not lhs_name or not isinstance(rhs_json, dict): return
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
        if lhs_name in local_map and isinstance(rhs_json, dict):
            local_map[lhs_name] = {**rhs_json, "__multi_write": True}
        else:
            local_map[lhs_name] = rhs_json
        return

    def _add_to_map(name, node, conds):
        _mark_proc_dirty(name)
        # Compound-assign marker: when `|=` / `&=` was rewritten upstream
        # to `lhs = lhs OP rhs`, the synthetic RHS carries __compound_op.
        # Promote that onto the ArtificialMux so the dispatcher can route
        # the mux to the AOI / parallel model rather than a priority chain.
        compound_op = node.get("__compound_op") if isinstance(node, dict) else None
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
            isinstance(_ex_pre, dict)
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
                    if (isinstance(_prev_ex, dict)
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
            if isinstance(ex, dict) and ex.get("kind") == "ArtificialMux":
                if ex.get("__snap_frozen"):
                    ex = dict(ex)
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
                _new_pm = {
                    "kind": "ArtificialMux",
                    "branches": [ex, node],
                    "selects": list(_eff_conds or ()),
                    # First branch (the previously-stored value) had its own
                    # origin, which we don't track here -- mark it "stmt" so
                    # the for-loop-one-hot check sees only iteration-origin
                    # branches BEYOND the implicit init.
                    "branch_origins": ["stmt", origin],
                    "compound_op": compound_op,
                }
                if (origin == "stmt" and fo4_state._COND_ELSE_DEPTH[0] == 0
                        and not compound_op and ('[' in name or '.' in name)):
                    _new_pm["__seq_non_else"] = [1]
                local_map[name] = _new_pm
                _trace_act = "promote-to-mux"
                _stamp_key = True
        else:
            if _eff_conds:
                _new_mux = {
                    "kind": "ArtificialMux",
                    "branches": [node],
                    "selects": list(_eff_conds),
                    "branch_origins": [origin],
                    "compound_op": compound_op,
                }
                if _is_range_slice_with_parent_in_map(name, local_map):
                    _new_mux["__opt_implicit_hold"] = True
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
            if isinstance(_c, dict) and _c.get("kind") == "ArtificialMux":
                _c["__key"] = name
        if _jump_guards or _obs_acc or _rdr_acc:
            _c = local_map.get(name)
            if isinstance(_c, dict) and _c.get("kind") == "ArtificialMux":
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
            if isinstance(_cur, dict) and _cur.get("kind") == "ArtificialMux":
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
                         node.get("kind") if isinstance(node, dict) else "?",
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
                             and isinstance(rhs_json, dict)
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
                            or (isinstance(rhs_json, dict) and rhs_json.get("kind") == "ConditionalExpression")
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
                            if isinstance(_ex_k, dict) and _ex_k.get("__opt_implicit_hold"):
                                if _ex_k.get("__snap_frozen"):
                                    _ex_k = dict(_ex_k)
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
                            if isinstance(_p_node, dict) and _p_node.get("kind") == "ArtificialMux":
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
    if isinstance(rhs, dict) and rhs.get("kind") == "InlinedStructReturn":
        for _suffix, _fnode in rhs.get("fields", {}).items():
            _base = lhs_name + ("" if _suffix.startswith("[") else ".") + _suffix
            _key = f"{_base}_dpin" if is_ff else _base
            register_assignment(_key, _fnode, local_map, active_conds)
        _whole = f"{lhs_name}_dpin" if is_ff else lhs_name
        register_assignment(_whole, rhs, local_map, active_conds)
    else:
        _key = f"{lhs_name}_dpin" if is_ff else lhs_name
        register_assignment(_key, rhs, local_map, active_conds)

# ---------------------------------------------------------------------------
# L1: per-parameterization arm selection for BARE parameter-conditional
# if-generates (e.g. parameterized reduction modules). A def whose body contains an
# IfGenerate OUTSIDE any LoopGenerate gets, per distinct parameterization
# (psig), its own signal map walked with (a) only the elaboration-selected
# arms (single criterion = isUninstantiated, same source as lazy-splice) and
# (b) a const_map carrying the REAL per-psig parameter values, so loop bounds
# (e.g. NumIn) unroll with instance truth instead of declaration defaults.
# Defs without the construct keep the per-def single-key path byte-identical.
# ---------------------------------------------------------------------------
fo4_state._IFGEN_SELECTION = {}   # def -> {psig -> {'sel': set, 'unsel': set, 'params': {name: int}}}
fo4_state._PSIG_MODULE_MAP = {}   # (def, psig) -> per-psig signal map
fo4_state._PSIG_ACTIVE_DEFS = set()  # defs with >=1 per-psig map built (resolver gate)
fo4_state._PSIG_CTX = [None]      # (def, psig) while a per-psig walk is active, else None
fo4_state._PSIG_WARNED = set()    # one-shot warning keys
fo4_state._PSIG_STATS = [0, 0, 0.0]  # [hit defs, per-psig walks, seconds] per run
fo4_state._PSIG_SCAN_HITS = []    # defs whose SYNTAX has a bare param-conditional if-gen
fo4_state._PSIG_SURVEY_DEFS = []  # walked defs with >=1 surveyed psig selection record
fo4_state._PSIG_RESOLVE_STATS = {}   # def -> {attempts, hit, fb_nobody, fb_nopsig, fb_nomap, first_reason}
fo4_state._PSIG_WALK_LOOKUPS = [0, 0]  # walk-side fo4_state._IFGEN_SELECTION lookups: [hit, miss/fallback]
fo4_state._PSIG_CONFLICT_DROPPED = []  # (def, psig) dropped by the sel/unsel conflict guard
fo4_state._PSIG_IN_LOOP = [0]     # >0 while walking inside a LoopGenerate body (any mode)



def _psig_of_body(body):
    """Canonical value-parameter signature of an elaborated instance body.
    Type parameters carry no .value (TypeParameterSymbol) and are EXCLUDED --
    two bodies differing only in a type parameter share a psig (guarded by
    the $bits condition scan + the sel/unsel conflict check)."""
    items = []
    for p in (getattr(body, "parameters", None) or []):
        v = getattr(p, "value", None)
        if v is None:
            continue
        items.append((str(getattr(p, "name", "")), str(v)))
    return tuple(sorted(items))



def _reachable_visit_key(body, defname):
    """Dedup key for the reachable scan: definition name + COMPLETE parameter
    binding (value params by value, TYPE params by resolved type text --
    psig alone is NOT enough here, it excludes type params and a
    `$bits(T)`-style generate condition could select differently between
    same-psig bodies). Two instance bodies with equal keys elaborate
    identical generate selections, so their reachable-definition
    contributions are identical and the subtree needs walking only once
    (the scan's output is a pure SET of def names; recording stays
    idempotent). Conservative by construction: any parameter exposing
    neither a value nor a resolved type text makes the body non-dedupable
    -> caller walks it like before."""
    items = []
    for p in (getattr(body, 'parameters', None) or []):
        nm = str(getattr(p, 'name', ''))
        v = getattr(p, 'value', None)
        if v is not None:
            items.append((nm, 'v', str(v)))
            continue
        t = getattr(getattr(p, 'targetType', None), 'type', None)
        ts = str(t) if t is not None else ''
        if not ts:
            return None
        items.append((nm, 't', ts))
    return (defname, tuple(sorted(items)))



def _int_params_of_body(body):
    """{name: int} for value parameters whose value parses as an int --
    feeds the per-psig const_map (loop bounds, genvar bounds).

    W24-C (hygiene C.i): this used to ALSO whole-body-mark every returned
    name into fo4_state._INST_OVERLAY_RESOLVED_SCOPED, keyed off `body`'s
    own defining-module name -- i.e. every int-valued parameter of ANY body
    loaded for ANY reason (a width probe OR the survey's psig-body dump)
    counted as "overlay resolved", whether or not the name that WARNED was
    ever looked up. That marking is REMOVED: the scoped set is now written
    ONLY by fo4_state._census_mark_overlay, called from the three W23-C
    plug points themselves (hierarchy.get_bit_width_from_elaborator's range
    fallback, delay_calc._r3_sel_width, delay_calc._part_select_width) for
    the specific identifiers a SUCCESSFUL range evaluation actually
    consumed. hierarchy._inst_params (the caller reached from the width
    ladder) stamps fo4_state._INST_PARAMS_MOD[inst_path] from this same
    `body` so those plug points can recover the module name without this
    function's help. W24-fresh-context verifier V4 correction: the
    bare-name fo4_state._INST_OVERLAY_RESOLVED_NAMES set is still WRITTEN
    (hierarchy.py's `_inst_params` caller still `.update()`s it) but is no
    longer READ anywhere in the run (grepped: no lookup/membership-test
    site remains, only the write site and the reset-global-state clear) --
    it is retained purely as a write-only diagnostic breadcrumb, not "the
    byte-identical fallback everything else in the run keeps using" this
    comment used to claim."""
    out = {}
    for p in (getattr(body, "parameters", None) or []):
        v = getattr(p, "value", None)
        if v is None:
            continue
        nm = str(getattr(p, "name", ""))
        sv = getattr(v, "value", None)
        if hasattr(sv, "hasUnknown"):
            if sv.hasUnknown:
                _psig_warn_once(("psig-param-nonint", nm),
                                f"unknown-bit parameter value {v!r} skipped in psig const_map")
                continue
            out[nm] = int(sv)
            continue
        try:
            out[nm] = int(str(v), 0)
        except (ValueError, TypeError):
            # m2 (one-shot): non-int parameter skipped from the psig const_map.
            _psig_warn_once(("psig-param-nonint", nm),
                            f"non-int parameter value {v!r} skipped in psig const_map")
            continue
    return out



def _ifgen_cond_loop_invariant(ifgen, psig):
    """beta1: True when EVERY identifier in EVERY condition of the
    if/else-if generate chain is a VALUE PARAMETER of the def (psig name
    set) -- i.e. the selection cannot depend on a genvar/loop variable.
    Post-genvar-substitution literal conditions (no identifiers) count as
    invariant. Anything unrecognised (package refs, $functions' arguments,
    type params) fails the subset test and keeps the conservative decline."""
    names = {n for n, _ in psig}
    node = ifgen
    while isinstance(node, dict):
        txt = fo4_state._SV_LITERAL_RE.sub(" ", _syntax_text(node.get("condition")))
        txt = _DOL_IDENT_RE.sub(" ", txt)
        for ident in fo4_state._IDENT_RE.findall(txt):
            if ident not in names:
                return False
        ec = node.get("elseClause")
        inner = None
        if isinstance(ec, dict):
            inner = ec.get("clause") if ec.get("kind") == "ElseClause" else ec
        node = inner if (isinstance(inner, dict)
                         and inner.get("kind") == "IfGenerate") else None
    return True



def _genblock_label(block):
    """Begin-block label of a GenerateBlock (e.g. 'gen_or'). '' if anonymous."""
    if not isinstance(block, dict):
        return ""
    bn = block.get("beginName")
    if isinstance(bn, dict):
        nm = bn.get("name")
        if isinstance(nm, dict):
            txt = (nm.get("text", "") or "").strip()
            if txt.startswith("\\"):
                txt = txt[1:]
            return txt
    return ""



def _ifgen_chain(ifgen):
    """All (label, GenerateBlock) arms of an if-generate chain, following
    nested IfGenerate nodes through ElseClause (if / else-if / ... / else)."""
    out = []
    blk = ifgen.get("block")
    if isinstance(blk, dict):
        out.append((_genblock_label(blk), blk))
    ec = ifgen.get("elseClause")
    if isinstance(ec, dict):
        inner = ec.get("clause") if ec.get("kind") == "ElseClause" else ec
        if isinstance(inner, dict):
            if inner.get("kind") == "IfGenerate":
                out.extend(_ifgen_chain(inner))
            else:
                if inner.get("kind") != "GenerateBlock":
                    inner = inner.get("block", inner)
                if isinstance(inner, dict):
                    out.append((_genblock_label(inner), inner))
    return out



def _scan_bare_ifgen(mod_json, mod_name, quick=False):
    """True if the module's syntax contains an IfGenerate that is NOT nested
    inside a LoopGenerate (those go through the existing slot machinery).
    Also fires the type-derived-condition guard: a generate condition that
    mentions $bits/$size/$typename depends on a TYPE parameter, which the
    value-only psig cannot distinguish -- report, don't silently share.
    quick=True: diagnostic mode -- early-exit on first hit, no guard warns."""
    found = [False]
    _cond_text = _syntax_text

    def walk(n, in_loop):
        if isinstance(n, dict):
            k = n.get("kind", "")
            if k == "LoopGenerate":
                in_loop = True
            elif k == "IfGenerate" and not in_loop:
                found[0] = True
                if quick:
                    return
                ct = _cond_text(n.get("condition"))
                if any(s in ct for s in ("$bits", "$size", "$typename")):
                    _psig_warn_once(
                        ("typecond", mod_name),
                        f"generate condition in {mod_name!r} uses a type-derived "
                        f"value ({ct.strip()!r}); psig keys only VALUE params -- "
                        "selection conflicts will force per-def fallback")
            if found[0] and quick:
                return
            for v in n.values():
                if isinstance(v, (dict, list)):
                    walk(v, in_loop)
                    if found[0] and quick:
                        return
        elif isinstance(n, list):
            for it in n:
                walk(it, in_loop)
                if found[0] and quick:
                    return

    walk(mod_json, False)
    return found[0]



def _walk_ifgen_psig(json_node, local_map, active_conds, func_map, const_map, param_types=None,
                     fn_const_map=None, fn_param_types=None, unroll_const_map=None,
                     fn_unroll_const_map=None):
    """Per-psig IfGenerate arm walk. Returns True when handled (selection
    info complete: every arm labeled and known to elaboration); False ->
    caller falls back to the generic all-arms descent (today's behavior).

    beta1: an if-generate INSIDE a LoopGenerate body used to decline
    unconditionally (C3 -- the per-(def,psig) table cannot represent
    per-slot genvar-conditional selection). That mis-hit LOOP-INVARIANT
    conditions (e.g. gen_bit: `Op == 0/1/2`, identical in every
    slot) -> generic all-arms -> 4 writers per bit -> the real-design
    Mux 4:1 (priority) 5.10 x483. Now: condition free-identifiers all
    VALUE PARAMS (psig names) -> resolve through the LOOP-space selection
    sets (loop_sel/loop_unsel, recorded per-slot by the survey; per-label
    cross-slot conflicts dropped there as the backstop); any genvar/
    loop-var/unknown identifier -> decline exactly as before."""
    defn, psig = fo4_state._PSIG_CTX[0]
    in_loop = bool(fo4_state._PSIG_IN_LOOP[0])
    if in_loop and not _ifgen_cond_loop_invariant(json_node, psig):
        # genvar-conditional (or unresolvable) selection: per-slot arms are
        # unrepresentable -- decline silently, keep generic all-arms.
        fo4_state._PSIG_WALK_LOOKUPS[1] += 1
        return False
    rec = (fo4_state._IFGEN_SELECTION.get(defn) or {}).get(psig)
    if not rec:
        fo4_state._PSIG_WALK_LOOKUPS[1] += 1
        return False
    arms = _ifgen_chain(json_node)
    sel_set = rec["loop_sel"] if in_loop else rec["sel"]
    known = sel_set | (rec["loop_unsel"] if in_loop else rec["unsel"])
    if not arms or any((not lbl) or (lbl not in known) for lbl, _ in arms):
        fo4_state._PSIG_WALK_LOOKUPS[1] += 1
        if not in_loop:
            # In-loop unknown arms stay SILENT (conflict-dropped labels are
            # the by-design genvar-conditional fallback, warned once at
            # survey time); module-level unknowns keep the loud warn.
            _psig_warn_once(("arms", defn, psig),
                            "if-generate arm unlabeled or unknown to elaboration "
                            "-> generic all-arms fallback for this construct")
        return False
    fo4_state._PSIG_WALK_LOOKUPS[0] += 1
    for lbl, blk in arms:
        if lbl in sel_set:
            walk_json_for_assignments(blk, local_map, active_conds, func_map, const_map, param_types=param_types,
                                      fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                      unroll_const_map=unroll_const_map,
                                      fn_unroll_const_map=fn_unroll_const_map)
    return True



def _psig_resolve_count(ast_mod_type, field, reason=None):
    rec = fo4_state._PSIG_RESOLVE_STATS.setdefault(
        ast_mod_type, {"attempts": 0, "hit": 0, "fb_nobody": 0,
                       "fb_nopsig": 0, "fb_nomap": 0, "first_reason": ""})
    rec["attempts"] += 1 if field == "attempts" else 0
    if field != "attempts":
        rec[field] += 1
        if reason and not rec["first_reason"]:
            rec["first_reason"] = reason



def _ensure_psig_built(mod_name, psig):
    """Materialize a deferred per-psig signal/const map on demand from _PSIG_LAZY_RECIPES."""
    if (mod_name, psig) in fo4_state._PSIG_MODULE_MAP and (mod_name, psig) in fo4_state._PSIG_CONST_MAPS:
        return True
    recipe = fo4_state._PSIG_LAZY_RECIPES.get(mod_name)
    if recipe is None:
        return False
    mod_json, fmap, _def_ov, _mod_scope_base, _scope_ext, _by_psig = recipe
    _rec = _by_psig.get(psig)
    if _rec is None:
        return False
    _t0 = time.time()
    _rp = _rec.get("params") or {}
    _ov = dict(_def_ov)
    _ov.update(_rp)
    _skip_p = {_pk for _pk, _ in psig} - set(_rp.keys())
    _cm = extract_param_values(mod_json, overrides=_ov, skip_keys=_skip_p,
                               scope_defaults=_mod_scope_base)
    _pt = extract_param_types(mod_json, _cm)
    fo4_state._PSIG_CONST_MAPS[(mod_name, psig)] = (_cm, _pt)
    _saved_mod = fo4_state._CUR_MODULE[0]
    _saved_ctx = fo4_state._PSIG_CTX[0]
    _saved_psym = fo4_state._PARAM_SYM_OUT[0]
    _saved_freads = fo4_state._FOLDED_READS_OUT[0]
    _saved_owrite = fo4_state._OPT_WRITE_OUT[0]
    _saved_owdepth = fo4_state._OPTIONAL_WRITE_DEPTH[0]
    _saved_cedepth = fo4_state._COND_ELSE_DEPTH[0]
    _saved_td_stack = list(fo4_state._ENCL_TYPEDEF_STACK)
    _fold_reads_p = set()
    _opt_writes_p = set()
    fo4_state._CUR_MODULE[0] = mod_name
    fo4_state._PSIG_CTX[0] = (mod_name, psig)
    fo4_state._PARAM_SYM_OUT[0] = None
    fo4_state._FOLDED_READS_OUT[0] = _fold_reads_p
    fo4_state._OPT_WRITE_OUT[0] = _opt_writes_p
    fo4_state._OPTIONAL_WRITE_DEPTH[0] = 0
    fo4_state._COND_ELSE_DEPTH[0] = 0
    fo4_state._ENCL_TYPEDEF_STACK.clear()
    _psig_walk_cm = {**_scope_ext, **_cm} if _scope_ext else _cm
    try:
        _pm = {}
        walk_json_for_assignments(mod_json, _pm, func_map=fmap,
                                  const_map=_psig_walk_cm, param_types=_pt)
        fo4_state._PSIG_MODULE_MAP[(mod_name, psig)] = _pm
        if _fold_reads_p:
            fo4_state._SIGMAP_FOLDED_READS[id(_pm)] = frozenset(_fold_reads_p)
        if _opt_writes_p:
            fo4_state._SIGMAP_OPT_WRITES[id(_pm)] = frozenset(_opt_writes_p)
    finally:
        fo4_state._CUR_MODULE[0] = _saved_mod
        fo4_state._PSIG_CTX[0] = _saved_ctx
        fo4_state._PARAM_SYM_OUT[0] = _saved_psym
        fo4_state._FOLDED_READS_OUT[0] = _saved_freads
        fo4_state._OPT_WRITE_OUT[0] = _saved_owrite
        fo4_state._OPTIONAL_WRITE_DEPTH[0] = _saved_owdepth
        fo4_state._COND_ELSE_DEPTH[0] = _saved_cedepth
        fo4_state._ENCL_TYPEDEF_STACK[:] = _saved_td_stack
    fo4_state._PSIG_STATS[1] += 1
    fo4_state._PSIG_STATS[2] += time.time() - _t0
    return True


def _resolve_module_signals(ast_mod_type, module_map, elaborator_body):
    """SINGLE chokepoint for per-def vs per-psig signal-map resolution.
    Hit defs (bare param-conditional if-generate, per-psig map built) resolve
    through the instance's elaborated parameter signature; everything else --
    and every fallback -- returns the per-def map exactly as before. Every
    attempt/hit/fallback on an ACTIVE def is counted for [PSIG-RESOLVE]."""
    if ast_mod_type in fo4_state._PSIG_ACTIVE_DEFS:
        _psig_resolve_count(ast_mod_type, "attempts")
        if elaborator_body is None:
            # The silent killer (nested lazy-deferred chains): no body means
            # no psig -- count + warn-once instead of dropping to per-def
            # without a trace.
            _psig_resolve_count(ast_mod_type, "fb_nobody", "no elaborator_body")
            _psig_warn_once(("nobody", ast_mod_type),
                            "resolve called WITHOUT elaborator_body -> per-def "
                            "fallback (nested/deferred site?)")
        else:
            try:
                psig = _psig_of_body(elaborator_body)
            except Exception as _pe:
                psig = None
                _psig_resolve_count(ast_mod_type, "fb_nopsig", f"psig error {_pe!r}")
            if psig is not None:
                m = fo4_state._PSIG_MODULE_MAP.get((ast_mod_type, psig))
                if m is None and _ensure_psig_built(ast_mod_type, psig):
                    m = fo4_state._PSIG_MODULE_MAP.get((ast_mod_type, psig))
                if m is not None:
                    _psig_resolve_count(ast_mod_type, "hit")
                    return m
                _psig_resolve_count(ast_mod_type, "fb_nomap", f"no map for psig {psig!r}")
                _psig_warn_once(("resolve", ast_mod_type, psig),
                                "instance psig has no per-psig map -> per-def fallback")
    return module_map.get(ast_mod_type)


def _resolve_module_const_map(ast_mod_type, elaborator_body):
    """Return the (const_map, param_types) pair matching _resolve_module_signals."""
    if ast_mod_type in fo4_state._PSIG_ACTIVE_DEFS and elaborator_body is not None:
        try:
            psig = _psig_of_body(elaborator_body)
        except Exception:
            psig = None
        if psig is not None:
            pair = fo4_state._PSIG_CONST_MAPS.get((ast_mod_type, psig))
            if pair is None and _ensure_psig_built(ast_mod_type, psig):
                pair = fo4_state._PSIG_CONST_MAPS.get((ast_mod_type, psig))
            if pair is not None:
                return pair
    pair = fo4_state._MODULE_CONST_MAPS.get(ast_mod_type)
    if pair is not None:
        return pair
    return (None, None)


def _resolve_module_for_bodies(ast_mod_type, module_map, elaborator_body,
                               all_bodies=None, same_sel_arms=False):
    """Resolve (sig_map, (const_map, param_types)) across all bodies sharing a collapsed path."""
    if not all_bodies or len(all_bodies) <= 1:
        return (
            _resolve_module_signals(ast_mod_type, module_map, elaborator_body),
            _resolve_module_const_map(ast_mod_type, elaborator_body),
        )
    try:
        psigs = [_psig_of_body_memo(b) for b in all_bodies]
    except Exception:
        return (
            module_map.get(ast_mod_type),
            fo4_state._MODULE_CONST_MAPS.get(ast_mod_type, (None, None)),
        )
    distinct_psigs = []
    _psig_to_body = {}
    for _p, _b in zip(psigs, all_bodies):
        if _p not in _psig_to_body:
            _psig_to_body[_p] = _b
            distinct_psigs.append(_p)
    if len(distinct_psigs) <= 1:
        return (
            _resolve_module_signals(ast_mod_type, module_map, elaborator_body),
            _resolve_module_const_map(ast_mod_type, elaborator_body),
        )
    psig_dicts = [dict(p) for p in distinct_psigs]
    all_keys = set().union(*psig_dicts)
    div_keys = frozenset(
        k for k in all_keys if len({d.get(k) for d in psig_dicts}) > 1
    )
    _rp0 = _int_params_of_body(all_bodies[0])
    _agreed_rp = {k: v for k, v in _rp0.items() if k not in div_keys}
    _skip_keys = frozenset(div_keys | (all_keys - set(_agreed_rp.keys())))
    _sel_psig = None
    if same_sel_arms:
        _by_p = fo4_state._IFGEN_SELECTION.get(ast_mod_type)
        if _by_p and all(p in _by_p for p in distinct_psigs):
            _r0 = _by_p[distinct_psigs[0]]
            if any(_r0.get(k) for k in ("sel", "unsel", "loop_sel", "loop_unsel")):
                _sel_psig = distinct_psigs[0]
    _def_pair = fo4_state._MODULE_CONST_MAPS.get(ast_mod_type, (None, None))
    _def_cm = _def_pair[0] or {}
    _spec = fo4_state._MODULE_WALK_SPEC.get(ast_mod_type)
    if (
        _sel_psig is None
        and not (_skip_keys & set(_def_cm.keys()))
        and all(_def_cm.get(k) == v for k, v in _agreed_rp.items())
        and (_spec is None or (not _has_loop_generate(_spec[0]) and not _has_param_for_loop(_spec[0])))
    ):
        return (module_map.get(ast_mod_type), _def_pair)
    _sorted_psigs = tuple(sorted(distinct_psigs))
    _cache_key = (
        ast_mod_type,
        tuple(sorted(_agreed_rp.items())),
        tuple(sorted(_skip_keys)),
        _sel_psig,
        _sorted_psigs,
    )
    _cached = fo4_state._PARTIAL_PSIG_CACHE.get(_cache_key)
    if _cached is not None:
        return _cached
    if _spec is None:
        return (
            module_map.get(ast_mod_type),
            (_strip_shadow(_def_pair[0], _skip_keys), _strip_shadow(_def_pair[1], _skip_keys)),
        )
    if len(_spec) >= 5:
        mod_json, fmap, _def_ov, _mod_scope_base, _scope_ext = _spec[:5]
    else:
        mod_json, fmap, _def_ov = _spec
        _mod_scope_base, _scope_ext = None, None
    _ov = dict(_def_ov)
    _ov.update(_agreed_rp)
    _cm = extract_param_values(mod_json, overrides=_ov, skip_keys=_skip_keys,
                               scope_defaults=_mod_scope_base)
    _pt = extract_param_types(mod_json, _cm)
    _lazy_recipe = fo4_state._PSIG_LAZY_RECIPES.get(ast_mod_type)
    _lazy_by_psig = _lazy_recipe[5] if _lazy_recipe is not None else None
    _ucm_list = []
    for _ps_b in _sorted_psigs:
        _pair_b = fo4_state._PSIG_CONST_MAPS.get((ast_mod_type, _ps_b))
        if _pair_b is not None and isinstance(_pair_b[0], dict):
            _ucm_list.append(_pair_b[0])
        else:
            _lrec = _lazy_by_psig.get(_ps_b) if _lazy_by_psig is not None else None
            if _lrec is not None and isinstance(_lrec.get("params"), dict):
                _rp_b = _lrec["params"]
            else:
                _rp_b = _int_params_of_body(_psig_to_body[_ps_b])
            _uov = dict(_def_ov)
            _uov.update(_rp_b)
            _uskip = {_pk for _pk, _ in _ps_b} - set(_rp_b.keys())
            _ucm_list.append(extract_param_values(mod_json, overrides=_uov, skip_keys=_uskip,
                                                  scope_defaults=_mod_scope_base))
    _ucm_tuple = tuple(_ucm_list) if _ucm_list else None
    _walk_cm = {**_scope_ext, **_cm} if _scope_ext else _cm
    _walk_ucm = (
        tuple({**_scope_ext, **u} if isinstance(u, dict) else u for u in _ucm_tuple)
        if (_ucm_tuple and _scope_ext) else _ucm_tuple
    )
    _pm = {}
    _saved_mod = fo4_state._CUR_MODULE[0]
    _saved_ctx = fo4_state._PSIG_CTX[0]
    _saved_psym = fo4_state._PARAM_SYM_OUT[0]
    _saved_freads = fo4_state._FOLDED_READS_OUT[0]
    _saved_owrite = fo4_state._OPT_WRITE_OUT[0]
    _saved_owdepth = fo4_state._OPTIONAL_WRITE_DEPTH[0]
    _saved_cedepth = fo4_state._COND_ELSE_DEPTH[0]
    _saved_td_stack = list(fo4_state._ENCL_TYPEDEF_STACK)
    _sym_lhs = set()
    _sym_reads = set()
    _sym_inst = {}
    _fold_reads = set()
    _opt_writes = set()
    fo4_state._CUR_MODULE[0] = ast_mod_type
    fo4_state._PSIG_CTX[0] = (ast_mod_type, _sel_psig) if _sel_psig is not None else None
    fo4_state._PARAM_SYM_OUT[0] = [_sym_lhs, _sym_reads, {}, _sym_inst] if _ucm_tuple else None
    fo4_state._FOLDED_READS_OUT[0] = _fold_reads
    fo4_state._OPT_WRITE_OUT[0] = _opt_writes
    fo4_state._OPTIONAL_WRITE_DEPTH[0] = 0
    fo4_state._COND_ELSE_DEPTH[0] = 0
    fo4_state._ENCL_TYPEDEF_STACK.clear()
    try:
        walk_json_for_assignments(mod_json, _pm, func_map=fmap, const_map=_walk_cm, param_types=_pt,
                                  unroll_const_map=_walk_ucm)
    finally:
        fo4_state._CUR_MODULE[0] = _saved_mod
        fo4_state._PSIG_CTX[0] = _saved_ctx
        fo4_state._PARAM_SYM_OUT[0] = _saved_psym
        fo4_state._FOLDED_READS_OUT[0] = _saved_freads
        fo4_state._OPT_WRITE_OUT[0] = _saved_owrite
        fo4_state._OPTIONAL_WRITE_DEPTH[0] = _saved_owdepth
        fo4_state._COND_ELSE_DEPTH[0] = _saved_cedepth
        fo4_state._ENCL_TYPEDEF_STACK[:] = _saved_td_stack
    if _ucm_tuple:
        _mod_stripped = frozenset(_active_stripped_params(_cm, _ucm_tuple))
        if _sym_lhs or _sym_reads or _mod_stripped or _sym_inst:
            fo4_state._SIGMAP_PARAM_SYM[id(_pm)] = (
                frozenset(_sym_lhs),
                frozenset(_sym_reads),
                _mod_stripped,
                {k: frozenset(v) for k, v in _sym_inst.items()},
            )
    if _fold_reads:
        fo4_state._SIGMAP_FOLDED_READS[id(_pm)] = frozenset(_fold_reads)
    if _opt_writes:
        fo4_state._SIGMAP_OPT_WRITES[id(_pm)] = frozenset(_opt_writes)
    _res = (_pm, (_cm, _pt))
    fo4_state._PARTIAL_PSIG_CACHE[_cache_key] = _res
    return _res





# ---------------------------------------------------------------------------
# W8-W R3: AST-declaration width tables (the four default-to-1 surfaces fix).
# Built at extraction with the MODULE's elaborated params; consumed by
# delay_calc's width fallback at the two instrumented consumer sites only.
# A SEPARATE evaluator on purpose: extending _eval_const_int would feed the
# decoded/priority mux classifier and move goldens outside R3's scope.

_R3_LITERAL_BOUND = None    # set below (compiled once)


def _r3_dims_of(type_node, pmap, expr_flag=None, mod_name=None):
    """Evaluated packed-dim width tuple from a type's `dimensions` list,
    or None when any bound does not evaluate. R3-E: when `expr_flag` is a
    one-element list it is set True if ANY bound was a non-literal
    EXPRESSION (a parameter, arithmetic, $clog2 ...), so a resulting
    width of 1 can be told apart from a source that literally says one
    bit. W25-C (ledger 47.2 part C): when `mod_name` is given, record a
    census reference (site "decl-dim") for each bound's text -- this is
    the busiest consumption site in the estimator (742 folds on the
    fixture corpus, zero failures, because _r3_eval supports $clog2 where
    _eval_const_int does not) and the one plug points miss entirely."""
    import re as _re
    dims = []
    _dim_sels = []
    for d in (type_node or {}).get("dimensions", []) or []:
        _dim_sels.append(((d.get("specifier") or {}).get("selector")) or {})
    if isinstance(type_node, dict) and type_node.get("kind") == "NamedType":
        for s in _named_type_packed_selectors(type_node):
            _dim_sels.append((s.get("selector") if s.get("kind") == "ElementSelect" else s) or {})
    for sel in _dim_sels:
        if sel.get("kind") not in ("SimpleRangeSelect", "RangeSelect"):
            return None
        lt = _r3_expr_text(sel.get("left"))
        rt = _r3_expr_text(sel.get("right"))
        if expr_flag is not None and not all(
                _re.fullmatch(r"\s*\d+\s*", t or "") for t in (lt, rt)):
            expr_flag[0] = True
        a = _r3_eval(lt, pmap)
        b = _r3_eval(rt, pmap)
        if mod_name:
            fo4_state._census_record_ref(
                fo4_state._PARAM_REF_WIDTH, "decl-dim", mod_name, lt, a is None)
            fo4_state._census_record_ref(
                fo4_state._PARAM_REF_WIDTH, "decl-dim", mod_name, rt, b is None)
        if a is None or b is None:
            return None
        dims.append(abs(a - b) + 1)
    return tuple(dims)


def _r3_type_name(type_node):
    """LAST identifier text of a NamedType's name (handles pkg::t scoped
    names and skips packed selector bounds), else None."""
    if not isinstance(type_node, dict) or type_node.get("kind") != "NamedType":
        return None
    nm = type_node.get("name")
    while isinstance(nm, dict) and nm.get("kind") in ("ScopedName", "ClassScopedName"):
        nm = nm.get("right")
    if isinstance(nm, dict) and nm.get("kind") in ("IdentifierName", "IdentifierSelectName"):
        ident = nm.get("identifier")
        if isinstance(ident, dict) and ident.get("text"):
            return ident["text"]
    last = [None]

    def walk(n):
        if isinstance(n, dict):
            if n.get("kind") == "Identifier" and n.get("text"):
                last[0] = n["text"]
            for k, v in n.items():
                if k == "selectors":
                    continue
                if isinstance(v, (dict, list)):
                    walk(v)
        elif isinstance(n, list):
            for it in n:
                walk(it)
    walk(type_node.get("name"))
    return last[0]


# LRM-fixed integer atom widths (explicit keywords only -- a DEFAULT enum
# base or an implicit type is deliberately NOT defaulted to int/32: synthesis
# recodes enum encodings, so billing 32b there would be a guess).
_R3_ATOM_DIMS = {"IntType": (32,), "IntegerType": (32,), "ByteType": (8,),
                 "ShortIntType": (16,), "LongIntType": (64,)}


def _w19_collect_param_leaves(mod_json):
    """W19 review fix (BLOCKING finding): every Parameter/localparam
    declarator NAME -- evaluable or not -- joins the enum-const
    blocklist, so a foreign enum's base width can never be floored onto
    a same-named parameter (the bugb collision class, second sighting).
    Enum MEMBERS are not ParameterDeclarations, so genuine members are
    unaffected."""
    def walk(n):
        if isinstance(n, dict):
            kind = n.get("kind", "")
            if "Parameter" in kind and "Declaration" in kind:
                for d in n.get("declarators", []) or []:
                    if isinstance(d, dict):
                        nm = get_text_safe(d.get("name"))
                        if nm:
                            fo4_state._W19_PARAM_LEAVES.add(nm)
            for v in n.values():
                walk(v)
        elif isinstance(n, list):
            for v in n:
                walk(v)
    walk(mod_json)


def _extract_pkg_import_pairs(items):
    """Extract (pkg, name_or_star) pairs from direct PackageImportDeclaration items."""
    pairs = []
    for it in (items or ()):
        if not isinstance(it, dict) or it.get("kind") != "PackageImportDeclaration":
            continue
        for pit in (it.get("items") or ()):
            if not isinstance(pit, dict) or pit.get("kind") != "PackageImportItem":
                continue
            pkg = get_text_safe(pit.get("package"))
            item_n = pit.get("item")
            if not isinstance(item_n, dict) or not pkg:
                continue
            nm = "*" if (item_n.get("kind") == "Star" or get_text_safe(item_n) == "*") else get_text_safe(item_n)
            if nm:
                pairs.append((pkg, nm))
    return pairs


def _resolve_pkg_import_params(items):
    """Two-pass lookup of direct PackageImportDeclaration params via fo4_state._PKG_PARAMS."""
    pairs = _extract_pkg_import_pairs(items)
    if not pairs:
        return {}
    wild_vals = {}
    wild_conf = set()
    for pkg, nm in pairs:
        if nm == "*":
            for pk, pv in (fo4_state._PKG_PARAMS.get(pkg) or {}).items():
                if not isinstance(pv, int) or isinstance(pv, bool):
                    continue
                if pk in wild_conf:
                    continue
                if pk in wild_vals and wild_vals[pk] != pv:
                    wild_conf.add(pk)
                    wild_vals.pop(pk, None)
                else:
                    wild_vals[pk] = pv
    out = dict(wild_vals)
    expl_seen = {}
    expl_conf = set()
    for pkg, nm in pairs:
        if nm != "*":
            pmap = fo4_state._PKG_PARAMS.get(pkg) or {}
            pv = pmap.get(nm)
            val = pv if (isinstance(pv, int) and not isinstance(pv, bool)) else None
            if nm in expl_conf:
                out.pop(nm, None)
                continue
            if nm in expl_seen and expl_seen[nm] != val:
                expl_conf.add(nm)
                out.pop(nm, None)
                continue
            expl_seen[nm] = val
            if val is None:
                out.pop(nm, None)
            else:
                out[nm] = val
    return out


def _resolve_block_pkg_import_params(items):
    """Resolve direct PackageImportDeclaration params for a block, excluding
    names declared locally by non-import declarations or localparams."""
    non_imp_direct = set()
    for it in (items or ()):
        if isinstance(it, dict) and it.get("kind") != "PackageImportDeclaration":
            non_imp_direct.update(_direct_block_decl_names(it))
    non_imp_direct.update(nm for nm, _ in _w31_scope_lps(items))
    imp_vals = _resolve_pkg_import_params(items)
    if imp_vals and non_imp_direct:
        imp_vals = {k: v for k, v in imp_vals.items() if k not in non_imp_direct}
    return imp_vals, non_imp_direct


def _apply_seq_pkg_import(stmt, blk_imp_v, blk_non_imp, blk_lp_vals, blk_lp_types,
                          cur_cm, cur_pt, cur_ucm, proc_const, pc_saved):
    """Apply one PackageImportDeclaration inside a SequentialBlockStatement using
    whole-block SV LRM 26.3 precedence (explicit > wildcard, local decls win)."""
    _dn = _collect_pkg_import_names(stmt) - blk_non_imp
    if _dn:
        cur_cm = _strip_shadow(cur_cm, _dn) or {}
        cur_pt = _strip_shadow(cur_pt, _dn)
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


def _r3_types_equiv(a, b, types_tab, pkg_tab, depth=0):
    """True iff two _R3_TYPES entries are structurally equivalent across block-scoped keys."""
    if depth > 8:
        return False
    if a == b:
        return True
    if not isinstance(a, dict) or not isinstance(b, dict):
        return False
    ka, kb = a.get("k"), b.get("k")
    if ka != kb or ka == "conflict":
        return False
    if a.get("upd", 0) != b.get("upd", 0) or a.get("dims") != b.get("dims"):
        return False

    def _lk(tn):
        ent = types_tab.get(tn) if isinstance(types_tab, dict) else None
        if ent is None and isinstance(pkg_tab, dict):
            ent = pkg_tab.get(tn)
        return ent

    if ka == "alias":
        ba, bb = a.get("base"), b.get("base")
        if ba == bb:
            return True
        if not ba or not bb:
            return False
        ea, eb = _lk(ba), _lk(bb)
        return (ea is not None and eb is not None
                and _r3_types_equiv(ea, eb, types_tab, pkg_tab, depth + 1))
    if ka in ("struct", "union"):
        ma, mb = a.get("members") or {}, b.get("members") or {}
        if ma.keys() != mb.keys():
            return False
        for mk, va in ma.items():
            vb = mb[mk]
            if va[0] != vb[0] or va[1] != vb[1]:
                return False
            ta, tb = va[2], vb[2]
            if ta == tb:
                continue
            if not ta or not tb:
                return False
            ea, eb = _lk(ta), _lk(tb)
            if (ea is None or eb is None
                    or not _r3_types_equiv(ea, eb, types_tab, pkg_tab, depth + 1)):
                return False
        return True
    return False


_R3_TYPE_NODE_KINDS = frozenset((
    "LogicType", "BitType", "RegType", "NamedType",
    "StructType", "UnionType", "EnumType",
))


def _is_unqual_named_type(ty):
    """True iff `ty` is an unqualified NamedType (not pkg::t)."""
    if not isinstance(ty, dict) or ty.get("kind") != "NamedType":
        return False
    nm = ty.get("name")
    return not (isinstance(nm, dict) and nm.get("kind") in ("ScopedName", "ClassScopedName"))


def _has_bits_call(node):
    """Fast iterative check for any `$bits` invocation inside `node`."""
    if not isinstance(node, (dict, list)):
        return False
    stack = [node]
    while stack:
        cur = stack.pop()
        if isinstance(cur, dict):
            if cur.get("kind") == "InvocationExpression" and _extract_sys_name(cur.get("left")) == "$bits":
                return True
            for v in cur.values():
                if isinstance(v, (dict, list)):
                    stack.append(v)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
    return False


def _eval_r3_type_entry_bits(tentry, mod_types, pkg_types, depth=0):
    """Packed bit-width of one _R3_TYPES entry, or None if unresolved/unpacked/conflict."""
    if depth > 8 or not isinstance(tentry, dict) or tentry.get("upd"):
        return None
    k = tentry.get("k")
    if k == "alias":
        base_w = 1
        base = tentry.get("base")
        if base:
            base_w = _eval_r3_type_name_bits(base, mod_types, pkg_types, depth + 1)
            if base_w is None:
                return None
        dims = tentry.get("dims")
        if dims is None:
            return None
        w = base_w
        for x in dims:
            if not isinstance(x, int) or x <= 0:
                return None
            w *= x
        return w
    if k in ("struct", "union"):
        total, mx = 0, 0
        for me in (tentry.get("members") or {}).values():
            mw = _eval_r3_decl_entry_bits(me, mod_types, pkg_types, depth + 1)
            if mw is None:
                return None
            total += mw
            if mw > mx:
                mx = mw
        base_w = mx if k == "union" else total
        if "dims" in tentry:
            dims = tentry.get("dims")
            if dims is None:
                return None
            for x in dims:
                if not isinstance(x, int) or x <= 0:
                    return None
                base_w *= x
        return base_w if base_w > 0 else None
    return None


def _eval_r3_type_name_bits(tname, mod_types, pkg_types, depth=0):
    """Look up `tname` in mod_types then pkg_types and return its packed bit-width."""
    if depth > 8 or not tname:
        return None
    ent = mod_types.get(tname) if isinstance(mod_types, dict) else None
    if ent is None and isinstance(pkg_types, dict):
        ent = pkg_types.get(tname)
    return _eval_r3_type_entry_bits(ent, mod_types, pkg_types, depth + 1)


def _eval_r3_decl_entry_bits(entry, mod_types, pkg_types, depth=0):
    """Packed bit-width of one (dims, upd, tname) declaration entry, or None."""
    if depth > 8 or not isinstance(entry, tuple) or len(entry) != 3:
        return None
    dims, upd, tname = entry
    if dims is None or upd > 0:
        return None
    w = 1
    if tname is not None:
        tw = _eval_r3_type_name_bits(tname, mod_types, pkg_types, depth + 1)
        if tw is None:
            return None
        w = tw
    for x in dims:
        if not isinstance(x, int) or x <= 0:
            return None
        w *= x
    return w


def _eval_r3_decl_entry_shape(entry, mod_types, pkg_types, depth=0):
    """Return `(eff_dim_count, kind, struct_member_sigs)` for struct/union or `(eff_dim_count, None)`."""
    if depth > 8 or not isinstance(entry, tuple) or len(entry) != 3:
        return None
    dims, upd, tname = entry
    if dims is None or upd > 0:
        return None
    eff_dims = len(dims)
    cur = tname
    while cur is not None:
        if depth > 8:
            return None
        ent = mod_types.get(cur) if isinstance(mod_types, dict) else None
        if ent is None and isinstance(pkg_types, dict):
            ent = pkg_types.get(cur)
        if not isinstance(ent, dict) or ent.get("upd"):
            return None
        k = ent.get("k")
        if k == "alias":
            adims = ent.get("dims")
            if adims is None:
                return None
            eff_dims += len(adims)
            cur = ent.get("base")
            depth += 1
            continue
        if k in ("struct", "union"):
            tdims = ent.get("dims")
            if "dims" in ent:
                if tdims is None:
                    return None
                eff_dims += len(tdims)
            mem_sig = []
            for mk, mv in sorted((ent.get("members") or {}).items()):
                mw = _eval_r3_decl_entry_bits(mv, mod_types, pkg_types, depth + 1)
                ms = _eval_r3_decl_entry_shape(mv, mod_types, pkg_types, depth + 1)
                if mw is None or ms is None:
                    return None
                mem_sig.append((mk, mw, ms))
            return (eff_dims, k, tuple(mem_sig))
        return None
    return (eff_dims, None)


def _eval_type_node_bits_readonly(ty, cur_pm, cur_types, mod_types, pkg_types, depth=0):
    """Evaluate packed bit-width of an AST type node without mutating global tables."""
    if depth > 8 or not isinstance(ty, dict):
        return None
    k = ty.get("kind", "")
    if k in _R3_ATOM_DIMS:
        w = 1
        for x in _R3_ATOM_DIMS[k]:
            w *= x
        return w
    if k == "NamedType":
        dims = _r3_dims_of(ty, cur_pm)
        if dims is None:
            return None
        raw_tn = _r3_type_name(ty)
        if not raw_tn:
            return None
        tkey = (cur_types.get(raw_tn, raw_tn) if _is_unqual_named_type(ty) and cur_types else raw_tn)
        tw = (
            _eval_r3_type_entry_bits(tkey, mod_types, pkg_types, depth + 1)
            if isinstance(tkey, dict)
            else _eval_r3_type_name_bits(tkey, mod_types, pkg_types, depth + 1)
        )
        if tw is None:
            return None
        w = tw
        for x in dims:
            w *= x
        return w
    if k in ("StructType", "UnionType"):
        total, mx = 0, 0
        for m in ty.get("members", []) or []:
            if not isinstance(m, dict) or m.get("kind") != "StructUnionMember":
                continue
            mw = _eval_type_node_bits_readonly(
                m.get("type"), cur_pm, cur_types, mod_types, pkg_types, depth + 1
            )
            if mw is None:
                return None
            for dcl in m.get("declarators", []) or []:
                if not isinstance(dcl, dict):
                    continue
                if dcl.get("dimensions"):
                    return None
                total += mw
                if mw > mx:
                    mx = mw
        base_w = mx if k == "UnionType" else total
        if ty.get("dimensions"):
            dims = _r3_dims_of(ty, cur_pm)
            if dims is None:
                return None
            for x in dims:
                base_w *= x
        return base_w if base_w > 0 else None
    if k == "EnumType":
        base = ty.get("baseType") or {}
        bk = base.get("kind", "")
        if bk in _R3_ATOM_DIMS:
            dims = _R3_ATOM_DIMS[bk]
        elif bk in ("LogicType", "BitType", "RegType"):
            dims = _r3_dims_of(base, cur_pm)
        else:
            return None
        if dims is None:
            return None
        w = 1
        for x in dims:
            w *= x
        return w
    dims = _r3_dims_of(ty, cur_pm)
    if dims is None:
        return None
    w = 1
    for x in dims:
        w *= x
    return w


def _eval_bits_call_in_scope(arg_node, cur_pm, cur_types, mod_types, pkg_types,
                             mod_decls=None, mod_name=""):
    """Evaluate `$bits(arg_node)` using lexical typedefs, module/package types, and decls."""
    arg = _unwrap_prop_seq(arg_node)
    while isinstance(arg, dict) and arg.get("kind") == "ParenthesizedExpression":
        nxt = arg.get("expression") or arg.get("expr")
        if not isinstance(nxt, dict):
            break
        arg = _unwrap_prop_seq(nxt)
    if not isinstance(arg, dict):
        return None
    ak = arg.get("kind", "")
    if ak == "IdentifierName":
        nm = get_text_safe(arg.get("identifier"))
        if not nm:
            return None
        if cur_types and nm in cur_types:
            tkey = cur_types[nm]
            if isinstance(tkey, dict):
                return _eval_r3_type_entry_bits(tkey, mod_types, pkg_types)
            return _eval_r3_type_name_bits(tkey, mod_types, pkg_types)
        if isinstance(mod_types, dict) and nm in mod_types:
            tw = _eval_r3_type_name_bits(nm, mod_types, pkg_types)
            if tw is not None:
                return tw
        if isinstance(pkg_types, dict) and nm in pkg_types:
            tw = _eval_r3_type_name_bits(nm, mod_types, pkg_types)
            if tw is not None:
                return tw
        if isinstance(mod_decls, dict) and nm in mod_decls:
            return _eval_r3_decl_entry_bits(mod_decls[nm], mod_types, pkg_types)
        return None
    if ak == "ScopedName":
        tn = _r3_type_name({"kind": "NamedType", "name": arg})
        left_nm = get_text_safe(arg.get("left"))
        if not tn:
            return None
        if left_nm and mod_name and left_nm == mod_name and isinstance(mod_types, dict) and tn in mod_types:
            return _eval_r3_type_name_bits(tn, mod_types, pkg_types)
        return _eval_r3_type_entry_bits(
            pkg_types.get(tn) if isinstance(pkg_types, dict) else None, mod_types, pkg_types
        )
    if ak in _R3_TYPE_NODE_KINDS or ak in _R3_ATOM_DIMS:
        return _eval_type_node_bits_readonly(arg, cur_pm, cur_types, mod_types, pkg_types)
    return None


def _subst_bits_in_expr(expr_node, cur_pm, cur_types, mod_types, pkg_types,
                        mod_decls=None, mod_name=""):
    """Replace resolvable `$bits(...)` calls inside `expr_node` with int literals."""
    if not _has_bits_call(expr_node):
        return expr_node

    def _rw(n):
        if isinstance(n, dict):
            if n.get("kind") == "InvocationExpression" and _extract_sys_name(n.get("left")) == "$bits":
                args = _extract_invocation_args(n)
                if len(args) == 1:
                    bw = _eval_bits_call_in_scope(
                        args[0], cur_pm, cur_types, mod_types, pkg_types,
                        mod_decls=mod_decls, mod_name=mod_name,
                    )
                    if isinstance(bw, int) and bw > 0:
                        return _int_literal_node(bw)
                return n
            changed = False
            out = {}
            for k, v in n.items():
                if isinstance(v, (dict, list)):
                    nv = _rw(v)
                    if nv is not v:
                        changed = True
                    out[k] = nv
                else:
                    out[k] = v
            return out if changed else n
        if isinstance(n, list):
            changed = False
            out = []
            for it in n:
                if isinstance(it, (dict, list)):
                    nit = _rw(it)
                    if nit is not it:
                        changed = True
                    out.append(nit)
                else:
                    out.append(it)
            return out if changed else n
        return n

    return _rw(expr_node)


def _resolve_lexical_typedef_map(mod_types, pkg_types, extra_tds=None, extra_cm=None):
    """Evaluate enclosing typedef stack (plus optional current frame) outer-to-inner."""
    cur_map = {}
    frames = list(fo4_state._ENCL_TYPEDEF_STACK)
    if extra_tds:
        frames.append((extra_tds, extra_cm))
    for frame_tds, frame_cm in frames:
        if not frame_tds:
            continue
        f_pm = dict(frame_cm or {})
        f_types = dict(cur_map)
        for tn, _ty, _tupd in frame_tds:
            f_types[tn] = {"k": "conflict"}
        for _ in range(max(2, len(frame_tds) + 1)):
            f_prog = False
            for tname, tnode, tupd in frame_tds:
                if tupd:
                    continue
                bw = _eval_type_node_bits_readonly(tnode, f_pm, f_types, mod_types, pkg_types)
                if isinstance(bw, int) and bw > 0:
                    ent = {"k": "alias", "dims": (bw,), "base": None}
                    if f_types.get(tname) != ent:
                        f_types[tname] = ent
                        f_prog = True
            if not f_prog:
                break
        cur_map = f_types
    return cur_map


def _eval_block_lps_with_bits(typed_lps, block_typedefs, cm, out_types=None, param_types=None):
    """Evaluate block localparams with `$bits(type)` support using lexical typedef frames."""
    has_bits = any(_has_bits_call(entry[1]) for entry in (typed_lps or ()))
    if not has_bits:
        return _w31_eval_lps(typed_lps, cm, out_types=out_types, param_types=param_types)
    cur_mod = fo4_state._CUR_MODULE[0] or ""
    mod_types = fo4_state._R3_TYPES.get(cur_mod, {}) if cur_mod else {}
    pkg_types = fo4_state._R3_TYPES.get("<packages>", {})
    mod_decls = fo4_state._R3_DECL.get(cur_mod, {}) if cur_mod else {}
    lps_list = list(typed_lps or ())
    tds_list = list(block_typedefs or ())
    loc_pm = dict(cm or {})
    cm_clean = dict(cm) if isinstance(cm, dict) else cm
    loc_types = _resolve_lexical_typedef_map(mod_types, pkg_types)
    for tn, _ty, _tupd in tds_list:
        loc_types[tn] = {"k": "conflict"}
    for tn in loc_types:
        loc_pm.pop(f"__bits__{tn}", None)
        if isinstance(cm_clean, dict):
            cm_clean.pop(f"__bits__{tn}", None)
    for entry in lps_list:
        _lnm = entry[0]
        loc_pm.pop(_lnm, None)
        loc_pm.pop(f"__bits__{_lnm}", None)
        if isinstance(cm_clean, dict):
            cm_clean.pop(_lnm, None)
            cm_clean.pop(f"__bits__{_lnm}", None)
    rw_map = {}
    resolved_lps = set()
    for _pass in range(max(3, len(lps_list) + len(tds_list) + 1)):
        progressed = False
        for tname, tnode, tupd in tds_list:
            if tupd:
                continue
            bw = _eval_type_node_bits_readonly(tnode, loc_pm, loc_types, mod_types, pkg_types)
            if isinstance(bw, int) and bw > 0:
                ent = {"k": "alias", "dims": (bw,), "base": None}
                if loc_types.get(tname) != ent:
                    loc_types[tname] = ent
                    progressed = True
        for idx, entry in enumerate(lps_list):
            if idx in resolved_lps:
                continue
            nm, init = entry[0], entry[1]
            ptype = entry[2] if len(entry) >= 3 else None
            rw_init = _subst_bits_in_expr(
                init, loc_pm, loc_types, mod_types, pkg_types,
                mod_decls=mod_decls, mod_name=cur_mod,
            )
            rw_map[idx] = rw_init
            v = _apply_param_decl_type(_eval_const_int(rw_init, loc_pm), ptype, loc_pm)
            if isinstance(v, int) and not isinstance(v, bool):
                loc_pm[nm] = v
                resolved_lps.add(idx)
                progressed = True
        if not progressed:
            break
    rewritten = [
        (entry[0], rw_map.get(idx, entry[1]), entry[2] if len(entry) >= 3 else None)
        for idx, entry in enumerate(lps_list)
    ]
    return _w31_eval_lps(rewritten, cm_clean, out_types=out_types, param_types=param_types)


def _collect_block_typedefs(items):
    """Collect direct (name, type_node, unpacked_dim_count) typedefs from block items."""
    out = []
    for it in (items or ()):
        if isinstance(it, dict) and it.get("kind") == "TypedefDeclaration":
            tn = ((it.get("name") or {}).get("text")) or ""
            ty = it.get("type")
            if tn and isinstance(ty, dict):
                out.append((tn, ty, len(it.get("dimensions") or [])))
    return out


def _block_typedef_bits_map(tds, cm):
    """Return `{"__bits__<tn>": bw}` for direct block typedefs whose packed width resolves."""
    if not tds:
        return {}
    cur_mod = fo4_state._CUR_MODULE[0] or ""
    mod_types = fo4_state._R3_TYPES.get(cur_mod, {}) if cur_mod else {}
    pkg_types = fo4_state._R3_TYPES.get("<packages>", {})
    td_map = _resolve_lexical_typedef_map(mod_types, pkg_types, extra_tds=tds, extra_cm=cm)
    out = {}
    for tn, _ty, tupd in tds:
        if tupd:
            continue
        ent = td_map.get(tn)
        if isinstance(ent, dict) and ent.get("k") == "alias" and ent.get("base") is None:
            dims = ent.get("dims")
            if dims and len(dims) == 1 and isinstance(dims[0], int) and dims[0] > 0:
                out[f"__bits__{tn}"] = dims[0]
    return out


def extract_decl_widths(mod_json, mod_name, pmap, use_pkg_params=True):
    """Populate the R3 width tables for one module/package.

    R3b (coverage fix, ruled after the ~1% real-design acceptance): the
    first cut only saw DataDeclaration + ANSI ports and collapsed NAMED
    types (enum/struct typedefs) to their absent packed dims -- i.e. it
    recorded an enum-typed struct member as ONE BIT, poisoning both
    unique-fallback tables. v2 records
      * wires (NetDeclaration) and non-ANSI PortDeclaration,
      * the NAMED type of every decl/member (width resolved lazily
        through _R3_TYPES at the consumer site),
      * every typedef (struct/union member layout, enum base dims,
        aliases) into _R3_TYPES[scope],
      * dims evaluated against module params + "<packages>" params (a
        package-parameterised packed dim no longer kills the entry).
    Never-guess: dims that do not evaluate on an UNNAMED type are
    skipped; a same-scope re-declaration at an incompatible shape poisons
    the leaf to "__CONFLICT__"; compatible packed shapes keep the wider
    declaration conservatively (KEEP-57)."""
    _w19_collect_param_leaves(mod_json)
    pm2 = dict(fo4_state._R3_PARAMS.get("<packages>", {})) if use_pkg_params else {}
    pm2.update(pmap or {})
    types = fo4_state._R3_TYPES.setdefault(mod_name, {})
    pkg_types = fo4_state._R3_TYPES.get("<packages>", {})
    # R3b: parameters whose defaults _eval_const_int could not fold
    # ($clog2 chains and friends -- deliberately NOT extended, it feeds
    # the mux classifier) are re-tried with the R3 evaluator, so packed
    # dims like [WPrnId-1:0] resolve. Iterated for dependency chains.
    _pend = []
    _top_tds = []

    _NESTED_PARAM_SCOPES = (
        "GenerateBlock",
        "SequentialBlockStatement",
        "FunctionDeclaration",
        "TaskDeclaration",
    )

    def _collect_top_decls(n):
        if isinstance(n, dict):
            nk = n.get("kind", "")
            if nk in _NESTED_PARAM_SCOPES:
                return
            if nk == "ParameterDeclaration":
                for d in n.get("declarators", []) or []:
                    if not isinstance(d, dict):
                        continue
                    nm = ((d.get("name") or {}).get("text")) or ""
                    init = d.get("initializer")
                    if isinstance(init, dict) \
                            and init.get("kind") == "EqualsValueClause":
                        init = init.get("expr")
                    if nm and isinstance(init, dict):
                        _pend.append((nm, init, n.get("type")))
                return
            if nk == "TypedefDeclaration":
                tn = ((n.get("name") or {}).get("text")) or ""
                if tn and isinstance(n.get("type"), dict):
                    _top_tds.append((tn, n.get("type"), len(n.get("dimensions") or [])))
            for v in n.values():
                if isinstance(v, (dict, list)):
                    _collect_top_decls(v)
        elif isinstance(n, list):
            for it in n:
                _collect_top_decls(it)
    _collect_top_decls(mod_json)
    _derived = {}
    _derived_conflict = set()
    _top_types = {}

    def record_decl(name, dims, updims, tname, expr_dims=False):
        if not name or (dims is None and tname is None):
            return
        if expr_dims:
            fo4_state._R3_EXPRDIM[(mod_name, name)] = True
        entry = (dims, updims, tname)
        decls = fo4_state._R3_DECL.setdefault(mod_name, {})
        old = decls.get(name)
        if old is not None and old != entry:
            if old != "__CONFLICT__":
                w_old = _eval_r3_decl_entry_bits(old, types, pkg_types)
                w_new = _eval_r3_decl_entry_bits(entry, types, pkg_types)
                sh_old = _eval_r3_decl_entry_shape(old, types, pkg_types)
                sh_new = _eval_r3_decl_entry_shape(entry, types, pkg_types)
                if (w_old is not None and w_new is not None
                        and sh_old is not None and sh_old == sh_new):
                    if (w_new, str(entry)) > (w_old, str(old)):
                        decls[name] = entry
                else:
                    decls[name] = "__CONFLICT__"
        elif old is None:
            decls[name] = entry
        fo4_state._R3_GLOBAL.setdefault(name, set()).add(
            (dims, updims, tname, mod_name))

    def _entry_has_none_dims(ent):
        if not isinstance(ent, dict):
            return False
        if "dims" in ent and ent["dims"] is None:
            return True
        if ent.get("k") in ("struct", "union"):
            for me in (ent.get("members") or {}).values():
                if isinstance(me, tuple) and len(me) == 3 and me[0] is None:
                    return True
        return False

    def typeref(ty, synth_hint, expr_flag=None, cur_pm=None, cur_types=None, blk_id=0):
        """(dims, tname) of a member/decl type; inline struct/union types
        are registered under a synthetic name. expr_flag (R3-E) reports
        whether any packed-dim bound was a non-literal expression."""
        if cur_pm is None:
            cur_pm = pm2
        k = (ty or {}).get("kind", "")
        if k == "NamedType":
            # NOTE: a None from _r3_dims_of means UNEVAL bounds and must
            # stay None (never-guess); the common no-dims case is ().
            raw_tn = _r3_type_name(ty)
            if raw_tn and _is_unqual_named_type(ty) and cur_types and raw_tn in cur_types:
                raw_tn = cur_types[raw_tn]
            return _r3_dims_of(ty, cur_pm, expr_flag, mod_name), raw_tn
        if k in ("StructType", "UnionType"):
            synth = "<anon:%s>" % synth_hint
            if blk_id > 0 and synth in types:
                synth = "<anon:%s#b%d>" % (synth_hint, blk_id)
            register_type(synth, ty, cur_pm=cur_pm, cur_types=cur_types, blk_id=blk_id)
            return _r3_dims_of(ty, cur_pm, expr_flag, mod_name), synth
        if k in _R3_ATOM_DIMS:
            return _R3_ATOM_DIMS[k], None
        return _r3_dims_of(ty, cur_pm, expr_flag, mod_name), None

    def register_type(name, ty, tupd=0, cur_pm=None, cur_types=None, blk_id=0):
        # tupd: unpacked-dim COUNT from the typedef's own declarator
        # (`typedef ctl_t ctl_arr_t[4]` -- the R3c S1 shape; the walk-side
        # materializer transfers it into the consuming state).
        if not name:
            return
        if cur_pm is None:
            cur_pm = pm2
        is_synth = name.startswith("<anon:") or name.startswith("<blk#")
        store_key = f"<blk#{blk_id}:{name}>" if (blk_id > 0 and not is_synth) else name
        k = (ty or {}).get("kind", "")
        if k in ("StructType", "UnionType"):
            members = {}
            for m in ty.get("members", []) or []:
                if not (isinstance(m, dict)
                        and m.get("kind") == "StructUnionMember"):
                    continue
                mdims, mtname = typeref(m.get("type"),
                                        "%s.%s" % (mod_name, store_key),
                                        cur_pm=cur_pm, cur_types=cur_types,
                                        blk_id=blk_id)
                for dcl in m.get("declarators", []) or []:
                    nm = ((dcl.get("name") or {}).get("text")) or ""
                    if nm:
                        members[nm] = (mdims,
                                       len(dcl.get("dimensions") or []),
                                       mtname)
            val = {"k": "struct" if k == "StructType" else "union",
                   "members": members}
            if ty.get("dimensions"):
                val["dims"] = _r3_dims_of(ty, cur_pm, mod_name=mod_name)
        elif k == "EnumType":
            base = ty.get("baseType") or {}
            bk = base.get("kind", "")
            if bk in _R3_ATOM_DIMS:
                dims = _R3_ATOM_DIMS[bk]
            elif bk in ("LogicType", "BitType", "RegType"):
                dims = _r3_dims_of(base, cur_pm, mod_name=mod_name)
            else:
                dims = None       # default/implicit enum base: never-guess
            val = {"k": "alias", "dims": dims, "base": None}
            # W19 item 3 (ruled): register every enum MEMBER name -> the
            # enum's base width, scoped AND bare.
            _ew = None
            if dims:
                _ew = 1
                for _d in dims:
                    try:
                        _ew *= int(_d)
                    except Exception:
                        _ew = None
                        break
            if _ew and _ew >= 1:
                _scope = mod_name
                if _scope == "<packages>":
                    _hn = ((mod_json.get("header") or {}).get("name")) or {}
                    _hn = _hn.get("text") or _hn.get("valueText") or ""
                    if _hn:
                        _scope = _hn
                _tab = fo4_state._ENUM_MEMBER_W
                for _m in ty.get("members", []) or []:
                    if not isinstance(_m, dict) or _m.get("kind") != "Declarator":
                        continue
                    _mn = ((_m.get("name") or {}).get("text")) or ""
                    if not _mn:
                        continue
                    _sk = f"{_scope}.{_mn}"
                    _sold = _tab.get(_sk)
                    if _sold is None:
                        _tab[_sk] = _ew
                    elif _sold != _ew:
                        _tab[_sk] = "__CONFLICT__"
                    _old = _tab.get(_mn)
                    if _old is None:
                        _tab[_mn] = _ew
                    elif _old != _ew:
                        _tab[_mn] = "__CONFLICT__"
        elif k == "NamedType":
            base_nm = _r3_type_name(ty)
            if base_nm and _is_unqual_named_type(ty) and cur_types and base_nm in cur_types:
                base_nm = cur_types[base_nm]
            val = {"k": "alias", "dims": _r3_dims_of(ty, cur_pm, mod_name=mod_name),
                   "base": base_nm}
        elif k in _R3_ATOM_DIMS:
            val = {"k": "alias", "dims": _R3_ATOM_DIMS[k], "base": None}
        else:
            val = {"k": "alias", "dims": _r3_dims_of(ty, cur_pm, mod_name=mod_name), "base": None}
        if tupd:
            val["upd"] = tupd
        old = types.get(store_key)
        if old is not None and old != val:
            if (blk_id > 0 or store_key == name) and _entry_has_none_dims(old) and not _entry_has_none_dims(val):
                types[store_key] = val
            elif _entry_has_none_dims(val) and not _entry_has_none_dims(old):
                pass
            else:
                types[store_key] = {"k": "conflict"}       # same-scope redefinition
        elif old is None:
            types[store_key] = val
        if blk_id > 0 and not is_synth and name not in _top_types:
            flat_old = types.get(name)
            if flat_old is None:
                types[name] = val
            elif not _r3_types_equiv(flat_old, val, types, pkg_types):
                if _entry_has_none_dims(flat_old) and not _entry_has_none_dims(val):
                    types[name] = val
                elif _entry_has_none_dims(val) and not _entry_has_none_dims(flat_old):
                    pass
                else:
                    types[name] = {"k": "conflict"}
        if cur_types is not None and not is_synth:
            cur_types[name] = store_key

    # Fixed-point pass for top-level typedefs and params (supports $bits(tt)).
    for _ in range(max(3, len(_pend) + len(_top_tds) + 1)):
        moved = False
        for tn, ty, tupd in _top_tds:
            prev = types.get(tn)
            register_type(tn, ty, tupd, cur_pm=pm2, cur_types=_top_types, blk_id=0)
            if types.get(tn) != prev:
                moved = True
        for nm, init, pd_ty in _pend:
            if nm in pm2:
                continue
            rw_init = _subst_bits_in_expr(
                init, pm2, _top_types, types, pkg_types, mod_name=mod_name
            )
            txt = _r3_expr_text(rw_init)
            v = _r3_eval(txt, pm2)
            if v is None and rw_init is not init:
                v = _eval_const_int(rw_init, pm2)
            if isinstance(v, int) and not isinstance(v, bool):
                tv = _apply_param_decl_type(v, pd_ty, pm2)
                rv = tv if tv is not None else v
                pm2[nm] = rv
                _derived[nm] = rv
                moved = True
        if not moved:
            break

    def _apply_nested_scope_decls(cur_pm, cur_types, items, blk_id):
        imp_vals = _resolve_pkg_import_params(items)
        imp_shadow = set()
        local_pds = []
        local_tds = []
        own_names = set()
        for it in (items or ()):
            if not isinstance(it, dict):
                continue
            ik = it.get("kind", "")
            if ik == "PackageImportDeclaration":
                imp_shadow.update(_collect_pkg_import_names(it))
                continue
            if ik == "TypedefDeclaration":
                tn = ((it.get("name") or {}).get("text")) or ""
                if tn and isinstance(it.get("type"), dict):
                    local_tds.append((tn, it.get("type"), len(it.get("dimensions") or [])))
                continue
            pd = it.get("parameter") if ik == "ParameterDeclarationStatement" else it
            if isinstance(pd, dict) and pd.get("kind") == "ParameterDeclaration":
                pd_ty = pd.get("type")
                for d in (pd.get("declarators") or ()):
                    if not isinstance(d, dict):
                        continue
                    nm = ((d.get("name") or {}).get("text")) or ""
                    if not nm:
                        continue
                    own_names.add(nm)
                    init = d.get("initializer")
                    if isinstance(init, dict) and init.get("kind") == "EqualsValueClause":
                        init = init.get("expr")
                    if isinstance(init, dict):
                        local_pds.append((nm, init, pd_ty))
        if not imp_vals and not imp_shadow and not local_pds and not local_tds:
            return cur_pm, cur_types, {}
        loc_pm = (_strip_shadow(cur_pm, imp_shadow) or {}) if imp_shadow else dict(cur_pm)
        loc_pm.update(imp_vals)
        for nm in own_names:
            loc_pm.pop(nm, None)
        loc_types = dict(cur_types) if cur_types else {}
        for tn, _ty, _tupd in local_tds:
            loc_pm.pop(f"__bits__{tn}", None)
        for tn, sk in loc_types.items():
            if sk != tn:
                loc_pm.pop(f"__bits__{tn}", None)
        loc_derived = {}
        for _ in range(max(3, len(local_pds) + len(local_tds) + 1)):
            moved = False
            for tn, ty, tupd in local_tds:
                sk = f"<blk#{blk_id}:{tn}>"
                prev = types.get(sk)
                register_type(tn, ty, tupd, cur_pm=loc_pm, cur_types=loc_types, blk_id=blk_id)
                if types.get(sk) != prev:
                    moved = True
            for nm, init, pd_ty in local_pds:
                if nm in loc_derived:
                    continue
                rw_init = _subst_bits_in_expr(
                    init, loc_pm, loc_types, types, pkg_types,
                    mod_decls=fo4_state._R3_DECL.get(mod_name), mod_name=mod_name,
                )
                v = _r3_eval(_r3_expr_text(rw_init), loc_pm)
                if v is None:
                    v = _eval_const_int(rw_init, loc_pm)
                if isinstance(v, int) and not isinstance(v, bool):
                    tv = _apply_param_decl_type(v, pd_ty, loc_pm)
                    rv = tv if tv is not None else v
                    loc_pm[nm] = rv
                    loc_derived[nm] = rv
                    moved = True
            if not moved:
                break
        return loc_pm, loc_types, loc_derived

    def _merge_nested_derived(loc_der):
        for _dk, _dv in loc_der.items():
            if _dk in pm2 or _dk in _derived_conflict:
                continue
            if _dk in _derived and _derived[_dk] != _dv:
                _derived_conflict.add(_dk)
                _derived.pop(_dk, None)
            else:
                _derived[_dk] = _dv

    blk_seq = [0]

    def walk(n, cur_pm=None, cur_types=None, blk_id=0):
        if cur_pm is None:
            cur_pm = pm2
        if cur_types is None:
            cur_types = _top_types
        if isinstance(n, dict):
            k = n.get("kind", "")
            if k == "LoopGenerate":
                _gv, _ginit, _gbnd, _gcmp, _gstep, _greason = _extract_genvar_bounds(
                    n, cur_pm, record_census=False
                )
                if (_gv is not None and _ginit is not None and _gbnd is not None
                        and _gcmp is not None and _gstep is not None and _greason is None):
                    _gvals = []
                    _gi = _ginit
                    _gn = 0
                    while _gn < fo4_state._UNROLL_CAP and _loop_continues(_gi, _gbnd, _gcmp):
                        _gvals.append(_gi)
                        _gi += _gstep
                        _gn += 1
                    if len(_gvals) > 64:
                        _gvals = [_gvals[0], _gvals[-1]]
                    if _gvals and isinstance(n.get("block"), dict):
                        for _iv in _gvals:
                            _gpm = dict(cur_pm)
                            _gpm[_gv] = _iv
                            walk(n["block"], _gpm, cur_types, blk_id)
                        return
            if k == "GenerateBlock":
                blk_seq[0] += 1
                sub_bid = blk_seq[0]
                loc_pm, loc_types, loc_der = _apply_nested_scope_decls(
                    cur_pm, cur_types, n.get("members"), sub_bid
                )
                _merge_nested_derived(loc_der)
                for v in n.values():
                    if isinstance(v, (dict, list)):
                        walk(v, loc_pm, loc_types, sub_bid)
                return
            if k == "SequentialBlockStatement":
                blk_seq[0] += 1
                sub_bid = blk_seq[0]
                loc_pm, loc_types, loc_der = _apply_nested_scope_decls(
                    cur_pm, cur_types, n.get("items"), sub_bid
                )
                _merge_nested_derived(loc_der)
                for v in n.values():
                    if isinstance(v, (dict, list)):
                        walk(v, loc_pm, loc_types, sub_bid)
                return
            if k in ("FunctionDeclaration", "TaskDeclaration"):
                blk_seq[0] += 1
                sub_bid = blk_seq[0]
                loc_pm, loc_types, loc_der = _apply_nested_scope_decls(
                    cur_pm, cur_types, n.get("items"), sub_bid
                )
                _merge_nested_derived(loc_der)
                for fk, fv in n.items():
                    if isinstance(fv, (dict, list)):
                        if fk == "items":
                            walk(fv, loc_pm, loc_types, sub_bid)
                        else:
                            walk(fv, cur_pm, cur_types, blk_id)
                return
            if k in ("DataDeclaration", "NetDeclaration",
                     "StructUnionMember", "PortDeclaration"):
                ty = n.get("type")
                if k == "PortDeclaration":
                    ty = (n.get("header") or {}).get("dataType")
                first = ""
                for dcl in n.get("declarators", []) or []:
                    nm = ((dcl.get("name") or {}).get("text")) or ""
                    if nm:
                        first = nm
                        break
                _ef = [False]
                dims, tname = typeref(
                    ty, "%s.%s" % (mod_name, first), _ef,
                    cur_pm=cur_pm, cur_types=cur_types, blk_id=blk_id,
                )
                for dcl in n.get("declarators", []) or []:
                    nm = ((dcl.get("name") or {}).get("text")) or ""
                    upd = len((dcl.get("dimensions") or []))
                    if k == "StructUnionMember":
                        if nm and (dims is not None or tname is not None):
                            fo4_state._R3_MEMBER.setdefault(nm, set()).add(
                                (dims, upd, tname, mod_name))
                            if _ef[0]:
                                fo4_state._R3_EXPRDIM[(mod_name, nm)] = True
                    else:
                        record_decl(nm, dims, upd, tname, _ef[0])
            elif k in ("ImplicitAnsiPort", "FunctionPort"):
                hdr = n.get("header") or {}
                _ef = [False]
                dims, tname = typeref(
                    n.get("dataType") or hdr.get("dataType"), mod_name, _ef,
                    cur_pm=cur_pm, cur_types=cur_types, blk_id=blk_id,
                )
                dcl = n.get("declarator") or {}
                nm = ((dcl.get("name") or {}).get("text")) or ""
                upd = len((dcl.get("dimensions") or []))
                record_decl(nm, dims, upd, tname, _ef[0])
            elif k == "AnsiPortList":
                prev_ty = None
                for port in n.get("ports", []) or []:
                    if not isinstance(port, dict):
                        continue
                    pk = port.get("kind", "")
                    if pk == "Comma":
                        continue
                    if pk == "ImplicitAnsiPort":
                        hdr = port.get("header") or {}
                        if hdr.get("kind") == "InterfacePortHeader":
                            prev_ty = None
                            walk(port, cur_pm, cur_types, blk_id)
                            continue
                        orig_ty = port.get("dataType") or hdr.get("dataType")
                        has_dir = bool(get_text_safe(hdr.get("direction")))
                        has_net = bool(get_text_safe(hdr.get("netType")))
                        has_var = bool(get_text_safe(hdr.get("varKeyword")))
                        is_implicit = (isinstance(orig_ty, dict)
                                       and orig_ty.get("kind") == "ImplicitType")
                        has_implicit_qual = (is_implicit
                                             and bool(orig_ty.get("dimensions")
                                                      or orig_ty.get("signing")))
                        if (is_implicit and not has_dir and not has_net and not has_var
                                and not has_implicit_qual and prev_ty is not None):
                            ty = prev_ty
                            inherited = True
                        else:
                            ty = orig_ty
                            inherited = False
                            if orig_ty is not None and (
                                    not is_implicit or has_dir or has_net or has_var
                                    or has_implicit_qual):
                                prev_ty = orig_ty
                            else:
                                prev_ty = None
                        _ef = [False]
                        dims, tname = typeref(
                            ty, mod_name, _ef,
                            cur_pm=cur_pm, cur_types=cur_types, blk_id=blk_id,
                        )
                        dcl = port.get("declarator") or {}
                        nm = ((dcl.get("name") or {}).get("text")) or ""
                        upd = len((dcl.get("dimensions") or []))
                        record_decl(nm, dims, upd, tname, _ef[0])
                        if not inherited and isinstance(orig_ty, dict):
                            walk(orig_ty, cur_pm, cur_types, blk_id)
                    elif pk in ("ExplicitAnsiPort", "InterfacePort"):
                        prev_ty = None
                        walk(port, cur_pm, cur_types, blk_id)
                    else:
                        walk(port, cur_pm, cur_types, blk_id)
                return
            elif k == "TypedefDeclaration":
                _tn = ((n.get("name") or {}).get("text")) or ""
                _already = (
                    (blk_id > 0 and f"<blk#{blk_id}:{_tn}>" in types)
                    or (blk_id == 0 and _tn in _top_types)
                )
                if not _already:
                    register_type(_tn,
                                  n.get("type"),
                                  len(n.get("dimensions") or []),
                                  cur_pm=cur_pm, cur_types=cur_types, blk_id=blk_id)
            for v in n.values():
                if isinstance(v, (dict, list)):
                    walk(v, cur_pm, cur_types, blk_id)
        elif isinstance(n, list):
            for it in n:
                walk(it, cur_pm, cur_types, blk_id)
    walk(mod_json, pm2, _top_types, 0)
    acc = fo4_state._R3_PARAMS.setdefault(mod_name, {})
    acc.update(pmap or {})
    acc.update(_derived)


def parse_module_interface(mod_json, port_dict, inst_list):
    """Extract a module's interface from its AST JSON: fills `port_dict`
    (port name -> "input"/"output"/"inout") from the ANSI port list, and
    appends to `inst_list` one dict per child instantiation ({name, type,
    connections (NAMED connections only -- positional are not captured; see
    code-review M5), in_generate flag}). PARAMETER-AGNOSTIC: instances inside
    every generate arm are listed regardless of selection (composition-side
    guards -- _SITE_OCC stubs, M3 recursion guard -- handle liveness).
    Mutates its out-params; returns None."""
    header = mod_json.get("header", {})
    ports = header.get("ports", {})
    if isinstance(ports, dict) and ports.get("kind") == "AnsiPortList":
        prev_dir = None
        for port in ports.get("ports", []):
            if isinstance(port, dict) and port.get("kind") in ["ImplicitAnsiPort", "ExplicitAnsiPort", "InterfacePort"]:
                pk = port.get("kind")
                port_header = port.get("header", {})
                raw_dir = get_text_safe(port_header.get("direction"))
                if pk == "InterfacePort" or port_header.get("kind") == "InterfacePortHeader":
                    direction = "inout"
                    prev_dir = None
                elif raw_dir:
                    direction = raw_dir
                    prev_dir = raw_dir
                elif pk == "ImplicitAnsiPort" and prev_dir is not None:
                    direction = prev_dir
                else:
                    direction = "inout"
                    prev_dir = None
                decl = port.get("declarator", {})
                name = get_text_safe(decl.get("name"))
                if name: port_dict[name] = direction

    def _walk_gen_branch(blk, kind_tag, lbl, ord_val, arm_idx, in_gen, gen_shadow, gen_path):
        sub_gp = gen_path + ((kind_tag, lbl, ord_val, arm_idx),)
        if isinstance(blk, dict) and blk.get("kind") == "GenerateBlock":
            _gb_mems = blk.get("members")
            _gb_sh = gen_shadow
            if isinstance(_gb_mems, list):
                _add_sh = _gen_direct_decl_names(_gb_mems) | {nm for nm, _ in _w31_scope_lps(_gb_mems)}
                if _add_sh:
                    _gb_sh = _gb_sh | _add_sh
            walk_members(_gb_mems, in_gen, _gb_sh, sub_gp)
        elif blk is not None:
            walk_members([blk], in_gen, gen_shadow, sub_gp)

    def walk_members(members, in_gen=False, gen_shadow=frozenset(), gen_path=(), ord_ref=None):
        if ord_ref is None:
            ord_ref = [0]
        if not isinstance(members, list):
            return
        for item in members:
            if isinstance(item, dict) and item.get("kind") in (
                "LoopGenerate", "IfGenerate", "CaseGenerate", "GenerateBlock",
            ):
                ord_ref[0] += 1
                walk_body(item, in_gen, gen_shadow, gen_path, ord_ref, arm_ref=[0])
            else:
                walk_body(item, in_gen, gen_shadow, gen_path, ord_ref, arm_ref=None)

    def walk_body(node, in_gen=False, gen_shadow=frozenset(), gen_path=(), ord_ref=None, arm_ref=None):
        if ord_ref is None:
            ord_ref = [0]
        if isinstance(node, dict):
            kind = node.get("kind", "")
            # Track generate-construct ancestry: instances under a loop/if/case
            # generate are composed LAZILY (deferred to first trace touch, see
            # fo4_state._LAZY_SITES). Bare `generate ... endgenerate` regions without a
            # conditional/loop construct stay eager (slang treats them as
            # transparent; so did the pre-descent baseline), sharing the enclosing
            # scope's construct ordinal counter per IEEE 1800-2017 section 27.6.
            if kind == "GenerateRegion":
                walk_members(node.get("members"), in_gen, gen_shadow, gen_path, ord_ref)
                return
            if kind == "LoopGenerate":
                _gv = get_text_safe(node.get("identifier"))
                _lg_sh = (gen_shadow | {_gv}) if _gv else gen_shadow
                _blk = node.get("block")
                _walk_gen_branch(_blk, "arr", _genblock_label(_blk), ord_ref[0], 0, True, _lg_sh, gen_path)
                return
            if kind == "IfGenerate":
                if arm_ref is None:
                    arm_ref = [0]
                _blk = node.get("block")
                if isinstance(_blk, dict):
                    if _blk.get("kind") in ("IfGenerate", "CaseGenerate"):
                        walk_body(_blk, True, gen_shadow, gen_path, ord_ref, arm_ref)
                    else:
                        _aidx = arm_ref[0]
                        arm_ref[0] += 1
                        _walk_gen_branch(_blk, "blk", _genblock_label(_blk), ord_ref[0], _aidx, True, gen_shadow, gen_path)
                _ec = node.get("elseClause")
                if isinstance(_ec, dict):
                    _inner = _ec.get("clause") if _ec.get("kind") == "ElseClause" else _ec
                    if isinstance(_inner, dict):
                        if _inner.get("kind") in ("IfGenerate", "CaseGenerate"):
                            walk_body(_inner, True, gen_shadow, gen_path, ord_ref, arm_ref)
                        else:
                            _aidx = arm_ref[0]
                            arm_ref[0] += 1
                            _walk_gen_branch(_inner, "blk", _genblock_label(_inner), ord_ref[0], _aidx, True, gen_shadow, gen_path)
                return
            if kind == "CaseGenerate":
                if arm_ref is None:
                    arm_ref = [0]
                _cg_items = [it for it in (node.get("items") or ()) if isinstance(it, dict)]
                _ordered_items = (
                    [it for it in _cg_items if it.get("kind") != "DefaultCaseItem"]
                    + [it for it in _cg_items if it.get("kind") == "DefaultCaseItem"]
                )
                for _it in _ordered_items:
                    _cl = _it.get("clause") or _it.get("block") or _it.get("statement")
                    if isinstance(_cl, dict):
                        if _cl.get("kind") in ("IfGenerate", "CaseGenerate"):
                            walk_body(_cl, True, gen_shadow, gen_path, ord_ref, arm_ref)
                        else:
                            _aidx = arm_ref[0]
                            arm_ref[0] += 1
                            _walk_gen_branch(_cl, "blk", _genblock_label(_cl), ord_ref[0], _aidx, True, gen_shadow, gen_path)
                return
            if kind == "GenerateBlock":
                _gb_mems = node.get("members")
                _gb_sh = gen_shadow
                if isinstance(_gb_mems, list):
                    _add_sh = _gen_direct_decl_names(_gb_mems) | {nm for nm, _ in _w31_scope_lps(_gb_mems)}
                    if _add_sh:
                        _gb_sh = _gb_sh | _add_sh
                _sub_gp = gen_path + (("blk", _genblock_label(node), ord_ref[0], 0),)
                walk_members(_gb_mems, in_gen, _gb_sh, _sub_gp)
                return
            if kind == "PortDeclaration":
                d_tok = node.get("header", {}).get("direction", {})
                c_dir = get_text_safe(d_tok) or "inout"
                for decl in node.get("declarators", []):
                    name = get_text_safe(decl.get("name"))
                    if name: port_dict[name] = c_dir

            elif kind == "HierarchyInstantiation":
                type_node = node.get("type", {})
                mod_type = get_base_name(type_node)

                for inst in node.get("instances", []):
                    inst_name = get_text_safe(inst.get("name"))
                    if not inst_name: inst_name = get_text_safe(inst.get("decl", {}).get("name"))

                    connections = []
                    has_wildcard = False

                    _conn_pos = 0
                    for conn in inst.get("connections", []):
                        if conn.get("kind") == "Comma":
                            continue   # separator token entry, not a connection
                        if conn.get("kind") == "WildcardPortConnection":
                            has_wildcard = True
                            continue
                        port_name = get_text_safe(conn.get("name"))
                        expr = conn.get("expr")
                        if not expr and (
                            conn.get("kind") == "ImplicitNamedPortConnection"
                            or (conn.get("kind") == "NamedPortConnection"
                                and port_name and "openParen" not in conn)
                        ):
                            expr = {"kind": "IdentifierName", "identifier": {"text": port_name}}
                        if port_name and expr:
                            connections.append({"port": port_name, "expr": expr})
                        elif (not port_name and expr
                                and conn.get("kind") == "OrderedPortConnection"):
                            # M5 (W2-C3): POSITIONAL connection -- the port
                            # name is unknowable here (the child's declaration
                            # isn't in this module's JSON); capture the
                            # position so the composition side (which holds
                            # child_ports in declaration order) aligns it by
                            # index instead of silently dropping it.
                            connections.append({"port": "", "pos": _conn_pos,
                                                "expr": expr})
                        _conn_pos += 1

                    if inst_name and mod_type:
                        inst_list.append({
                            "name": inst_name,
                            "type": mod_type,
                            "connections": connections,
                            "has_wildcard": has_wildcard,
                            "in_generate": in_gen,
                            "gen_shadow": gen_shadow,
                            "gen_path": gen_path,
                        })
            for v in node.values(): walk_body(v, in_gen, gen_shadow, gen_path, ord_ref, arm_ref)
        elif isinstance(node, list):
            for i in node: walk_body(i, in_gen, gen_shadow, gen_path, ord_ref, arm_ref)

    walk_members(mod_json.get("members", []))

# ---------------------------------------------------------
# Timing Calculation Engine
# ---------------------------------------------------------
fo4_state._BIT_WIDTH_CACHE = {}  # absolute_path -> bit_width; cleared per main() run.
fo4_state._SCAN_CACHE = {}  # SCANCACHE (ledger 50.54): (body, name) -> symbol; same lifetime.

# beta2 width channel: instance path -> deep-found psig body, for sites whose
# regular elaborator_body is None (generate-nested / lazy-deferred chains).
# Consulted ONLY by get_bit_width_from_elaborator (read-only type queries);
# _is_parameter_name / connection mapping / elab_inst_map are untouched, so
# the blast radius is exactly the width probe. Without it, every signal
# under a deferred chain probes width 1 and reduction stages degenerate to
# Wire 0 (the real-design `(|u_or.in_trans[0])` op='Wire' lines: a NumIn=100
# reduction billed at ZERO cost).
fo4_state._PSIG_WIDTH_BODIES = {}

def _psig_of_body_memo(body):
    """Plain pass-through -- NO memoization is implemented. A safe memo
    would need a string key (scope path); keying on wrapper id() is the
    documented PySlang trap (fresh wrapper per C++ node access -> zero
    hits + unbounded growth). Kept as the single call point so a future
    string-keyed memo lands in one place."""
    return _psig_of_body(body)
