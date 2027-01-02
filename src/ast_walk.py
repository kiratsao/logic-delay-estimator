"""Move-only split from src/ast_extract.py (Wave A1a)."""

import logging
import copy
import time
import fo4_state
import synth_ir
import ast_decl
import ast_inline
import ast_loops
import ast_subst
from utils import (
    _psig_warn_once, _syntax_text, extract_signals, extract_single_name, get_node_name,
    get_text_safe,
)
from const_eval import _eval_const_int, eval_const_sv_cond
from knobs import W31_B_ON as _W31_B_ON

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
    if not isinstance(item, synth_ir.AST_NODE_TYPES):
        return
    k = item.get("kind", "")
    if k in ("NetDeclaration", "ParameterDeclarationStatement", "TypedefDeclaration", "PackageImportDeclaration"):
        _decl_nms = ast_decl._direct_block_decl_names(item)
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
        for _en in ast_decl._collect_enum_member_names(item.get("type")):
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
        _is_int_scalar = ast_subst._is_int_scalar_decl_type(item.get("type"))
        _tinfo = ast_decl._param_decl_type_info(item.get("type"), const_map) if _is_int_scalar else None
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
                ast_inline._poison_modified_scalars(raw_init, scalar_env, func_map=func_map)
                ast_inline._poison_proc_const(raw_init, proc_const, func_map=func_map)
            if not (_is_scalar_decl and nm):
                continue
            scalar_decls.add(nm)
            if _tinfo is not None:
                scalar_ptypes[nm] = _tinfo
            init = raw_init
            if isinstance(init, dict) and init.get("kind") == "EqualsValueClause":
                init = init.get("expr")
            if not isinstance(init, synth_ir.AST_NODE_TYPES):
                continue
            eff_cm = dict(ast_decl._strip_shadow(const_map, shadow_decls) or {})
            eff_pt = dict(ast_decl._strip_shadow(param_types, shadow_decls) or {})
            subst_map = {}
            for sn, sv in scalar_env.items():
                if isinstance(sv, int):
                    eff_cm[sn] = sv
                    if sn in scalar_ptypes:
                        eff_pt[sn] = scalar_ptypes[sn]
                    subst_map[sn] = ast_decl._typed_int_literal_node(sv, scalar_ptypes.get(sn))
            val = _eval_const_int(init, eff_cm)
            if isinstance(val, int) and not isinstance(val, bool):
                scalar_env[nm] = val
                if proc_const is not None:
                    proc_const[nm] = val
                ast_subst.register_assignment(nm, ast_decl._typed_int_literal_node(val, scalar_ptypes.get(nm)), local_map, active_conds)
            else:
                scalar_env[nm] = None
                if proc_const is not None:
                    proc_const[nm] = None
                sub_sm = {sn: sv for sn, sv in subst_map.items() if sn != nm}
                rhs_sub = ast_subst._substitute_idents(init, sub_sm) if sub_sm else init
                synth = {
                    "kind": "AssignmentExpression",
                    "left": {"kind": "IdentifierName", "identifier": {"text": nm}},
                    "right": ast_subst._fold_const_selects(rhs_sub, eff_cm, eff_pt),
                    "operatorToken": {"text": "="},
                }
                _call_cm = ast_decl._strip_shadow(const_map, scalar_decls | shadow_decls) or {}
                _call_pt = ast_decl._strip_shadow(param_types, scalar_decls | shadow_decls)
                _call_ucm = ast_subst._strip_shadow_unroll(unroll_const_map, scalar_decls | shadow_decls)
                walk_json_for_assignments(synth, local_map, active_conds, func_map, _call_cm, param_types=_call_pt,
                                          fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                          unroll_const_map=_call_ucm)
        return
    if k == "SequentialBlockStatement":
        _blk_items = item.get("items") or []
        _blk_imp_v, _blk_non_imp = ast_decl._resolve_block_pkg_import_params(_blk_items)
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
                    if _tn and isinstance(_ty, synth_ir.AST_NODE_TYPES):
                        _blk_tds.append((_tn, _ty, len(sub.get("dimensions") or [])))
                    _td_dn = ast_decl._direct_block_decl_names(sub)
                    if _td_dn:
                        cur_cm = ast_decl._strip_shadow(cur_cm, _td_dn) or {}
                        cur_pt = ast_decl._strip_shadow(cur_pt, _td_dn)
                        cur_ucm = ast_subst._strip_shadow_unroll(cur_ucm, _td_dn)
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
                    _td_bits = ast_decl._block_typedef_bits_map(
                        _blk_tds, ast_decl._strip_shadow(cur_cm, blk_shadow) or {}
                    )
                    if _td_bits:
                        cur_cm = {**(cur_cm or {}), **_td_bits}
                        if cur_ucm is not None:
                            cur_ucm = ast_subst._merge_unroll_dict(cur_ucm, _td_bits)
                        for _bk in _td_bits:
                            blk_shadow.discard(_bk[8:])
                    continue
                if isinstance(sub, dict) and sub.get("kind") == "PackageImportDeclaration":
                    cur_cm, cur_pt, cur_ucm, _sub_dn, _add_imp = ast_subst._apply_seq_pkg_import(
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
                    with fo4_state.StackFrameScope(fo4_state._ENCL_TYPEDEF_STACK, (_blk_tds, ast_decl._strip_shadow(cur_cm, blk_shadow) or {})):
                        _walk_const_for_item(sub, local_map, active_conds, func_map, cur_cm, scalar_env, scalar_decls,
                                             param_types=cur_pt, scalar_ptypes=scalar_ptypes,
                                             shadow_decls=blk_shadow, block_saved=blk_saved,
                                             fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                             unroll_const_map=cur_ucm,
                                             proc_const=proc_const, pc_saved=blk_pc_saved)
                else:
                    _walk_const_for_item(sub, local_map, active_conds, func_map, cur_cm, scalar_env, scalar_decls,
                                         param_types=cur_pt, scalar_ptypes=scalar_ptypes,
                                         shadow_decls=blk_shadow, block_saved=blk_saved,
                                         fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                         unroll_const_map=cur_ucm,
                                         proc_const=proc_const, pc_saved=blk_pc_saved)
                if isinstance(sub, synth_ir.AST_NODE_TYPES) and sub.get("kind") == "ParameterDeclarationStatement":
                    _lp_eval_cm = ast_decl._strip_shadow(cur_cm, blk_shadow) or {}
                    _lp_eval_pt = ast_decl._strip_shadow(cur_pt, blk_shadow)
                    _lp_pt = {}
                    _lp_v, _ = ast_decl._eval_block_lps_with_bits(
                        ast_decl._w31_scope_lps_typed([sub]), _blk_tds, _lp_eval_cm,
                        out_types=_lp_pt, param_types=_lp_eval_pt,
                    )
                    if _lp_v:
                        _blk_lp_vals.update(_lp_v)
                        cur_cm = dict(cur_cm or {})
                        cur_cm.update(_lp_v)
                        if cur_ucm is not None:
                            cur_ucm = ast_subst._merge_unroll_dict(cur_ucm, _lp_v)
                        if _lp_pt:
                            _blk_lp_types.update(_lp_pt)
                            cur_pt = dict(cur_pt or {})
                            cur_pt.update(_lp_pt)
                        blk_shadow.difference_update(_lp_v.keys())
                if (fo4_state._LOOP_JUMP_STACK and isinstance(sub, synth_ir.AST_NODE_TYPES)
                        and sub.get("kind") in ("ConditionalStatement", "CaseStatement")):
                    _eff_cm = dict(ast_decl._strip_shadow(cur_cm, blk_shadow) or {})
                    _eff_pt = dict(ast_decl._strip_shadow(cur_pt, blk_shadow) or {})
                    for _sn, _sv in scalar_env.items():
                        if isinstance(_sv, int):
                            _eff_cm[_sn] = _sv
                            if _sn in scalar_ptypes:
                                _eff_pt[_sn] = scalar_ptypes[_sn]
                    _cp, _bp = ast_loops._extract_jump_preds(sub, _eff_cm, _eff_pt)
                    if _cp:
                        fo4_state._LOOP_JUMP_STACK[-1][0].extend(_cp)
                    if _bp:
                        fo4_state._LOOP_JUMP_STACK[-1][1].extend(_bp)
        finally:
            ast_subst._restore_scalar_locals(blk_saved, scalar_env, scalar_decls, scalar_ptypes)
            if proc_const is not None and blk_pc_saved:
                for _pnm, (_had_p, _old_p) in blk_pc_saved.items():
                    if _had_p:
                        proc_const[_pnm] = _old_p
                    else:
                        proc_const.pop(_pnm, None)
        return
    if k == "ExpressionStatement":
        expr = item.get("expr")
        if isinstance(expr, synth_ir.AST_NODE_TYPES):
            _walk_const_for_item(expr, local_map, active_conds, func_map, const_map, scalar_env, scalar_decls,
                                 param_types=param_types, scalar_ptypes=scalar_ptypes,
                                 shadow_decls=shadow_decls, block_saved=block_saved,
                                 fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                 unroll_const_map=unroll_const_map,
                                 proc_const=proc_const, pc_saved=pc_saved)
        return
    if k in ast_subst._CONST_FOR_INC_DEC_KINDS:
        ast_inline._poison_modified_scalars(item.get("operand"), scalar_env, func_map=func_map)
        nm = extract_single_name(item.get("operand"))
        base_nm = ast_subst._scalar_base_name(nm)
        if nm in scalar_decls:
            cur = scalar_env.get(nm)
            if isinstance(cur, int):
                delta = 1 if "increment" in k else -1
                nval = cur + delta
                scalar_env[nm] = nval
                if proc_const is not None:
                    proc_const[nm] = nval
                ast_subst.register_assignment(nm, ast_decl._typed_int_literal_node(nval, scalar_ptypes.get(nm)), local_map, active_conds)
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
            ast_inline._poison_proc_const(item.get("operand"), proc_const, func_map=func_map)
        _inc_cm = ast_decl._strip_shadow(const_map, shadow_decls) or {}
        _inc_pt = ast_decl._strip_shadow(param_types, shadow_decls)
        _inc_ucm = ast_subst._strip_shadow_unroll(unroll_const_map, shadow_decls)
        walk_json_for_assignments(item, local_map, active_conds, func_map, _inc_cm, param_types=_inc_pt,
                                  fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                  unroll_const_map=_inc_ucm)
        return
    if k == "AssignmentExpression":
        lhs_name = extract_single_name(item.get("left"))
        lhs_base = ast_subst._scalar_base_name(lhs_name)
        eff_cm = dict(ast_decl._strip_shadow(const_map, shadow_decls) or {})
        eff_pt = dict(ast_decl._strip_shadow(param_types, shadow_decls) or {})
        subst_map = {}
        for sn, sv in scalar_env.items():
            if isinstance(sv, int):
                eff_cm[sn] = sv
                if sn in scalar_ptypes:
                    eff_pt[sn] = scalar_ptypes[sn]
                if sn != lhs_base:
                    subst_map[sn] = ast_decl._typed_int_literal_node(sv, scalar_ptypes.get(sn))
        if lhs_name and lhs_name in scalar_decls:
            ast_inline._poison_modified_scalars(item.get("left"), scalar_env, func_map=func_map)
            ast_inline._poison_modified_scalars(item.get("right"), scalar_env, func_map=func_map)
            ast_inline._poison_proc_const(item.get("left"), proc_const, func_map=func_map)
            ast_inline._poison_proc_const(item.get("right"), proc_const, func_map=func_map)
            val = _eval_const_int(item.get("right"), eff_cm)
            if isinstance(val, int) and not isinstance(val, bool):
                scalar_env[lhs_name] = val
                if proc_const is not None:
                    proc_const[lhs_name] = val
                ast_subst.register_assignment(lhs_name, ast_decl._typed_int_literal_node(val, scalar_ptypes.get(lhs_name)), local_map, active_conds)
                return
            scalar_env[lhs_name] = None
            if proc_const is not None:
                proc_const[lhs_name] = None
            rewritten = dict(item)
            if "left" in item:
                rewritten["left"] = ast_subst._fold_const_selects(item["left"], eff_cm, eff_pt)
            if "right" in item:
                rhs_sub = ast_subst._substitute_idents(item["right"], subst_map) if subst_map else item["right"]
                rewritten["right"] = ast_subst._fold_const_selects(rhs_sub, eff_cm, eff_pt)
            _call_cm = ast_decl._strip_shadow(const_map, scalar_decls | shadow_decls) or {}
            _call_pt = ast_decl._strip_shadow(param_types, scalar_decls | shadow_decls)
            _call_ucm = ast_subst._strip_shadow_unroll(unroll_const_map, scalar_decls | shadow_decls)
            walk_json_for_assignments(rewritten, local_map, active_conds, func_map, _call_cm, param_types=_call_pt,
                                      fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                      unroll_const_map=_call_ucm)
            return
        _lhs_bns = ast_subst._lhs_written_bases(item.get("left"))
        if any(_bn in scalar_decls for _bn in _lhs_bns):
            ast_inline._poison_modified_scalars(item.get("left"), scalar_env, func_map=func_map)
            ast_inline._poison_modified_scalars(item.get("right"), scalar_env, func_map=func_map)
            for _bn in _lhs_bns:
                if _bn in scalar_decls:
                    scalar_env[_bn] = None
    if k == "NonblockingAssignmentExpression":
        _lhs_bns = ast_subst._lhs_written_bases(item.get("left"))
        if any(_bn in scalar_decls for _bn in _lhs_bns):
            ast_inline._poison_modified_scalars(item.get("left"), scalar_env, func_map=func_map)
            ast_inline._poison_modified_scalars(item.get("right"), scalar_env, func_map=func_map)
            for _bn in _lhs_bns:
                if _bn in scalar_decls:
                    scalar_env[_bn] = None
    if k in ast_subst._COMPOUND_ASSIGN_OPS:
        lhs_name = extract_single_name(item.get("left"))
        lhs_base = ast_subst._scalar_base_name(lhs_name)
        if lhs_base and lhs_base in scalar_decls:
            eff_cm = dict(ast_decl._strip_shadow(const_map, shadow_decls) or {})
            eff_pt = dict(ast_decl._strip_shadow(param_types, shadow_decls) or {})
            subst_map = {}
            for sn, sv in scalar_env.items():
                if isinstance(sv, int):
                    eff_cm[sn] = sv
                    if sn in scalar_ptypes:
                        eff_pt[sn] = scalar_ptypes[sn]
                    if sn != lhs_base:
                        subst_map[sn] = ast_decl._typed_int_literal_node(sv, scalar_ptypes.get(sn))
            ast_inline._poison_modified_scalars(item.get("left"), scalar_env, func_map=func_map)
            ast_inline._poison_modified_scalars(item.get("right"), scalar_env, func_map=func_map)
            ast_inline._poison_proc_const(item, proc_const, func_map=func_map)
            scalar_env[lhs_base] = None
            if proc_const is not None:
                proc_const[lhs_base] = None
            rewritten = dict(item)
            if "left" in item:
                rewritten["left"] = ast_subst._fold_const_selects(item["left"], eff_cm, eff_pt)
            if "right" in item:
                rhs_sub = ast_subst._substitute_idents(item["right"], subst_map) if subst_map else item["right"]
                rewritten["right"] = ast_subst._fold_const_selects(rhs_sub, eff_cm, eff_pt)
            _call_cm = ast_decl._strip_shadow(const_map, scalar_decls | shadow_decls) or {}
            _call_pt = ast_decl._strip_shadow(param_types, scalar_decls | shadow_decls)
            _call_ucm = ast_subst._strip_shadow_unroll(unroll_const_map, scalar_decls | shadow_decls)
            walk_json_for_assignments(rewritten, local_map, active_conds, func_map, _call_cm, param_types=_call_pt,
                                      fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                      unroll_const_map=_call_ucm)
            return
    if k == "ConditionalStatement":
        ast_inline._poison_modified_scalars(item.get("predicate"), scalar_env, func_map=func_map)
        ast_inline._poison_proc_const(item.get("predicate"), proc_const, func_map=func_map)
        _no_sc_sh = not shadow_decls and not scalar_env and not scalar_decls
        if _no_sc_sh:
            eff_cm = const_map or {}
            eff_pt = param_types
        else:
            eff_cm = dict(ast_decl._strip_shadow(const_map, shadow_decls) or {})
            eff_pt = dict(ast_decl._strip_shadow(param_types, shadow_decls) or {})
            for sn, sv in scalar_env.items():
                if isinstance(sv, int):
                    eff_cm[sn] = sv
                    if sn in scalar_ptypes:
                        eff_pt[sn] = scalar_ptypes[sn]
        cv = ast_subst._eval_const_cond_stmt(item, eff_cm, eff_pt)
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
        ast_inline._poison_modified_scalars(item.get("statement"), scalar_env, func_map=func_map)
        ast_inline._poison_modified_scalars(item.get("elseClause"), scalar_env, func_map=func_map)
        if _no_sc_sh:
            _cond_cm = const_map or {}
            _cond_pt = param_types
            _cond_ucm = unroll_const_map
        else:
            _cond_cm = dict(ast_decl._strip_shadow(const_map, scalar_decls | shadow_decls) or {})
            _cond_pt = dict(ast_decl._strip_shadow(param_types, scalar_decls | shadow_decls) or {})
            _scalar_ints = {sn: sv for sn, sv in scalar_env.items() if isinstance(sv, int)}
            for sn, sv in _scalar_ints.items():
                _cond_cm[sn] = sv
                if sn in scalar_ptypes:
                    _cond_pt[sn] = scalar_ptypes[sn]
            _cond_ucm = ast_subst._merge_unroll_dict(
                ast_subst._strip_shadow_unroll(unroll_const_map, scalar_decls | shadow_decls),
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
        eff_cm = dict(ast_decl._strip_shadow(const_map, shadow_decls) or {})
        eff_pt = dict(ast_decl._strip_shadow(param_types, shadow_decls) or {})
        _scalar_ints = {sn: sv for sn, sv in scalar_env.items() if isinstance(sv, int)}
        for sn, sv in _scalar_ints.items():
            eff_cm[sn] = sv
            if sn in scalar_ptypes:
                eff_pt[sn] = scalar_ptypes[sn]
        eff_ucm = ast_subst._merge_unroll_dict(
            ast_subst._strip_shadow_unroll(unroll_const_map, shadow_decls),
            _scalar_ints,
        )
        _hdr_decls = ast_subst._for_header_decl_names(item)
        hdr_cm = ast_decl._strip_shadow(eff_cm, _hdr_decls) or {}
        hdr_pt = ast_decl._strip_shadow(eff_pt, _hdr_decls)
        hdr_ucm = ast_subst._strip_shadow_unroll(eff_ucm, _hdr_decls)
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
            loop_var, init_val, bound, cmp_op, step, _lf_reason, _ov_iters, _opt_info = ast_subst._resolve_covering_loop_iters(
                ast_loops._extract_for_bounds, item, hdr_cm, hdr_ucm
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
                        while _sf_n < fo4_state._UNROLL_CAP and ast_decl._loop_continues(_sf_i, bound, cmp_op):
                            _sf_vals.append(_sf_i)
                            _sf_i += step
                            _sf_n += 1
                        _sf_capped = ast_decl._loop_continues(_sf_i, bound, cmp_op)
                    if len(_sf_vals) >= 2 and not _sf_capped:
                        _pc_match = ast_loops._detect_popcount_for(item) if not active_conds else None
                        if _pc_match is not None:
                            _pc_acc = _pc_match.get("acc_name", "")
                            if (not ast_loops._is_bare_any_const_int(local_map.get(_pc_acc), eff_cm)
                                    or any(_mk.startswith(_pc_acc + "[") or _mk.startswith(_pc_acc + ".")
                                           for _mk in local_map)):
                                _pc_match = None
                        _sf_match = (
                            None if _pc_match is not None
                            else ast_loops._detect_sticky_first_hit_for(
                                item, local_map, loop_var, active_conds=active_conds, const_map=hdr_cm
                            )
                        )
                        if _pc_match is not None or _sf_match is not None:
                            _exempt = {loop_var}
                            if _pc_match is not None and _pc_match.get("acc_name"):
                                _exempt.add(_pc_match["acc_name"])
                            if _sf_match is not None and _sf_match.get("flag_name"):
                                _exempt.add(_sf_match["flag_name"])
                            _body_rw = ast_inline._collect_proc_written_bases(body, func_map=func_map) | ast_loops._collect_all_idents(body)
                            _other_tracked = any(
                                isinstance(scalar_env.get(bn), int) and bn not in _exempt
                                for bn in _body_rw
                            )
                            if not _other_tracked:
                                ast_inline._poison_modified_scalars(item, scalar_env, func_map=func_map)
                                ast_inline._poison_proc_const(item, proc_const, func_map=func_map)
                                walk_json_for_assignments(item, local_map, active_conds, func_map, eff_cm, param_types=eff_pt,
                                                          fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                                          unroll_const_map=eff_ucm)
                                return
                _lv_type = None if loop_var in _hdr_decls else scalar_ptypes.get(loop_var)
                for _init_n in (item.get("initializers") or ()):
                    if isinstance(_init_n, dict) and _init_n.get("kind") == "ForVariableDeclaration":
                        _decl = _init_n.get("declarator") or _init_n.get("declarators")
                        _decls = _decl if isinstance(_decl, list) else [_decl] if isinstance(_decl, synth_ir.AST_NODE_TYPES) else []
                        _found = False
                        for _d in _decls:
                            if isinstance(_d, dict) and _d.get("kind") != "Comma" and get_text_safe(_d.get("name")) == loop_var:
                                _lv_t = ast_decl._param_decl_type_info(_init_n.get("type"), hdr_cm)
                                if _lv_t is not None:
                                    _lv_type = _lv_t
                                _found = True
                                break
                        if _found:
                            break
                for _hdr_key in ("initializers", "stopExpr", "steps"):
                    ast_inline._poison_modified_scalars(item.get(_hdr_key), scalar_env, func_map=func_map)
                    ast_inline._poison_proc_const(item.get(_hdr_key), proc_const, func_map=func_map)
                _body_shadow = set(shadow_decls) | (_hdr_decls - {loop_var})
                i = init_val
                n = 0
                max_iter = fo4_state._UNROLL_CAP
                if _ov_iters is not None:
                    _run_vals, _run_capped = _ov_iters
                else:
                    _run_vals = []
                    _tmp_i = init_val
                    while n < max_iter and ast_decl._loop_continues(_tmp_i, bound, cmp_op):
                        _run_vals.append(_tmp_i)
                        _tmp_i += step
                        n += 1
                    _run_capped = bool(n >= max_iter and ast_decl._loop_continues(_tmp_i, bound, cmp_op))
                n = 0
                with fo4_state.CompositeScope(
                    fo4_state.DepthScope(fo4_state._FOR_LOOP_DEPTH),
                    lambda: fo4_state.StackFrameScope(fo4_state._LOOP_ACC_FLAGS_STACK, ast_loops._analyze_loop_body_accum(body)),
                    fo4_state.StackFrameScope(fo4_state._LOOP_JUMP_STACK, [[], []]),
                ):
                    _poisoned_opt = False
                    _loop_nf = {}
                    _loop_tids = (
                        ast_subst._collect_var_subtree_ids(body, {loop_var}, nonfold_ids=_loop_nf)
                        if len(_run_vals) > 1 else None
                    )
                    _body_has_jump = False
                    if isinstance(body, synth_ir.AST_CONTAINER_TYPES):
                        _j_stk = [body]
                        _j_seen = set()
                        while _j_stk:
                            _jn = _j_stk.pop()
                            _jid = id(_jn)
                            if _jid in _j_seen:
                                continue
                            _j_seen.add(_jid)
                            if isinstance(_jn, synth_ir.AST_NODE_TYPES):
                                if "text" in _jn:
                                    continue
                                _jk = _jn.get("kind", "")
                                if _jk in ("BreakStatement", "ContinueStatement"):
                                    _body_has_jump = True
                                    break
                                if _jk in ast_subst._SUBST_LEAF_KINDS:
                                    continue
                                for _jkk, _jvv in _jn.items():
                                    if _jkk not in ast_subst._SUBST_SKIP_KEYS and isinstance(_jvv, synth_ir.AST_CONTAINER_TYPES):
                                        _j_stk.append(_jvv)
                            else:
                                for _jit in _jn:
                                    if isinstance(_jit, synth_ir.AST_CONTAINER_TYPES):
                                        _j_stk.append(_jit)
                    _hoist_cm = None
                    _hoist_pt = None
                    _hoist_ucm = None
                    if not scalar_env:
                        _hoist_cm = ast_decl._strip_shadow(const_map, _body_shadow) or {}
                        _hoist_pt = dict(ast_decl._strip_shadow(param_types, _body_shadow) or {})
                        if _lv_type is not None:
                            _hoist_pt[loop_var] = _lv_type
                        elif loop_var in _hdr_decls:
                            _hoist_pt.pop(loop_var, None)
                        _hoist_ucm = ast_subst._strip_shadow_unroll(unroll_const_map, _body_shadow)
                    _fast_if = None
                    if (not scalar_env and proc_const is None and not _body_has_jump
                            and not _opt_iters and _hoist_cm is not None
                            and isinstance(body, synth_ir.AST_NODE_TYPES)
                            and body.get("kind") == "ConditionalStatement"
                            and body.get("elseClause") is None):
                        _fp_pnode = body.get("predicate")
                        _fp_conds = _fp_pnode.get("conditions") if isinstance(_fp_pnode, synth_ir.AST_NODE_TYPES) and _fp_pnode.get("kind") == "ConditionalPredicate" else None
                        if (isinstance(_fp_conds, list) and len(_fp_conds) == 1
                                and isinstance(_fp_conds[0], synth_ir.AST_NODE_TYPES)
                                and _fp_conds[0].get("kind") in ("", "ConditionalPattern")
                                and _fp_conds[0].get("matchesClause") is None
                                and set(_fp_conds[0].keys()) <= {"kind", "expr"}
                                and isinstance(_fp_conds[0].get("expr"), synth_ir.AST_NODE_TYPES)):
                            _fp_stmt = body.get("statement")
                            if isinstance(_fp_stmt, synth_ir.AST_NODE_TYPES) and _fp_stmt.get("kind") == "ExpressionStatement":
                                _fp_stmt = _fp_stmt.get("expr")
                            if isinstance(_fp_stmt, synth_ir.AST_NODE_TYPES) and _fp_stmt.get("kind") == "AssignmentExpression":
                                _fp_op = _fp_stmt.get("operator", "")
                                _fp_ot = _fp_stmt.get("operatorToken")
                                if isinstance(_fp_ot, dict) and _fp_ot.get("text"):
                                    _fp_op = _fp_ot["text"]
                                _fp_lhs = _fp_stmt.get("left")
                                _fp_rhs = _fp_stmt.get("right")
                                _fp_pexpr = _fp_conds[0]["expr"]
                                if (_fp_op != "<=" and "Nonblocking" not in _fp_op
                                        and isinstance(_fp_lhs, synth_ir.AST_NODE_TYPES)
                                        and _fp_lhs.get("kind") not in ("ConcatenationExpression", "ParenthesizedExpression")
                                        and isinstance(_fp_rhs, synth_ir.AST_NODE_TYPES)
                                        and not ast_loops._has_side_effect_expr(_fp_pexpr)
                                        and not ast_loops._has_side_effect_expr(_fp_lhs)
                                        and not ast_loops._has_side_effect_expr(_fp_rhs)):
                                    _fast_if = (_fp_pexpr, _fp_lhs, _fp_rhs)
                    if _fast_if is not None:
                        _fp_pred, _fp_lhs, _fp_rhs = _fast_if

                        def _is_const_bit_sel_of_lv(_n):
                            if not isinstance(_n, synth_ir.AST_NODE_TYPES) or _n.get("kind") != "ArtificialExprSelect":
                                return None
                            _be = _n.get("expr")
                            if (not isinstance(_be, synth_ir.AST_NODE_TYPES)
                                    or "__orig_src" in _be
                                    or "__folded_sym" in _be):
                                return None
                            _bi = ast_decl._fast_plain_lit_info(_be)
                            if _bi is None:
                                return None
                            _sels = _n.get("selectors")
                            if not (isinstance(_sels, list) and len(_sels) == 1
                                    and isinstance(_sels[0], synth_ir.AST_NODE_TYPES)
                                    and _sels[0].get("kind") == "ElementSelect"):
                                return None
                            _sel = _sels[0].get("selector")
                            if not (isinstance(_sel, dict) and _sel.get("kind") == "BitSelect"):
                                return None
                            _se = _sel.get("expr")
                            if (isinstance(_se, synth_ir.AST_NODE_TYPES) and _se.get("kind") == "IdentifierName"
                                    and isinstance(_se.get("identifier"), dict)
                                    and _se["identifier"].get("text") == loop_var):
                                _bval, _bw, _ = _bi
                                if _bw is not None and _bw > 0:
                                    _bu = (_bval & ((1 << _bw) - 1)) if _bval < 0 else _bval
                                    return (_bu, _bw)
                            return None

                        def _extract_mask_bit_info(_node):
                            if not isinstance(_node, synth_ir.AST_NODE_TYPES):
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
                                        if isinstance(_it, synth_ir.AST_CONTAINER_TYPES):
                                            _stk.append(_it)
                                    continue
                                if not isinstance(_cur, synth_ir.AST_NODE_TYPES):
                                    continue
                                _ck = _cur.get("kind", "")
                                if _ck in ast_decl._RANGE_SELECT_KINDS:
                                    return True
                                if _ck == "ArtificialExprSelect":
                                    if ast_decl._fast_plain_lit_info(_cur.get("expr")) is not None:
                                        _asels = _cur.get("selectors")
                                        if (isinstance(_asels, list) and len(_asels) == 1
                                                and isinstance(_asels[0], synth_ir.AST_NODE_TYPES)
                                                and _asels[0].get("kind") == "ElementSelect"):
                                            _asel = _asels[0].get("selector")
                                            if isinstance(_asel, dict) and _asel.get("kind") == "BitSelect":
                                                _abe = _asel.get("expr")
                                                if isinstance(_abe, synth_ir.AST_NODE_TYPES) and (
                                                    ast_decl._is_canon_int_lit(_abe)
                                                    or (_abe.get("kind") == "IdentifierName"
                                                        and isinstance(_abe.get("identifier"), dict)
                                                        and _abe["identifier"].get("text") == loop_var)
                                                ):
                                                    continue
                                    return True
                                if _ck == "BitSelect":
                                    _be = _cur.get("expr")
                                    if isinstance(_be, synth_ir.AST_NODE_TYPES):
                                        if ast_decl._is_canon_int_lit(_be):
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
                                    if _kk not in ast_subst._FOLD_SKIP_KEYS and isinstance(_vv, synth_ir.AST_CONTAINER_TYPES):
                                        _stk.append(_vv)
                            return False

                        _mask_info = None
                        if (_fp_pred.get("kind") in ("LogicalAndExpression", "BinaryExpression")
                                and isinstance(_fp_pred.get("operatorToken"), synth_ir.AST_NODE_TYPES)
                                and _fp_pred["operatorToken"].get("text") == "&&"):
                            _ml = _fp_pred.get("left")
                            _mr = _fp_pred.get("right")
                            _mi_r = _extract_mask_bit_info(_mr)
                            if (_mi_r is not None and isinstance(_ml, synth_ir.AST_NODE_TYPES)
                                    and _ml.get("kind") in ast_decl._ONE_BIT_LOGICAL_KINDS):
                                _mask_info = (_mi_r[0], _mi_r[1], _mi_r[2], _ml)
                            else:
                                _mi_l = _extract_mask_bit_info(_ml)
                                if (_mi_l is not None and isinstance(_mr, synth_ir.AST_NODE_TYPES)
                                        and _mr.get("kind") in ast_decl._ONE_BIT_LOGICAL_KINDS):
                                    _mask_info = (_mi_l[0], _mi_l[1], _mi_l[2], _mr)
                        _eff_fp_pred = _mask_info[3] if _mask_info is not None else _fp_pred
                        _pred_tids = ast_subst._collect_var_subtree_ids(_eff_fp_pred, {loop_var}, nonfold_ids=_loop_nf) if len(_run_vals) > 1 else None
                        _lhs_tids = ast_subst._collect_var_subtree_ids(_fp_lhs, {loop_var}, nonfold_ids=_loop_nf) if len(_run_vals) > 1 else None
                        _rhs_tids = ast_subst._collect_var_subtree_ids(_fp_rhs, {loop_var}, nonfold_ids=_loop_nf) if len(_run_vals) > 1 else None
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
                                    _pred_tids = ast_subst._collect_var_subtree_ids(_eff_fp_pred, {loop_var}, nonfold_ids=_loop_nf) if len(_run_vals) > 1 else None
                                    _pred_nf = _subtree_needs_fold(_eff_fp_pred)
                            _fast_cm[loop_var] = i
                            _sub_map = {loop_var: ast_decl._typed_int_literal_node(i, _lv_type)}
                            sub_pred = ast_subst._substitute_idents(
                                _eff_fp_pred, _sub_map, nonfold_ids=_loop_nf,
                                _has_brk_keys=False, cow=True, target_ids=_pred_tids, _has_sub_keys=False,
                            )
                            if _pred_nf:
                                sub_pred = ast_subst._fold_const_selects(sub_pred, _fast_cm, _hoist_pt)
                            _sp_k = sub_pred.get("kind", "")
                            if _sp_k == "IntegerLiteralExpression" and isinstance(sub_pred.get("literal"), dict) and sub_pred["literal"].get("text") in ("0", "1'd0"):
                                cv = 0
                            elif _sp_k == "LogicalAndExpression":
                                _sl = sub_pred.get("left")
                                _sr = sub_pred.get("right")
                                if ((isinstance(_sl, dict) and _sl.get("kind") == "IntegerLiteralExpression" and isinstance(_sl.get("literal"), dict) and _sl["literal"].get("text") in ("0", "1'd0"))
                                        or (isinstance(_sr, dict) and _sr.get("kind") == "IntegerLiteralExpression" and isinstance(_sr.get("literal"), dict) and _sr["literal"].get("text") in ("0", "1'd0"))):
                                    cv = 0
                                elif (isinstance(_sl, synth_ir.AST_NODE_TYPES) and isinstance(_sr, synth_ir.AST_NODE_TYPES)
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
                            sub_lhs = ast_subst._substitute_idents(
                                _fp_lhs, _sub_map, nonfold_ids=_loop_nf,
                                _has_brk_keys=False, cow=True, target_ids=_lhs_tids, _has_sub_keys=False,
                            )
                            sub_rhs = ast_subst._substitute_idents(
                                _fp_rhs, _sub_map, nonfold_ids=_loop_nf,
                                _has_brk_keys=False, cow=True, target_ids=_rhs_tids, _has_sub_keys=False,
                            )
                            if _lhs_nf:
                                sub_lhs = ast_subst._fold_const_selects(sub_lhs, _fast_cm, _hoist_pt)
                            if _rhs_nf:
                                sub_rhs = ast_subst._fold_const_selects(sub_rhs, _fast_cm, _hoist_pt)
                            if cv is not None and cv != 0:
                                eff_conds = active_conds
                                iter_ucm = ast_subst._bind_unroll_var(_hoist_ucm, loop_var, i) if _psym_active else None
                            else:
                                eff_conds = active_conds + [sub_pred]
                                iter_ucm = ast_subst._bind_unroll_var(_hoist_ucm, loop_var, i) if _psym_active else None
                                if _psym_active:
                                    ast_subst._record_param_sym_reads(sub_pred, _fast_cm, iter_ucm)
                            if sub_lhs.get("kind") in ("IdentifierName", "IdentifierSelectName"):
                                _nm_lhs = get_node_name(sub_lhs)
                                _lhs_sigs = (_nm_lhs,) if _nm_lhs else ()
                            else:
                                _lhs_sigs = extract_signals(sub_lhs)
                            for lhs_name in _lhs_sigs:
                                _rhs_eff = _wrap_dyn_write_rhs(sub_rhs, sub_lhs, lhs_name, _fast_cm)
                                if _psym_active:
                                    ast_subst._record_param_sym_lhs(lhs_name, _rhs_eff, _fast_cm, iter_ucm, is_ff=False, lhs_node=sub_lhs)
                                ast_subst._register_assignment_expand(lhs_name, _rhs_eff, local_map, eff_conds, is_ff=False)
                            n += 1
                    else:
                        for _li_idx, i in enumerate(_run_vals):
                            fo4_state._LOOP_JUMP_STACK[-1][0].clear()
                            _is_opt = i in _opt_iters
                            if _is_opt and not _poisoned_opt:
                                ast_inline._poison_modified_scalars(body, scalar_env, func_map=func_map)
                                _poisoned_opt = True
                            if _hoist_cm is not None and not scalar_env:
                                iter_cm = {**_hoist_cm, loop_var: i}
                                iter_pt = _hoist_pt
                                iter_ucm = ast_subst._bind_unroll_var(_hoist_ucm, loop_var, i)
                            else:
                                iter_cm = dict(ast_decl._strip_shadow(const_map, _body_shadow) or {})
                                _cur_scalars = {sn: sv for sn, sv in scalar_env.items() if isinstance(sv, int)}
                                iter_cm.update(_cur_scalars)
                                iter_cm[loop_var] = i
                                iter_ucm = ast_subst._bind_unroll_var(
                                    ast_subst._merge_unroll_dict(
                                        ast_subst._strip_shadow_unroll(unroll_const_map, _body_shadow),
                                        _cur_scalars,
                                    ),
                                    loop_var,
                                    i,
                                )
                                iter_pt = dict(ast_decl._strip_shadow(param_types, _body_shadow) or {})
                                if _lv_type is not None:
                                    iter_pt[loop_var] = _lv_type
                                elif loop_var in _hdr_decls:
                                    iter_pt.pop(loop_var, None)
                            # Substitute ONLY loop_var across the body so mutable tracked
                            # scalars (e.g. `idx++`) remain writable identifiers.
                            subst_body = ast_subst._substitute_idents(
                                body, {loop_var: ast_decl._typed_int_literal_node(i, _lv_type)},
                                nonfold_ids=_loop_nf, _has_brk_keys=False, cow=True,
                                target_ids=_loop_tids, _has_sub_keys=False,
                            )
                            iter_saved = {}
                            iter_pc_saved = {} if proc_const is not None else None
                            _pre_opt_pc = dict(proc_const) if (_is_opt and proc_const is not None) else None
                            with (fo4_state.DepthScope(fo4_state._OPTIONAL_WRITE_DEPTH) if _is_opt else fo4_state.NOOP_SCOPE):
                                try:
                                    _walk_const_for_item(subst_body, local_map, active_conds, func_map, iter_cm, scalar_env, scalar_decls,
                                                         param_types=iter_pt, scalar_ptypes=scalar_ptypes,
                                                         shadow_decls=set(_body_shadow), block_saved=iter_saved,
                                                         fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                                         unroll_const_map=iter_ucm,
                                                         fn_unroll_const_map=fn_unroll_const_map,
                                                         proc_const=proc_const, pc_saved=iter_pc_saved)
                                    if (_body_has_jump
                                            and isinstance(subst_body, synth_ir.AST_NODE_TYPES)
                                            and subst_body.get("kind") in ("ConditionalStatement", "CaseStatement")):
                                        _, _bp = ast_loops._extract_jump_preds(subst_body, iter_cm, iter_pt)
                                        if _bp:
                                            fo4_state._LOOP_JUMP_STACK[-1][1].extend(_bp)
                                finally:
                                    ast_subst._restore_scalar_locals(iter_saved, scalar_env, scalar_decls, scalar_ptypes)
                                    if proc_const is not None and iter_pc_saved:
                                        for _pnm, (_had_p, _old_p) in iter_pc_saved.items():
                                            if _had_p:
                                                proc_const[_pnm] = _old_p
                                            else:
                                                proc_const.pop(_pnm, None)
                                    if _pre_opt_pc is not None:
                                        ast_loops._merge_proc_const(proc_const, [_pre_opt_pc, proc_const])
                            n += 1
                    if proc_const is not None and loop_var not in _hdr_decls:
                        proc_const[loop_var] = None
                    if _run_capped:
                        _lhs_names = ast_loops._loop_body_lhs_names(body)
                        _stop_r = item.get("stopExpr", {}).get("right") if isinstance(item.get("stopExpr"), synth_ir.AST_NODE_TYPES) else None
                        _site = ast_loops._report_unroll_cap("for-loop", loop_var, init_val,
                                                   _stop_r, bound, cmp_op, step, n, _lhs_names)
                        _base_names = {_nm.split('[', 1)[0] for _nm in _lhs_names}
                        for _mk, _mv in local_map.items():
                            if isinstance(_mv, synth_ir.AST_NODE_TYPES) and _mk.split('[', 1)[0] in _base_names:
                                ast_subst._mark_proc_dirty(_mk)
                                local_map[_mk] = synth_ir.with_fields(_mv, {"__capped": _site})
                return
            ast_inline._poison_modified_scalars(item, scalar_env, func_map=func_map)
            walk_json_for_assignments(item, local_map, active_conds, func_map, hdr_cm, param_types=hdr_pt,
                                      fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                      unroll_const_map=hdr_ucm, proc_const=proc_const)
            return
        finally:
            ast_subst._restore_scalar_locals(for_hdr_saved, scalar_env, scalar_decls, scalar_ptypes)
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
        _eff_cm = dict(ast_decl._strip_shadow(const_map, shadow_decls) or {})
        _eff_pt = dict(ast_decl._strip_shadow(param_types, shadow_decls) or {})
        _scalar_ints = {sn: sv for sn, sv in scalar_env.items() if isinstance(sv, int)}
        for sn, sv in _scalar_ints.items():
            _eff_cm[sn] = sv
            if sn in scalar_ptypes:
                _eff_pt[sn] = scalar_ptypes[sn]
        _eff_ucm = ast_subst._merge_unroll_dict(ast_subst._strip_shadow_unroll(unroll_const_map, shadow_decls), _scalar_ints)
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
                _b_decls = ast_decl._loop_body_decl_names(_lbody)
                if (ast_loops._stmt_can_use_while_ssa(_lbody)
                        and not any(ast_loops._stmt_writes_var(_lbody, _sn) for _sn in scalar_decls)):
                    _sm = {
                        _sn: ast_decl._typed_int_literal_node(_sv, scalar_ptypes.get(_sn))
                        for _sn, _sv in _scalar_ints.items()
                    }
                    _rep_body = ast_subst._substitute_idents(_lbody, _sm) if _sm else _lbody
                    _ssa_ok = ast_inline._unroll_while_via_ssa(
                        [_rep_body] * _limit, local_map, active_conds, func_map,
                        _eff_cm, _eff_pt, _eff_ucm,
                        fn_const_map, fn_param_types, fn_unroll_const_map,
                        _b_decls,
                    )
                    if _ssa_ok:
                        ast_inline._poison_proc_const(_lbody, proc_const, func_map=func_map)
                        if _run_capped:
                            _lhs_names = ast_loops._loop_body_lhs_names(_lbody)
                            _site = ast_loops._report_unroll_cap("behavioral-repeat", "repeat", 0,
                                                       item.get("expr"), _cnt_v, "<", 1, _limit, _lhs_names)
                            _base_names = {_nm.split("[", 1)[0] for _nm in _lhs_names}
                            for _mk, _mv in local_map.items():
                                if isinstance(_mv, synth_ir.AST_NODE_TYPES) and _mk.split("[", 1)[0] in _base_names:
                                    ast_subst._mark_proc_dirty(_mk)
                                    local_map[_mk] = synth_ir.with_fields(_mv, {"__capped": _site})
                        return
                with fo4_state.CompositeScope(
                    fo4_state.DepthScope(fo4_state._FOR_LOOP_DEPTH),
                    lambda: fo4_state.StackFrameScope(fo4_state._LOOP_ACC_FLAGS_STACK, ast_loops._analyze_loop_body_accum(_lbody)),
                    fo4_state.StackFrameScope(fo4_state._LOOP_JUMP_STACK, [[], []]),
                ):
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
                        ast_subst._restore_scalar_locals(_iter_saved, scalar_env, scalar_decls, scalar_ptypes)
                        if proc_const is not None and _iter_pc_saved:
                            for _pnm, (_had_p, _old_p) in _iter_pc_saved.items():
                                if _had_p:
                                    proc_const[_pnm] = _old_p
                                else:
                                    proc_const.pop(_pnm, None)
                    if _run_capped:
                        _lhs_names = ast_loops._loop_body_lhs_names(_lbody)
                        _site = ast_loops._report_unroll_cap("behavioral-repeat", "repeat", 0,
                                                   item.get("expr"), _cnt_v, "<", 1, _limit, _lhs_names)
                        _base_names = {_nm.split("[", 1)[0] for _nm in _lhs_names}
                        for _mk, _mv in local_map.items():
                            if isinstance(_mv, synth_ir.AST_NODE_TYPES) and _mk.split("[", 1)[0] in _base_names:
                                ast_subst._mark_proc_dirty(_mk)
                                local_map[_mk] = synth_ir.with_fields(_mv, {"__capped": _site})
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
                if not isinstance(_lv_v, synth_ir.AST_NODE_TYPES) or _lv_v.get("__uninit_decl"):
                    return None
                if _lv_v.get("kind") in ("ArtificialMux", "ArtificialCoverMax", "LoopBreak"):
                    return None
                return _eval_const_int(_lv_v, _wl_cm)
            _wlv, _winit, _wbnd, _wcmp, _wstep, _wsi, _wrsn = ast_loops._extract_while_bounds(
                item, _cf_wl_init, _wl_cm, is_do_while=_is_dw,
            )
            if _wlv is not None and _winit is not None and _wbnd is not None and _wstep is not None and _wrsn is None:
                _wvals, _wcapped, _wfinal = ast_loops._compute_while_run_vals(
                    _winit, _wbnd, _wcmp, _wstep, fo4_state._UNROLL_CAP, is_do_while=_is_dw,
                )
                _wtype = scalar_ptypes.get(_wlv)
                _b_decls = ast_decl._loop_body_decl_names(_lbody)
                if (ast_loops._stmt_can_use_while_ssa(_lbody)
                        and not any(ast_loops._stmt_writes_var(_lbody, _sn) for _sn in scalar_decls if _sn != _wlv)):
                    _sm = {
                        _sn: ast_decl._typed_int_literal_node(_sv, scalar_ptypes.get(_sn))
                        for _sn, _sv in _scalar_ints.items()
                        if _sn != _wlv
                    }
                    _sub_body = ast_subst._substitute_idents(_lbody, _sm) if _sm else _lbody
                    _iter_stmts = [
                        ast_loops._build_while_iter_stmt(_sub_body, _wlv, _wi, _wstep, _wsi, _wtype)
                        for _wi in _wvals
                    ]
                    _ssa_ok = ast_inline._unroll_while_via_ssa(
                        _iter_stmts, local_map, active_conds, func_map,
                        _eff_cm, _eff_pt, _eff_ucm,
                        fn_const_map, fn_param_types, fn_unroll_const_map,
                        _b_decls, loop_var=_wlv,
                    )
                    if _ssa_ok:
                        ast_inline._poison_proc_const(_lbody, proc_const, func_map=func_map)
                        if not _wcapped and "break" not in ast_loops._stmt_jump_kinds(_lbody):
                            if proc_const is not None:
                                proc_const[_wlv] = _wfinal
                            if _wlv in scalar_decls:
                                scalar_env[_wlv] = _wfinal
                            elif not active_conds and fo4_state._COND_ELSE_DEPTH[0] == 0:
                                local_map[_wlv] = ast_decl._typed_int_literal_node(_wfinal, _wtype)
                            else:
                                ast_subst.register_assignment(_wlv, ast_decl._typed_int_literal_node(_wfinal, _wtype), local_map, active_conds)
                        else:
                            if proc_const is not None:
                                proc_const[_wlv] = None
                            if _wlv in scalar_decls:
                                scalar_env[_wlv] = None
                            if _wcapped:
                                _lhs_names = ast_loops._loop_body_lhs_names(_lbody)
                                _site = ast_loops._report_unroll_cap("behavioral-while", _wlv, _winit,
                                                           item.get("expr"), _wbnd, _wcmp, _wstep, len(_wvals), _lhs_names)
                                _base_names = {_nm.split("[", 1)[0] for _nm in _lhs_names}
                                for _mk, _mv in local_map.items():
                                    if isinstance(_mv, synth_ir.AST_NODE_TYPES) and _mk.split("[", 1)[0] in _base_names:
                                        ast_subst._mark_proc_dirty(_mk)
                                        local_map[_mk] = synth_ir.with_fields(_mv, {"__capped": _site})
                        return
                _saw_brk = False
                with fo4_state.CompositeScope(
                    fo4_state.DepthScope(fo4_state._FOR_LOOP_DEPTH),
                    lambda: fo4_state.StackFrameScope(fo4_state._LOOP_ACC_FLAGS_STACK, ast_loops._analyze_loop_body_accum(_lbody)),
                    fo4_state.StackFrameScope(fo4_state._LOOP_JUMP_STACK, [[], []]),
                ):
                    for _wi in _wvals:
                        fo4_state._LOOP_JUMP_STACK[-1][0].clear()
                        _wb_sub = ast_loops._build_while_iter_stmt(_lbody, _wlv, _wi, _wstep, _wsi, _wtype)
                        _iter_cm = dict(_eff_cm)
                        _iter_cm[_wlv] = _wi
                        _iter_ucm = ast_subst._bind_unroll_var(_eff_ucm, _wlv, _wi)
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
                        ast_subst._restore_scalar_locals(_iter_saved, scalar_env, scalar_decls, scalar_ptypes)
                        if proc_const is not None and _iter_pc_saved:
                            for _pnm, (_had_p, _old_p) in _iter_pc_saved.items():
                                if _had_p:
                                    proc_const[_pnm] = _old_p
                                else:
                                    proc_const.pop(_pnm, None)
                    ast_inline._poison_proc_const(_lbody, proc_const, func_map=func_map)
                    if not _saw_brk and not _wcapped:
                        if proc_const is not None:
                            proc_const[_wlv] = _wfinal
                        if _wlv in scalar_decls:
                            scalar_env[_wlv] = _wfinal
                        elif not active_conds and fo4_state._COND_ELSE_DEPTH[0] == 0:
                            local_map[_wlv] = ast_decl._typed_int_literal_node(_wfinal, _wtype)
                        else:
                            ast_subst.register_assignment(_wlv, ast_decl._typed_int_literal_node(_wfinal, _wtype), local_map, active_conds)
                    else:
                        if proc_const is not None:
                            proc_const[_wlv] = None
                        if _wlv in scalar_decls:
                            scalar_env[_wlv] = None
                    if _wcapped:
                        _lhs_names = ast_loops._loop_body_lhs_names(_lbody)
                        _site = ast_loops._report_unroll_cap("behavioral-while", _wlv, _winit,
                                                   item.get("expr"), _wbnd, _wcmp, _wstep, len(_wvals), _lhs_names)
                        _base_names = {_nm.split("[", 1)[0] for _nm in _lhs_names}
                        for _mk, _mv in local_map.items():
                            if isinstance(_mv, synth_ir.AST_NODE_TYPES) and _mk.split("[", 1)[0] in _base_names:
                                ast_subst._mark_proc_dirty(_mk)
                                local_map[_mk] = synth_ir.with_fields(_mv, {"__capped": _site})
                return
        ast_inline._poison_modified_scalars(item, scalar_env, func_map=func_map)
        walk_json_for_assignments(item, local_map, active_conds, func_map, _eff_cm, param_types=_eff_pt,
                                  fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                  fn_unroll_const_map=fn_unroll_const_map, unroll_const_map=_eff_ucm,
                                  proc_const=proc_const)
        return
    if k in ("AssignmentExpression", "NonblockingAssignmentExpression") or k in ast_subst._COMPOUND_ASSIGN_OPS:
        lhs_name_pc = extract_single_name(item.get("left"))
        lhs_base = ast_subst._scalar_base_name(lhs_name_pc)
        eff_cm = dict(ast_decl._strip_shadow(const_map, shadow_decls) or {})
        eff_pt = dict(ast_decl._strip_shadow(param_types, shadow_decls) or {})
        subst_map = {}
        for sn, sv in scalar_env.items():
            if isinstance(sv, int):
                eff_cm[sn] = sv
                if sn in scalar_ptypes:
                    eff_pt[sn] = scalar_ptypes[sn]
                if sn != lhs_base:
                    subst_map[sn] = ast_decl._typed_int_literal_node(sv, scalar_ptypes.get(sn))
        if proc_const is not None:
            if k == "AssignmentExpression" and lhs_name_pc and "[" not in lhs_name_pc and "." not in lhs_name_pc:
                ast_inline._poison_proc_const(item.get("right"), proc_const, func_map=func_map)
                _val_pc = _eval_const_int(item.get("right"), eff_cm)
                proc_const[lhs_name_pc] = _val_pc if (isinstance(_val_pc, int) and not isinstance(_val_pc, bool)) else None
            else:
                ast_inline._poison_proc_const(item, proc_const, func_map=func_map)
        ast_inline._poison_modified_scalars(item.get("left"), scalar_env, func_map=func_map)
        ast_inline._poison_modified_scalars(item.get("right"), scalar_env, func_map=func_map)
        for _bn in ast_subst._lhs_written_bases(item.get("left")):
            if _bn in scalar_decls:
                scalar_env[_bn] = None
        rewritten = dict(item)
        if "left" in item:
            rewritten["left"] = ast_subst._fold_const_selects(item["left"], eff_cm, eff_pt)
        if "right" in item:
            rhs_sub = ast_subst._substitute_idents(item["right"], subst_map) if subst_map else item["right"]
            rewritten["right"] = ast_subst._fold_const_selects(rhs_sub, eff_cm, eff_pt)
        _call_cm = ast_decl._strip_shadow(const_map, scalar_decls | shadow_decls) or {}
        _call_pt = ast_decl._strip_shadow(param_types, scalar_decls | shadow_decls)
        _call_ucm = ast_subst._strip_shadow_unroll(unroll_const_map, scalar_decls | shadow_decls)
        walk_json_for_assignments(rewritten, local_map, active_conds, func_map, _call_cm, param_types=_call_pt,
                                  fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                  unroll_const_map=_call_ucm)
        return
    ast_inline._poison_modified_scalars(item, scalar_env, func_map=func_map)
    _fb_cm = ast_decl._strip_shadow(const_map, shadow_decls) or {}
    _fb_pt = ast_decl._strip_shadow(param_types, shadow_decls)
    _fb_ucm = ast_subst._strip_shadow_unroll(unroll_const_map, shadow_decls)
    walk_json_for_assignments(item, local_map, active_conds, func_map, _fb_cm, param_types=_fb_pt,
                              fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                              unroll_const_map=_fb_ucm, proc_const=proc_const)


def _extract_dyn_write_part_sels(lhs_node, lhs_name, const_map):
    """Return (dyn_base_exprs, target_base) for dynamic +:/-: or 2-D bit-write LHS selects."""
    if not isinstance(lhs_node, synth_ir.AST_NODE_TYPES) or not lhs_name:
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
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
            continue
        if not isinstance(cur, synth_ir.AST_NODE_TYPES):
            continue
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        ck = cur.get("kind", "")
        if ck in ("AscendingRangeSelect", "DescendingRangeSelect"):
            lp = cur.get("left")
            if isinstance(lp, synth_ir.AST_NODE_TYPES) and _eval_const_int(lp, const_map) is None:
                dyn_sels.append(lp)
        elif ck in ("ElementSelect", "BitSelect"):
            inner = cur.get("selector") or cur.get("expr")
            if isinstance(inner, synth_ir.AST_NODE_TYPES) and inner.get("kind") in (
                "AscendingRangeSelect", "DescendingRangeSelect",
            ):
                stack.append(inner)
        elif ck == "IdentifierSelectName":
            sels = cur.get("selectors")
            if isinstance(sels, list):
                stack.append(sels)
        elif ck == "ElementSelectExpression":
            sel = cur.get("selector")
            if isinstance(sel, synth_ir.AST_NODE_TYPES) and sel.get("kind") in (
                "ElementSelect", "BitSelect", "AscendingRangeSelect", "DescendingRangeSelect",
            ):
                stack.append(sel)
            base_n = cur.get("left") or cur.get("value") or cur.get("expr")
            if isinstance(base_n, synth_ir.AST_NODE_TYPES):
                stack.append(base_n)
        elif ck in ("ScopedName", "ClassScopedName"):
            for sk in ("right", "left"):
                sn = cur.get(sk)
                if isinstance(sn, synth_ir.AST_NODE_TYPES):
                    stack.append(sn)
        elif ck == "MemberAccessExpression":
            bn = cur.get("value") or cur.get("expression") or cur.get("expr") or cur.get("left")
            if isinstance(bn, synth_ir.AST_NODE_TYPES):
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
                        while isinstance(_unw, synth_ir.AST_NODE_TYPES) and _unw.get("kind") in (
                            "MemberAccessExpression", "ScopedName", "ClassScopedName",
                        ):
                            _uk = _unw.get("kind")
                            if _uk == "MemberAccessExpression":
                                _unw = _unw.get("right") or _unw.get("name") or _unw.get("member") or _unw.get("value")
                            else:
                                _unw = _unw.get("right") or _unw.get("left")
                        _raw_sel = None
                        if isinstance(_unw, synth_ir.AST_NODE_TYPES):
                            _uk = _unw.get("kind", "")
                            if _uk == "IdentifierSelectName":
                                _slist = [s for s in (_unw.get("selectors") or ()) if isinstance(s, synth_ir.AST_NODE_TYPES)]
                                if _slist:
                                    _raw_sel = _slist[-1]
                            elif _uk == "ElementSelectExpression":
                                _raw_sel = _unw.get("selector")
                        _sel_expr = _raw_sel
                        if isinstance(_sel_expr, dict) and _sel_expr.get("kind") == "ElementSelect":
                            _sel_expr = _sel_expr.get("selector")
                        if isinstance(_sel_expr, dict) and _sel_expr.get("kind") == "BitSelect":
                            _sel_expr = _sel_expr.get("expr")
                        if (isinstance(_sel_expr, synth_ir.AST_NODE_TYPES)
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
    if (not isinstance(lhs_node, synth_ir.AST_NODE_TYPES) or not lhs_name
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
        if not isinstance(n, synth_ir.AST_NODE_TYPES):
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
            if isinstance(sel, synth_ir.AST_NODE_TYPES):
                all_sels.append(sel)
        elif nk == "IdentifierSelectName":
            for s in (n.get("selectors") or ()):
                if isinstance(s, synth_ir.AST_NODE_TYPES):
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
        if (isinstance(cur, synth_ir.AST_NODE_TYPES)
                and cur.get("kind") not in (
                    "SimpleRangeSelect", "RangeSelect",
                    "AscendingRangeSelect", "DescendingRangeSelect",
                )
                and _eval_const_int(cur, const_map) is None):
            dyn_sels.append(cur)
    return (dyn_sels, parent_name) if dyn_sels else ([], "")


def _wrap_dyn_write_rhs(rhs_node, lhs_node, lhs_name, const_map):
    if not isinstance(rhs_node, synth_ir.AST_NODE_TYPES):
        return rhs_node
    dyn_sels, target_base = _extract_dyn_write_part_sels(lhs_node, lhs_name, const_map)
    if dyn_sels:
        return synth_ir.ArtificialDynWriteSel(
            provenance=synth_ir.Provenance.DYN_PART_WRITE,
            expr=rhs_node,
            selectors=dyn_sels,
            target_base=target_base,
        )
    elem_sels, parent_base = _extract_dyn_elem_fixed_bit_sels(lhs_node, lhs_name, const_map)
    if elem_sels:
        return synth_ir.ArtificialDynWriteSel(
            provenance=synth_ir.Provenance.DYN_ELEM_WRITE,
            expr=rhs_node,
            selectors=elem_sels,
            target_base=parent_base,
            mux_width=2,
            dyn_elem_decode=True,
        )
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

    if not isinstance(json_node, synth_ir.AST_NODE_TYPES):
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
    if not kind or kind in ast_subst._SUBST_LEAF_KINDS:
        return
    if kind == "ModuleDeclaration" and param_types is None:
        param_types = ast_decl.extract_param_types(json_node, const_map)
    if fn_const_map is None:
        fn_const_map = const_map
        if fn_param_types is None:
            fn_param_types = param_types
        if fn_unroll_const_map is None:
            fn_unroll_const_map = unroll_const_map

    if (kind == "SequentialBlockStatement"
            and fo4_state._FOR_LOOP_DEPTH[0] == 0
            and ast_subst._block_has_const_for_features(json_node)):
        _scalar_env = {}
        _scalar_decls = set()
        _walk_const_for_item(json_node, local_map, active_conds, func_map, const_map, _scalar_env, _scalar_decls,
                             param_types=param_types, fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                             unroll_const_map=unroll_const_map, proc_const=proc_const)
        return

    if kind == "SequentialBlockStatement":
        _blk_items = json_node.get("items") or ()
        _blk_imp_v, _blk_non_imp = ast_decl._resolve_block_pkg_import_params(_blk_items)
        _blk_lp_vals = {}
        _blk_lp_types = {}
        _blk_tds = []
        cur_cm = const_map
        cur_pt = param_types
        cur_ucm = unroll_const_map
        _seq_pc_saved = {} if proc_const is not None else None
        try:
            for _sub in _blk_items:
                if isinstance(_sub, synth_ir.AST_NODE_TYPES):
                    if _sub.get("kind") == "PackageImportDeclaration":
                        cur_cm, cur_pt, cur_ucm, _, _ = ast_subst._apply_seq_pkg_import(
                            _sub, _blk_imp_v, _blk_non_imp, _blk_lp_vals, _blk_lp_types,
                            cur_cm, cur_pt, cur_ucm, proc_const, _seq_pc_saved,
                        )
                        continue
                    _dn = ast_decl._direct_block_decl_names(_sub)
                    if _dn:
                        cur_cm = ast_decl._strip_shadow(cur_cm, _dn) or {}
                        cur_pt = ast_decl._strip_shadow(cur_pt, _dn)
                        cur_ucm = ast_subst._strip_shadow_unroll(cur_ucm, _dn)
                        if proc_const is not None:
                            for _dnm in _dn:
                                if _dnm != "*" and _dnm not in _seq_pc_saved:
                                    _seq_pc_saved[_dnm] = (_dnm in proc_const, proc_const.get(_dnm))
                                if _dnm != "*":
                                    proc_const.pop(_dnm, None)
                    if _sub.get("kind") == "TypedefDeclaration":
                        _tn = ((_sub.get("name") or {}).get("text")) or ""
                        _ty = _sub.get("type")
                        if _tn and isinstance(_ty, synth_ir.AST_NODE_TYPES):
                            _blk_tds.append((_tn, _ty, len(_sub.get("dimensions") or [])))
                        _td_bits = ast_decl._block_typedef_bits_map(_blk_tds, cur_cm)
                        if _td_bits:
                            cur_cm = {**(cur_cm or {}), **_td_bits}
                            if cur_ucm is not None:
                                cur_ucm = ast_subst._merge_unroll_dict(cur_ucm, _td_bits)
                        continue
                    if _sub.get("kind") == "ParameterDeclarationStatement":
                        _lp_pt = {}
                        _lp_v, _ = ast_decl._eval_block_lps_with_bits(
                            ast_decl._w31_scope_lps_typed([_sub]), _blk_tds, cur_cm,
                            out_types=_lp_pt, param_types=cur_pt,
                        )
                        if _lp_v:
                            _blk_lp_vals.update(_lp_v)
                            cur_cm = dict(cur_cm or {})
                            cur_cm.update(_lp_v)
                            if cur_ucm is not None:
                                cur_ucm = ast_subst._merge_unroll_dict(cur_ucm, _lp_v)
                            if _lp_pt:
                                _blk_lp_types.update(_lp_pt)
                                cur_pt = dict(cur_pt or {})
                                cur_pt.update(_lp_pt)
                if _blk_tds:
                    with fo4_state.StackFrameScope(fo4_state._ENCL_TYPEDEF_STACK, (_blk_tds, cur_cm)):
                        walk_json_for_assignments(_sub, local_map, active_conds, func_map, cur_cm, param_types=cur_pt,
                                                  fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                                  unroll_const_map=cur_ucm, proc_const=proc_const)
                else:
                    walk_json_for_assignments(_sub, local_map, active_conds, func_map, cur_cm, param_types=cur_pt,
                                              fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                              unroll_const_map=cur_ucm, proc_const=proc_const)
                if (fo4_state._LOOP_JUMP_STACK and isinstance(_sub, synth_ir.AST_NODE_TYPES)
                        and _sub.get("kind") in ("ConditionalStatement", "CaseStatement")):
                    _cp, _bp = ast_loops._extract_jump_preds(_sub, cur_cm, cur_pt)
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
        ast_subst._record_param_sym_inst(json_node, const_map, unroll_const_map)
        return

    if kind == "ExpressionStatement":
        _es_expr = json_node.get("expr")
        if isinstance(_es_expr, synth_ir.AST_NODE_TYPES):
            walk_json_for_assignments(_es_expr, local_map, active_conds, func_map, const_map, param_types=param_types,
                                      fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                      unroll_const_map=unroll_const_map, proc_const=proc_const)
        return

    if kind in ("ProceduralBlock", "AlwaysCombBlock", "AlwaysBlock", "AlwaysFFBlock", "AlwaysLatchBlock"):
        _p_stmt = json_node.get("statement")
        if not isinstance(_p_stmt, synth_ir.AST_NODE_TYPES):
            return
        _reassigned, _has_task_call, _needs_pc = ast_loops._collect_proc_block_info(_p_stmt)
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
                if not _ck or _ck in ast_subst._SUBST_LEAF_KINDS:
                    continue
                if func_map and _ck == "InvocationExpression":
                    _has_re_cond = True
                    break
                if _ck == "ConditionalStatement":
                    if ast_loops._ast_mentions_any_ident(_cur.get("predicate"), _reassigned):
                        _has_re_cond = True
                        break
                elif _ck == "CaseStatement":
                    if ast_loops._ast_mentions_any_ident(_cur.get("expr") or _cur.get("expression"), _reassigned):
                        _has_re_cond = True
                        break
                elif _ck == "ConditionalExpression":
                    if ast_loops._ast_mentions_any_ident(_cur.get("predicate"), _reassigned):
                        _has_re_cond = True
                        break
                for _kk, _vv in _cur.items():
                    if _kk in ast_subst._SUBST_SKIP_KEYS:
                        continue
                    if isinstance(_vv, synth_ir.AST_NODE_TYPES):
                        _pc_stk.append(_vv)
                    elif isinstance(_vv, list):
                        for _it in _vv:
                            if isinstance(_it, synth_ir.AST_NODE_TYPES):
                                _pc_stk.append(_it)
        else:
            _has_re_cond = False
        if not _has_task_call and not _has_re_cond:
            walk_json_for_assignments(_p_stmt, local_map, active_conds, func_map, const_map, param_types=param_types,
                                      fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                      unroll_const_map=unroll_const_map, proc_const=_proc_pc)
            return
        _dirty = set()
        try:
            with fo4_state.StackFrameScope(fo4_state._PROC_DIRTY_KEYS_STACK, _dirty):
                walk_json_for_assignments(_p_stmt, local_map, active_conds, func_map, const_map, param_types=param_types,
                                          fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                          unroll_const_map=unroll_const_map, proc_const=_proc_pc)
        finally:
            if fo4_state._PROC_DIRTY_KEYS_STACK and _dirty:
                fo4_state._PROC_DIRTY_KEYS_STACK[-1].update(_dirty)
        _sel_hit_cache = {}
        for _ak in _dirty:
            _av = local_map.get(_ak)
            if not isinstance(_av, synth_ir.AST_NODE_TYPES):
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
                                _hit = ast_loops._ast_mentions_any_ident(_sel, _reassigned)
                                _sel_hit_cache[_sid] = _hit
                            if _hit:
                                _cur["__reassigned_select"] = True
                                break
                    for _br in _cur.get("branches") or ():
                        if isinstance(_br, synth_ir.AST_NODE_TYPES):
                            _stack.append(_br)
                    for _sel in _sels:
                        if isinstance(_sel, synth_ir.AST_NODE_TYPES):
                            _stack.append(_sel)
                else:
                    for _kk, _vv in _cur.items():
                        if _kk in ast_subst._SUBST_SKIP_KEYS:
                            continue
                        if isinstance(_vv, synth_ir.AST_NODE_TYPES):
                            _stack.append(_vv)
                        elif isinstance(_vv, list):
                            for _it in _vv:
                                if isinstance(_it, synth_ir.AST_NODE_TYPES):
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
        if isinstance(case_expr, synth_ir.AST_NODE_TYPES):
            case_expr = ast_subst._fold_const_selects(case_expr, const_map, param_types)
            ast_subst._record_param_sym_reads(case_expr, const_map, unroll_const_map)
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
            if arm_pc is None or not isinstance(expr_node, synth_ir.AST_NODE_TYPES):
                return
            ek = expr_node.get("kind", "")
            if in_cond or ek == "NonblockingAssignmentExpression" or ek in ast_subst._COMPOUND_ASSIGN_OPS:
                ast_inline._poison_proc_const(expr_node, arm_pc, func_map=func_map)
                return
            if ek == "AssignmentExpression":
                lhs_n = extract_single_name(expr_node.get("left"))
                rhs_n = expr_node.get("right")
                if lhs_n and "[" not in lhs_n and "." not in lhs_n and isinstance(rhs_n, synth_ir.AST_NODE_TYPES):
                    ast_inline._poison_proc_const(rhs_n, arm_pc, func_map=func_map)
                    _pc_cm = dict(cur_cm or {})
                    for _pk, _pv in arm_pc.items():
                        if isinstance(_pv, int) and not isinstance(_pv, bool):
                            _pc_cm[_pk] = _pv
                        else:
                            _pc_cm.pop(_pk, None)
                    _cv = _eval_const_int(rhs_n, _pc_cm)
                    arm_pc[lhs_n] = _cv if (isinstance(_cv, int) and not isinstance(_cv, bool)) else None
                else:
                    ast_inline._poison_proc_const(expr_node, arm_pc, func_map=func_map)

        def _collect_case_assigns(clause, cur_cm, cur_pt, cur_ucm=None, arm_uncond=None,
                                  in_cond=False, arm_pc=None, arm_state=None):
            if isinstance(clause, list):
                for it in clause:
                    _collect_case_assigns(it, cur_cm, cur_pt, cur_ucm, arm_uncond=arm_uncond,
                                          in_cond=in_cond, arm_pc=arm_pc, arm_state=arm_state)
                return
            if not isinstance(clause, synth_ir.AST_NODE_TYPES): return
            ck = clause.get("kind", "")
            if ck == "SequentialBlockStatement":
                _blk_items = clause.get("items") or ()
                _blk_imp_v, _blk_non_imp = ast_decl._resolve_block_pkg_import_params(_blk_items)
                _blk_lp_vals = {}
                _blk_lp_types = {}
                _blk_tds = []
                seq_cm = cur_cm
                seq_pt = cur_pt
                seq_ucm = cur_ucm
                _c_pc_saved = {} if arm_pc is not None else None
                try:
                    for _sit in _blk_items:
                        if isinstance(_sit, synth_ir.AST_NODE_TYPES):
                            if _sit.get("kind") == "PackageImportDeclaration":
                                seq_cm, seq_pt, seq_ucm, _, _ = ast_subst._apply_seq_pkg_import(
                                    _sit, _blk_imp_v, _blk_non_imp, _blk_lp_vals, _blk_lp_types,
                                    seq_cm, seq_pt, seq_ucm, arm_pc, _c_pc_saved,
                                )
                                continue
                            _dn = ast_decl._direct_block_decl_names(_sit)
                            if _dn:
                                seq_cm = ast_decl._strip_shadow(seq_cm, _dn) or {}
                                seq_pt = ast_decl._strip_shadow(seq_pt, _dn)
                                seq_ucm = ast_subst._strip_shadow_unroll(seq_ucm, _dn)
                                if arm_pc is not None:
                                    for _dnm in _dn:
                                        if _dnm != "*" and _dnm not in _c_pc_saved:
                                            _c_pc_saved[_dnm] = (_dnm in arm_pc, arm_pc.get(_dnm))
                                        if _dnm != "*":
                                            arm_pc.pop(_dnm, None)
                            if _sit.get("kind") == "TypedefDeclaration":
                                _tn = ((_sit.get("name") or {}).get("text")) or ""
                                _ty = _sit.get("type")
                                if _tn and isinstance(_ty, synth_ir.AST_NODE_TYPES):
                                    _blk_tds.append((_tn, _ty, len(_sit.get("dimensions") or [])))
                                _td_bits = ast_decl._block_typedef_bits_map(_blk_tds, seq_cm)
                                if _td_bits:
                                    seq_cm = {**(seq_cm or {}), **_td_bits}
                                    if seq_ucm is not None:
                                        seq_ucm = ast_subst._merge_unroll_dict(seq_ucm, _td_bits)
                                continue
                            if _sit.get("kind") == "ParameterDeclarationStatement":
                                _lp_pt = {}
                                _lp_v, _ = ast_decl._eval_block_lps_with_bits(
                                    ast_decl._w31_scope_lps_typed([_sit]), _blk_tds, seq_cm,
                                    out_types=_lp_pt, param_types=seq_pt,
                                )
                                if _lp_v:
                                    _blk_lp_vals.update(_lp_v)
                                    seq_cm = dict(seq_cm or {})
                                    seq_cm.update(_lp_v)
                                    if seq_ucm is not None:
                                        seq_ucm = ast_subst._merge_unroll_dict(seq_ucm, _lp_v)
                                    if _lp_pt:
                                        _blk_lp_types.update(_lp_pt)
                                        seq_pt = dict(seq_pt or {})
                                        seq_pt.update(_lp_pt)
                        if _blk_tds:
                            with fo4_state.StackFrameScope(fo4_state._ENCL_TYPEDEF_STACK, (_blk_tds, seq_cm)):
                                _collect_case_assigns(_sit, seq_cm, seq_pt, seq_ucm, arm_uncond=arm_uncond,
                                                      in_cond=in_cond, arm_pc=arm_pc, arm_state=arm_state)
                        else:
                            _collect_case_assigns(_sit, seq_cm, seq_pt, seq_ucm, arm_uncond=arm_uncond,
                                                  in_cond=in_cond, arm_pc=arm_pc, arm_state=arm_state)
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
                        _sk: ast_loops._snapshot_mux_for_ssa(_sv, _cs_memo)
                        for _sk, _sv in local_map.items()
                        if isinstance(_sv, synth_ir.AST_NODE_TYPES) and not _sv.get("__uninit_decl")
                    }
                    for _ak, _av in arm_state[1]:
                        _arm_loc[_ak] = _av
                    arm_state[0] = _arm_loc
                _arm_loc = arm_state[0] if arm_state is not None else {}
                _before_arm = {
                    _bk: (id(_bv), len(_bv.get("branches") or ()) if isinstance(_bv, synth_ir.AST_NODE_TYPES) and _bv.get("kind") == "ArtificialMux" else -1)
                    for _bk, _bv in _arm_loc.items()
                }
                with fo4_state.SlotValueScope(fo4_state._OPT_WRITE_OUT, None):
                    walk_json_for_assignments(
                        clause, _arm_loc, [], func_map, cur_cm, param_types=cur_pt,
                        fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                        unroll_const_map=cur_ucm, fn_unroll_const_map=fn_unroll_const_map,
                        proc_const=arm_pc,
                    )
                for _lk, _lv_node in _arm_loc.items():
                    _l_len = len(_lv_node.get("branches") or ()) if isinstance(_lv_node, synth_ir.AST_NODE_TYPES) and _lv_node.get("kind") == "ArtificialMux" else -1
                    if _before_arm.get(_lk) != (id(_lv_node), _l_len):
                        lvalue_branches.setdefault(_lk, []).append(_lv_node)
                return
            if ck == "ForLoopStatement":
                ast_inline._poison_proc_const(clause, arm_pc, func_map=func_map)
                _sh = ast_subst._for_header_decl_names(clause) | ast_decl._loop_body_decl_names(clause.get("statement", {}))
                _l_cm = ast_decl._strip_shadow(cur_cm, _sh) or {}
                _l_pt = ast_decl._strip_shadow(cur_pt, _sh)
                _l_ucm = ast_subst._strip_shadow_unroll(cur_ucm, _sh)
                for kk, vv in clause.items():
                    if kk in ("kind", "operator", "operatorToken", "type", "attributes"): continue
                    if isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                        _collect_case_assigns(vv, _l_cm, _l_pt, _l_ucm, arm_uncond=arm_uncond,
                                              in_cond=True, arm_pc=arm_pc, arm_state=arm_state)
                return
            if ck == "ConditionalStatement":
                pred = clause.get("predicate", {})
                if isinstance(pred, synth_ir.AST_NODE_TYPES):
                    ast_inline._poison_proc_const(pred, arm_pc, func_map=func_map)
                    for c in pred.get("conditions", []) or []:
                        e = c.get("expr") if isinstance(c, synth_ir.AST_NODE_TYPES) else None
                        if isinstance(e, synth_ir.AST_NODE_TYPES):
                            _fe = ast_subst._fold_const_selects(e, cur_cm, cur_pt)
                            ast_subst._record_param_sym_reads(_fe, cur_cm, cur_ucm)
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
                    ast_loops._merge_proc_const(arm_pc, [_sub_then_pc, _sub_else_pc])
                return
            if ck == "ExpressionStatement":
                expr = clause.get("expr", {})
                if isinstance(expr, synth_ir.AST_NODE_TYPES) and expr.get("kind") in ("AssignmentExpression", "NonblockingAssignmentExpression"):
                    lhs_f = ast_subst._fold_const_selects(expr.get("left", {}), cur_cm, cur_pt)
                    rhs_f = ast_subst._fold_const_selects(expr.get("right", {}), cur_cm, cur_pt)
                    _update_case_pc(expr, cur_cm, arm_pc, in_cond)
                    rhs = ast_inline.inline_calls_in_tree(
                        rhs_f, func_map, caller_cm=cur_cm, caller_pt=cur_pt,
                        fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                        caller_ucm=cur_ucm, fn_unroll_const_map=fn_unroll_const_map,
                    )
                    _is_ff = expr.get("kind") == "NonblockingAssignmentExpression"
                    _lhs_sigs = extract_signals(lhs_f)
                    _lhs_u = ast_decl._unwrap_prop_seq(lhs_f)
                    while isinstance(_lhs_u, synth_ir.AST_NODE_TYPES) and _lhs_u.get("kind") == "ParenthesizedExpression":
                        _lhs_u = ast_decl._unwrap_prop_seq(_lhs_u.get("expression") or _lhs_u.get("expr"))
                    _rhs_reg = (synth_ir.with_fields(rhs, {"__concat_lhs": True})
                                if (isinstance(_lhs_u, synth_ir.AST_NODE_TYPES) and _lhs_u.get("kind") == "ConcatenationExpression"
                                    and len(_lhs_sigs) > 1 and isinstance(rhs, synth_ir.AST_NODE_TYPES))
                                else rhs)
                    for lhs_name in _lhs_sigs:
                        ast_subst._record_param_sym_lhs(lhs_name, _rhs_reg, cur_cm, cur_ucm, is_ff=_is_ff, lhs_node=lhs_f)
                        lvalue_branches.setdefault(lhs_name, []).append(_rhs_reg)
                        if not in_cond:
                            if arm_uncond is not None:
                                arm_uncond.add(lhs_name)
                            if arm_state is not None and not _is_ff:
                                if arm_state[0] is not None:
                                    arm_state[0][lhs_name] = _rhs_reg
                                else:
                                    arm_state[1].append((lhs_name, _rhs_reg))
                elif isinstance(expr, synth_ir.AST_NODE_TYPES) and expr.get("kind") in ast_subst._CONST_FOR_INC_DEC_KINDS and arm_pc is not None:
                    ast_inline._poison_proc_const(expr.get("operand"), arm_pc, func_map=func_map)
                elif isinstance(expr, synth_ir.AST_NODE_TYPES) and expr.get("kind") in ast_subst._COMPOUND_ASSIGN_OPS:
                    ast_inline._poison_proc_const(expr, arm_pc, func_map=func_map)
                return
            if ck in ("AssignmentExpression", "NonblockingAssignmentExpression"):
                lhs_f = ast_subst._fold_const_selects(clause.get("left", {}), cur_cm, cur_pt)
                rhs_f = ast_subst._fold_const_selects(clause.get("right", {}), cur_cm, cur_pt)
                _update_case_pc(clause, cur_cm, arm_pc, in_cond)
                rhs = ast_inline.inline_calls_in_tree(
                    rhs_f, func_map, caller_cm=cur_cm, caller_pt=cur_pt,
                    fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                    caller_ucm=cur_ucm, fn_unroll_const_map=fn_unroll_const_map,
                )
                _is_ff = ck == "NonblockingAssignmentExpression"
                _lhs_sigs = extract_signals(lhs_f)
                _lhs_u = ast_decl._unwrap_prop_seq(lhs_f)
                while isinstance(_lhs_u, synth_ir.AST_NODE_TYPES) and _lhs_u.get("kind") == "ParenthesizedExpression":
                    _lhs_u = ast_decl._unwrap_prop_seq(_lhs_u.get("expression") or _lhs_u.get("expr"))
                _rhs_reg = (synth_ir.with_fields(rhs, {"__concat_lhs": True})
                            if (isinstance(_lhs_u, synth_ir.AST_NODE_TYPES) and _lhs_u.get("kind") == "ConcatenationExpression"
                                and len(_lhs_sigs) > 1 and isinstance(rhs, synth_ir.AST_NODE_TYPES))
                            else rhs)
                for lhs_name in _lhs_sigs:
                    ast_subst._record_param_sym_lhs(lhs_name, _rhs_reg, cur_cm, cur_ucm, is_ff=_is_ff, lhs_node=lhs_f)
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
                ast_inline._poison_proc_const(clause, arm_pc, func_map=func_map)
                with fo4_state.DepthScope(fo4_state._OPTIONAL_WRITE_DEPTH):
                    walk_json_for_assignments(clause, local_map, active_conds, func_map, cur_cm, param_types=cur_pt,
                                              fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                              unroll_const_map=cur_ucm,
                                              fn_unroll_const_map=fn_unroll_const_map)
                return
            for kk, vv in clause.items():
                if kk in ("kind", "operator", "operatorToken", "type", "attributes"): continue
                if isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                    _collect_case_assigns(vv, cur_cm, cur_pt, cur_ucm, arm_uncond=arm_uncond,
                                          in_cond=True, arm_pc=arm_pc, arm_state=arm_state)

        for item in items:
            if not isinstance(item, synth_ir.AST_NODE_TYPES): continue
            arm_uncond = set()
            arm_pc = dict(_case_base_pc) if _case_base_pc is not None else None
            arm_state = [None, []]
            clause = item.get("clause") or item.get("statement") or item.get("body")
            if isinstance(clause, synth_ir.AST_NODE_TYPES):
                _collect_case_assigns(clause, const_map, param_types, unroll_const_map,
                                      arm_uncond=arm_uncond, in_cond=False, arm_pc=arm_pc, arm_state=arm_state)
            arm_records.append((item.get("kind") == "DefaultCaseItem", arm_uncond))
            if arm_pc is not None:
                _case_arm_pcs.append(arm_pc)

        has_default = any(is_def for is_def, _ in arm_records)
        if proc_const is not None:
            if not has_default:
                _case_arm_pcs.append(_case_base_pc)
            ast_loops._merge_proc_const(proc_const, _case_arm_pcs)
        for lv, rhses in lvalue_branches.items():
            selects = []
            if isinstance(case_expr, synth_ir.AST_NODE_TYPES): selects.append(case_expr)
            selects.extend(extra_select_signals)
            case_mux = synth_ir.ArtificialMux(
                provenance=synth_ir.Provenance.CASE_STMT,
                branches=rhses,
                selects=selects,
                is_case=True,
                case_qualifier=case_qualifier,
            )
            provably_all_arms = has_default and bool(arm_records) and all(lv in au for _, au in arm_records)
            if not provably_all_arms and ('[' in lv or '.' in lv):
                with fo4_state.DepthScope(fo4_state._OPTIONAL_WRITE_DEPTH):
                    ast_subst.register_assignment(lv, case_mux, local_map, active_conds)
            else:
                ast_subst.register_assignment(lv, case_mux, local_map, active_conds)
        return

    # Behavioral for-loop (inside always_*) -- unroll if bounds are statically known.
    # Generate-for is a different node (LoopGenerate) and untouched here.
    if kind == "ForLoopStatement":
        _hdr_decls = ast_subst._for_header_decl_names(json_node)
        for_cm = ast_decl._strip_shadow(const_map, _hdr_decls) or {}
        for_pt = ast_decl._strip_shadow(param_types, _hdr_decls)
        for_ucm = ast_subst._strip_shadow_unroll(unroll_const_map, _hdr_decls)
        _pc_hdr_saved = {} if proc_const is not None else None
        if proc_const is not None:
            for _dn in _hdr_decls:
                _pc_hdr_saved[_dn] = (_dn in proc_const, proc_const.get(_dn))
                proc_const.pop(_dn, None)
        try:
            loop_var, init_val, bound, cmp_op, step, _lf_reason, _ov_iters, _opt_info = ast_subst._resolve_covering_loop_iters(
                ast_loops._extract_for_bounds, json_node, for_cm, for_ucm
            )
            _opt_iters = _opt_info[0] if _opt_info is not None else frozenset()
            if (loop_var is not None and init_val is not None and bound is not None
                    and _lf_reason is not None):
                ast_loops._warn_loopform_unrecognised("behavioral-for", loop_var, json_node, _lf_reason)
            if (loop_var is not None and init_val is not None and bound is not None
                    and cmp_op is not None and step is not None):
                popcount_info = ast_loops._detect_popcount_for(json_node) if not active_conds else None
                if popcount_info is not None:
                    _pc_acc = popcount_info["acc_name"]
                    if (not ast_loops._is_bare_any_const_int(local_map.get(_pc_acc), const_map)
                            or any(_mk.startswith(_pc_acc + "[") or _mk.startswith(_pc_acc + ".")
                                   for _mk in local_map)):
                        popcount_info = None
                if popcount_info is not None:
                    ast_inline._poison_proc_const(json_node, proc_const, func_map=func_map)
                    acc = popcount_info["acc_name"]
                    pred = popcount_info["pred_template"]
                    terms = []
                    _pop_site = None
                    if _ov_iters is not None:
                        _pc_vals, _pc_capped = _ov_iters
                        terms = [ast_subst._substitute_idents(pred, {loop_var: ast_decl._int_literal_node(_iv)}) for _iv in _pc_vals]
                        n = len(_pc_vals)
                    else:
                        i = init_val; n = 0
                        while n < fo4_state._UNROLL_CAP and ast_decl._loop_continues(i, bound, cmp_op):
                            terms.append(ast_subst._substitute_idents(pred, {loop_var: ast_decl._int_literal_node(i)}))
                            i += step; n += 1
                        _pc_capped = bool(n >= fo4_state._UNROLL_CAP and ast_decl._loop_continues(i, bound, cmp_op))
                    if _pc_capped:
                        _pop_site = ast_loops._report_unroll_cap("popcount", loop_var, init_val,
                                           json_node.get("stopExpr", {}).get("right"),
                                           bound, cmp_op, step, n, [acc])
                        _psig_warn_once(("unroll-cap", "popcount", loop_var),
                                        "popcount unroll hit the %d cap -- terms "
                                        "beyond the cap DROPPED (under-count)"
                                        % fo4_state._UNROLL_CAP)
                    if terms:
                        synth = synth_ir.ArtificialPopcount(
                            provenance=synth_ir.Provenance.LOOP_POPCOUNT,
                            lhs_ref={"kind": "IdentifierName",
                                     "identifier": {"text": acc}},
                            operands=terms,
                        )
                        if _pop_site:
                            synth.capped = _pop_site
                        ast_subst._mark_proc_dirty(acc)
                        local_map[acc] = synth
                        return

                if _ov_iters is not None:
                    _sf_vals, _sf_capped = _ov_iters
                else:
                    _sf_vals = []
                    _sf_i = init_val
                    _sf_n = 0
                    while _sf_n < fo4_state._UNROLL_CAP and ast_decl._loop_continues(_sf_i, bound, cmp_op):
                        _sf_vals.append(_sf_i)
                        _sf_i += step
                        _sf_n += 1
                    _sf_capped = ast_decl._loop_continues(_sf_i, bound, cmp_op)
                if _lf_reason is None and len(_sf_vals) >= 2 and not _sf_capped:
                    sticky_info = ast_loops._detect_sticky_first_hit_for(
                        json_node, local_map, loop_var, active_conds=active_conds, const_map=for_cm,
                    )
                    if sticky_info is not None:
                        ast_inline._poison_proc_const(json_node, proc_const, func_map=func_map)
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
                        with fo4_state.StackFrameScope(fo4_state._LOOP_LOCAL_FRAMES, set()):
                            for _sv in reversed(_sf_vals):
                                substituted = ast_subst._substitute_idents(synth_if, {loop_var: ast_decl._int_literal_node(_sv)})
                                _is_opt = _sv in _opt_iters
                                _iter_scope = (
                                    fo4_state.CompositeScope(
                                        fo4_state.DepthScope(fo4_state._FOR_LOOP_DEPTH),
                                        fo4_state.DepthScope(fo4_state._OPTIONAL_WRITE_DEPTH),
                                    )
                                    if _is_opt
                                    else fo4_state.DepthScope(fo4_state._FOR_LOOP_DEPTH)
                                )
                                with _iter_scope:
                                    walk_json_for_assignments(substituted, local_map, active_conds, func_map, for_cm, param_types=for_pt,
                                                              fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                                              unroll_const_map=for_ucm,
                                                              fn_unroll_const_map=fn_unroll_const_map)
                        return

                body = json_node.get("statement", {})
                loop_locals = ast_decl._loop_body_decl_names(body)
                with fo4_state.CompositeScope(
                    fo4_state.StackFrameScope(fo4_state._LOOP_LOCAL_FRAMES, loop_locals),
                    lambda: fo4_state.StackFrameScope(fo4_state._LOOP_ACC_FLAGS_STACK, ast_loops._analyze_loop_body_accum(body)),
                    fo4_state.StackFrameScope(fo4_state._LOOP_JUMP_STACK, [[], []]),
                ):
                    max_iter = fo4_state._UNROLL_CAP
                    if _ov_iters is not None:
                        _run_vals, _run_capped = _ov_iters
                    else:
                        _run_vals = []
                        _tmp_i = init_val
                        _tmp_n = 0
                        while _tmp_n < max_iter and ast_decl._loop_continues(_tmp_i, bound, cmp_op):
                            _run_vals.append(_tmp_i)
                            _tmp_i += step
                            _tmp_n += 1
                        _run_capped = bool(_tmp_n >= max_iter and ast_decl._loop_continues(_tmp_i, bound, cmp_op))
                    n = 0
                    _dbg = logging.getLogger(__name__)
                    _loop_nf = {}
                    for i in _run_vals:
                        fo4_state._LOOP_JUMP_STACK[-1][0].clear()
                        substituted = ast_subst._substitute_idents(
                            body, {loop_var: ast_decl._int_literal_node(i)},
                            nonfold_ids=_loop_nf, _has_brk_keys=False, cow=True,
                        )
                        if _dbg.isEnabledFor(logging.DEBUG):
                            sample_lhs = []
                            def _collect_lhs(n_):
                                if not isinstance(n_, synth_ir.AST_NODE_TYPES): return
                                if n_.get("kind") in ("AssignmentExpression", "NonblockingAssignmentExpression",
                                                      "ContinuousAssign"):
                                    for nm in extract_signals(n_.get("left", {})):
                                        sample_lhs.append(nm)
                                for v in n_.values():
                                    if isinstance(v, synth_ir.AST_NODE_TYPES): _collect_lhs(v)
                                    elif isinstance(v, list):
                                        for it in v:
                                            if isinstance(it, synth_ir.AST_NODE_TYPES): _collect_lhs(it)
                            _collect_lhs(substituted)
                            _dbg.debug("BEHAVIORAL FOR: %s=%d, lhs after subst: %s",
                                       loop_var, i, sample_lhs[:4])
                        _is_opt = i in _opt_iters
                        _pre_opt_pc = dict(proc_const) if (_is_opt and proc_const is not None) else None
                        _iter_scope = (
                            fo4_state.CompositeScope(
                                fo4_state.DepthScope(fo4_state._FOR_LOOP_DEPTH),
                                fo4_state.DepthScope(fo4_state._OPTIONAL_WRITE_DEPTH),
                            )
                            if _is_opt
                            else fo4_state.DepthScope(fo4_state._FOR_LOOP_DEPTH)
                        )
                        with _iter_scope:
                            try:
                                walk_json_for_assignments(substituted, local_map, active_conds, func_map, for_cm, param_types=for_pt,
                                                          fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                                          unroll_const_map=for_ucm,
                                                          fn_unroll_const_map=fn_unroll_const_map,
                                                          proc_const=proc_const)
                                if (isinstance(substituted, synth_ir.AST_NODE_TYPES)
                                        and substituted.get("kind") in ("ConditionalStatement", "CaseStatement")):
                                    _, _bp = ast_loops._extract_jump_preds(substituted, for_cm, for_pt)
                                    if _bp:
                                        fo4_state._LOOP_JUMP_STACK[-1][1].extend(_bp)
                            finally:
                                if _pre_opt_pc is not None:
                                    ast_loops._merge_proc_const(proc_const, [_pre_opt_pc, proc_const])
                        n += 1
                    if proc_const is not None and loop_var not in _hdr_decls:
                        proc_const[loop_var] = None
                    if _run_capped:
                        _lhs_names = ast_loops._loop_body_lhs_names(body)
                        _site = ast_loops._report_unroll_cap("behavioral-for", loop_var, init_val,
                                                   json_node.get("stopExpr", {}).get("right"),
                                                   bound, cmp_op, step, n, _lhs_names)
                        _base_names = {_nm.split('[', 1)[0] for _nm in _lhs_names}
                        for _mk, _mv in local_map.items():
                            if isinstance(_mv, synth_ir.AST_NODE_TYPES) and _mk.split('[', 1)[0] in _base_names:
                                ast_subst._mark_proc_dirty(_mk)
                                local_map[_mk] = synth_ir.with_fields(_mv, {"__capped": _site})
                        _psig_warn_once(("unroll-cap", "behavioral-for", loop_var),
                                        "behavioral for-loop unroll hit the %d cap "
                                        "-- iterations beyond the cap DROPPED (under-count)"
                                        % fo4_state._UNROLL_CAP)
                return
            _for_body = json_node.get("statement", {})
            _for_wl_cm = (
                {**for_ucm, **(for_cm or {})}
                if isinstance(for_ucm, dict) and for_ucm
                else for_cm
            )
            _for_stop = json_node.get("stopExpr")
            _for_steps = json_node.get("steps") or ()
            _for_stop_c = _eval_const_int(_for_stop, _for_wl_cm) if isinstance(_for_stop, synth_ir.AST_NODE_TYPES) else None
            _for_is_inf = (
                not _for_steps
                and (
                    _for_stop is None
                    or _for_stop == {}
                    or (isinstance(_for_stop, synth_ir.AST_NODE_TYPES) and _for_stop.get("kind") == "EmptyExpression")
                    or (_for_stop_c is not None and _for_stop_c != 0)
                )
            )
            _for_init_overrides = {}
            _for_init_names = set()
            for _fini in (json_node.get("initializers") or ()):
                if not isinstance(_fini, synth_ir.AST_NODE_TYPES):
                    continue
                _fik = _fini.get("kind", "")
                if _fik == "ForVariableDeclaration":
                    _fd = _fini.get("declarator") or _fini.get("declarators")
                    _fds = _fd if isinstance(_fd, list) else ([_fd] if isinstance(_fd, synth_ir.AST_NODE_TYPES) else [])
                    for _d in _fds:
                        if isinstance(_d, dict) and _d.get("kind") != "Comma":
                            _fnm = get_text_safe(_d.get("name"))
                            if _fnm:
                                _for_init_names.add(_fnm)
                                _iv = _d.get("initializer")
                                if isinstance(_iv, dict) and _iv.get("kind") == "EqualsValueClause":
                                    _iv = _iv.get("expr", {})
                                _ivc = _eval_const_int(_iv, _for_wl_cm) if isinstance(_iv, synth_ir.AST_NODE_TYPES) else None
                                if _ivc is not None:
                                    _for_init_overrides[_fnm] = _ivc
                elif _fik == "AssignmentExpression":
                    _fnm = extract_single_name(_fini.get("left", {}))
                    if _fnm:
                        _for_init_names.add(_fnm)
                        _ivc = _eval_const_int(_fini.get("right"), _for_wl_cm)
                        if _ivc is not None:
                            _for_init_overrides[_fnm] = _ivc
            if _for_is_inf and isinstance(_for_body, synth_ir.AST_NODE_TYPES):
                def _for_init_lookup(lv):
                    if lv in _for_init_overrides:
                        return _for_init_overrides[lv]
                    if lv in _for_init_names:
                        return None
                    if proc_const is not None and lv in proc_const:
                        _pv = proc_const[lv]
                        return _pv if isinstance(_pv, int) and not isinstance(_pv, bool) else None
                    _lv_v = local_map.get(lv)
                    if not isinstance(_lv_v, synth_ir.AST_NODE_TYPES) or _lv_v.get("__uninit_decl"):
                        return None
                    if _lv_v.get("kind") in ("ArtificialMux", "ArtificialCoverMax", "LoopBreak"):
                        return None
                    return _eval_const_int(_lv_v, _for_wl_cm)
                _bidx, _exit_cond, _stripped_body = ast_loops._extract_while1_leading_break(_for_body)
                if _exit_cond is not None:
                    _inv_cond = ast_loops._invert_while_exit_cond(_exit_cond)
                    if _inv_cond is not None:
                        _syn_while = {"kind": "LoopStatement", "expr": _inv_cond, "statement": _stripped_body}
                        _wlv, _winit, _wbnd, _wcmp, _wstep, _wsi, _wrsn = ast_loops._extract_while_bounds(
                            _syn_while, _for_init_lookup, _for_wl_cm, is_do_while=False,
                        )
                        if _wlv is not None and _winit is not None and _wbnd is not None and _wstep is not None and _wrsn is None:
                            _wvals, _wcapped, _wfinal = ast_loops._compute_while_run_vals(
                                _winit, _wbnd, _wcmp, _wstep, fo4_state._UNROLL_CAP, is_do_while=False,
                            )
                            _b_decls = ast_decl._loop_body_decl_names(_stripped_body)
                            if ast_loops._stmt_can_use_while_ssa(_stripped_body):
                                _iter_stmts = [
                                    ast_loops._build_while_iter_stmt(_stripped_body, _wlv, _wi, _wstep, _wsi)
                                    for _wi in _wvals
                                ]
                                _ssa_ok = ast_inline._unroll_while_via_ssa(
                                    _iter_stmts, local_map, active_conds, func_map,
                                    for_cm, for_pt, for_ucm,
                                    fn_const_map, fn_param_types, fn_unroll_const_map,
                                    _b_decls, loop_var=_wlv,
                                )
                                if _ssa_ok:
                                    ast_inline._poison_proc_const(_stripped_body, proc_const, func_map=func_map)
                                    if _wlv not in _hdr_decls:
                                        if not _wcapped and "break" not in ast_loops._stmt_jump_kinds(_stripped_body):
                                            if proc_const is not None:
                                                proc_const[_wlv] = _wfinal
                                            if not active_conds and fo4_state._COND_ELSE_DEPTH[0] == 0:
                                                local_map[_wlv] = ast_decl._int_literal_node(_wfinal)
                                            else:
                                                ast_subst.register_assignment(_wlv, ast_decl._int_literal_node(_wfinal), local_map, active_conds)
                                        elif proc_const is not None:
                                            proc_const[_wlv] = None
                                    if _wcapped:
                                        _lhs_names = ast_loops._loop_body_lhs_names(_stripped_body)
                                        _site = ast_loops._report_unroll_cap("behavioral-for", _wlv, _winit,
                                                                   _inv_cond, _wbnd, _wcmp, _wstep, len(_wvals), _lhs_names)
                                        _base_names = {_nm.split("[", 1)[0] for _nm in _lhs_names}
                                        for _mk, _mv in local_map.items():
                                            if isinstance(_mv, synth_ir.AST_NODE_TYPES) and _mk.split("[", 1)[0] in _base_names:
                                                ast_subst._mark_proc_dirty(_mk)
                                                local_map[_mk] = synth_ir.with_fields(_mv, {"__capped": _site})
                                    return
                            _saw_brk = False
                            with fo4_state.CompositeScope(
                                fo4_state.StackFrameScope(fo4_state._LOOP_LOCAL_FRAMES, _b_decls),
                                lambda: fo4_state.StackFrameScope(fo4_state._LOOP_ACC_FLAGS_STACK, ast_loops._analyze_loop_body_accum(_stripped_body)),
                                fo4_state.StackFrameScope(fo4_state._LOOP_JUMP_STACK, [[], []]),
                            ):
                                for _wi in _wvals:
                                    fo4_state._LOOP_JUMP_STACK[-1][0].clear()
                                    _wb_sub = ast_loops._build_while_iter_stmt(_stripped_body, _wlv, _wi, _wstep, _wsi)
                                    with fo4_state.DepthScope(fo4_state._FOR_LOOP_DEPTH):
                                        walk_json_for_assignments(
                                            _wb_sub, local_map, active_conds, func_map, for_cm,
                                            param_types=for_pt, fn_const_map=fn_const_map,
                                            fn_param_types=fn_param_types, unroll_const_map=for_ucm,
                                            fn_unroll_const_map=fn_unroll_const_map,
                                            proc_const=proc_const,
                                        )
                                    if fo4_state._LOOP_JUMP_STACK[-1][1]:
                                        _saw_brk = True
                                ast_inline._poison_proc_const(_stripped_body, proc_const, func_map=func_map)
                                if _wlv not in _hdr_decls:
                                    if not _saw_brk and not _wcapped:
                                        if proc_const is not None:
                                            proc_const[_wlv] = _wfinal
                                        if not active_conds and fo4_state._COND_ELSE_DEPTH[0] == 0:
                                            local_map[_wlv] = ast_decl._int_literal_node(_wfinal)
                                        else:
                                            ast_subst.register_assignment(_wlv, ast_decl._int_literal_node(_wfinal), local_map, active_conds)
                                    elif proc_const is not None:
                                        proc_const[_wlv] = None
                                if _wcapped:
                                    _lhs_names = ast_loops._loop_body_lhs_names(_stripped_body)
                                    _site = ast_loops._report_unroll_cap("behavioral-for", _wlv, _winit,
                                                               _inv_cond, _wbnd, _wcmp, _wstep, len(_wvals), _lhs_names)
                                    _base_names = {_nm.split("[", 1)[0] for _nm in _lhs_names}
                                    for _mk, _mv in local_map.items():
                                        if isinstance(_mv, synth_ir.AST_NODE_TYPES) and _mk.split("[", 1)[0] in _base_names:
                                            ast_subst._mark_proc_dirty(_mk)
                                            local_map[_mk] = synth_ir.with_fields(_mv, {"__capped": _site})
                            return
            _can_for_fb = (
                fo4_state._WHILE_FB_DEPTH[0] < 2
                and not ast_loops._body_has_fb_hard_blocker(_for_body)
            )
            if _can_for_fb:
                _for_step_stmts = [
                    {"kind": "ExpressionStatement", "expr": _st}
                    for _st in _for_steps if isinstance(_st, synth_ir.AST_NODE_TYPES)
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
                ast_inline._poison_proc_const(json_node, proc_const, func_map=func_map)
                return
            ast_inline._poison_proc_const(json_node, proc_const, func_map=func_map)
            with fo4_state.StackFrameScope(fo4_state._LOOP_LOCAL_FRAMES, ast_decl._loop_body_decl_names(_for_body)):
                for k, v in json_node.items():
                    if k not in ("kind", "operator", "operatorToken", "attributes", "type"):
                        walk_json_for_assignments(v, local_map, active_conds, func_map, for_cm, param_types=for_pt,
                                                  fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                                  unroll_const_map=for_ucm, proc_const=proc_const)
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
                _b_decls = ast_decl._loop_body_decl_names(_lbody)
                if ast_loops._stmt_can_use_while_ssa(_lbody):
                    _ssa_ok = ast_inline._unroll_while_via_ssa(
                        [_lbody] * _limit, local_map, active_conds, func_map,
                        const_map, param_types, unroll_const_map,
                        fn_const_map, fn_param_types, fn_unroll_const_map,
                        _b_decls,
                    )
                    if _ssa_ok:
                        ast_inline._poison_proc_const(_lbody, proc_const, func_map=func_map)
                        if _run_capped:
                            _lhs_names = ast_loops._loop_body_lhs_names(_lbody)
                            _site = ast_loops._report_unroll_cap("behavioral-repeat", "repeat", 0,
                                                       json_node.get("expr"), _cnt_v, "<", 1, _limit, _lhs_names)
                            _base_names = {_nm.split("[", 1)[0] for _nm in _lhs_names}
                            for _mk, _mv in local_map.items():
                                if isinstance(_mv, synth_ir.AST_NODE_TYPES) and _mk.split("[", 1)[0] in _base_names:
                                    ast_subst._mark_proc_dirty(_mk)
                                    local_map[_mk] = synth_ir.with_fields(_mv, {"__capped": _site})
                        return
                with fo4_state.CompositeScope(
                    fo4_state.StackFrameScope(fo4_state._LOOP_LOCAL_FRAMES, _b_decls),
                    lambda: fo4_state.StackFrameScope(fo4_state._LOOP_ACC_FLAGS_STACK, ast_loops._analyze_loop_body_accum(_lbody)),
                    fo4_state.StackFrameScope(fo4_state._LOOP_JUMP_STACK, [[], []]),
                ):
                    for _ in range(_limit):
                        fo4_state._LOOP_JUMP_STACK[-1][0].clear()
                        with fo4_state.DepthScope(fo4_state._FOR_LOOP_DEPTH):
                            walk_json_for_assignments(
                                _lbody, local_map, active_conds, func_map, const_map,
                                param_types=param_types, fn_const_map=fn_const_map,
                                fn_param_types=fn_param_types, unroll_const_map=unroll_const_map,
                                fn_unroll_const_map=fn_unroll_const_map,
                                proc_const=proc_const,
                            )
                    ast_inline._poison_proc_const(_lbody, proc_const, func_map=func_map)
                    if _run_capped:
                        _lhs_names = ast_loops._loop_body_lhs_names(_lbody)
                        _site = ast_loops._report_unroll_cap("behavioral-repeat", "repeat", 0,
                                                   json_node.get("expr"), _cnt_v, "<", 1, _limit, _lhs_names)
                        _base_names = {_nm.split("[", 1)[0] for _nm in _lhs_names}
                        for _mk, _mv in local_map.items():
                            if isinstance(_mv, synth_ir.AST_NODE_TYPES) and _mk.split("[", 1)[0] in _base_names:
                                ast_subst._mark_proc_dirty(_mk)
                                local_map[_mk] = synth_ir.with_fields(_mv, {"__capped": _site})
                return
            _can_fb = (
                fo4_state._WHILE_FB_DEPTH[0] < 2
                and not ast_loops._body_has_fb_hard_blocker(_lbody)
            )
            _fb_iters = ast_loops._unresolved_loop_fb_iters(json_node.get("expr"), _lbody, _wl_cm, is_repeat=True) if _can_fb else 1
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
                if not isinstance(_lv_v, synth_ir.AST_NODE_TYPES) or _lv_v.get("__uninit_decl"):
                    return None
                if _lv_v.get("kind") in ("ArtificialMux", "ArtificialCoverMax", "LoopBreak"):
                    return None
                return _eval_const_int(_lv_v, _wl_cm)
            _eff_while_node = json_node
            _eff_lbody = _lbody
            if not _is_dw:
                _c_cond = _eval_const_int(json_node.get("expr"), _wl_cm)
                if _c_cond is not None and _c_cond != 0:
                    _bidx, _exit_cond, _stripped_body = ast_loops._extract_while1_leading_break(_lbody)
                    if _exit_cond is not None:
                        _inv_cond = ast_loops._invert_while_exit_cond(_exit_cond)
                        if _inv_cond is not None:
                            _eff_while_node = {**json_node, "expr": _inv_cond, "statement": _stripped_body}
                            _eff_lbody = _stripped_body
            _wlv, _winit, _wbnd, _wcmp, _wstep, _wsi, _wrsn = ast_loops._extract_while_bounds(
                _eff_while_node, _wl_init, _wl_cm, is_do_while=_is_dw,
            )
            if _wlv is not None and _winit is not None and _wbnd is not None and _wstep is not None and _wrsn is None:
                _wvals, _wcapped, _wfinal = ast_loops._compute_while_run_vals(
                    _winit, _wbnd, _wcmp, _wstep, fo4_state._UNROLL_CAP, is_do_while=_is_dw,
                )
                _b_decls = ast_decl._loop_body_decl_names(_eff_lbody)
                if ast_loops._stmt_can_use_while_ssa(_eff_lbody):
                    _iter_stmts = [
                        ast_loops._build_while_iter_stmt(_eff_lbody, _wlv, _wi, _wstep, _wsi)
                        for _wi in _wvals
                    ]
                    _ssa_ok = ast_inline._unroll_while_via_ssa(
                        _iter_stmts, local_map, active_conds, func_map,
                        const_map, param_types, unroll_const_map,
                        fn_const_map, fn_param_types, fn_unroll_const_map,
                        _b_decls, loop_var=_wlv,
                    )
                    if _ssa_ok:
                        ast_inline._poison_proc_const(_eff_lbody, proc_const, func_map=func_map)
                        if not _wcapped and "break" not in ast_loops._stmt_jump_kinds(_eff_lbody):
                            if proc_const is not None:
                                proc_const[_wlv] = _wfinal
                            if not active_conds and fo4_state._COND_ELSE_DEPTH[0] == 0:
                                local_map[_wlv] = ast_decl._int_literal_node(_wfinal)
                            else:
                                ast_subst.register_assignment(_wlv, ast_decl._int_literal_node(_wfinal), local_map, active_conds)
                        else:
                            if proc_const is not None:
                                proc_const[_wlv] = None
                            if _wcapped:
                                _lhs_names = ast_loops._loop_body_lhs_names(_eff_lbody)
                                _site = ast_loops._report_unroll_cap("behavioral-while", _wlv, _winit,
                                                           _eff_while_node.get("expr"), _wbnd, _wcmp, _wstep, len(_wvals), _lhs_names)
                                _base_names = {_nm.split("[", 1)[0] for _nm in _lhs_names}
                                for _mk, _mv in local_map.items():
                                    if isinstance(_mv, synth_ir.AST_NODE_TYPES) and _mk.split("[", 1)[0] in _base_names:
                                        ast_subst._mark_proc_dirty(_mk)
                                        local_map[_mk] = synth_ir.with_fields(_mv, {"__capped": _site})
                        return
                _saw_brk = False
                with fo4_state.CompositeScope(
                    fo4_state.StackFrameScope(fo4_state._LOOP_LOCAL_FRAMES, _b_decls),
                    lambda: fo4_state.StackFrameScope(fo4_state._LOOP_ACC_FLAGS_STACK, ast_loops._analyze_loop_body_accum(_eff_lbody)),
                    fo4_state.StackFrameScope(fo4_state._LOOP_JUMP_STACK, [[], []]),
                ):
                    for _wi in _wvals:
                        fo4_state._LOOP_JUMP_STACK[-1][0].clear()
                        _wb_sub = ast_loops._build_while_iter_stmt(_eff_lbody, _wlv, _wi, _wstep, _wsi)
                        with fo4_state.DepthScope(fo4_state._FOR_LOOP_DEPTH):
                            walk_json_for_assignments(
                                _wb_sub, local_map, active_conds, func_map, const_map,
                                param_types=param_types, fn_const_map=fn_const_map,
                                fn_param_types=fn_param_types, unroll_const_map=unroll_const_map,
                                fn_unroll_const_map=fn_unroll_const_map,
                                proc_const=proc_const,
                            )
                        if fo4_state._LOOP_JUMP_STACK[-1][1]:
                            _saw_brk = True
                    ast_inline._poison_proc_const(_eff_lbody, proc_const, func_map=func_map)
                    if not _saw_brk and not _wcapped:
                        if proc_const is not None:
                            proc_const[_wlv] = _wfinal
                        if not active_conds and fo4_state._COND_ELSE_DEPTH[0] == 0:
                            local_map[_wlv] = ast_decl._int_literal_node(_wfinal)
                        else:
                            ast_subst.register_assignment(_wlv, ast_decl._int_literal_node(_wfinal), local_map, active_conds)
                    elif proc_const is not None:
                        proc_const[_wlv] = None
                    if _wcapped:
                        _lhs_names = ast_loops._loop_body_lhs_names(_eff_lbody)
                        _site = ast_loops._report_unroll_cap("behavioral-while", _wlv, _winit,
                                                   _eff_while_node.get("expr"), _wbnd, _wcmp, _wstep, len(_wvals), _lhs_names)
                        _base_names = {_nm.split("[", 1)[0] for _nm in _lhs_names}
                        for _mk, _mv in local_map.items():
                            if isinstance(_mv, synth_ir.AST_NODE_TYPES) and _mk.split("[", 1)[0] in _base_names:
                                ast_subst._mark_proc_dirty(_mk)
                                local_map[_mk] = synth_ir.with_fields(_mv, {"__capped": _site})
                return
            if _wrsn == "unrecognised-step":
                _ms = ast_loops._extract_while_bounded_multistep(_eff_while_node, _wl_init, _wl_cm, is_do_while=_is_dw)
                if _ms is not None and ast_loops._stmt_can_use_while_ssa(_eff_lbody):
                    _ms_lv, _, _, _, _ms_trips = _ms
                    _ms_body = ast_loops._strip_var_writes(_eff_lbody, _ms_lv)
                    _ms_ok = ast_inline._unroll_while_via_ssa(
                        [_ms_body] * _ms_trips, local_map, active_conds, func_map,
                        const_map, param_types, unroll_const_map,
                        fn_const_map, fn_param_types, fn_unroll_const_map,
                        ast_decl._loop_body_decl_names(_eff_lbody), loop_var=None,
                        extra_skip_names={_ms_lv},
                    )
                    if _ms_ok:
                        ast_inline._poison_proc_const(_eff_lbody, proc_const, func_map=func_map)
                        if proc_const is not None:
                            proc_const[_ms_lv] = None
                        return
            _can_fb = (
                fo4_state._WHILE_FB_DEPTH[0] < 2
                and not ast_loops._body_has_fb_hard_blocker(_lbody)
            )
            _fb_iters = ast_loops._unresolved_loop_fb_iters(json_node.get("expr"), _lbody, _wl_cm, is_repeat=False) if _can_fb else 1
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
            with fo4_state.StackFrameScope(fo4_state._LOOP_LOCAL_FRAMES, ast_decl._loop_body_decl_names(_lbody)):
                for k, v in json_node.items():
                    if k not in ("kind", "operator", "operatorToken", "attributes", "type"):
                        walk_json_for_assignments(v, local_map, active_conds, func_map, const_map,
                                                  param_types=param_types, fn_const_map=fn_const_map,
                                                  fn_param_types=fn_param_types,
                                                  fn_unroll_const_map=fn_unroll_const_map,
                                                  unroll_const_map=unroll_const_map,
                                                  proc_const=proc_const)
        ast_inline._poison_proc_const(json_node, proc_const, func_map=func_map)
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
        if not isinstance(arm, synth_ir.AST_NODE_TYPES):
            return
        if arm.get("kind") == "ElseClause":
            _walk_gen_arm(arm.get("clause"), force_scope=force_scope)
            return
        if force_scope or arm.get("kind") not in ("GenerateBlock", "IfGenerate"):
            fo4_state._GEN_ANON_SEQ[0] += 1
            _pfx = "K" if force_scope else "C"
            with fo4_state.StackFrameScope(fo4_state._GEN_SCOPE_STACK, (f"{_pfx}{fo4_state._GEN_ANON_SEQ[0]}", 0)):
                walk_json_for_assignments(arm, local_map, active_conds, func_map, const_map, param_types=param_types,
                                          fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                          unroll_const_map=unroll_const_map)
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
                    if not isinstance(_cit, synth_ir.AST_NODE_TYPES):
                        continue
                    _ck = _cit.get("kind", "")
                    _arm = _cit.get("clause") or _cit.get("block") or _cit.get("statement")
                    if _ck == "DefaultCaseItem":
                        _cg_default = _arm
                        continue
                    _exprs = [
                        _e for _e in (_cit.get("expressions") or [])
                        if isinstance(_e, synth_ir.AST_NODE_TYPES) and _e.get("kind") not in ("Comma", "Token")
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
            if isinstance(_cit, synth_ir.AST_NODE_TYPES):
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
        _gb_lbl = ast_decl._genblock_label(json_node)
        if _gb_lbl:
            _gb_tag = f"B{len(_gb_lbl)}_{_gb_lbl}"
        else:
            fo4_state._GEN_ANON_SEQ[0] += 1
            _gb_tag = f"C{fo4_state._GEN_ANON_SEQ[0]}"
        with fo4_state.StackFrameScope(fo4_state._GEN_SCOPE_STACK, (_gb_tag, 0)):
            _gb_mems = json_node.get("members")
            _gb_lps = ast_decl._w31_scope_lps(_gb_mems) if isinstance(_gb_mems, list) else ()
            _gb_tds = ast_decl._collect_block_typedefs(_gb_mems) if isinstance(_gb_mems, list) else []
            _gb_direct = ast_decl._gen_direct_decl_names(_gb_mems) if isinstance(_gb_mems, list) else set()
            _gb_imp_v, _ = ast_decl._resolve_block_pkg_import_params(_gb_mems) if isinstance(_gb_mems, list) else ({}, set())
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
                    _gb_cand_sigs, _gb_can_mangle = ast_subst._collect_gen_local_signals(_gb_mems, json_node)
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
            if _W31_B_ON and id(json_node) not in ast_loops._W31_SYM_BODIES:
                _w31m = _gb_mems
                _w31l = _gb_lps
                _w31_eval_cm = ast_decl._strip_shadow(ast_loops._w31_scope_cm(_w31l, const_map), _gb_direct)
                if _gb_imp_v:
                    _w31_eval_cm = dict(_w31_eval_cm or {})
                    _w31_eval_cm.update(_gb_imp_v)
                if _w31l and ast_loops._w31_needs_lps(_w31m, _w31l, _w31_eval_cm):
                    _w31t = {}
                    _w31_eval_pt = ast_decl._strip_shadow(param_types, _gb_direct)
                    _w31v, _w31u = ast_decl._eval_block_lps_with_bits(
                        ast_decl._w31_scope_lps_typed(_w31m), _gb_tds, _w31_eval_cm,
                        out_types=_w31t, param_types=_w31_eval_pt,
                    )
                    if _w31v:
                        _gb_base_sh = _gb_direct | {nm for nm, _ in _gb_lps if nm not in _w31v}
                        _w31cm_in = ast_decl._strip_shadow(const_map, _gb_base_sh) or {}
                        if _gb_imp_v:
                            _w31cm_in = dict(_w31cm_in)
                            _w31cm_in.update(_gb_imp_v)
                        _w31ucm_in = ast_loops._eval_block_lps_unroll(
                            unroll_const_map, _w31m, _w31l, _gb_direct, extra_cm=_gb_imp_v
                        )
                        _w31pt = dict(ast_decl._strip_shadow(param_types, _gb_base_sh) or {})
                        _w31pt.update(_w31t)
                        _w31b4 = dict(local_map)
                        _gb_psym = fo4_state._PARAM_SYM_OUT[0]
                        if _gb_psym is not None and unroll_const_map is not None:
                            _saved_clpe = _gb_psym[2]
                            _gb_psym[2] = ast_loops._compute_block_const_lp_env(
                                _saved_clpe, _w31m, _w31l, _gb_direct, const_map,
                                resolved_in_cm=_w31v.keys(), extra_cm=_gb_imp_v,
                            )
                        if _gb_local_sigs:
                            ast_subst._register_gen_mangled_r3(
                                _gb_local_sigs, _gb_scope_tag, _w31m,
                                {**_w31cm_in, **_w31v}, fo4_state._CUR_MODULE[0], _gb_tds,
                            )
                        if _gb_tds:
                            _gb_td_bits = ast_decl._block_typedef_bits_map(_gb_tds, {**_w31cm_in, **_w31v})
                            if _gb_td_bits:
                                _w31cm_in = {**_w31cm_in, **_gb_td_bits}
                                if _w31ucm_in is not None:
                                    _w31ucm_in = ast_subst._merge_unroll_dict(_w31ucm_in, _gb_td_bits)
                        with (fo4_state.StackFrameScope(fo4_state._ENCL_TYPEDEF_STACK, (_gb_tds, {**_w31cm_in, **_w31v})) if _gb_tds else fo4_state.NOOP_SCOPE):
                            try:
                                _w31um = _w31_lp_walk(_w31m, _w31v, _gb_subst, local_map, active_conds,
                                                      func_map, _w31cm_in, skip_decls=bool(_gb_local_sigs),
                                                      local_names=_gb_local_names, param_types=_w31pt, lps_types=_w31t,
                                                      fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                                      unroll_const_map=_w31ucm_in)
                            finally:
                                if _gb_psym is not None and unroll_const_map is not None:
                                    _gb_psym[2] = _saved_clpe
                        ast_loops._w31_stamp(_w31b4, local_map, "%s:%s" % (
                            ast_decl._cur_module_name(), _gb_lbl or "-"),
                            _w31um)
                        return
            _gb_lp_vals = {}
            _gb_lp_types = {}
            if _gb_lps and id(json_node) not in ast_loops._W31_SYM_BODIES:
                _gb_eval_cm = dict(ast_decl._strip_shadow(ast_loops._w31_scope_cm(_gb_lps, const_map), _gb_direct) or {})
                if _gb_imp_v:
                    _gb_eval_cm.update(_gb_imp_v)
                _gb_eval_pt = ast_decl._strip_shadow(param_types, _gb_direct)
                _gb_lp_vals, _ = ast_decl._eval_block_lps_with_bits(
                    ast_decl._w31_scope_lps_typed(_gb_mems), _gb_tds, _gb_eval_cm,
                    out_types=_gb_lp_types, param_types=_gb_eval_pt,
                )
            _gb_sh = _gb_direct | {nm for nm, _ in _gb_lps}
            _gb_cm = ast_decl._strip_shadow(const_map, _gb_sh) or {}
            if _gb_imp_v:
                _gb_cm = dict(_gb_cm)
                _gb_cm.update(_gb_imp_v)
            if _gb_lp_vals:
                _gb_cm = dict(_gb_cm)
                _gb_cm.update(_gb_lp_vals)
            _gb_ucm = (
                ast_loops._eval_block_lps_unroll(unroll_const_map, _gb_mems, _gb_lps, _gb_direct, extra_cm=_gb_imp_v)
                if _gb_lps else ast_subst._strip_shadow_unroll(unroll_const_map, _gb_sh)
            )
            if not _gb_lps and _gb_imp_v and _gb_ucm is not None:
                _gb_ucm = ast_subst._merge_unroll_dict(_gb_ucm, _gb_imp_v)
            _gb_pt = ast_decl._strip_shadow(param_types, _gb_sh)
            if _gb_lp_types:
                _gb_pt = dict(_gb_pt or {})
                _gb_pt.update(_gb_lp_types)
            _gb_psym = fo4_state._PARAM_SYM_OUT[0]
            if _gb_psym is not None and unroll_const_map is not None:
                _saved_clpe = _gb_psym[2]
                _gb_psym[2] = ast_loops._compute_block_const_lp_env(
                    _saved_clpe, _gb_mems, _gb_lps, _gb_direct, const_map,
                    resolved_in_cm=(_gb_lp_vals.keys() if _gb_lp_vals else None), extra_cm=_gb_imp_v,
                )
            if _gb_local_sigs:
                ast_subst._register_gen_mangled_r3(
                    _gb_local_sigs, _gb_scope_tag, _gb_mems,
                    _gb_cm, fo4_state._CUR_MODULE[0], _gb_tds,
                )
            if _gb_tds:
                _gb_td_bits = ast_decl._block_typedef_bits_map(_gb_tds, _gb_cm)
                if _gb_td_bits:
                    _gb_cm = {**_gb_cm, **_gb_td_bits}
                    if _gb_ucm is not None:
                        _gb_ucm = ast_subst._merge_unroll_dict(_gb_ucm, _gb_td_bits)
            with (fo4_state.StackFrameScope(fo4_state._ENCL_TYPEDEF_STACK, (_gb_tds, _gb_cm)) if _gb_tds else fo4_state.NOOP_SCOPE):
                try:
                    if _gb_local_sigs:
                        for m in _gb_mems:
                            if not isinstance(m, synth_ir.AST_NODE_TYPES):
                                continue
                            if m.get("kind") in ("DataDeclaration", "NetDeclaration"):
                                continue
                            if m.get("kind") == "HierarchyInstantiation":
                                walk_json_for_assignments(m, local_map, active_conds, func_map, _gb_cm, param_types=_gb_pt,
                                                          fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                                          unroll_const_map=_gb_ucm)
                                continue
                            _sub_m = ast_subst._fold_const_selects(
                                ast_subst._gen_subst_locals(m, _gb_subst, _gb_local_names, cow=True),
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
                    if _gb_psym is not None and unroll_const_map is not None:
                        _gb_psym[2] = _saved_clpe
            return

    if kind == "LoopGenerate":
        _SINGLE_GEN_KINDS = (
            "ContinuousAssign", "ProceduralBlock",
            "LoopGenerate", "IfGenerate", "CaseGenerate",
        )
        gv, init_val, bound, cmp_op, step, _lf_reason, _ov_iters, _opt_info = ast_subst._resolve_covering_loop_iters(
            ast_decl._extract_genvar_bounds, json_node, const_map, unroll_const_map
        )
        _opt_iters = _opt_info[0] if _opt_info is not None else frozenset()
        block = json_node.get("block", {})
        if isinstance(block, synth_ir.AST_NODE_TYPES) and "members" in block:
            members = block.get("members", [])
        elif isinstance(block, synth_ir.AST_NODE_TYPES) and block.get("kind") in _SINGLE_GEN_KINDS:
            members = [block]
        else:
            members = []
        _dbg = logging.getLogger(__name__)
        # W23-LOOPFORM: bounds resolved but the comparison/step form is
        # unrecognised -- never a silent '<'/+1 default. PER-SITE, no dedup.
        if (gv is not None and init_val is not None and bound is not None
                and _lf_reason is not None):
            ast_loops._warn_loopform_unrecognised("loop-generate", gv, json_node, _lf_reason,
                                        step_field="iterationExpr")
        has_local_decl = any(
            isinstance(m, dict) and m.get("kind") in ("DataDeclaration", "NetDeclaration")
            for m in (members if isinstance(members, list) else [])
        )
        local_sigs, can_mangle = ast_subst._collect_gen_local_signals(members, block) if has_local_decl else ([], False)
        unrollable = (gv is not None and init_val is not None and bound is not None
                      and cmp_op is not None and step is not None
                      and (not has_local_decl or can_mangle))
        if (unrollable and isinstance(block, synth_ir.AST_NODE_TYPES)
                and block.get("kind") not in ("GenerateBlock", "HierarchyInstantiation") + _SINGLE_GEN_KINDS):
            # P-2 (ledger 50.36): a body that is a single statement without
            # begin/end has no `members`, so the unroll below walks nothing.
            ast_loops._gen_noblock_warn(gv)
        if unrollable:
            if isinstance(block, dict) and block.get("kind") == "HierarchyInstantiation":
                _lg_psym_b = fo4_state._PARAM_SYM_OUT[0]
                if _lg_psym_b is not None and gv:
                    _saved_b_clpe = _lg_psym_b[2]
                    _lg_psym_b[2] = ast_decl._strip_shadow(_saved_b_clpe, {gv}) or {}
                try:
                    ast_subst._record_param_sym_inst(
                        block,
                        ast_decl._strip_shadow(const_map, {gv}) or {},
                        ast_subst._strip_shadow_unroll(unroll_const_map, {gv}),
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
                while _tmp_n < max_iter and ast_decl._loop_continues(_tmp_i, bound, cmp_op):
                    _run_vals.append(_tmp_i)
                    _tmp_i += step
                    _tmp_n += 1
                _run_capped = bool(_tmp_n >= max_iter and ast_decl._loop_continues(_tmp_i, bound, cmp_op))
            # W31(b): evaluate loop-body localparams unconditionally per iteration
            # so index localparams (e.g. Idx0/Idx1) resolve alongside nested bounds.
            _w31l = ast_decl._w31_scope_lps(members) if _W31_B_ON else ()
            _lg_direct = ast_decl._gen_direct_decl_names(members) if isinstance(members, list) else set()
            _w31_do_stamp = bool(
                _w31l and ast_loops._w31_needs_lps(members, _w31l, ast_decl._strip_shadow(ast_loops._w31_scope_cm(_w31l, const_map), _lg_direct))
            )
            _w31b4 = dict(local_map) if _w31_do_stamp else None
            _w31any = False
            _w31um = set()
            _raw_lbl = ast_decl._genblock_label(block)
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
            with fo4_state.DepthScope(fo4_state._PSIG_IN_LOOP):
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
                                bool(_lg_lpn and ast_loops._w31_shadows(_sm, _lg_lpn)),
                                bool(local_names and ast_subst._gen_shadows_locals(_sm, local_names)),
                            )
                            _rlhs = ast_loops._loop_body_lhs_names(_sm)
                            _lg_raw_nonsimple[id(_sm)] = (
                                len(_rlhs) >= 256
                                or any(ast_loops._w31_merge_base(_ln) is not None for _ln in _rlhs)
                            )
                            if len(_run_vals) > 1:
                                _lg_tids[id(_sm)] = ast_subst._collect_var_subtree_ids(_sm, _lg_subst_names, nonfold_ids=_loop_nf)
                for i in _run_vals:
                    _is_opt = i in _opt_iters
                    _gen_scope = (
                        fo4_state.CompositeScope(
                            fo4_state.StackFrameScope(fo4_state._GEN_SCOPE_STACK, (blk_label, i)),
                            fo4_state.DepthScope(fo4_state._OPTIONAL_WRITE_DEPTH),
                        )
                        if _is_opt
                        else fo4_state.StackFrameScope(fo4_state._GEN_SCOPE_STACK, (blk_label, i))
                    )
                    with _gen_scope:
                        subst = {gv: ast_decl._int_literal_node(i)}
                        iter_cm = dict(const_map or {})
                        iter_cm[gv] = i
                        iter_ucm = ast_subst._bind_unroll_var(unroll_const_map, gv, i)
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
                        _lg_tds = ast_decl._collect_block_typedefs(members)
                        _w31v = None
                        _w31t = {}
                        if _w31l:
                            _w31cm = dict(ast_decl._strip_shadow(ast_loops._w31_scope_cm(_w31l, iter_cm), _lg_direct) or {})
                            _w31cm[gv] = i
                            _w31_eval_pt = ast_decl._strip_shadow(iter_pt, _lg_direct)
                            _w31v, _w31u = ast_decl._eval_block_lps_with_bits(
                                ast_decl._w31_scope_lps_typed(members),
                                _lg_tds, _w31cm,
                                out_types=_w31t, param_types=_w31_eval_pt,
                            )
                        _lg_unres = _lg_direct | (
                            {nm for nm, _ in _w31l if not _w31v or nm not in _w31v}
                            if _w31l else set()
                        )
                        _eff_iter_cm = dict(ast_decl._strip_shadow(iter_cm, _lg_unres) or {})
                        if _w31v:
                            _eff_iter_cm.update(_w31v)
                        if local_sigs:
                            ast_subst._register_gen_mangled_r3(
                                local_sigs, scope_tag, members, _eff_iter_cm, cur_mod, _lg_tds,
                            )
                        if _w31v:
                            _w31any = True
                            _w31cm_in = ast_decl._strip_shadow(iter_cm, _lg_unres) or {}
                            _w31ucm_in = ast_loops._eval_block_lps_unroll(iter_ucm, members, _w31l, _lg_direct)
                            _w31pt = dict(ast_decl._strip_shadow(iter_pt, _lg_unres) or {})
                            _w31pt.update(_w31t)
                            _lg_psym = fo4_state._PARAM_SYM_OUT[0]
                            if _lg_psym is not None and unroll_const_map is not None:
                                _saved_clpe = _lg_psym[2]
                                _prev_iter = ast_decl._strip_shadow(_saved_clpe, {gv}) or {}
                                _lg_psym[2] = ast_loops._compute_block_const_lp_env(
                                    _prev_iter, members, _w31l, _lg_direct, iter_cm,
                                    resolved_in_cm=_w31v.keys(),
                                )
                            if _lg_tds:
                                _lg_td_bits = ast_decl._block_typedef_bits_map(_lg_tds, _eff_iter_cm)
                                if _lg_td_bits:
                                    _w31cm_in = {**_w31cm_in, **_lg_td_bits}
                                    if _w31ucm_in is not None:
                                        _w31ucm_in = ast_subst._merge_unroll_dict(_w31ucm_in, _lg_td_bits)
                            with (fo4_state.StackFrameScope(fo4_state._ENCL_TYPEDEF_STACK, (_lg_tds, _eff_iter_cm)) if _lg_tds else fo4_state.NOOP_SCOPE):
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
                                    if _lg_psym is not None and unroll_const_map is not None:
                                        _lg_psym[2] = _saved_clpe
                        else:
                            _lp_sh = _lg_direct | ({nm for nm, _ in _w31l} if _w31l else set())
                            _m_cm = ast_decl._strip_shadow(iter_cm, _lp_sh) or {}
                            _m_ucm = (
                                ast_loops._eval_block_lps_unroll(iter_ucm, members, _w31l, _lg_direct)
                                if _w31l else ast_subst._strip_shadow_unroll(iter_ucm, _lg_direct)
                            )
                            _m_pt = ast_decl._strip_shadow(iter_pt, _lp_sh)
                            _lg_psym = fo4_state._PARAM_SYM_OUT[0]
                            if _lg_psym is not None and unroll_const_map is not None:
                                _saved_clpe = _lg_psym[2]
                                _prev_iter = ast_decl._strip_shadow(_saved_clpe, {gv}) or {}
                                _lg_psym[2] = ast_loops._compute_block_const_lp_env(
                                    _prev_iter, members, _w31l, _lg_direct, iter_cm
                                )
                            if _lg_tds:
                                _lg_td_bits = ast_decl._block_typedef_bits_map(_lg_tds, _m_cm)
                                if _lg_td_bits:
                                    _m_cm = {**_m_cm, **_lg_td_bits}
                                    if _m_ucm is not None:
                                        _m_ucm = ast_subst._merge_unroll_dict(_m_ucm, _lg_td_bits)
                            with (fo4_state.StackFrameScope(fo4_state._ENCL_TYPEDEF_STACK, (_lg_tds, _m_cm)) if _lg_tds else fo4_state.NOOP_SCOPE):
                                try:
                                    for m in (members if isinstance(members, list) else []):
                                        if not isinstance(m, synth_ir.AST_NODE_TYPES): continue
                                        # Instances stay symbolic for the existing elaborator path;
                                        # don't unroll them (avoids double-registering instance signals).
                                        if m.get("kind") == "HierarchyInstantiation":
                                            ast_subst._record_param_sym_inst(m, _m_cm, _m_ucm)
                                            continue
                                        if local_sigs and m.get("kind") in ("DataDeclaration", "NetDeclaration"):
                                            continue
                                        _sub_node = (ast_subst._gen_subst_locals(m, subst, local_names, nonfold_ids=_loop_nf, cow=True)
                                                     if local_names else ast_subst._substitute_idents(
                                                         m, subst, nonfold_ids=_loop_nf,
                                                         _has_brk_keys=False, cow=True,
                                                     ))
                                        _sub_m = ast_subst._fold_const_selects(_sub_node, _m_cm, _m_pt)
                                        walk_json_for_assignments(_sub_m,
                                                                  local_map, active_conds, func_map, _m_cm,
                                                                  param_types=_m_pt,
                                                                  fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                                                  unroll_const_map=_m_ucm,
                                                                  fn_unroll_const_map=fn_unroll_const_map)
                                finally:
                                    if _lg_psym is not None and unroll_const_map is not None:
                                        _lg_psym[2] = _saved_clpe
                    n += 1
                if _w31any and _w31_do_stamp:
                    ast_loops._w31_stamp(_w31b4, local_map, "%s:%s" % (ast_decl._cur_module_name(), gv),
                               _w31um)
                if _run_capped:
                    # m3: cap hit -> generate slots beyond it are DROPPED (under-count)
                    _lhs_names = ast_loops._loop_body_lhs_names(members)
                    _site = ast_loops._report_unroll_cap("loop-generate", gv, init_val,
                                               json_node.get("stopExpr", {}).get("right"),
                                               bound, cmp_op, step, n, _lhs_names)
                    # W23-LOOPFORM round-4 fix 2 (MAJOR, same as the
                    # behavioral-for site above): stamp by BASE NAME across
                    # ALL of local_map, not a direct (pre-substitution) key
                    # lookup restricted to ArtificialMux.
                    _base_names = {_nm.split('[', 1)[0] for _nm in _lhs_names}
                    for _mk, _mv in local_map.items():
                        if isinstance(_mv, synth_ir.AST_NODE_TYPES) and _mk.split('[', 1)[0] in _base_names:
                            ast_subst._mark_proc_dirty(_mk)
                            local_map[_mk] = synth_ir.with_fields(_mv, {"__capped": _site})
                    _psig_warn_once(("unroll-cap", "loop-generate", gv),
                                    "generate-for unroll hit the %d cap -- "
                                    "slots beyond the cap DROPPED (under-count)"
                                    % fo4_state._UNROLL_CAP)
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
            ast_loops._w31_bound_unresolved(json_node, gv)
        _w31sb = id(block) if (_W31_B_ON and isinstance(block, synth_ir.AST_NODE_TYPES)) else None
        with fo4_state.CompositeScope(
            lambda: fo4_state.StackFrameScope(fo4_state._LOOP_LOCAL_FRAMES, ast_decl._loop_body_decl_names(block)),
            fo4_state.DepthScope(fo4_state._PSIG_IN_LOOP),  # L1/C3: see the unrolled branch above
            fo4_state.SetMemberScope(ast_loops._W31_SYM_BODIES, _w31sb) if _w31sb is not None else None,
        ):
            _lg_sh = ({gv} if gv else set()) | (
                (ast_decl._gen_direct_decl_names(members) | {nm for nm, _ in ast_decl._w31_scope_lps(members)})
                if isinstance(members, list) else set()
            )
            _lg_cm = ast_decl._strip_shadow(const_map, _lg_sh) or {}
            _lg_ucm = ast_subst._strip_shadow_unroll(unroll_const_map, _lg_sh)
            _lg_pt = ast_decl._strip_shadow(param_types, _lg_sh)
            _lg_psym_f = fo4_state._PARAM_SYM_OUT[0]
            _saved_f_clpe = _lg_psym_f[2] if _lg_psym_f is not None else None
            _stripped_f_clpe = (ast_decl._strip_shadow(_saved_f_clpe, _lg_sh) or {}) if _lg_psym_f is not None else None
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
        return

    if kind == "ConditionalStatement":
        def _cond_uncond_targets(stmt_n):
            if not isinstance(stmt_n, synth_ir.AST_NODE_TYPES):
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
            if sk in ("AssignmentExpression", "NonblockingAssignmentExpression") or sk in ast_subst._COMPOUND_ASSIGN_OPS:
                return set(extract_signals(ast_subst._fold_const_selects(stmt_n.get("left", {}), const_map, param_types)))
            if sk == "ConditionalStatement":
                if "statement" in stmt_n and "elseClause" in stmt_n:
                    return _cond_uncond_targets(stmt_n["statement"]) & _cond_uncond_targets(stmt_n["elseClause"])
                return set()
            return set()

        pred_conds = list(active_conds)
        pred = json_node.get("predicate", {})
        if isinstance(pred, synth_ir.AST_NODE_TYPES):
            for cond in pred.get("conditions", []):
                if isinstance(cond, synth_ir.AST_NODE_TYPES):
                    expr = cond.get("expr", {})
                    if expr:
                        _fe = ast_subst._fold_const_selects(expr, const_map, param_types)
                        ast_subst._record_param_sym_reads(_fe, const_map, unroll_const_map)
                        pred_conds.append(_fe)
        if isinstance(pred, synth_ir.AST_NODE_TYPES):
            if proc_const is not None:
                ast_inline._poison_proc_const(pred, proc_const, func_map=func_map)
            if ast_loops._has_side_effect_expr(pred):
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
            with fo4_state.DepthScope(fo4_state._COND_ELSE_DEPTH):
                walk_json_for_assignments(json_node["elseClause"], local_map, pred_conds, func_map, const_map, param_types=param_types,
                                          fn_const_map=fn_const_map, fn_param_types=fn_param_types, fn_unroll_const_map=fn_unroll_const_map,
                                          unroll_const_map=unroll_const_map, proc_const=_else_pc)
        if proc_const is not None:
            ast_loops._merge_proc_const(proc_const, [_then_pc, _else_pc])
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
            if isinstance(assign, synth_ir.AST_NODE_TYPES):
                lhs_f = ast_subst._fold_const_selects(assign.get("left", {}), const_map, param_types)
                rhs_f = ast_subst._fold_const_selects(assign.get("right", {}), const_map, param_types)
                rhs = ast_inline.inline_calls_in_tree(
                    rhs_f, func_map, caller_cm=const_map, caller_pt=param_types,
                    fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                    caller_ucm=unroll_const_map, fn_unroll_const_map=fn_unroll_const_map,
                )
                _lhs_sigs = extract_signals(lhs_f)
                _lhs_u = ast_decl._unwrap_prop_seq(lhs_f)
                while isinstance(_lhs_u, synth_ir.AST_NODE_TYPES) and _lhs_u.get("kind") == "ParenthesizedExpression":
                    _lhs_u = ast_decl._unwrap_prop_seq(_lhs_u.get("expression") or _lhs_u.get("expr"))
                _is_concat_lhs = (
                    isinstance(_lhs_u, synth_ir.AST_NODE_TYPES) and _lhs_u.get("kind") == "ConcatenationExpression"
                    and len(_lhs_sigs) > 1 and isinstance(rhs, synth_ir.AST_NODE_TYPES)
                )
                _rhs_reg = synth_ir.with_fields(rhs, {"__concat_lhs": True}) if _is_concat_lhs else rhs
                for lhs_name in _lhs_sigs:
                    _rhs_eff = _rhs_reg if _is_concat_lhs else _wrap_dyn_write_rhs(_rhs_reg, lhs_f, lhs_name, const_map)
                    ast_subst._record_param_sym_lhs(lhs_name, _rhs_eff, const_map, unroll_const_map, is_ff=False, lhs_node=lhs_f)
                    ast_subst._register_assignment_expand(lhs_name, _rhs_eff, local_map, active_conds)
        return

    # Compound assignments (`|=`, `&=`, `+=`, ...) have their own AST kind
    # in slang -- `OrAssignmentExpression`, `AndAssignmentExpression`, etc.
    # Without this mapping the walker silently dropped every `|=` in a
    # behavioral for-loop body, leaving the lhs stuck at its init value.
    # Rewrite `lhs op= rhs` to `lhs = lhs op rhs` so the rest of the
    # assignment flow (function inlining, register_assignment, mux merge)
    # handles them as plain blocking assigns.
    if kind in ast_subst._COMPOUND_ASSIGN_OPS:
        ast_inline._poison_proc_const(json_node, proc_const, func_map=func_map)
        bin_op = ast_subst._COMPOUND_ASSIGN_OPS[kind]
        lhs_node = ast_subst._fold_const_selects(json_node.get("left", {}), const_map, param_types)
        rhs_node = ast_subst._fold_const_selects(json_node.get("right", {}), const_map, param_types)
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
        rhs = ast_inline.inline_calls_in_tree(
            synth_rhs, func_map, caller_cm=const_map, caller_pt=param_types,
            fn_const_map=fn_const_map, fn_param_types=fn_param_types,
            caller_ucm=unroll_const_map, fn_unroll_const_map=fn_unroll_const_map,
        )
        for lhs_name in extract_signals(lhs_node):
            _rhs_eff = _wrap_dyn_write_rhs(rhs, lhs_node, lhs_name, const_map)
            ast_subst._record_param_sym_lhs(lhs_name, _rhs_eff, const_map, unroll_const_map, is_ff=False, lhs_node=lhs_node)
            ast_subst.register_assignment(lhs_name, _rhs_eff, local_map, active_conds)
        return

    if kind in ("AssignmentExpression", "NonblockingAssignmentExpression"):
        op = json_node.get("operator", "")
        op_tok = json_node.get("operatorToken", {})
        if isinstance(op_tok, dict):
            op_text = op_tok.get("text", "")
            if op_text: op = op_text

        is_ff = (op == "<=" or "Nonblocking" in op or "Nonblocking" in kind)
        lhs_f = ast_subst._fold_const_selects(json_node.get("left", {}), const_map, param_types)
        rhs_f = ast_subst._fold_const_selects(json_node.get("right", {}), const_map, param_types)
        if proc_const is not None:
            if is_ff:
                ast_inline._poison_proc_const(json_node, proc_const, func_map=func_map)
            else:
                _pc_lhs = extract_single_name(lhs_f)
                if _pc_lhs and "[" not in _pc_lhs and "." not in _pc_lhs:
                    ast_inline._poison_proc_const(rhs_f, proc_const, func_map=func_map)
                    _pc_cm = dict(const_map or {})
                    for _pk, _pv in proc_const.items():
                        if isinstance(_pv, int) and not isinstance(_pv, bool):
                            _pc_cm[_pk] = _pv
                        else:
                            _pc_cm.pop(_pk, None)
                    _pc_val = _eval_const_int(rhs_f, _pc_cm)
                    proc_const[_pc_lhs] = _pc_val if (isinstance(_pc_val, int) and not isinstance(_pc_val, bool)) else None
                else:
                    ast_inline._poison_proc_const(json_node, proc_const, func_map=func_map)
        rhs = ast_inline.inline_calls_in_tree(
            rhs_f, func_map, caller_cm=const_map, caller_pt=param_types,
            fn_const_map=fn_const_map, fn_param_types=fn_param_types,
            caller_ucm=unroll_const_map, fn_unroll_const_map=fn_unroll_const_map,
        )

        _lhs_sigs = extract_signals(lhs_f)
        _lhs_u = ast_decl._unwrap_prop_seq(lhs_f)
        while isinstance(_lhs_u, synth_ir.AST_NODE_TYPES) and _lhs_u.get("kind") == "ParenthesizedExpression":
            _lhs_u = ast_decl._unwrap_prop_seq(_lhs_u.get("expression") or _lhs_u.get("expr"))
        _is_concat_lhs = (
            isinstance(_lhs_u, synth_ir.AST_NODE_TYPES) and _lhs_u.get("kind") == "ConcatenationExpression"
            and len(_lhs_sigs) > 1 and isinstance(rhs, synth_ir.AST_NODE_TYPES)
        )
        _rhs_reg = synth_ir.with_fields(rhs, {"__concat_lhs": True}) if _is_concat_lhs else rhs
        for lhs_name in _lhs_sigs:
            _rhs_eff = (_rhs_reg if (is_ff or _is_concat_lhs)
                        else _wrap_dyn_write_rhs(_rhs_reg, lhs_f, lhs_name, const_map))
            ast_subst._record_param_sym_lhs(lhs_name, _rhs_eff, const_map, unroll_const_map, is_ff=is_ff, lhs_node=lhs_f)
            ast_subst._register_assignment_expand(lhs_name, _rhs_eff, local_map, active_conds, is_ff=is_ff)
        return

    if kind == "VariableDeclarator":
        name_node = json_node.get("name", {})
        lhs_name = get_text_safe(name_node)
        init = json_node.get("initializer")
        if init and isinstance(init, synth_ir.AST_NODE_TYPES):
            if init.get("kind") == "EqualsValueClause":
                init = init.get("expr", {})
            if lhs_name and isinstance(init, synth_ir.AST_NODE_TYPES):
                init_f = ast_subst._fold_const_selects(init, const_map, param_types)
                if proc_const is not None:
                    ast_inline._poison_proc_const(init_f, proc_const, func_map=func_map)
                    _pc_cm = dict(const_map or {})
                    for _pk, _pv in proc_const.items():
                        if isinstance(_pv, int) and not isinstance(_pv, bool):
                            _pc_cm[_pk] = _pv
                        else:
                            _pc_cm.pop(_pk, None)
                    _pc_val = _eval_const_int(init_f, _pc_cm)
                    proc_const[lhs_name] = _pc_val if (isinstance(_pc_val, int) and not isinstance(_pc_val, bool)) else None
                rhs = ast_inline.inline_calls_in_tree(
                    init_f, func_map, caller_cm=const_map, caller_pt=param_types,
                    fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                    caller_ucm=unroll_const_map, fn_unroll_const_map=fn_unroll_const_map,
                )
                ast_subst._record_param_sym_lhs(lhs_name, rhs, const_map, unroll_const_map, is_ff=False)
                ast_subst.register_assignment(lhs_name, rhs, local_map, active_conds)
        elif proc_const is not None and lhs_name:
            proc_const[lhs_name] = None
        return

    if kind in ast_subst._CONST_FOR_INC_DEC_KINDS and proc_const is not None:
        _inc_nm = extract_single_name(json_node.get("operand"))
        if _inc_nm and "[" not in _inc_nm and "." not in _inc_nm:
            _cur_pc = proc_const.get(_inc_nm)
            if isinstance(_cur_pc, int) and not isinstance(_cur_pc, bool):
                proc_const[_inc_nm] = _cur_pc + (1 if "increment" in kind else -1)
            else:
                proc_const[_inc_nm] = None
        else:
            ast_inline._poison_proc_const(json_node.get("operand"), proc_const, func_map=func_map)

    for k, v in json_node.items():
        if k not in ("kind", "operator", "attributes", "type") and k not in ast_subst._SUBST_SKIP_KEYS and isinstance(v, synth_ir.AST_CONTAINER_TYPES):
            walk_json_for_assignments(v, local_map, active_conds, func_map, const_map, param_types=param_types,
                                      fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                      unroll_const_map=unroll_const_map,
                                      fn_unroll_const_map=fn_unroll_const_map,
                                      proc_const=proc_const)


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
        sub[nm] = ast_decl._typed_int_literal_node(v, (lps_types or {}).get(nm))
    icm = dict(cm or {})
    icm.update(lps_vals)
    iucm = ast_subst._merge_unroll_dict(unroll_const_map, lps_vals)
    ipt = dict(param_types or {})
    if lps_types:
        ipt.update(lps_types)
    lpn = frozenset(lps_vals)
    _lp_nf = nonfold_ids if nonfold_ids is not None else {}
    _all_subst_simple = (
        raw_lhs_has_nonsimple is not None
        and all(
            isinstance(_sv, synth_ir.AST_NODE_TYPES) and (
                (_sv.get("kind") == "IntegerLiteralExpression"
                 and isinstance(_sv.get("literal"), dict)
                 and str(_sv["literal"].get("text", "")).isdigit())
                or (_sv.get("kind") == "IdentifierName"
                    and isinstance(_sv.get("identifier"), dict)
                    and bool(ast_subst._SIMPLE_INDEX_RE1.match(str(_sv["identifier"].get("text", "")))))
            )
            for _sv in subst.values()
        )
    )
    merged = set()
    with fo4_state.StackFrameScope(ast_loops._W31_INJECTED, lpn):
        for m in members if isinstance(members, list) else ():
            if not isinstance(m, synth_ir.AST_NODE_TYPES):
                continue
            if m.get("kind") == "HierarchyInstantiation":
                ast_subst._record_param_sym_inst(m, icm, iucm)
                if skip_inst:
                    continue
            if skip_decls and m.get("kind") in ("DataDeclaration", "NetDeclaration"):
                continue
            _m_tids = target_ids_map.get(id(m)) if target_ids_map is not None else None
            if not (_all_subst_simple and not raw_lhs_has_nonsimple.get(id(m), True)):
                _m_sub = ast_subst._substitute_idents(m, subst, nonfold_ids=_lp_nf, _has_brk_keys=False, cow=cow, target_ids=_m_tids)
                for lhs in ast_loops._loop_body_lhs_names(_m_sub):
                    b = ast_loops._w31_merge_base(lhs)
                    if b:
                        merged.add(b)
            _sh_lp = _sh_loc = None
            if shadow_info is not None:
                _si = shadow_info.get(id(m))
                if _si is not None:
                    _sh_lp, _sh_loc = _si
            _sub_m = ast_subst._fold_const_selects(
                ast_loops._w31_subst(m, sub, lpn, local_names, nonfold_ids=_lp_nf, cow=cow,
                           has_lp_shadow=_sh_lp, has_loc_shadow=_sh_loc, target_ids=_m_tids),
                icm, ipt,
            )
            walk_json_for_assignments(_sub_m, local_map,
                                      active_conds, func_map, icm, param_types=ipt,
                                      fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                      unroll_const_map=iucm,
                                      fn_unroll_const_map=fn_unroll_const_map)
    return {b for b in merged if b not in local_map}


def _run_unresolved_loop_fallback(full_node, lbody, wcond, wlv, wl_cm,
                                  local_map, active_conds, func_map,
                                  const_map, param_types, fn_const_map,
                                  fn_param_types, fn_unroll_const_map,
                                  unroll_const_map, proc_const,
                                  is_repeat=False, step_stmts=None,
                                  init_const_names=None, hdr_decls=None):
    """Conservative fallback walk for unresolved while/do-while/repeat/for loops."""
    _brk_conds = ast_loops._collect_while_break_conds(lbody)
    _b_decls = ast_decl._loop_body_decl_names(lbody) | set(hdr_decls or ())
    _fb_iters = ast_loops._unresolved_loop_fb_iters(wcond, lbody, wl_cm, is_repeat=is_repeat)
    _fb_conds = list(active_conds)
    if (isinstance(wcond, synth_ir.AST_NODE_TYPES) and wcond
            and wcond.get("kind") != "EmptyExpression"
            and _eval_const_int(wcond, wl_cm) is None):
        _fb_conds.append(wcond)
    for _bc in _brk_conds:
        if isinstance(_bc, synth_ir.AST_NODE_TYPES) and _eval_const_int(_bc, wl_cm) is None:
            _fb_conds.append(_bc)

    _did_for_init = False
    if isinstance(full_node, synth_ir.AST_NODE_TYPES) and full_node.get("kind") == "ForLoopStatement":
        _for_inits = full_node.get("initializers")
        if _for_inits:
            with fo4_state.StackFrameScope(fo4_state._LOOP_LOCAL_FRAMES, _b_decls):
                walk_json_for_assignments(
                    _for_inits, local_map, active_conds, func_map, const_map,
                    param_types=param_types, fn_const_map=fn_const_map,
                    fn_param_types=fn_param_types,
                    fn_unroll_const_map=fn_unroll_const_map,
                    unroll_const_map=unroll_const_map,
                    proc_const=proc_const,
                )
            _did_for_init = True

    # Fast linear SSA path inside an outer static loop (KEEP-61-b): avoids
    # growing ArtificialMux trees across outer iterations.
    if (fo4_state._FOR_LOOP_DEPTH[0] > 0
            and fo4_state._COND_ELSE_DEPTH[0] == 0
            and ast_loops._stmt_can_use_while_ssa(lbody)):
        _fast_ctrs = ast_inline._while_fb_counter_vars(
            lbody, wcond, _brk_conds, wlv, local_map, wl_cm,
            step_stmts=step_stmts, init_const_names=init_const_names,
        )
        _fast_ok = False
        with fo4_state.CompositeScope(
            fo4_state.SlotValueScope(fo4_state._OPT_WRITE_OUT, None),
            fo4_state.DepthScope(fo4_state._WHILE_FB_DEPTH),
        ):
            _fast_ok = ast_inline._unroll_while_via_ssa(
                [lbody] * _fb_iters, local_map, active_conds, func_map,
                const_map, param_types, unroll_const_map,
                fn_const_map, fn_param_types, fn_unroll_const_map,
                _b_decls, loop_var=None, wrap_conds=_fb_conds,
                force_overwrite_scalars=True, extra_skip_names=_fast_ctrs,
                step_stmts=step_stmts,
            )
        if _fast_ok:
            return True

    _fb_snap_memo = {}
    _pre_snap = {
        _sk: ast_loops._snapshot_mux_for_ssa(_sv, _fb_snap_memo)
        for _sk, _sv in local_map.items()
        if isinstance(_sv, synth_ir.AST_NODE_TYPES) and not _sv.get("__uninit_decl")
    }
    with fo4_state.StackFrameScope(fo4_state._LOOP_LOCAL_FRAMES, _b_decls):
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

    _counter_vars = ast_inline._while_fb_counter_vars(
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
            len(_tv.get("branches") or ()) if isinstance(_tv, synth_ir.AST_NODE_TYPES) and _tv.get("kind") == "ArtificialMux" else -1,
        )
        for _tk, _tv in _tmp_map.items()
    }
    _fb_ok = False
    with fo4_state.CompositeScope(
        fo4_state.SlotValueScope(fo4_state._OPT_WRITE_OUT, None),
        fo4_state.SlotValueScope(fo4_state._COND_ELSE_DEPTH, 0),
        fo4_state.DepthScope(fo4_state._WHILE_FB_DEPTH),
    ):
        if ast_loops._stmt_can_use_while_ssa(lbody):
            _fb_ok = ast_inline._unroll_while_via_ssa(
                [lbody] * _fb_iters, _tmp_map, [], func_map,
                const_map, param_types, unroll_const_map,
                fn_const_map, fn_param_types, fn_unroll_const_map,
                _b_decls, loop_var=None, extra_skip_names=_counter_vars,
                step_stmts=step_stmts,
            )
        if not _fb_ok:
            _fb_body = ast_loops._strip_jumps_for_fb(lbody)
            _tmp_pc = {}
            _pop_keys = _counter_vars | _b_decls
            for _iter_idx in range(_fb_iters):
                if _iter_idx >= 1 and _pop_keys:
                    for _tk in list(_tmp_map.keys()):
                        if _tk.split("[", 1)[0].split(".", 1)[0] in _pop_keys:
                            _tmp_map.pop(_tk, None)
                    for _pk in _pop_keys:
                        _tmp_pc.pop(_pk, None)
                with fo4_state.StackFrameScope(fo4_state._LOOP_LOCAL_FRAMES, _b_decls):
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
            _fb_ok = True
    if _fb_ok:
        for _tk, _tv in _tmp_map.items():
            _base_k = _tk.split("[", 1)[0].split(".", 1)[0]
            _cur_sig = (
                id(_tv),
                len(_tv.get("branches") or ()) if isinstance(_tv, synth_ir.AST_NODE_TYPES) and _tv.get("kind") == "ArtificialMux" else -1,
            )
            if (_base_k not in _counter_vars and _base_k not in _b_decls
                    and isinstance(_tv, synth_ir.AST_NODE_TYPES) and _cur_sig != _tmp_before.get(_tk)):
                ast_subst.register_assignment(_tk, _tv, local_map, _fb_conds)
    return _fb_ok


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
# def -> {psig -> {'sel': set, 'unsel': set, 'params': {name: int}}}


# (def, psig) -> per-psig signal map


# defs with >=1 per-psig map built (resolver gate)


# (def, psig) while a per-psig walk is active, else None


# one-shot warning keys


# [hit defs, per-psig walks, seconds] per run


# defs whose SYNTAX has a bare param-conditional if-gen


# walked defs with >=1 surveyed psig selection record


# def -> {attempts, hit, fb_nobody, fb_nopsig, fb_nomap, first_reason}


# walk-side fo4_state._IFGEN_SELECTION lookups: [hit, miss/fallback]


# (def, psig) dropped by the sel/unsel conflict guard


# >0 while walking inside a LoopGenerate body (any mode)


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
    while isinstance(node, synth_ir.AST_NODE_TYPES):
        txt = fo4_state._SV_LITERAL_RE.sub(" ", _syntax_text(node.get("condition")))
        txt = ast_subst._DOL_IDENT_RE.sub(" ", txt)
        for ident in fo4_state._IDENT_RE.findall(txt):
            if ident not in names:
                return False
        ec = node.get("elseClause")
        inner = None
        if isinstance(ec, synth_ir.AST_NODE_TYPES):
            inner = ec.get("clause") if ec.get("kind") == "ElseClause" else ec
        node = inner if (isinstance(inner, synth_ir.AST_NODE_TYPES)
                         and inner.get("kind") == "IfGenerate") else None
    return True


def _ifgen_chain(ifgen):
    """All (label, GenerateBlock) arms of an if-generate chain, following
    nested IfGenerate nodes through ElseClause (if / else-if / ... / else)."""
    out = []
    blk = ifgen.get("block")
    if isinstance(blk, synth_ir.AST_NODE_TYPES):
        out.append((ast_decl._genblock_label(blk), blk))
    ec = ifgen.get("elseClause")
    if isinstance(ec, synth_ir.AST_NODE_TYPES):
        inner = ec.get("clause") if ec.get("kind") == "ElseClause" else ec
        if isinstance(inner, synth_ir.AST_NODE_TYPES):
            if inner.get("kind") == "IfGenerate":
                out.extend(_ifgen_chain(inner))
            else:
                if inner.get("kind") != "GenerateBlock":
                    inner = inner.get("block", inner)
                if isinstance(inner, synth_ir.AST_NODE_TYPES):
                    out.append((ast_decl._genblock_label(inner), inner))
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
        if isinstance(n, synth_ir.AST_NODE_TYPES):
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
                if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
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
    _cm = ast_decl.extract_param_values(mod_json, overrides=_ov, skip_keys=_skip_p,
                               scope_defaults=_mod_scope_base)
    _pt = ast_decl.extract_param_types(mod_json, _cm)
    fo4_state._PSIG_CONST_MAPS[(mod_name, psig)] = (_cm, _pt)
    _fold_reads_p = set()
    _opt_writes_p = set()
    _psig_walk_cm = {**_scope_ext, **_cm} if _scope_ext else _cm
    with fo4_state.module_walk_scope(mod_name, (mod_name, psig), None, _fold_reads_p, _opt_writes_p):
        _pm = {}
        walk_json_for_assignments(mod_json, _pm, func_map=fmap,
                                  const_map=_psig_walk_cm, param_types=_pt)
        fo4_state._PSIG_MODULE_MAP[(mod_name, psig)] = _pm
        if _fold_reads_p:
            fo4_state._SIGMAP_FOLDED_READS[id(_pm)] = frozenset(_fold_reads_p)
        if _opt_writes_p:
            fo4_state._SIGMAP_OPT_WRITES[id(_pm)] = frozenset(_opt_writes_p)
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
        and (_spec is None or (not ast_subst._has_loop_generate(_spec[0]) and not ast_subst._has_param_for_loop(_spec[0])))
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
            (ast_decl._strip_shadow(_def_pair[0], _skip_keys), ast_decl._strip_shadow(_def_pair[1], _skip_keys)),
        )
    if len(_spec) >= 5:
        mod_json, fmap, _def_ov, _mod_scope_base, _scope_ext = _spec[:5]
    else:
        mod_json, fmap, _def_ov = _spec
        _mod_scope_base, _scope_ext = None, None
    _ov = dict(_def_ov)
    _ov.update(_agreed_rp)
    _cm = ast_decl.extract_param_values(mod_json, overrides=_ov, skip_keys=_skip_keys,
                               scope_defaults=_mod_scope_base)
    _pt = ast_decl.extract_param_types(mod_json, _cm)
    _lazy_recipe = fo4_state._PSIG_LAZY_RECIPES.get(ast_mod_type)
    _lazy_by_psig = _lazy_recipe[5] if _lazy_recipe is not None else None
    _ucm_list = []
    for _ps_b in _sorted_psigs:
        _pair_b = fo4_state._PSIG_CONST_MAPS.get((ast_mod_type, _ps_b))
        if _pair_b is not None and isinstance(_pair_b[0], synth_ir.AST_NODE_TYPES):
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
            _ucm_list.append(ast_decl.extract_param_values(mod_json, overrides=_uov, skip_keys=_uskip,
                                                  scope_defaults=_mod_scope_base))
    _ucm_tuple = tuple(_ucm_list) if _ucm_list else None
    _walk_cm = {**_scope_ext, **_cm} if _scope_ext else _cm
    _walk_ucm = (
        tuple({**_scope_ext, **u} if isinstance(u, synth_ir.AST_NODE_TYPES) else u for u in _ucm_tuple)
        if (_ucm_tuple and _scope_ext) else _ucm_tuple
    )
    _pm = {}
    _sym_lhs = set()
    _sym_reads = set()
    _sym_inst = {}
    _fold_reads = set()
    _opt_writes = set()
    with fo4_state.module_walk_scope(
        ast_mod_type,
        (ast_mod_type, _sel_psig) if _sel_psig is not None else None,
        [_sym_lhs, _sym_reads, {}, _sym_inst] if _ucm_tuple else None,
        _fold_reads,
        _opt_writes,
    ):
        walk_json_for_assignments(mod_json, _pm, func_map=fmap, const_map=_walk_cm, param_types=_pt,
                                  unroll_const_map=_walk_ucm)
    if _ucm_tuple:
        _mod_stripped = frozenset(ast_subst._active_stripped_params(_cm, _ucm_tuple))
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


def _psig_of_body_memo(body):
    """Plain pass-through -- NO memoization is implemented. A safe memo
    would need a string key (scope path); keying on wrapper id() is the
    documented PySlang trap (fresh wrapper per C++ node access -> zero
    hits + unbounded growth). Kept as the single call point so a future
    string-keyed memo lands in one place."""
    return _psig_of_body(body)
