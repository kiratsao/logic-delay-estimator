"""Thin compatibility facade for Wave A1a move-only split of ast_extract.py."""

import sys as _sys

import ast_decl
import ast_subst
import ast_loops
import ast_inline
import ast_walk

from ast_decl import (
    _ONE_BIT_LOGICAL_KINDS, _PARAM_WALK_SKIP_KINDS, _R3_LITERAL_BOUND, _R3_TYPE_NODE_KINDS,
    _RANGE_SELECT_KINDS, _apply_param_decl_type, _block_typedef_bits_map,
    _census_scan_wrapper_params, _collect_block_typedefs, _collect_enum_member_names,
    _collect_module_local_nonparam_names, _collect_pkg_import_names, _cur_module_name,
    _direct_block_decl_names, _eval_bits_call_in_scope, _eval_block_lps_with_bits,
    _eval_r3_decl_entry_bits, _eval_r3_decl_entry_shape, _eval_r3_type_entry_bits,
    _eval_r3_type_name_bits, _eval_select_index, _eval_type_node_bits_readonly,
    _extract_genvar_bounds, _extract_loop_step, _extract_pkg_import_pairs, _extract_step_value,
    _fast_plain_lit_info, _gen_direct_decl_names, _genblock_label, _has_bits_call,
    _int_literal_node, _is_canon_int_lit, _is_unqual_named_type, _loop_body_decl_names,
    _loop_continues, _named_type_packed_selectors, _param_decl_type_info,
    _param_unresolved_reason, _parent_prefixes, _r3_dims_of, _r3_type_name, _r3_types_equiv,
    _resolve_block_pkg_import_params, _resolve_lexical_typedef_map, _resolve_pkg_import_params,
    _resolve_step_and_reason, _step_reaches_bound, _strip_shadow, _subst_bits_in_expr,
    _typed_int_literal_node, _unwrap_prop_seq, _w19_collect_param_leaves, _w31_eval_lps,
    _w31_scope_lps, _w31_scope_lps_typed, extract_decl_widths, extract_param_types,
    extract_param_values, parse_module_interface,
)
from ast_subst import (
    _ALWAYS_NONCONST_KINDS, _BASE_IDENT_RE, _COMPOUND_ASSIGN_OPS, _CONST_FOR_INC_DEC_KINDS,
    _DOL_IDENT_RE, _FOLD_LEAF_KINDS, _FOLD_SKIP_KEYS, _NEVER_FOLD_KINDS, _PLAIN_NAME_KINDS,
    _POISON_SKIP_KEYS, _PROPAGATED_DUNDERS, _SEL_IDENT_SKIP_KEYS, _SIMPLE_INDEX_RE1,
    _SIMPLE_INDEX_RE2, _SIMPLE_INDEX_RE3, _SUBST_LEAF_KINDS, _SUBST_SKIP_KEYS,
    _active_stripped_params, _apply_member_to_expr, _apply_select_to_expr,
    _apply_seq_pkg_import, _array_select_mux_info, _assignment_is_accumulating,
    _ast_expr_uses_any_ident, _ast_node_has_folded_sym_select, _base_ident, _bind_unroll_var,
    _block_has_const_for_features, _collect_folded_select_signals, _collect_gen_local_signals,
    _collect_select_ident_signals, _collect_select_signals_where, _collect_var_subtree_ids,
    _copy_dunders, _eval_const_cond_stmt, _expr_proven_nonconst, _extract_bracket_segs,
    _extract_decl_packed_meta, _extract_lhs_targets, _extract_member_tag_and_sels,
    _extract_nonconst_sel_exprs, _find_func_return, _fold_const_selects,
    _for_header_decl_names, _gen_shadows_locals, _gen_subst_locals, _has_loop_generate,
    _has_param_for_loop, _has_shadow_prefix, _has_sized_or_based_lit, _is_int_scalar_decl_type,
    _is_loop_local_name, _is_nonfold, _is_range_slice_with_parent_in_map, _is_union_node,
    _iter_signal_selectors, _last_assign_rhs_to, _lhs_written_bases, _mark_proc_dirty,
    _member_position_guard, _merge_local_sibling_writes, _merge_scoped_local_siblings,
    _merge_unroll_dict, _node_mentions_base, _overlapping_local_sub_keys, _packed_dims_product,
    _packed_selectors_product, _project_dotted_member, _r3_lookup_type_ast,
    _r3_lookup_type_raw, _r3_member_decl_meta, _r3_peel_one_array_dim, _r3_type_is_union,
    _record_folded_select_reads, _record_param_sym_inst, _record_param_sym_lhs,
    _record_param_sym_reads, _register_assignment_expand, _register_gen_mangled_r3,
    _replace_decl_dunders, _resolve_covering_loop_iters, _resolve_lhs_target,
    _resolve_union_scoped_read, _restore_scalar_locals, _scalar_base_name, _selector_has_range,
    _signal_node_selectors_use_any_ident, _split_access_steps, _stamp_decl_meta_on_node,
    _stamp_folded_select_lit, _strip_shadow_unroll, _substitute_idents, _with_newer_sub_keys,
    extract_function_decls, register_assignment,
)
from ast_loops import (
    _ACC_BINOP_KINDS, _LOOP_STMT_KINDS, _SIDE_EFFECT_KINDS, _W31_IDENT_TXT,
    _WHILE_DECL_ONLY_KINDS, _WHILE_FB_HARD_BLOCKER_KINDS, _WHILE_SSA_BLOCKER_KINDS,
    _advance_while_step, _analyze_loop_body_accum, _ast_mentions_any_ident, _bare_ident_name,
    _body_has_fb_hard_blocker, _body_has_nested_loop, _build_while_iter_stmt,
    _collect_all_idents, _collect_proc_block_info, _collect_proc_reassigned_bases,
    _collect_proc_reassignment_info, _collect_selector_idents, _collect_while_break_conds,
    _compute_block_const_lp_env, _compute_while_run_vals, _contains_ast_kind,
    _detect_popcount_for, _detect_sticky_first_hit_for, _eval_block_lps_unroll,
    _extract_bound_expr, _extract_for_bounds, _extract_jump_preds, _extract_logical_zero_ident,
    _extract_predicate_expr, _extract_single_plain_predicate, _extract_while1_leading_break,
    _extract_while_bounded_multistep, _extract_while_bounds, _extract_while_step,
    _flatten_logical_and, _gen_noblock_sites, _gen_noblock_warn, _has_side_effect_expr,
    _invert_while_exit_cond, _is_bare_any_const_int, _is_bare_const_int, _is_pure_break_stmt,
    _jump_stmt_kind, _loop_body_lhs_names, _merge_proc_const, _rebuild_logical_and,
    _report_unroll_cap, _snapshot_mux_for_ssa, _static_bound_bitwidth, _stmt_can_use_while_ssa,
    _stmt_jump_kinds, _stmt_must_step_var, _stmt_writes_var, _strict_bare_ident,
    _strip_jumps_for_fb, _strip_var_writes, _unresolved_loop_fb_iters, _unwrap_parens_expr,
    _unwrap_while_expr, _w31_bound_sites, _w31_bound_unresolved, _w31_merge_base,
    _w31_needs_lps, _w31_scope_cm, _w31_shadows, _w31_stamp, _w31_subst,
    _warn_loopform_unrecognised, _while_ssa_decl_meta, _while_step_reaches_bound,
)
from ast_inline import (
    _DAG_DEPTH_SKIP_KEYS, _DISALLOWED_TPL_ACTUAL_KINDS, _FN_INLINE_CALL_CAP,
    _FN_INLINE_DAG_CAP, _FN_INLINE_DAG_DEPTH_CAP, _SCALAR_FORMAL_KINDS, _SSA_CHUNK_DEPTH,
    _SSA_RAW_DEPTH, _apply_inline_iter_jumps, _body_assigns_func_name, _body_has_return_stmt,
    _branch_var_val, _cached_dag_depth, _call_may_mutate_arg_bases, _clear_sub_keys,
    _collect_inline_loop_conds, _collect_proc_written_bases, _collect_ssa_slot_ids,
    _combine_jump_guard, _dag_budget_account, _dag_budget_trip, _dag_depths, _dag_node_op,
    _ensure_cached_depth, _eval_cond_expr_inline, _extract_call_fname,
    _extract_for_header_exprs, _fork_loop_budget, _func_has_loop, _inline_single_walk_loop,
    _is_cons_budget, _make_conservative_budget, _make_dag_budget, _maybe_checkpoint_ssa,
    _merge_fn_snapshots, _mux_jump_snaps, _negate_any_guard, _poison_modified_scalars,
    _poison_proc_const, _process_stmt_inline, _scope_update_param_decl, _stamp_fn_loop_cap,
    _stamp_lhs_family, _stamp_var_dict, _tree_has_invocation, _unroll_while_via_ssa,
    _while_fb_counter_vars, _wrap_ssa_graph, inline_calls_in_tree, inline_function_call,
)
from ast_walk import (
    _ensure_psig_built, _extract_dyn_elem_fixed_bit_sels, _extract_dyn_write_part_sels,
    _ifgen_chain, _ifgen_cond_loop_invariant, _int_params_of_body, _psig_of_body,
    _psig_of_body_memo, _psig_resolve_count, _reachable_visit_key, _resolve_module_const_map,
    _resolve_module_for_bodies, _resolve_module_signals, _run_unresolved_loop_fallback,
    _scan_bare_ifgen, _w31_lp_walk, _walk_const_for_item, _walk_ifgen_psig,
    _wrap_dyn_write_rhs, walk_json_for_assignments,
)
import re
import logging
import copy
import time
import fo4_state
from types import MappingProxyType
from utils import (
    _canonical_ast, _psig_warn_once, _selector_idx_text, _syntax_text, extract_signals,
    mux_trace_idents, extract_single_name, get_base_name, get_node_name, get_text_safe,
)
from const_eval import (
    _eval_const_int, _extract_invocation_args, _extract_sys_name, _r3_eval, _r3_expr_text,
    _sv_parse_lit, _trunc_div, contains_cast_expression, contains_signed_syntax,
    eval_const_sv_cond, infer_const_expr_type,
)
from knobs import W31_B_ON as _W31_B_ON

__all__ = ['walk_json_for_assignments', 'extract_function_decls', 'extract_param_values', 'extract_param_types', '_last_assign_rhs_to', '_find_func_return', '_substitute_idents', '_fold_const_selects', '_collect_select_ident_signals', '_collect_folded_select_signals', '_strip_shadow', '_extract_for_bounds', '_extract_genvar_bounds', '_extract_step_value', '_extract_loop_step', '_step_reaches_bound', '_cur_module_name', '_loop_body_lhs_names', '_warn_loopform_unrecognised', '_report_unroll_cap', '_loop_continues', '_int_literal_node', '_loop_body_decl_names', '_detect_popcount_for', '_extract_predicate_expr', '_process_stmt_inline', '_unwrap_prop_seq', '_extract_call_fname', '_body_has_return_stmt', '_body_assigns_func_name', 'inline_function_call', 'inline_calls_in_tree', '_base_ident', '_is_loop_local_name', '_node_mentions_base', '_assignment_is_accumulating', 'register_assignment', '_register_assignment_expand', '_psig_of_body', '_reachable_visit_key', '_int_params_of_body', '_ifgen_cond_loop_invariant', '_genblock_label', '_ifgen_chain', '_scan_bare_ifgen', '_has_loop_generate', '_has_param_for_loop', '_walk_ifgen_psig', '_psig_resolve_count', '_resolve_module_signals', '_resolve_module_const_map', '_resolve_module_for_bodies', 'extract_decl_widths', 'parse_module_interface', '_psig_of_body_memo', '_census_scan_wrapper_params']

_SUBMODULES = (ast_decl, ast_subst, ast_loops, ast_inline, ast_walk,)
_STATE_ONLY = frozenset({
    '_GEN_NOBLOCK_QUIET',
    '_GEN_NOBLOCK_TREES',
    '_R3_ATOM_DIMS',
    '_W31_INJECTED',
    '_W31_SYM_BODIES',
})
_OWNER_MAP = fo4_state.build_facade_owner_map(_SUBMODULES)


def hotspot_scope(es_wrapped):
    return fo4_state.FacadeAttrScope(_sys.modules[__name__], (("extract_signals", es_wrapped),))


_FacadeModule = fo4_state.make_facade_class(_OWNER_MAP, _SUBMODULES, _STATE_ONLY)


_sys.modules[__name__].__class__ = _FacadeModule
