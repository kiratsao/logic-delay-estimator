"""Thin compatibility facade for Wave A1a move-only split of delay_calc.py."""

import sys as _sys

import delay_memo
import delay_width
import delay_w31
import delay_scc_prep
import delay_walk
import const_eval

from delay_memo import (
    DepSet, ElabServices, ElabServicesProtocol, M3DepSet, RunCtx, ServicesScope, _BRACKET_RE, _M23_ON, _M2_ALIAS, _M2_ID_KINDS, _M2_ON, _M2_SITES,
    _M3_COLS, _M3_COL_KEYS, _M3_DIFF_SAMPLE_CAP, _M3_HIST_COLS, _M3_ON, _O1_MEMO_CAP,
    _PERF2A_CHECK, _PERF2B_CHECK, _PERF2B_OFF, _ServicesScope, _W27_AGREE_ON, _W27_DIFF_SAMPLE_CAP,
    _W27_PENDING_CAP, _W30_MARK, _W31_WIDE_CAP, _classify_miss_old, _diag_record_migration,
    _diag_record_miss, _intern_frozenset, _is_const_only, _m23_abort, _m23_close, _m23_evict,
    _m23_memo_reset, _m23_open, _m23_open_w4, _m23_reroute_test, _m23_stored, _m2_carry,
    _m2_close, _m2_mark, _m2_open, _m2_region_line, _m2_reset, _m2_site, _m3_c_append,
    _m3_c_lookup, _m3_dir, _m3_eval_close, _m3_eval_unwind, _m3_final, _m3_fire,
    _m3_first_max_real, _m3_hit, _m3_keep, _m3_keepB_from, _m3_kid, _m3_lines,
    _m3_mark_ternary, _m3_new_kid_union, _m3_pct, _m3_pop_merge, _m3_push, _m3_reset,
    _m3_resolve, _m3_sample, _m3_simulate, _m3_stored, _m3_unresolved, _memo_lookup,
    _memo_lookup_armed, _memo_store, _memo_store_x, _perf2a_check, _perf2b_alias_check,
    _perf2b_fold, _perf2b_line, _perf2b_reset, _w27_eval_frame, _w27_hit_merge, _w27_merge,
    _w27_park, _w27_resolve, _w31_store, op_fo4,
)
from delay_width import (
    _AEQ_IN_PROG, _FLIP_CMP_OP, _GENBLK_ANON_RE, _GEN_MANGLED_HEAD_RE, _INTRINSIC_1B_BINOPS,
    _INTRINSIC_1B_KINDS, _INTRINSIC_1B_UNOPS, _LIT_ONLY_RE, _LIT_ZERO_CAND_KINDS,
    _NW_ONE_BIT_BINARY_OPS, _NW_ONE_BIT_RESULT_KINDS, _NW_ONE_BIT_UNARY_OPS, _NW_SHIFT_KINDS,
    _NW_SHIFT_OPS, _NW_SIG_LEAF_KINDS, _NW_SIG_SKIP_KEYS, _NW_SKIP_META_KEYS,
    _WIDTH_SENSITIVE_OPS, _agg_sig, _agg_tokens, _all_literal_int_brackets,
    _census_mod_for_node, _classify_miss_new, _collect_dyn_sels_from_sel, _compound_snippet,
    _decl_field_select_width, _decl_field_width, _decl_node_width, _diag_record_rescue,
    _dump_inst_overlay_slice, _eq_const_operand, _eval_const_int_scoped, _expr_exact_width,
    _expr_ident_leaves, _extract_scc_ext_wires, _extract_stage_sigs, _find_gen_slot_scopes,
    _find_var_in_gen_slot, _fold_brackets, _fold_literal_int, _gen_mangled_r3_width,
    _has_conflicting_signal_map_write, _has_incomplete_stop, _has_loopbreak_or_trunc,
    _has_part_select, _has_partial_or_member_override, _hotspot_wrap, _ids_in_node,
    _inst_overlay_pm_for_node, _inst_overlay_pms_for_node, _inst_path_and_overlay_for_node,
    _is_bool_or_1b_en, _is_gen_block, _is_gen_block_array, _is_inst_boundary,
    _is_lit_zero_node, _is_lsb0_packed_vector, _is_proven_1b, _is_proven_const_zero,
    _is_self_q_expr, _is_var_or_net, _leading_int_brackets, _make_signed_lookup,
    _make_strict_width_fn, _match_add_const_cmp, _member_width_from_expr, _miss_dump_common,
    _miss_rescue_nameform, _miss_rescue_nx, _miss_rescue_symbolic, _mux_signal,
    _node_binop_text, _node_is_const_subtree, _node_width, _note_rescue, _op_label,
    _operand_snippet, _operand_snippet_body, _other_subclass, _p1_is_ff_q,
    _parse_gen_mangled_leaf, _parse_static_bit_select, _parse_static_slice_bounds,
    _part_select_width, _pop_agg_self, _push_agg_self, _qpin_probe_candidates,
    _r2_norm_operand, _r3_1b_reason, _r3_apply, _r3_apply_indexes, _r3_chain, _r3_chain_from,
    _r3_consume_index, _r3_entry_width, _r3_lookup_type, _r3_materialize, _r3_member_chain,
    _r3_note_computed_1b, _r3_resolve, _r3_scope_module, _r3_sel_width, _r3_to_struct,
    _r3_type_width, _r3_unique, _r3_width_fallback, _restore_w4_lhs_tok, _resume_seq_self,
    _safe_const_int, _safe_param_map, _sig_binary, _sig_operand, _sig_ternary, _sig_tree,
    _sig_unary, _slot_at_gen_index, _snippet_cap, _ssa_width_sig_update,
    _strip_trailing_bracket_group, _suspend_seq_self, _tag_walk_sig,
    _type_bit_width_for_mangled, _uncollided_global_params, _unwrap_parens_shallow,
    _w19_decl_leaf_blocklist, _w19_enum_const_name, _w19_enum_const_width, _w19_enum_lookup,
    _w19_is_enum_const, _w2_sized_literal_width, _w4_shift_data_width, _with_signal,
)
from delay_w31 import (
    _HOLD_PAR_ACTIVE, _W30_KEY_RE, _W30_MISS, _W31B_ANC, _W31B_INM, _W31B_OFFM,
    _W31_COVER_TAGS, _W31_DSM_ON, _W31_DSM_TAG, _W31_IDENT_ONLY, _W31_IDENT_RE, _W31_ITEM_TAGS,
    _W31_LIT_EXPR_KINDS, _W31_PARKED_LEAF_KINDS, _W31_PURE_TOKEN_KEYS, _W31_SG_EXPR,
    _W31_SG_NAMES, _W31_SIGTOK, _W31_TAG, _diag_record_outcome, _literal_elem_sig,
    _provably_distinct_elems, _w30_agg_get, _w30_agg_put, _w30_bail, _w30_book_late,
    _w30_book_prescan, _w30_is_self, _w30_link, _w30_link_at, _w30_mentions, _w30_names,
    _w30_opnd, _w30_opof, _w30_pop, _w30_sig, _w30_stamp, _w30_step, _w30_summary,
    _w30_unparen, _w30_unparen_n, _w30_width_diag, _w30x_hit, _w31_close_terminal,
    _w31_decl_range, _w31_dguard_build, _w31_dout, _w31_dskip, _w31_dsm_hit, _w31_dsm_ident,
    _w31_dsm_store, _w31_dsm_text, _w31_dtargets, _w31_false_cut, _w31_groups, _w31_in_range,
    _w31_int, _w31_lp_read, _w31_parked_scan, _w31_pm, _w31_ps_chain, _w31_r2_static, _w31_ran,
    _w31_range, _w31_refs, _w31_reset, _w31_seed_split, _w31_sel_tail, _w31_sg_overlap,
    _w31_sg_refs, _w31_sg_resolve, _w31_sig, _w31_still_capped, _w31_tag, _w31_um_read,
    _w31_uncap, _w31_uncap_hit, _w31_uncap_walked, _w31b_build, _w31b_cover, _w31b_enter,
    _w31b_exit, _w31b_unmarked,
)
from delay_scc_prep import (
    _DAG_MEMO_CAP, _DAG_MEMO_SKIP_KINDS, _EMPTY_FS, _NAT_SPLIT_RE, _OPT_FB_SCC, _OPT_REF_KS,
    _OPT_SKIP_KS, _agg_note, _agg_relation, _agg_selftest, _ast_has_seq_graph,
    _ast_mentions_signal, _big_mux_census, _bill_power_op, _collect_opt_refs,
    _collect_seq_graph_targets, _flatten_priority_ternary, _get_sym_alias_keys,
    _has_nonlit_opt_bracket, _in_comp_or_field_alias, _interleaved_scc_order,
    _is_const_init_entry, _is_decoded_select_chain, _is_folded_select_read,
    _is_multi_write_entry, _is_runtime_selector_expr, _leaf_mentions_multi_write,
    _lookup_ssa_expr, _mux_branches_selfref, _natural_sig_sort_key, _opt_bucket_info,
    _opt_deeper_map, _opt_dense_scc_info, _opt_overlapping_siblings_cached,
    _safe_anc_default_node, _scc_direct_dep_graph, _scc_ext_ancestors, _scc_kahn_order,
    _selfref_accumulate_op, _subtree_contains_obj, _subtrees_use_ssa_slot, _swap_w4_lhs_tok,
)
from delay_walk import (
    _AEQ_TRIVIA, _W30_AGG_OFF, _W30_OFF, _aggregate_elem_max, _ast_equal,
    _calculate_tree_delay_impl, _eval_future_scc_prewrite, _eval_safe_anc_cached,
    _flatten_gf2_cached, _scc_is_ready, _solve_dense_scc, _try_gf2_xor, _try_onehot_decode_or,
    _w30_prefix, _w31_agg_walk, _w31_book_arm, _w31_dynsel_walk, _w31_portagg_walk,
    _w31_ps_slice, _w31_smc_walk, _w31b_resolve, _w31b_rung, _w4_scc_dispatch, _w4_walk_signal,
    _walk_deeper_partial_children, _walk_optional_write_fallback,
    _walk_optional_write_fallback_m3, _walk_partial_agg_enclosing, _walk_sym_aliases,
    calculate_tree_delay,
)
import re
import ast as _pyast
import time
import logging
import hashlib
import fo4_state
from collections import deque
from types import MappingProxyType
from bool_opt import (
    find_absorbed_indices, flatten_gf2_xor, flatten_gf2_xor_terms, huffman_xor_tree_delay,
    qm_sop_delay, simplify_const_eq_disjunction,
)
from comb_models import (
    _eval_safe_const_int, analyze_onehot_decode_or_bit, analyze_root_self_hold,
    barrel_shift_delay, dadda_csa_cpa_delay, match_factored_add_mux, match_unsigned_abs_diff,
    naf_nonzero_count, priority_mux_envelope, prove_mutually_exclusive_predicates,
    simplify_masked_eq,
)
from const_eval import (
    _eval_const_int, _extract_invocation_args, _extract_sys_name, _r3_eval, _r3_expr_text,
    _unwrap_prop_seq_expr, _W31_CEVAL_TOK, _w31_ceval, contains_unsized_fill_one,
    eval_safe_unsigned_leaf_int, is_safe_zero_leaf,
)
from type_algebra import (
    Signedness, can_simplify_unsigned_div_mod, eval_interval, fold_unsigned_add_cmp,
    infer_signedness, is_high_slice_provably_zero,
)
from knobs import (
    env_flag01 as _env_flag01, env_int_cap as _env_int_cap, W31_A_ON as _W31_A_ON,
    W31_ANY as _W31_ANY, W31_B_ON as _W31_B_ON, W31_C_ON as _W31_C_ON, W31_D_ON as _W31_D_ON,
    W31_DM_ON as _W31_DM_ON, W31_E_ON as _W31_E_ON, W31_OFF as _W31_OFF,
    W31_PS_ON as _W31_PS_ON, W31_UNCAP_MAX as _W31_UNCAP_MAX,
)
from utils import (
    _canonical_ast, _log2_ceil, _make_stage, _materialize_stages, _normalize_brackets,
    _syntax_text, mux_trace_idents, extract_signals, extract_single_name, get_node_name,
    get_text_safe, strip_top_level_brackets, LazySignal,
)

__all__ = ['op_fo4', 'calculate_tree_delay', 'RunCtx', 'DepSet', 'ServicesScope', '_node_width', '_part_select_width', '_has_part_select', '_node_is_const_subtree', '_eval_const_int', '_operand_snippet', '_compound_snippet', '_snippet_cap', '_op_label', '_with_signal', '_hotspot_wrap', '_is_const_only', '_node_binop_text', '_selfref_accumulate_op', '_is_decoded_select_chain', '_is_const_init_entry', '_aggregate_elem_max', '_ast_equal', '_eq_const_operand']

_SUBMODULES = (delay_memo, delay_width, delay_w31, delay_scc_prep, delay_walk,)
_STATE_ONLY = frozenset({
    '_AGG_SELFTEST_NOT_OUTSIDE',
    '_AGG_SELFTEST_OUTSIDE',
    '_AGG_SELFTEST_SIG',
    '_M2_CNT',
    '_M2_ENTRY_SITE',
    '_M2_STACK',
    '_M3C',
    '_M3_CL',
    '_M3_COL',
    '_M3_DIFF',
    '_M3_EVAL',
    '_M3_FIRE',
    '_M3_KEYSIG',
    '_M3_L',
    '_M3_RRT',
    '_M3_STACK',
    '_M3_STORE',
    '_M3_SUSP',
    '_O1_TESTED_CAP',
    '_PERF2A_CHECKED',
    '_PERF2B_RUN',
    '_PERF2B_TERM',
    '_W27_COST',
    '_W27_DIFF_KEYS',
    '_W27_EVAL',
    '_W27_LIVE',
    '_W27_UNWOUND',
    '_W30_BOOKL',
    '_W30_HW',
    '_W30_IN',
    '_W30_LHS',
    '_W30_OPS',
    '_W30_PI',
    '_W30_RR',
    '_W30_XSPAN',
    '_W31B',
    '_W31B_KEYS',
    '_W31B_MSTACK',
    '_W31C_MUTE',
    '_W31_DK',
    '_W31_DLEAF',
    '_W31_DOUT',
    '_W31_DOUT_STAT',
    '_W31_DREAD',
    '_W31_DSM_REC',
    '_W31_DT',
    '_W31_LP_KEYS',
    '_W31_OUTSIDE',
    '_W31_PARKED',
    '_W31_PM',
    '_W31_PS_CHAIN',
    '_W31_R2_STAT',
    '_W31_R2_WD',
    '_W31_RAN',
    '_W31_SEEDIX',
    '_W31_SG_KR',
    '_W31_SG_LEAF',
    '_W31_SG_OV',
    '_W31_SG_REFS',
    '_W31_SIG',
    '_W31_UM_KEYS',
    '_W31_WIDE',
    '_ACTIVE_SERVICES',
})
_OWNER_MAP = fo4_state.build_facade_owner_map(_SUBMODULES, extra={"_W31_CEVAL_BIN": const_eval})


def hotspot_scope(wrap_fn, es_wrapped, snip_wrapped):
    _s = _sys.modules[__name__]
    return fo4_state.FacadeAttrScope(_s, (
        ("_node_width", wrap_fn("_node_width", _s._node_width)),
        ("_node_is_const_subtree", wrap_fn("_node_is_const_subtree", _s._node_is_const_subtree)),
        ("_operand_snippet", snip_wrapped),
        ("extract_signals", es_wrapped),
    ))


_FacadeModule = fo4_state.make_facade_class(_OWNER_MAP, _SUBMODULES, _STATE_ONLY)


_sys.modules[__name__].__class__ = _FacadeModule
