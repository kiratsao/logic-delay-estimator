#!/usr/bin/env python3
"""Phase 1 architecture, state-registry, knob, hygiene, and pyslang probe gates."""

import ast
from collections import Counter, UserDict, UserList, defaultdict, deque
import dataclasses
import enum
import importlib
import io
import logging
import os
import random
import re
import struct
import subprocess
import sys
import tokenize
import types
from types import MappingProxyType
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
if SRC not in sys.path:
    sys.path.insert(0, SRC)

# Canonical 5-layer acyclic import DAG: module -> (layer, rank_within_layer).
# Ranks are multiples of 10 so later module insertions are single-row diffs.
# A module may only import modules with strictly lower (layer, rank).
LAYER_MAP = {
    "knobs": (0, 10),
    "compare_outputs": (0, 10),
    "sta_parser": (0, 10),
    "synth_ir": (0, 10),
    "sta_align": (0, 20),
    "fo4_state": (0, 20),
    "utils": (0, 30),
    "const_eval": (1, 10),
    "type_algebra": (1, 20),
    "ast_decl": (1, 30),
    "ast_subst": (1, 40),
    "ast_loops": (1, 50),
    "ast_inline": (1, 60),
    "ast_walk": (1, 70),
    "ast_extract": (1, 80),
    "bool_opt": (2, 10),
    "comb_models": (2, 10),
    "delay_memo": (2, 20),
    "delay_width": (2, 30),
    "delay_w31": (2, 40),
    "delay_scc_prep": (2, 50),
    "delay_walk": (2, 60),
    "delay_calc": (2, 70),
    "cache_contract": (3, 10),
    "parallel_fork": (3, 10),
    "cache_store": (3, 20),
    "incremental": (3, 30),
    "hierarchy": (4, 10),
    "reporting": (4, 10),
    "ux_cli": (4, 10),
    "cli_elab": (4, 20),
    "cli_support": (4, 30),
    "cli": (4, 40),
    "lde": (4, 50),
}

LEGACY_MODULES = frozenset({
    "ast_decl", "ast_extract", "ast_inline", "ast_loops", "ast_subst", "ast_walk",
    "bool_opt", "cache_contract", "cache_store", "cli", "cli_elab", "cli_support",
    "comb_models", "compare_outputs", "const_eval", "delay_calc", "delay_memo",
    "delay_scc_prep", "delay_w31", "delay_walk", "delay_width", "fo4_state",
    "hierarchy", "incremental", "knobs", "lde", "parallel_fork", "reporting",
    "sta_align", "sta_parser", "synth_ir", "type_algebra", "utils", "ux_cli",
})

VALID_LIFECYCLES = {"reset_per_run", "clear_per_run", "preserve_across_runs", "env_config"}
VALID_ROLES = {"shared_readonly", "worker_private", "transient_scaffold", "shard_merged"}
VALID_PHASES = {"frontend", "delay_walk", "postprocess", "cross_phase"}

BASELINE_LEGACY_TREE_LOC = 62564
LEGACY_TREE_MAX_LOC = 61898
LEGACY_TREE_MAX_STMTS = 42413
NEW_MODULE_MAX_LINE_LEN = 120

# Per-wave budget for new modules added after Wave A1d:
# wave_name -> {"modules": frozenset(...), "max_new_loc": int, "required_legacy_delta": int (<= 0)}
WAVE_LOC_LEDGER = {}

DEFAULT_MAX_FILE_LOC = 4000
LEGACY_FILE_LOC_RATCHET = {
    "ast_walk": 4225,
    "cli": 6081,
    "delay_walk": 7380,
    "delay_width": 4201,
}
LEGACY_FILE_STMT_RATCHET = {
    "ast_walk": 2923,
    "cli": 3452,
    "delay_walk": 5268,
    "delay_width": 3131,
}

DEFAULT_MAX_FUNC_LOC = 400
LEGACY_FUNC_LOC_RATCHET = {
    ("ast_decl", "extract_decl_widths"): 532,
    ("ast_inline", "_process_stmt_inline"): 1257,
    ("ast_inline", "inline_function_call"): 604,
    ("ast_subst", "_substitute_idents"): 751,
    ("ast_walk", "_walk_const_for_item"): 1228,
    ("ast_walk", "walk_json_for_assignments"): 1995,
    ("cli", "_main_impl"): 5696,
    ("delay_scc_prep", "_opt_dense_scc_info"): 589,
    ("delay_walk", "_calculate_tree_delay_impl"): 4477,
    ("delay_walk", "_solve_dense_scc"): 592,
    ("delay_width", "_node_width"): 530,
    ("hierarchy", "build_hybrid_hierarchy"): 846,
    ("hierarchy", "get_bit_width_from_elaborator"): 532,
}
LEGACY_FUNC_STMT_RATCHET = {
    ("ast_decl", "extract_decl_widths"): 425,
    ("ast_inline", "_process_stmt_inline"): 802,
    ("ast_inline", "inline_function_call"): 362,
    ("ast_subst", "_substitute_idents"): 587,
    ("ast_walk", "_walk_const_for_item"): 928,
    ("ast_walk", "walk_json_for_assignments"): 1386,
    ("cli", "_main_impl"): 3223,
    ("delay_scc_prep", "_opt_dense_scc_info"): 523,
    ("delay_walk", "_calculate_tree_delay_impl"): 3056,
    ("delay_walk", "_solve_dense_scc"): 481,
    ("delay_width", "_node_width"): 460,
    ("hierarchy", "build_hybrid_hierarchy"): 466,
    ("hierarchy", "get_bit_width_from_elaborator"): 326,
}

LEGACY_SEMICOLON_RATCHET = {
    "ast_inline": 2,
    "ast_loops": 2,
    "ast_walk": 2,
    "cli": 10,
    "cli_elab": 1,
    "delay_scc_prep": 15,
    "delay_walk": 74,
    "delay_width": 4,
    "hierarchy": 3,
    "utils": 1,
}

LEGACY_ONELINE_COMPOUND_RATCHET = {
    "ast_decl": 28,
    "ast_inline": 32,
    "ast_loops": 25,
    "ast_subst": 9,
    "ast_walk": 14,
    "cli": 20,
    "cli_support": 1,
    "const_eval": 58,
    "delay_memo": 9,
    "delay_scc_prep": 17,
    "delay_w31": 1,
    "delay_walk": 179,
    "delay_width": 40,
    "fo4_state": 2,
    "hierarchy": 37,
    "utils": 35,
}

LEGACY_DICT_CHECK_RATCHET = {
    "ast_decl": 35,
    "ast_inline": 21,
    "ast_loops": 15,
    "ast_subst": 49,
    "ast_walk": 40,
    "bool_opt": 21,
    "comb_models": 5,
    "delay_scc_prep": 2,
    "delay_w31": 7,
    "delay_walk": 15,
    "delay_width": 26,
    "incremental": 15,
    "type_algebra": 13,
}

CONCERN_OWNERSHIP = {
    "runtime_knobs": ("knobs", 0, ("KnobKind", "KnobSpec", "KNOB_REGISTRY", "semantic_fingerprint")),
    "report_diff_cli": ("compare_outputs", 0, ("extract_report_blocks", "main")),
    "sta_report_parsing": ("sta_parser", 0, ("STAParseError", "STAStage", "STAPath", "STAReport")),
    "typed_synth_ir": ("synth_ir", 0, ("Provenance", "SynthNode", "SynthVisitor", "canonical_semantic_key")),
    "sta_endpoint_alignment": ("sta_align", 0, ("normalize_endpoint_segments", "bus_stem", "dedup_by_bus_stem")),
    "central_state_registry": ("fo4_state", 0, ("StateSpec", "STATE_REGISTRY", "EXTERNAL_STATE_REGISTRY", "state_var", "external_state_var", "StackFrameScope")),
    "shared_ast_and_stage_utils": ("utils", 0, ("setup_logger", "get_safe", "get_base_name", "extract_signals")),
    "constant_expression_eval": ("const_eval", 1, ("is_unsized_fill_one", "_eval_const_int", "_w31_ceval")),
    "sv_type_and_interval_algebra": ("type_algebra", 1, ("Signedness", "Interval", "_combine_operand_signedness")),
    "ast_decl_and_param_extraction": ("ast_decl", 1, ("extract_decl_widths", "extract_param_types", "extract_param_values")),
    "ast_generate_and_ident_substitution": ("ast_subst", 1, ("_has_loop_generate", "_gen_subst_locals", "_substitute_idents")),
    "ast_loop_and_block_analysis": ("ast_loops", 1, ("_eval_block_lps_unroll", "_collect_proc_block_info")),
    "ast_function_inlining": ("ast_inline", 1, ("inline_function_call", "_process_stmt_inline")),
    "ast_procedural_assignment_walk": ("ast_walk", 1, ("walk_json_for_assignments", "_walk_const_for_item")),
    "ast_extract_facade": ("ast_extract", 1, ("_FacadeModule", "_SUBMODULES")),
    "boolean_gf2_optimization": ("bool_opt", 2, ("flatten_gf2_xor", "_canonical_leaf_key")),
    "combinational_operator_models": ("comb_models", 2, ("dadda_levels", "_eval_safe_const_int")),
    "delay_memo_and_run_context": ("delay_memo", 2, ("ElabServicesProtocol", "ElabServices", "RunCtx", "DepSet")),
    "delay_width_and_slice_projection": ("delay_width", 2, ("_node_width", "_fold_literal_int")),
    "delay_w31_dynamic_select_tables": ("delay_w31", 2, ("_w31_reset", "_w31_tag", "_w31_dsm_store")),
    "delay_scc_prep_and_mux_census": ("delay_scc_prep", 2, ("_opt_dense_scc_info", "_big_mux_census")),
    "delay_tree_walk_and_scc_solver": ("delay_walk", 2, ("_calculate_tree_delay_impl", "_solve_dense_scc")),
    "delay_calc_facade": ("delay_calc", 2, ("_FacadeModule", "_SUBMODULES")),
    "cache_provenance_contract": ("cache_contract", 3, ("ProvenanceKey", "build_provenance_key", "compute_source_tree_sha256")),
    "parallel_fork_worker_pool": ("parallel_fork", 3, ("ForkUnsafeError", "ParallelWorkerError", "is_fork_safe")),
    "persistent_cache_storage": ("cache_store", 3, ("CacheCorruptError", "_encode_json_bytes", "_decode_json_bytes")),
    "incremental_signal_digest_and_deps": ("incremental", 3, ("digest_ast_node", "compute_signal_digests", "extract_rhs_deps")),
    "hybrid_hierarchy_elaboration": ("hierarchy", 4, ("RecursiveInstantiationError", "build_hybrid_hierarchy", "get_bit_width_from_elaborator")),
    "report_formatting_and_hashes": ("reporting", 4, ("_report_sources_summary", "_write_report_file")),
    "ux_json_and_cli_formatting": ("ux_cli", 4, ("_json_dumps_strict", "_emit_output")),
    "cli_pyslang_compilation_helpers": ("cli_elab", 4, ("_load_pyslang", "_flist_resolve", "_compile_single_unit_tree")),
    "cli_arg_and_path_support": ("cli_support", 4, ("_build_arg_parser", "_cache_bypass_reason")),
    "cli_main_orchestrator_facade": ("cli", 4, ("main", "_main_impl", "_FacadeModule")),
    "lde_thin_entrypoint": ("lde", 4, ("main",)),
}

ALLOWED_HOTSPOT_CROSS_MOD_WRITES = frozenset()

ALLOWED_CROSS_MOD_GETATTR_PRIV = frozenset({
    ("incremental", "fo4_state", "_W19_DECL_LEAVES"),
})

# Wave-scoped temporary private reads from a new module into a legacy module:
# (new_mod, legacy_mod) -> frozenset(names). Never allow private access into new modules.
WAVE_PRIVATE_EDGES = {}

LEGACY_CROSS_FAMILY_PRIVATE_CALLS = {
    ("ast_decl", "fo4_state"): frozenset(["_census_record_ref"]),
    ("ast_loops", "fo4_state"): frozenset(["_census_record_ref"]),
    ("ast_subst", "fo4_state"): frozenset(["_lit_bracket_range_ext"]),
    ("ast_walk", "fo4_state"): frozenset(["_lit_bracket_range_ext"]),
    ("cli", "ast_extract"): frozenset(["_active_stripped_params", "_apply_param_decl_type", "_collect_enum_member_names", "_collect_module_local_nonparam_names"]),
    ("cli", "delay_calc"): frozenset(["_m23_memo_reset", "_m2_region_line", "_m2_reset", "_m3_lines", "_m3_reset", "_perf2b_line", "_perf2b_reset", "_w31_book_arm", "_w31_close_terminal", "_w31_reset"]),
    ("cli", "fo4_state"): frozenset(["_shard_apply", "_shard_dec", "_shard_delta", "_shard_enc", "_shard_snapshot", "_w22_counters_str", "_w27_agree_line", "_w27_cost_line"]),
    ("cli", "hierarchy"): frozenset(["_deepfind_seed"]),
    ("cli", "incremental"): frozenset(["_TrackingSignalMap", "_dyn_pair_is_dirty"]),
    ("cli_support", "delay_calc"): frozenset(["_p1_is_ff_q"]),
    ("delay_memo", "fo4_state"): frozenset(["_reset_in_place"]),
    ("delay_scc_prep", "fo4_state"): frozenset(["_lit_bracket_range_ext"]),
    ("delay_walk", "fo4_state"): frozenset(["_GlobalTimeout", "_SignalTimeout", "_w22_heartbeat_check"]),
    ("delay_width", "fo4_state"): frozenset(["_census_bump_unattributable", "_census_mark_overlay", "_census_record_ref", "_census_record_ref_node"]),
    ("hierarchy", "fo4_state"): frozenset(["_census_mark_overlay", "_census_record_ref", "_fanout_note", "_w22_width_poll"]),
}

LEGACY_CROSS_FAMILY_PRIVATE_IMPORTS = {
    ("ast_decl", "const_eval"): frozenset(["_eval_const_int", "_extract_invocation_args", "_extract_sys_name", "_r3_eval", "_r3_expr_text"]),
    ("ast_decl", "utils"): frozenset(["_psig_warn_once", "_syntax_text"]),
    ("ast_extract", "const_eval"): frozenset(["_eval_const_int", "_extract_invocation_args", "_extract_sys_name", "_r3_eval", "_r3_expr_text", "_sv_parse_lit", "_trunc_div"]),
    ("ast_extract", "utils"): frozenset(["_canonical_ast", "_psig_warn_once", "_selector_idx_text", "_syntax_text"]),
    ("ast_inline", "const_eval"): frozenset(["_eval_const_int", "_extract_invocation_args", "_extract_sys_name"]),
    ("ast_inline", "utils"): frozenset(["_canonical_ast", "_psig_warn_once"]),
    ("ast_loops", "const_eval"): frozenset(["_eval_const_int", "_extract_invocation_args", "_extract_sys_name", "_trunc_div"]),
    ("ast_loops", "utils"): frozenset(["_syntax_text"]),
    ("ast_subst", "const_eval"): frozenset(["_eval_const_int", "_sv_parse_lit"]),
    ("ast_subst", "utils"): frozenset(["_canonical_ast", "_selector_idx_text"]),
    ("ast_walk", "const_eval"): frozenset(["_eval_const_int"]),
    ("ast_walk", "utils"): frozenset(["_psig_warn_once", "_syntax_text"]),
    ("bool_opt", "const_eval"): frozenset(["_unwrap_prop_seq_expr"]),
    ("bool_opt", "utils"): frozenset(["_canonical_ast"]),
    ("cli", "ast_extract"): frozenset(["_census_scan_wrapper_params", "_has_loop_generate", "_has_param_for_loop", "_int_params_of_body", "_psig_of_body", "_reachable_visit_key", "_scan_bare_ifgen"]),
    ("cli", "const_eval"): frozenset(["_eval_const_int", "_r3_eval", "_r3_expr_text"]),
    ("cli", "delay_calc"): frozenset(["_hotspot_wrap", "_operand_snippet", "_r3_chain", "_w19_decl_leaf_blocklist"]),
    ("cli", "hierarchy"): frozenset(["_build_global_param_leaves"]),
    ("cli", "reporting"): frozenset(["_report_sources_summary", "_w31_cover_rows", "_w31_gen_bound_consumed", "_write_report_file"]),
    ("cli", "utils"): frozenset(["_build_path_records", "_make_stage", "_materialize_stages", "_print_path_block", "_psig_warn_once", "_psig_warn_summary"]),
    ("cli_elab", "ast_extract"): frozenset(["_reachable_visit_key"]),
    ("cli_support", "reporting"): frozenset(["_write_report_file"]),
    ("cli_support", "utils"): frozenset(["_build_path_records", "_print_path_block"]),
    ("comb_models", "const_eval"): frozenset(["_eval_const_int", "_unwrap_prop_seq_expr"]),
    ("delay_calc", "comb_models"): frozenset(["_eval_safe_const_int"]),
    ("delay_calc", "const_eval"): frozenset(["_W31_CEVAL_TOK", "_eval_const_int", "_extract_invocation_args", "_extract_sys_name", "_r3_eval", "_r3_expr_text", "_unwrap_prop_seq_expr", "_w31_ceval"]),
    ("delay_calc", "utils"): frozenset(["_canonical_ast", "_log2_ceil", "_make_stage", "_materialize_stages", "_normalize_brackets", "_syntax_text"]),
    ("delay_memo", "utils"): frozenset(["_log2_ceil"]),
    ("delay_scc_prep", "const_eval"): frozenset(["_eval_const_int", "_unwrap_prop_seq_expr"]),
    ("delay_scc_prep", "utils"): frozenset(["_canonical_ast", "_make_stage", "_normalize_brackets"]),
    ("delay_w31", "const_eval"): frozenset(["_eval_const_int", "_w31_ceval"]),
    ("delay_w31", "utils"): frozenset(["_canonical_ast", "_log2_ceil", "_make_stage", "_normalize_brackets", "_syntax_text"]),
    ("delay_walk", "const_eval"): frozenset(["_eval_const_int", "_extract_invocation_args", "_extract_sys_name", "_unwrap_prop_seq_expr"]),
    ("delay_walk", "utils"): frozenset(["_canonical_ast", "_log2_ceil", "_make_stage", "_materialize_stages", "_normalize_brackets"]),
    ("delay_width", "comb_models"): frozenset(["_eval_safe_const_int"]),
    ("delay_width", "const_eval"): frozenset(["_eval_const_int", "_extract_sys_name", "_r3_eval", "_r3_expr_text", "_unwrap_prop_seq_expr"]),
    ("delay_width", "utils"): frozenset(["_normalize_brackets"]),
    ("hierarchy", "ast_extract"): frozenset(["_collect_folded_select_signals", "_collect_select_ident_signals", "_fold_const_selects", "_int_params_of_body", "_psig_of_body_memo", "_r3_eval", "_reachable_visit_key", "_resolve_module_const_map", "_resolve_module_for_bodies", "_resolve_module_signals", "_strip_shadow"]),
    ("hierarchy", "const_eval"): frozenset(["_eval_const_int"]),
    ("hierarchy", "utils"): frozenset(["_psig_warn_once"]),
    ("type_algebra", "const_eval"): frozenset(["_eval_const_int", "_extract_invocation_args", "_extract_sys_name", "_unwrap_prop_seq_expr"]),
}

LEGACY_CROSS_FAMILY_PRIVATE_LOADS = {
    ("ast_decl", "fo4_state"): frozenset(["_UNROLL_CAP"]),
    ("ast_inline", "fo4_state"): frozenset(["_UNROLL_CAP"]),
    ("ast_loops", "fo4_state"): frozenset(["_UNROLL_CAP"]),
    ("ast_subst", "fo4_state"): frozenset(["_MUX_TRACE", "_NAME_MAX_DEPTH", "_UNROLL_CAP"]),
    ("ast_walk", "fo4_state"): frozenset(["_IDENT_RE", "_SV_LITERAL_RE", "_UNROLL_CAP"]),
    ("cache_contract", "fo4_state"): frozenset(["_DELAY_MAX_DEPTH"]),
    ("cli", "ast_loops"): frozenset(["_GEN_NOBLOCK_QUIET", "_GEN_NOBLOCK_TREES"]),
    ("cli", "delay_calc"): frozenset(["_M23_ON", "_M2_ON", "_M2_SITES", "_M3_COLS", "_M3_ON", "_PERF2B_CHECK", "_W27_AGREE_ON", "_W27_DIFF_SAMPLE_CAP", "_W27_PENDING_CAP", "_W30_MARK", "_W30_OFF", "_W31B_ANC", "_W31_ANY", "_W31_DM_ON", "_W31_DSM_ON", "_W31_DSM_TAG", "_W31_E_ON", "_W31_OFF", "_operand_snippet"]),
    ("cli", "delay_memo"): frozenset(["_W27_COST", "_W27_DIFF_KEYS", "_W27_EVAL", "_W27_LIVE", "_W27_UNWOUND", "_W30_IN"]),
    ("cli", "delay_w31"): frozenset(["_W31B_KEYS", "_W31_DOUT_STAT", "_W31_PARKED", "_W31_R2_STAT", "_W31_R2_WD"]),
    ("cli", "fo4_state"): frozenset(["_AGG_DIAG", "_AGG_SITES", "_DELAY_MAX_DEPTH", "_FANOUT_DUMP", "_FEATAB_K", "_GlobalTimeout", "_M2_ON", "_M2_RAW", "_M3_ON", "_M3_RAW", "_MISS_DUMP", "_MUX_TRACE", "_P1_XCHECK_BASELINE", "_P1_XCHECK_BASELINE_ARMED", "_SHARD_SCAFFOLD", "_SHARD_WALK_EVENT_CENSUSES", "_SignalTimeout", "_W27_AGREE_ON", "_W27_AGREE_RAW", "_W27_PAIRING", "_WIDTH_DUMP"]),
    ("delay_memo", "fo4_state"): frozenset(["_CONST_OPS", "_DELAY_MAX_DEPTH", "_M2_ON", "_M3_ON", "_NAMEFORM_RE", "_W27_AGREE_ON"]),
    ("delay_w31", "fo4_state"): frozenset(["_DELAY_MAX_DEPTH", "_MISS_DUMP"]),
    ("delay_walk", "fo4_state"): frozenset(["_ABORT_CHECK_PERIOD", "_AGG_DIAG", "_DELAY_MAX_DEPTH", "_FEATAB_K", "_MUX_TRACE", "_WIDTH_DUMP"]),
    ("delay_width", "fo4_state"): frozenset(["_BINOP_TEXTS", "_BRACKET_RE", "_CONST_NAME_RE", "_IDENT_RE", "_LEAF_NAME_KINDS", "_MISS_DUMP", "_NAMEFORM_RE", "_OP_LABELS", "_SNIPPET_MAX_CDEPTH", "_SNIPPET_MAX_LEN", "_WIDTH_DUMP"]),
    ("hierarchy", "fo4_state"): frozenset(["_FANOUT_DUMP", "_IDENT_RE", "_PARAM_DECL_KINDS", "_W25_PERINST_OFF", "_WIDTH_DUMP"]),
    ("incremental", "fo4_state"): frozenset(["_LEAF_NAME_KINDS"]),
    ("reporting", "delay_calc"): frozenset(["_W31_DM_ON", "_W31_PARKED", "_W31_R2_WD"]),
    ("reporting", "fo4_state"): frozenset(["_DELAY_MAX_DEPTH"]),
    ("utils", "fo4_state"): frozenset(["_BRACKET_RE", "_BRACKET_TOKEN_RE", "_FANOUT_DUMP", "_NAME_MAX_DEPTH", "_PSIG_FAMILY_CAPPED"]),
}

LEGACY_INTRA_FAMILY_PRIVATE_CALL_BUDGET = {
    ("ast_inline", "ast_decl"): 10,
    ("ast_inline", "ast_loops"): 13,
    ("ast_inline", "ast_subst"): 22,
    ("ast_loops", "ast_decl"): 13,
    ("ast_loops", "ast_subst"): 7,
    ("ast_subst", "ast_decl"): 18,
    ("ast_walk", "ast_decl"): 20,
    ("ast_walk", "ast_inline"): 5,
    ("ast_walk", "ast_loops"): 38,
    ("ast_walk", "ast_subst"): 27,
    ("cli", "cli_elab"): 11,
    ("cli", "cli_support"): 10,
    ("cli_support", "cli_elab"): 1,
    ("delay_scc_prep", "delay_width"): 7,
    ("delay_w31", "delay_memo"): 2,
    ("delay_w31", "delay_width"): 8,
    ("delay_walk", "delay_memo"): 29,
    ("delay_walk", "delay_scc_prep"): 29,
    ("delay_walk", "delay_w31"): 38,
    ("delay_walk", "delay_width"): 54,
    ("delay_width", "delay_memo"): 2,
}

LEGACY_INTRA_FAMILY_PRIVATE_IMPORT_BUDGET = {
    ("ast_extract", "ast_decl"): 55,
    ("ast_extract", "ast_inline"): 48,
    ("ast_extract", "ast_loops"): 72,
    ("ast_extract", "ast_subst"): 93,
    ("ast_extract", "ast_walk"): 19,
    ("cli", "cli_elab"): 22,
    ("cli", "cli_support"): 13,
    ("delay_calc", "delay_memo"): 80,
    ("delay_calc", "delay_scc_prep"): 42,
    ("delay_calc", "delay_w31"): 83,
    ("delay_calc", "delay_walk"): 29,
    ("delay_calc", "delay_width"): 132,
}

LEGACY_INTRA_FAMILY_PRIVATE_LOAD_BUDGET = {
    ("ast_inline", "ast_loops"): 2,
    ("ast_inline", "ast_subst"): 4,
    ("ast_loops", "ast_subst"): 7,
    ("ast_subst", "ast_decl"): 3,
    ("ast_walk", "ast_decl"): 3,
    ("ast_walk", "ast_loops"): 3,
    ("ast_walk", "ast_subst"): 7,
    ("cli", "cli_elab"): 1,
    ("cli", "cli_support"): 7,
    ("delay_scc_prep", "delay_memo"): 4,
    ("delay_scc_prep", "delay_w31"): 2,
    ("delay_w31", "delay_memo"): 7,
    ("delay_w31", "delay_width"): 2,
    ("delay_walk", "delay_memo"): 18,
    ("delay_walk", "delay_scc_prep"): 5,
    ("delay_walk", "delay_w31"): 17,
    ("delay_walk", "delay_width"): 8,
    ("delay_width", "delay_memo"): 1,
}

_ALLOWED_RUNTIME_SINGLETONS = frozenset({
    ("fo4_state", "_REGISTRY"),
    ("fo4_state", "NOOP_SCOPE"),
})

_MUTABLE_CONSTRUCTOR_NAMES = frozenset({
    "dict",
    "list",
    "set",
    "defaultdict",
    "OrderedDict",
    "Counter",
    "deque",
    "bytearray",
    "UserDict",
    "UserList",
})

_MUTATING_DICT_METHODS = frozenset({
    "update",
    "pop",
    "clear",
    "setdefault",
    "popitem",
    "__setitem__",
    "__delitem__",
    "__ior__",
})

_TRY_NODES = tuple(t for t in (ast.Try, getattr(ast, "TryStar", None)) if t is not None)
_MATCH_NODE = getattr(ast, "Match", None)
_COMPOUND_NODES = (
    ast.If, ast.For, ast.AsyncFor, ast.While, ast.With, ast.AsyncWith,
    ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.ExceptHandler,
) + _TRY_NODES
_DICT_CHECK_SCOPE_EXACT = frozenset({"bool_opt", "comb_models", "type_algebra", "incremental"})
_ROOT_BANNED_EXTS = (".pyw", ".pyi", ".so")
_NESTED_BANNED_EXTS = (".py", ".pyw", ".pyi", ".so")


def _module_family(modname):
    if modname.startswith("ast_"):
        return "ast"
    if modname.startswith("delay_"):
        return "delay"
    if modname == "cli" or modname.startswith("cli_"):
        return "cli"
    return modname


def _is_private_name(name):
    return name.startswith("_") and not (name.startswith("__") and name.endswith("__"))


def _resolve_internal_mod_chain(dotted, all_mods):
    parts = dotted.split(".")
    if parts[0] == "src":
        parts = parts[1:]
    prefix = []
    for part in parts:
        if part in all_mods:
            prefix.append(part)
        else:
            break
    return prefix


def _resolve_internal_mod(dotted, all_mods):
    chain = _resolve_internal_mod_chain(dotted, all_mods)
    return chain[-1] if chain else None


def _resolve_mod_expr(expr, mod_aliases, all_mods):
    if isinstance(expr, ast.Name):
        return mod_aliases.get(expr.id)
    if isinstance(expr, ast.Attribute):
        if isinstance(expr.value, ast.Name) and expr.value.id == "src":
            return expr.attr if expr.attr in all_mods else None
        parent = _resolve_mod_expr(expr.value, mod_aliases, all_mods)
        if parent is not None and expr.attr in all_mods:
            return expr.attr
    return None


def _iter_target_nodes(target):
    if isinstance(target, (ast.Tuple, ast.List)):
        for elt in target.elts:
            yield from _iter_target_nodes(elt)
    elif isinstance(target, ast.Starred):
        yield from _iter_target_nodes(target.value)
    else:
        yield target


def _iter_target_names(target):
    for node in _iter_target_nodes(target):
        if isinstance(node, ast.Name):
            yield node.id


def _iter_module_level_stmts(stmts):
    for stmt in stmts:
        yield stmt
        if isinstance(stmt, (ast.If, ast.For, ast.AsyncFor, ast.While)):
            yield from _iter_module_level_stmts(stmt.body)
            yield from _iter_module_level_stmts(stmt.orelse)
        elif isinstance(stmt, (ast.With, ast.AsyncWith)):
            yield from _iter_module_level_stmts(stmt.body)
        elif isinstance(stmt, _TRY_NODES):
            yield from _iter_module_level_stmts(stmt.body)
            for handler in stmt.handlers:
                yield from _iter_module_level_stmts(handler.body)
            yield from _iter_module_level_stmts(stmt.orelse)
            yield from _iter_module_level_stmts(stmt.finalbody)
        elif _MATCH_NODE is not None and isinstance(stmt, _MATCH_NODE):
            for case in stmt.cases:
                yield from _iter_module_level_stmts(case.body)


def _expr_is_bare_mutable_container(node):
    if isinstance(node, (ast.Dict, ast.List, ast.Set, ast.DictComp, ast.ListComp, ast.SetComp)):
        return True
    if isinstance(node, ast.Tuple):
        return any(_expr_is_bare_mutable_container(elt) for elt in node.elts)
    if isinstance(node, ast.IfExp):
        return _expr_is_bare_mutable_container(node.body) or _expr_is_bare_mutable_container(node.orelse)
    if isinstance(node, ast.BinOp):
        return _expr_is_bare_mutable_container(node.left) or _expr_is_bare_mutable_container(node.right)
    if hasattr(ast, "NamedExpr") and isinstance(node, ast.NamedExpr):
        return _expr_is_bare_mutable_container(node.value)
    if isinstance(node, ast.Call):
        fn = node.func
        name = None
        if isinstance(fn, ast.Name):
            name = fn.id
        elif isinstance(fn, ast.Attribute):
            name = fn.attr
        if name in _MUTABLE_CONSTRUCTOR_NAMES:
            return True
    return False


def _count_ast_stmts(node):
    return sum(1 for n in ast.walk(node) if isinstance(n, ast.stmt))


def _count_semicolons(text):
    return sum(
        1
        for tok in tokenize.generate_tokens(io.StringIO(text).readline)
        if tok.type == tokenize.OP and tok.string == ";"
    )


def _count_oneline_compounds(tree):
    cnt = 0
    for n in ast.walk(tree):
        if isinstance(n, _COMPOUND_NODES):
            body = getattr(n, "body", None)
            if body and body[0].lineno == n.lineno:
                cnt += 1
            orelse = getattr(n, "orelse", None)
            if orelse and not (len(orelse) == 1 and isinstance(orelse[0], ast.If)):
                if body and orelse[0].lineno == body[-1].end_lineno:
                    cnt += 1
            finalbody = getattr(n, "finalbody", None)
            if finalbody and body and finalbody[0].lineno == body[-1].end_lineno:
                cnt += 1
    return cnt


def _count_dict_checks(tree):
    cnt = 0
    for n in ast.walk(tree):
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "isinstance" and len(n.args) >= 2:
            t_arg = n.args[1]
            if isinstance(t_arg, ast.Name) and t_arg.id == "dict":
                cnt += 1
            elif isinstance(t_arg, ast.Tuple):
                if any(isinstance(e, ast.Name) and e.id == "dict" for e in t_arg.elts):
                    cnt += 1
        elif isinstance(n, ast.Compare) and len(n.ops) == 1 and len(n.comparators) == 1:
            op = n.ops[0]
            if isinstance(op, (ast.Is, ast.IsNot, ast.Eq, ast.NotEq)):
                lhs, rhs = n.left, n.comparators[0]
                lhs_type = isinstance(lhs, ast.Call) and isinstance(lhs.func, ast.Name) and lhs.func.id == "type"
                rhs_type = isinstance(rhs, ast.Call) and isinstance(rhs.func, ast.Name) and rhs.func.id == "type"
                lhs_dict = isinstance(lhs, ast.Name) and lhs.id == "dict"
                rhs_dict = isinstance(rhs, ast.Name) and rhs.id == "dict"
                if (lhs_type and rhs_dict) or (rhs_type and lhs_dict):
                    cnt += 1
    return cnt


def _is_allowed_runtime_immutable(val, _seen=None):
    if val is None or isinstance(val, (bool, int, float, complex, str, bytes, re.Pattern, struct.Struct, logging.Logger, enum.Enum, MappingProxyType)):
        return True
    if type(val) is object:
        return True
    if isinstance(val, (
        types.ModuleType,
        types.FunctionType,
        types.BuiltinFunctionType,
        type,
        types.MethodType,
        types.WrapperDescriptorType,
        types.MethodDescriptorType,
        types.BuiltinMethodType,
        types.GetSetDescriptorType,
        types.MemberDescriptorType,
    )):
        return True
    if type(val).__name__ == "_lru_cache_wrapper":
        return True
    if _seen is None:
        _seen = set()
    oid = id(val)
    if oid in _seen:
        return True
    if isinstance(val, (tuple, frozenset)):
        _seen.add(oid)
        try:
            return all(_is_allowed_runtime_immutable(x, _seen) for x in val)
        finally:
            _seen.discard(oid)
    if dataclasses.is_dataclass(val) and not isinstance(val, type):
        params = getattr(type(val), "__dataclass_params__", None)
        if params is not None and getattr(params, "frozen", False):
            _seen.add(oid)
            try:
                return all(
                    _is_allowed_runtime_immutable(getattr(val, f.name), _seen)
                    for f in dataclasses.fields(val)
                )
            finally:
                _seen.discard(oid)
    return False


def _iter_binding_pairs(target, value):
    if isinstance(target, (ast.Tuple, ast.List)) and isinstance(value, (ast.Tuple, ast.List)):
        if len(target.elts) == len(value.elts) and not any(isinstance(e, ast.Starred) for e in target.elts):
            for te, ve in zip(target.elts, value.elts):
                yield from _iter_binding_pairs(te, ve)
            return
    for name in _iter_target_names(target):
        yield name, value


def _iter_scope_direct_nodes(stmts):
    """Yield AST nodes belonging to the current lexical scope without entering nested scopes."""
    stack = list(reversed(stmts))
    while stack:
        node = stack.pop()
        yield node
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda)):
            continue
        if isinstance(node, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
            continue
        stack.extend(reversed(list(ast.iter_child_nodes(node))))


def _scope_param_names(node):
    names = set()
    if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
        args = node.args
        for a in list(args.posonlyargs) + list(args.args) + list(args.kwonlyargs):
            names.add(a.arg)
        if args.vararg is not None:
            names.add(args.vararg.arg)
        if args.kwarg is not None:
            names.add(args.kwarg.arg)
    return names


class _LexicalScope:
    def __init__(self, parent=None, is_class=False):
        self.parent = parent
        self.is_class = is_class
        self.globals_decl = set()
        self.locals_assigned = set()
        self.mod = defaultdict(set)
        self.mod_dict = defaultdict(set)
        self.sys_names = set()
        self.sys_modules_names = set()
        self.dyn_import_names = set()

    def _owner_chain(self, name):
        cur = self
        if cur.parent is not None and name in cur.globals_decl:
            root = cur
            while root.parent is not None:
                root = root.parent
            return root
        while cur is not None:
            if name in cur.locals_assigned:
                return cur
            if cur.parent is not None and name in cur.globals_decl:
                root = cur
                while root.parent is not None:
                    root = root.parent
                return root
            if cur.is_class and cur is not self:
                cur = cur.parent
                continue
            cur = cur.parent
        return None

    def get_mods(self, name):
        owner = self._owner_chain(name)
        return owner.mod.get(name, frozenset()) if owner is not None else frozenset()

    def get_mod_dicts(self, name):
        owner = self._owner_chain(name)
        return owner.mod_dict.get(name, frozenset()) if owner is not None else frozenset()

    def is_sys_name(self, name):
        owner = self._owner_chain(name)
        return name in owner.sys_names if owner is not None else False

    def is_sys_modules_name(self, name):
        owner = self._owner_chain(name)
        return name in owner.sys_modules_names if owner is not None else False

    def is_dyn_import_name(self, name):
        owner = self._owner_chain(name)
        return name in owner.dyn_import_names if owner is not None else False


def _resolve_mod_expr_multi(expr, scope, all_mods):
    if isinstance(expr, ast.Name):
        return set(scope.get_mods(expr.id))
    if isinstance(expr, ast.Attribute):
        if isinstance(expr.value, ast.Name) and expr.value.id == "src":
            return {expr.attr} if expr.attr in all_mods else set()
        parents = _resolve_mod_expr_multi(expr.value, scope, all_mods)
        if parents and expr.attr in all_mods:
            return {expr.attr}
    return set()


def _is_sys_expr_scoped(expr, scope):
    return (
        (isinstance(expr, ast.Name) and scope.is_sys_name(expr.id))
        or (isinstance(expr, ast.Attribute) and expr.attr in ("sys", "_sys"))
    )


def _is_sys_dict_expr_scoped(expr, scope):
    if isinstance(expr, ast.Attribute) and expr.attr == "__dict__":
        return _is_sys_expr_scoped(expr.value, scope)
    if (
        isinstance(expr, ast.Call)
        and isinstance(expr.func, ast.Name)
        and expr.func.id == "vars"
        and len(expr.args) == 1
    ):
        return _is_sys_expr_scoped(expr.args[0], scope)
    return False


def _is_sys_modules_expr_scoped(expr, scope):
    if isinstance(expr, ast.Name) and scope.is_sys_modules_name(expr.id):
        return True
    if isinstance(expr, ast.Attribute) and expr.attr == "modules" and _is_sys_expr_scoped(expr.value, scope):
        return True
    if (
        isinstance(expr, ast.Call)
        and isinstance(expr.func, ast.Name)
        and expr.func.id == "getattr"
        and len(expr.args) >= 2
        and _is_sys_expr_scoped(expr.args[0], scope)
        and isinstance(expr.args[1], ast.Constant)
        and expr.args[1].value == "modules"
    ):
        return True
    if (
        isinstance(expr, ast.Subscript)
        and _is_sys_dict_expr_scoped(expr.value, scope)
        and isinstance(expr.slice, ast.Constant)
        and expr.slice.value == "modules"
    ):
        return True
    return False


def _is_dyn_import_expr_scoped(expr, scope):
    if isinstance(expr, ast.Name):
        return scope.is_dyn_import_name(expr.id) or expr.id in ("__import__", "import_module")
    if isinstance(expr, ast.Attribute):
        return expr.attr in ("import_module", "__import__")
    if (
        isinstance(expr, ast.Call)
        and isinstance(expr.func, ast.Name)
        and expr.func.id == "getattr"
        and len(expr.args) >= 2
        and isinstance(expr.args[1], ast.Constant)
        and expr.args[1].value in ("import_module", "__import__")
    ):
        return True
    return False


def _mod_dict_owners_scoped(expr, scope, all_mods, self_mod):
    if isinstance(expr, ast.Name):
        return set(scope.get_mod_dicts(expr.id))
    if isinstance(expr, ast.Attribute) and expr.attr == "__dict__":
        return {m for m in _resolve_mod_expr_multi(expr.value, scope, all_mods) if m != self_mod}
    if (
        isinstance(expr, ast.Call)
        and isinstance(expr.func, ast.Name)
        and expr.func.id == "vars"
        and expr.args
    ):
        return {m for m in _resolve_mod_expr_multi(expr.args[0], scope, all_mods) if m != self_mod}
    return set()


def _populate_scope(scope, mod_scope, direct_stmts, all_mods, self_mod, param_names=()):
    scope.locals_assigned.update(param_names)
    bindings = []
    for node in _iter_scope_direct_nodes(direct_stmts):
        if isinstance(node, ast.Global):
            scope.globals_decl.update(node.names)
            continue
        if isinstance(node, ast.Import):
            for alias in node.names:
                tgt = _resolve_internal_mod(alias.name, all_mods)
                if tgt is not None:
                    nm = alias.asname or (alias.name.split(".")[0] if alias.name.split(".")[0] in all_mods else None)
                    if nm is not None:
                        scope.locals_assigned.add(nm)
                        scope.mod[nm].add(tgt)
                if alias.name == "sys":
                    nm = alias.asname or "sys"
                    scope.locals_assigned.add(nm)
                    scope.sys_names.add(nm)
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module == "src" or _resolve_internal_mod(node.module, all_mods) is not None:
                for alias in node.names:
                    if alias.name in all_mods:
                        nm = alias.asname or alias.name
                        scope.locals_assigned.add(nm)
                        scope.mod[nm].add(alias.name)
            elif node.module == "sys":
                for alias in node.names:
                    if alias.name == "modules":
                        nm = alias.asname or "modules"
                        scope.locals_assigned.add(nm)
                        scope.sys_modules_names.add(nm)
            elif node.module == "importlib":
                for alias in node.names:
                    if alias.name == "import_module":
                        nm = alias.asname or "import_module"
                        scope.locals_assigned.add(nm)
                        scope.dyn_import_names.add(nm)
            elif node.module == "builtins":
                for alias in node.names:
                    if alias.name == "__import__":
                        nm = alias.asname or "__import__"
                        scope.locals_assigned.add(nm)
                        scope.dyn_import_names.add(nm)
        elif isinstance(node, ast.Assign):
            for raw_t in node.targets:
                for nm, val in _iter_binding_pairs(raw_t, node.value):
                    bindings.append((nm, val))
                    if nm not in scope.globals_decl:
                        scope.locals_assigned.add(nm)
        elif isinstance(node, ast.AnnAssign) and node.value is not None:
            for nm, val in _iter_binding_pairs(node.target, node.value):
                bindings.append((nm, val))
                if nm not in scope.globals_decl:
                    scope.locals_assigned.add(nm)
        elif hasattr(ast, "NamedExpr") and isinstance(node, ast.NamedExpr):
            if isinstance(node.target, ast.Name):
                nm = node.target.id
                bindings.append((nm, node.value))
                if nm not in scope.globals_decl:
                    scope.locals_assigned.add(nm)
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if node.name not in scope.globals_decl:
                scope.locals_assigned.add(node.name)

    changed = True
    while changed:
        changed = False
        for nm, val in bindings:
            target_scope = mod_scope if nm in scope.globals_decl else scope
            if nm in scope.globals_decl:
                target_scope.locals_assigned.add(nm)
            mods = _resolve_mod_expr_multi(val, scope, all_mods)
            if mods and not (mods <= target_scope.mod[nm]):
                target_scope.mod[nm].update(mods)
                changed = True
            mdicts = _mod_dict_owners_scoped(val, scope, all_mods, self_mod)
            if mdicts and not (mdicts <= target_scope.mod_dict[nm]):
                target_scope.mod_dict[nm].update(mdicts)
                changed = True
            if _is_sys_expr_scoped(val, scope) and nm not in target_scope.sys_names:
                target_scope.sys_names.add(nm)
                changed = True
            if _is_sys_modules_expr_scoped(val, scope) and nm not in target_scope.sys_modules_names:
                target_scope.sys_modules_names.add(nm)
                changed = True
            if _is_dyn_import_expr_scoped(val, scope) and nm not in target_scope.dyn_import_names:
                target_scope.dyn_import_names.add(nm)
                changed = True


def _iter_internal_imports(tree, all_mods):
    """Yield (lineno, target_mod, is_top_level) for every internal import in tree."""
    top_ids = {id(n) for n in tree.body}
    for node in ast.walk(tree):
        is_top = id(node) in top_ids
        if isinstance(node, ast.Import):
            for alias in node.names:
                for mod in _resolve_internal_mod_chain(alias.name, all_mods):
                    yield node.lineno, mod, is_top
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module == "src":
                for alias in node.names:
                    if alias.name in all_mods:
                        yield node.lineno, alias.name, is_top
            else:
                chain = _resolve_internal_mod_chain(node.module, all_mods)
                for mod in chain:
                    yield node.lineno, mod, is_top
                if chain:
                    for alias in node.names:
                        if alias.name in all_mods:
                            yield node.lineno, alias.name, is_top


class ArchitectureGatesTest(unittest.TestCase):
    def test_01_five_layer_acyclic_dag_and_no_lazy_imports(self):
        py_files = sorted(f for f in os.listdir(SRC) if f.endswith(".py"))
        all_mods = {f[:-3] for f in py_files}
        self.assertEqual(
            all_mods,
            set(LAYER_MAP.keys()),
            f"Unmapped or missing src modules: diff={all_mods ^ set(LAYER_MAP.keys())}",
        )
        violations = []
        adj = {m: set() for m in all_mods}
        for mod in sorted(all_mods):
            src_path = os.path.join(SRC, f"{mod}.py")
            with open(src_path, "r", encoding="utf-8") as fh:
                tree = ast.parse(fh.read(), filename=src_path)
            src_rank = LAYER_MAP[mod]
            for lineno, target, is_top in _iter_internal_imports(tree, all_mods):
                if not is_top:
                    violations.append(f"{mod}.py:{lineno}: forbidden lazy import of {target}")
                tgt_rank = LAYER_MAP[target]
                if tgt_rank >= src_rank:
                    violations.append(
                        f"{mod}.py:{lineno}: DAG violation {mod}{src_rank} -> {target}{tgt_rank}"
                    )
                adj[mod].add(target)
        # Explicit cycle check (Kahn's algorithm)
        indeg = {m: 0 for m in all_mods}
        for m, deps in adj.items():
            for d in deps:
                indeg[d] += 1
        q = [m for m, deg in indeg.items() if deg == 0]
        seen = 0
        while q:
            cur = q.pop()
            seen += 1
            for d in adj[cur]:
                indeg[d] -= 1
                if indeg[d] == 0:
                    q.append(d)
        self.assertEqual(seen, len(all_mods), "Cycle detected in internal module graph!")
        self.assertEqual(violations, [], "DAG/lazy-import violations:\n" + "\n".join(violations))

    def test_02_random_order_standalone_imports(self):
        mods = sorted(LAYER_MAP.keys())
        rng = random.Random(20261223)
        for trial in range(10):
            order = mods[:]
            rng.shuffle(order)
            code = (
                f"import sys; sys.path.insert(0, {SRC!r})\n"
                + "\n".join(f"import {m}" for m in order)
            )
            tests_dir = os.path.dirname(os.path.abspath(__file__))
            if tests_dir not in sys.path:
                sys.path.insert(0, tests_dir)
            import _lde_test_util as _test_util
            proc = subprocess.run(
                _test_util.python_cmd("-c", code),
                cwd=ROOT,
                env=_test_util.base_python_env(),
                capture_output=True,
                text=True,
            )
            self.assertEqual(
                proc.returncode,
                0,
                f"Random import trial {trial} failed (order={order}):\n{proc.stderr}",
            )

    def test_03_central_state_registry_coverage_and_cross_writes(self):
        import fo4_state

        # Verify every StateSpec has valid enums
        for name, spec in fo4_state.STATE_REGISTRY.items():
            self.assertEqual(spec.name, name)
            self.assertIn(spec.lifecycle, VALID_LIFECYCLES, f"Bad lifecycle for {name}")
            self.assertIn(spec.concurrency_role, VALID_ROLES, f"Bad role for {name}")
            self.assertIn(spec.phase, VALID_PHASES, f"Bad phase for {name}")

        for (modname, name), spec in fo4_state.EXTERNAL_STATE_REGISTRY.items():
            self.assertEqual(spec.name, name)
            self.assertIn(spec.lifecycle, VALID_LIFECYCLES, f"Bad lifecycle for {modname}.{name}")
            self.assertIn(spec.concurrency_role, VALID_ROLES, f"Bad role for {modname}.{name}")
            self.assertIn(spec.phase, VALID_PHASES, f"Bad phase for {modname}.{name}")

        # Verify 100% of mutable containers in fo4_state are registered
        fo4_mut = {
            n
            for n in dir(fo4_state)
            if not n.startswith("__") and isinstance(getattr(fo4_state, n), (dict, list, set))
        }
        missing_fo4 = sorted(fo4_mut - set(fo4_state.STATE_REGISTRY.keys()))
        self.assertEqual(missing_fo4, [], f"Unregistered fo4_state containers: {missing_fo4}")

        # Verify _shard_capturable() excludes registries and moved W27 scaffold counters
        capturable = set(fo4_state._shard_capturable())
        for forbidden in (
            "STATE_REGISTRY",
            "EXTERNAL_STATE_REGISTRY",
            "_W27_COST",
            "_W27_LIVE",
            "_W27_UNWOUND",
        ):
            self.assertNotIn(forbidden, capturable, f"{forbidden} must not be shard-captured")

        # Verify 100% of mutable containers in other modules are registered
        for modname in sorted(set(LAYER_MAP.keys()) - {"fo4_state"}):
            m = importlib.import_module(modname)
            mut = {
                n
                for n in dir(m)
                if not n.startswith("__") and isinstance(getattr(m, n), (dict, list, set))
            }
            reg = {n for mn, n in fo4_state.EXTERNAL_STATE_REGISTRY.keys() if mn == modname}
            missing = sorted(mut - reg)
            self.assertEqual(missing, [], f"Unregistered containers in {modname}: {missing}")

        # Static AST scan: ban unregistered cross-module global attribute writes
        internal_mods = set(LAYER_MAP.keys())
        registered_fo4 = set(fo4_state.STATE_REGISTRY.keys())
        registered_ext = set(fo4_state.EXTERNAL_STATE_REGISTRY.keys())
        unreg_writes = []
        for modname in sorted(internal_mods):
            src_path = os.path.join(SRC, f"{modname}.py")
            with open(src_path, "r", encoding="utf-8") as fh:
                tree = ast.parse(fh.read(), filename=src_path)
            for node in ast.walk(tree):
                targets = []
                if isinstance(node, ast.Assign):
                    targets = node.targets
                elif isinstance(node, ast.AugAssign):
                    targets = [node.target]
                for tgt in targets:
                    if isinstance(tgt, ast.Attribute) and isinstance(tgt.value, ast.Name):
                        owner = tgt.value.id
                        attr = tgt.attr
                        if owner in internal_mods and owner != modname:
                            if owner == "fo4_state":
                                if attr not in registered_fo4 and not attr.startswith("_"):
                                    continue
                                if attr in registered_fo4:
                                    continue
                                # Allow documented scalar/hook assignments only when present on fo4_state
                                if hasattr(fo4_state, attr):
                                    continue
                                unreg_writes.append(f"{modname}.py:{node.lineno}: {owner}.{attr}")
                            else:
                                if (owner, attr) not in registered_ext and attr.startswith("_") and attr.isupper():
                                    unreg_writes.append(f"{modname}.py:{node.lineno}: {owner}.{attr}")
        self.assertEqual(unreg_writes, [], "Unregistered cross-module writes:\n" + "\n".join(unreg_writes))

    def test_04_knob_classification_and_cache_provenance(self):
        import cache_contract
        import knobs
        import pyslang

        # Ban raw os.environ access for LDE_* outside knobs.py
        bad_env = []
        lde_re = re.compile(r"LDE_[A-Z0-9_]+")
        for modname in sorted(LAYER_MAP.keys()):
            if modname == "knobs":
                continue
            src_path = os.path.join(SRC, f"{modname}.py")
            with open(src_path, "r", encoding="utf-8") as fh:
                text = fh.read()
            tree = ast.parse(text, filename=src_path)
            for node in ast.walk(tree):
                if isinstance(node, ast.Attribute) and node.attr == "environ":
                    if isinstance(node.value, ast.Name) and node.value.id == "os":
                        bad_env.append(f"{modname}.py:{node.lineno}: raw os.environ access")
                if isinstance(node, ast.Subscript) and isinstance(node.slice, ast.Constant):
                    if isinstance(node.slice.value, str) and lde_re.fullmatch(node.slice.value):
                        if node.slice.value not in knobs.KNOB_REGISTRY:
                            bad_env.append(f"{modname}.py:{node.lineno}: unregistered {node.slice.value}")
        self.assertEqual(bad_env, [], "Raw os.environ or unregistered knob:\n" + "\n".join(bad_env))

        # Semantic fingerprint invariance against RUNTIME knobs
        base_env = {}
        fp_base = knobs.semantic_fingerprint(env=base_env)
        runtime_env = {
            "LDE_SCANCACHE_OFF": "1",
            "LDE_HEARTBEAT_S": "5",
            "LDE_TERMINAL_BUDGET_S": "120",
            "LDE_O1_MEMO": "0",
            "LDE_GC_FREEZE": "0",
            "LDE_WALKER_TRACE": "/tmp/trace.log",
            "LDE_WORKERS": "4",
        }
        self.assertEqual(fp_base, knobs.semantic_fingerprint(env=runtime_env))

        # Semantic fingerprint sensitivity to SEMANTIC knobs
        for key, val in (("LDE_W31_OFF", "1"), ("LDE_UNROLL_CAP", "128"), ("LDE_W30_OFF", "1")):
            self.assertNotEqual(fp_base, knobs.semantic_fingerprint(env={key: val}), f"{key} did not alter fingerprint")

        # Cache provenance key contract
        pk1 = cache_contract.build_provenance_key(
            ordered_inputs=["a.sv", "b.sv"],
            compilation_mode="direct",
            pyslang_version=pyslang.__version__,
            env=base_env,
        )
        pk2 = cache_contract.build_provenance_key(
            ordered_inputs=["a.sv", "b.sv"],
            compilation_mode="direct",
            pyslang_version=pyslang.__version__,
            env=runtime_env,
        )
        pk3 = cache_contract.build_provenance_key(
            ordered_inputs=["a.sv", "b.sv"],
            compilation_mode="direct",
            pyslang_version=pyslang.__version__,
            env={"LDE_W31_OFF": "1"},
        )
        self.assertEqual(pk1, pk2)
        self.assertNotEqual(pk1, pk3)

    def test_05_hygiene_and_hashes_manifest(self):
        import cli

        py_files = sorted(f for f in os.listdir(SRC) if f.endswith(".py"))
        expected_count = len(LAYER_MAP)
        self.assertEqual(len(py_files), expected_count)
        for fn in py_files:
            mod = fn[:-3]
            with open(os.path.join(SRC, fn), "rb") as fh:
                raw = fh.read()
            self.assertNotIn(b"\r", raw, f"{fn}: contains CR")
            self.assertNotIn(b"\t", raw, f"{fn}: contains TAB")
            self.assertTrue(raw.endswith(b"\n"), f"{fn}: missing trailing LF")
            for b in raw:
                self.assertLess(b, 128, f"{fn}: non-ASCII byte {b:#x}")
            for ln, line in enumerate(raw.decode("ascii").split("\n")[:-1], 1):
                self.assertFalse(line.endswith(" "), f"{fn}:{ln}: trailing whitespace")
                if mod not in LEGACY_MODULES:
                    self.assertLessEqual(
                        len(line),
                        NEW_MODULE_MAX_LINE_LEN,
                        f"{fn}:{ln}: line length {len(line)} exceeds {NEW_MODULE_MAX_LINE_LEN}",
                    )

        marker, rows = cli._report_sources_summary()
        self.assertEqual(marker, "", f"docs/HASHES.txt mismatch marker: {marker!r}")
        self.assertEqual(len(rows), expected_count)

    def test_06_pyslang_api_probes(self):
        import pyslang

        self.assertEqual(pyslang.__version__, "11.0.0")
        self.assertTrue(hasattr(pyslang.driver, "Driver"))
        self.assertTrue(hasattr(pyslang.syntax, "SyntaxTree"))
        self.assertTrue(hasattr(pyslang, "SourceManager"))

        sm = pyslang.SourceManager()
        buf = sm.assignText(
            "probe.sv",
            "module p(input logic [7:0] u_arr [0:3], output logic y);\n"
            "  assign y = u_arr[0][0];\n"
            "endmodule\n",
        )
        tree = pyslang.syntax.SyntaxTree.fromBuffers([buf], sm)
        comp = pyslang.ast.Compilation()
        comp.addSyntaxTree(tree)
        top = comp.getRoot().topInstances[0].body
        u_arr = top.find("u_arr")
        self.assertIsNotNone(u_arr)
        self.assertTrue(hasattr(u_arr.type, "elementType"))
        self.assertEqual(int(u_arr.type.elementType.bitWidth), 8)
        self.assertTrue(hasattr(pyslang.syntax, "ScopedNameSyntax"))
        self.assertTrue(hasattr(pyslang.syntax.SyntaxKind, "ScopedName"))

    def test_07_loc_caps_whole_tree_ratchet_and_ownership_table(self):
        nested_entries = []
        root_pycache = os.path.abspath(os.path.join(SRC, "__pycache__"))
        for dirpath, dirnames, filenames in os.walk(SRC, followlinks=False):
            abs_dir = os.path.abspath(dirpath)
            is_root = abs_dir == os.path.abspath(SRC)
            is_root_pycache = abs_dir == root_pycache
            for d in sorted(dirnames):
                full_d = os.path.join(dirpath, d)
                if os.path.islink(full_d):
                    nested_entries.append(os.path.relpath(full_d, ROOT) + " (symlink dir)")
            for fn in sorted(filenames):
                if is_root:
                    if fn.endswith(_ROOT_BANNED_EXTS):
                        nested_entries.append(os.path.relpath(os.path.join(dirpath, fn), ROOT))
                else:
                    if fn.endswith(_NESTED_BANNED_EXTS) or (fn.endswith(".pyc") and not is_root_pycache):
                        nested_entries.append(os.path.relpath(os.path.join(dirpath, fn), ROOT))
        self.assertEqual(
            nested_entries,
            [],
            "Unexpected nested source/binary files or symlinked dirs under src/:\n"
            + "\n".join(nested_entries),
        )

        py_files = sorted(f for f in os.listdir(SRC) if f.endswith(".py"))
        all_mods = {f[:-3] for f in py_files}
        self.assertEqual(
            all_mods,
            set(LAYER_MAP.keys()),
            f"Unmapped or missing src modules: diff={all_mods ^ set(LAYER_MAP.keys())}",
        )
        self.assertTrue(
            LEGACY_MODULES <= all_mods,
            f"Missing legacy modules: {sorted(LEGACY_MODULES - all_mods)}",
        )
        self.assertLessEqual(
            LEGACY_TREE_MAX_LOC,
            BASELINE_LEGACY_TREE_LOC,
            f"LEGACY_TREE_MAX_LOC {LEGACY_TREE_MAX_LOC} must never exceed {BASELINE_LEGACY_TREE_LOC}",
        )
        self.assertEqual(
            set(LEGACY_FILE_STMT_RATCHET.keys()),
            set(LEGACY_FILE_LOC_RATCHET.keys()),
            "LEGACY_FILE_STMT_RATCHET keys must match LEGACY_FILE_LOC_RATCHET",
        )
        self.assertEqual(
            set(LEGACY_FUNC_STMT_RATCHET.keys()),
            set(LEGACY_FUNC_LOC_RATCHET.keys()),
            "LEGACY_FUNC_STMT_RATCHET keys must match LEGACY_FUNC_LOC_RATCHET",
        )
        new_mods = all_mods - LEGACY_MODULES
        self.assertEqual(
            sorted(set(LEGACY_FILE_LOC_RATCHET.keys()) & new_mods),
            [],
            "New modules must never receive LEGACY_FILE_LOC_RATCHET waivers",
        )
        self.assertEqual(
            sorted({m for m, _fn in LEGACY_FUNC_LOC_RATCHET.keys()} & new_mods),
            [],
            "New modules must never receive LEGACY_FUNC_LOC_RATCHET waivers",
        )
        self.assertTrue(
            set(LEGACY_FILE_LOC_RATCHET.keys()) <= all_mods,
            f"Unknown modules in LEGACY_FILE_LOC_RATCHET: {set(LEGACY_FILE_LOC_RATCHET.keys()) - all_mods}",
        )

        legacy_total_loc = 0
        legacy_total_stmts = 0
        mod_loc = {}
        file_violations = []
        func_violations = []
        stmt_violations = []
        golf_violations = []
        dict_check_violations = []
        seen_legacy_funcs = {}
        seen_legacy_func_stmts = {}
        top_defs_by_mod = {}

        for mod in sorted(all_mods):
            src_path = os.path.join(SRC, f"{mod}.py")
            with open(src_path, "r", encoding="utf-8") as fh:
                text = fh.read()
            loc = text.count("\n")
            self.assertEqual(loc, len(text.splitlines()), f"{mod}.py: line count mismatch")
            mod_loc[mod] = loc

            tree = ast.parse(text, filename=src_path)
            stmts = _count_ast_stmts(tree)
            if mod in LEGACY_MODULES:
                legacy_total_loc += loc
                legacy_total_stmts += stmts

            if mod in LEGACY_FILE_LOC_RATCHET:
                cap = LEGACY_FILE_LOC_RATCHET[mod]
                scap = LEGACY_FILE_STMT_RATCHET[mod]
                if cap <= DEFAULT_MAX_FILE_LOC:
                    file_violations.append(
                        f"{mod}.py: legacy ratchet {cap} <= default {DEFAULT_MAX_FILE_LOC}; remove waiver"
                    )
                if loc > cap:
                    file_violations.append(f"{mod}.py: LOC {loc} exceeds legacy ratchet {cap}")
                elif loc <= DEFAULT_MAX_FILE_LOC:
                    file_violations.append(
                        f"{mod}.py: LOC {loc} <= default {DEFAULT_MAX_FILE_LOC}; remove stale waiver"
                    )
                elif loc < cap:
                    file_violations.append(
                        f"{mod}.py: LOC {loc} < legacy ratchet {cap}; tighten cap == actual"
                    )
                if stmts > scap:
                    stmt_violations.append(
                        f"{mod}.py: AST stmts {stmts} exceeds legacy ratchet {scap}"
                    )
            elif loc > DEFAULT_MAX_FILE_LOC:
                file_violations.append(f"{mod}.py: LOC {loc} exceeds cap {DEFAULT_MAX_FILE_LOC}")

            semi_cnt = _count_semicolons(text)
            if mod in LEGACY_SEMICOLON_RATCHET:
                semi_cap = LEGACY_SEMICOLON_RATCHET[mod]
                if semi_cap <= 0 or semi_cnt == 0:
                    golf_violations.append(
                        f"{mod}.py: stale semicolon ratchet {semi_cap} (actual {semi_cnt})"
                    )
                elif semi_cnt > semi_cap:
                    golf_violations.append(
                        f"{mod}.py: semicolon count {semi_cnt} exceeds ratchet {semi_cap}"
                    )
            elif semi_cnt > 0:
                golf_violations.append(f"{mod}.py: forbidden semicolon(s) ({semi_cnt})")

            ol_cnt = _count_oneline_compounds(tree)
            if mod in LEGACY_ONELINE_COMPOUND_RATCHET:
                ol_cap = LEGACY_ONELINE_COMPOUND_RATCHET[mod]
                if ol_cap <= 0 or ol_cnt == 0:
                    golf_violations.append(
                        f"{mod}.py: stale single-line compound ratchet {ol_cap} (actual {ol_cnt})"
                    )
                elif ol_cnt > ol_cap:
                    golf_violations.append(
                        f"{mod}.py: single-line compound count {ol_cnt} exceeds ratchet {ol_cap}"
                    )
            elif ol_cnt > 0:
                golf_violations.append(f"{mod}.py: forbidden single-line compound body ({ol_cnt})")

            in_dict_scope = mod.startswith(("ast_", "delay_")) or mod in _DICT_CHECK_SCOPE_EXACT
            if in_dict_scope:
                dc_cnt = _count_dict_checks(tree)
                if mod in LEGACY_DICT_CHECK_RATCHET:
                    dc_cap = LEGACY_DICT_CHECK_RATCHET[mod]
                    if dc_cap <= 0 or dc_cnt == 0:
                        dict_check_violations.append(
                            f"{mod}.py: stale dict-check ratchet {dc_cap} (actual {dc_cnt})"
                        )
                    elif dc_cnt > dc_cap:
                        dict_check_violations.append(
                            f"{mod}.py: dict-check count {dc_cnt} exceeds ratchet {dc_cap}"
                        )
                elif dc_cnt > 0:
                    dict_check_violations.append(
                        f"{mod}.py: forbidden raw dict check ({dc_cnt}); use synth_ir.AST_NODE_TYPES or node_kind()"
                    )
            elif mod in LEGACY_DICT_CHECK_RATCHET:
                dict_check_violations.append(f"{mod}.py: out-of-scope entry in LEGACY_DICT_CHECK_RATCHET")

            top_syms = set()
            for stmt in tree.body:
                if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                    top_syms.add(stmt.name)
                elif isinstance(stmt, ast.Assign):
                    for tgt in stmt.targets:
                        top_syms.update(_iter_target_names(tgt))
                elif isinstance(stmt, ast.AnnAssign):
                    top_syms.update(_iter_target_names(stmt.target))
            top_defs_by_mod[mod] = top_syms

            def _walk_funcs(node, prefix):
                for child in ast.iter_child_nodes(node):
                    if isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef)):
                        qn = f"{prefix}.{child.name}" if prefix else child.name
                        fn_loc = child.end_lineno - child.lineno + 1
                        fn_stmts = _count_ast_stmts(child)
                        key = (mod, qn)
                        if key in LEGACY_FUNC_LOC_RATCHET:
                            fcap = LEGACY_FUNC_LOC_RATCHET[key]
                            fscap = LEGACY_FUNC_STMT_RATCHET[key]
                            prev = seen_legacy_funcs.get(key, 0)
                            if fn_loc > prev:
                                seen_legacy_funcs[key] = fn_loc
                            prev_s = seen_legacy_func_stmts.get(key, 0)
                            if fn_stmts > prev_s:
                                seen_legacy_func_stmts[key] = fn_stmts
                            if fn_loc > fcap:
                                func_violations.append(
                                    f"{mod}.{qn}: LOC {fn_loc} exceeds legacy ratchet {fcap}"
                                )
                            if fn_stmts > fscap:
                                stmt_violations.append(
                                    f"{mod}.{qn}: AST stmts {fn_stmts} exceeds legacy ratchet {fscap}"
                                )
                        elif fn_loc > DEFAULT_MAX_FUNC_LOC:
                            func_violations.append(
                                f"{mod}.{qn}: LOC {fn_loc} exceeds cap {DEFAULT_MAX_FUNC_LOC}"
                            )
                        _walk_funcs(child, qn)
                    elif isinstance(child, ast.ClassDef):
                        qn = f"{prefix}.{child.name}" if prefix else child.name
                        _walk_funcs(child, qn)
                    else:
                        _walk_funcs(child, prefix)

            _walk_funcs(tree, "")

        for mod in sorted(set(LEGACY_SEMICOLON_RATCHET) - all_mods):
            golf_violations.append(f"{mod}: missing module in LEGACY_SEMICOLON_RATCHET")
        for mod in sorted(set(LEGACY_ONELINE_COMPOUND_RATCHET) - all_mods):
            golf_violations.append(f"{mod}: missing module in LEGACY_ONELINE_COMPOUND_RATCHET")
        for mod in sorted(set(LEGACY_DICT_CHECK_RATCHET) - all_mods):
            dict_check_violations.append(f"{mod}: missing module in LEGACY_DICT_CHECK_RATCHET")

        self.assertEqual(file_violations, [], "File LOC violations:\n" + "\n".join(file_violations))
        self.assertEqual(func_violations, [], "Function LOC violations:\n" + "\n".join(func_violations))
        self.assertEqual(stmt_violations, [], "AST statement count violations:\n" + "\n".join(stmt_violations))
        self.assertEqual(golf_violations, [], "Anti-golf violations:\n" + "\n".join(golf_violations))
        self.assertEqual(dict_check_violations, [], "Raw dict check violations:\n" + "\n".join(dict_check_violations))

        stale_func_waivers = []
        for key, fcap in sorted(LEGACY_FUNC_LOC_RATCHET.items()):
            if fcap <= DEFAULT_MAX_FUNC_LOC:
                stale_func_waivers.append(f"{key}: ratchet {fcap} <= default {DEFAULT_MAX_FUNC_LOC}")
            elif key not in seen_legacy_funcs:
                stale_func_waivers.append(f"{key}: function missing from AST")
            elif seen_legacy_funcs[key] <= DEFAULT_MAX_FUNC_LOC:
                stale_func_waivers.append(
                    f"{key}: LOC {seen_legacy_funcs[key]} <= default {DEFAULT_MAX_FUNC_LOC}"
                )
            elif seen_legacy_funcs[key] < fcap:
                stale_func_waivers.append(
                    f"{key}: LOC {seen_legacy_funcs[key]} < ratchet {fcap}; tighten cap == actual"
                )
        self.assertEqual(
            stale_func_waivers,
            [],
            "Stale or loose legacy function LOC waivers:\n" + "\n".join(stale_func_waivers),
        )

        self.assertLessEqual(
            legacy_total_loc,
            LEGACY_TREE_MAX_LOC,
            f"Legacy tree src LOC {legacy_total_loc} exceeds ratchet {LEGACY_TREE_MAX_LOC}",
        )
        self.assertLessEqual(
            legacy_total_stmts,
            LEGACY_TREE_MAX_STMTS,
            f"Legacy tree AST stmts {legacy_total_stmts} exceeds ratchet {LEGACY_TREE_MAX_STMTS}",
        )

        claimed_new = {}
        total_req_delta = 0
        ledger_errors = []
        for wave_name, entry in sorted(WAVE_LOC_LEDGER.items()):
            w_mods = set(entry["modules"])
            max_new = entry["max_new_loc"]
            req_delta = entry["required_legacy_delta"]
            if req_delta > 0:
                ledger_errors.append(f"{wave_name}: required_legacy_delta {req_delta} must be <= 0")
            if max_new < 0:
                ledger_errors.append(f"{wave_name}: max_new_loc {max_new} must be >= 0")
            total_req_delta += req_delta
            w_loc = 0
            for m in sorted(w_mods):
                if m in LEGACY_MODULES:
                    ledger_errors.append(f"{wave_name}: legacy module {m} listed in WAVE_LOC_LEDGER")
                elif m not in all_mods:
                    ledger_errors.append(f"{wave_name}: missing module {m} listed in WAVE_LOC_LEDGER")
                elif m in claimed_new:
                    ledger_errors.append(f"{wave_name}: module {m} already claimed by {claimed_new[m]}")
                else:
                    claimed_new[m] = wave_name
                    w_loc += mod_loc[m]
            if w_loc > max_new:
                ledger_errors.append(f"{wave_name}: new module LOC {w_loc} exceeds max_new_loc {max_new}")
        for m in sorted(new_mods - set(claimed_new.keys())):
            ledger_errors.append(f"New module {m} not claimed in WAVE_LOC_LEDGER")
        if legacy_total_loc > BASELINE_LEGACY_TREE_LOC + total_req_delta:
            ledger_errors.append(
                f"Legacy tree LOC {legacy_total_loc} exceeds baseline+delta "
                f"{BASELINE_LEGACY_TREE_LOC + total_req_delta}"
            )
        self.assertEqual(ledger_errors, [], "WAVE_LOC_LEDGER violations:\n" + "\n".join(ledger_errors))

        self.assertEqual(
            len(CONCERN_OWNERSHIP),
            len(all_mods),
            f"CONCERN_OWNERSHIP count {len(CONCERN_OWNERSHIP)} != module count {len(all_mods)}",
        )
        mapped_mods = [entry[0] for entry in CONCERN_OWNERSHIP.values()]
        self.assertEqual(
            len(mapped_mods),
            len(set(mapped_mods)),
            "Duplicate modules assigned in CONCERN_OWNERSHIP",
        )
        self.assertEqual(
            set(mapped_mods),
            all_mods,
            f"CONCERN_OWNERSHIP mismatch: diff={set(mapped_mods) ^ all_mods}",
        )
        ownership_errors = []
        for concern, (mod, expected_layer, anchors) in sorted(CONCERN_OWNERSHIP.items()):
            if LAYER_MAP[mod][0] != expected_layer:
                ownership_errors.append(
                    f"{concern}: {mod} layer {LAYER_MAP[mod][0]} != expected {expected_layer}"
                )
            if not anchors:
                ownership_errors.append(f"{concern}: {mod} has empty anchor symbols")
                continue
            for sym in anchors:
                if sym not in top_defs_by_mod[mod]:
                    ownership_errors.append(f"{concern}: {mod} missing anchor symbol {sym!r}")
        self.assertEqual(
            ownership_errors,
            [],
            "CONCERN_OWNERSHIP violations:\n" + "\n".join(ownership_errors),
        )

    def test_08_ban_cross_module_private_calls_and_global_writes(self):
        # Intentional false-positive boundaries (A1d-NOTE-13):
        # - Attribute reads named .sys or ._sys on any object are treated as sys
        #   references so wrapped sys aliases cannot bypass sys.modules bans.
        # - Any method call named import_module or __import__ is forbidden.
        # - Any read of fn.__annotations__ / cls.__annotations__ is rejected by
        #   test_09 (use typing.get_type_hints instead).
        import fo4_state

        all_mods = {f[:-3] for f in os.listdir(SRC) if f.endswith(".py")}
        new_mods = all_mods - LEGACY_MODULES
        fo4_reg = set(fo4_state.STATE_REGISTRY.keys())
        observed_writes = []
        forbidden_writes = []
        forbidden_dynamic_getattr = []
        obs_getattr_priv = set()
        obs_cross_calls = defaultdict(set)
        obs_intra_calls = defaultdict(set)
        obs_cross_imports = defaultdict(set)
        obs_intra_imports = defaultdict(set)
        obs_cross_loads = defaultdict(set)
        obs_intra_loads = defaultdict(set)
        obs_new_mod_priv = defaultdict(set)
        obs_into_new_priv = []

        def _record_priv(src_mod, tgt_mod, name, kind):
            if tgt_mod in new_mods:
                obs_into_new_priv.append(f"{src_mod} -> {tgt_mod}.{name} ({kind})")
                return
            if src_mod in new_mods:
                obs_new_mod_priv[(src_mod, tgt_mod)].add(name)
                return
            same_fam = _module_family(tgt_mod) == _module_family(src_mod)
            if kind == "call":
                (obs_intra_calls if same_fam else obs_cross_calls)[(src_mod, tgt_mod)].add(name)
            elif kind == "import":
                (obs_intra_imports if same_fam else obs_cross_imports)[(src_mod, tgt_mod)].add(name)
            else:
                (obs_intra_loads if same_fam else obs_cross_loads)[(src_mod, tgt_mod)].add(name)

        def _build_scopes(tree, self_mod):
            mod_scope = _LexicalScope()
            scope_map = {id(tree): mod_scope}
            entries = [(mod_scope, tree.body, ())]

            def _collect(node, parent_scope):
                for child in ast.iter_child_nodes(node):
                    if isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef)):
                        sc = _LexicalScope(parent=parent_scope, is_class=False)
                        scope_map[id(child)] = sc
                        entries.append((sc, child.body, _scope_param_names(child)))
                        _collect(child, sc)
                    elif isinstance(child, ast.ClassDef):
                        sc = _LexicalScope(parent=parent_scope, is_class=True)
                        scope_map[id(child)] = sc
                        entries.append((sc, child.body, ()))
                        _collect(child, sc)
                    elif isinstance(child, ast.Lambda):
                        sc = _LexicalScope(parent=parent_scope, is_class=False)
                        scope_map[id(child)] = sc
                        entries.append((sc, [child.body], _scope_param_names(child)))
                        _collect(child, sc)
                    else:
                        _collect(child, parent_scope)

            _collect(tree, mod_scope)

            def _snap_mod():
                return (
                    {k: frozenset(v) for k, v in mod_scope.mod.items()},
                    {k: frozenset(v) for k, v in mod_scope.mod_dict.items()},
                    frozenset(mod_scope.sys_names),
                    frozenset(mod_scope.sys_modules_names),
                    frozenset(mod_scope.dyn_import_names),
                )

            prev_snap = None
            for _ in range(10):
                for sc, body, params in entries:
                    _populate_scope(sc, mod_scope, body, all_mods, self_mod, param_names=params)
                cur_snap = _snap_mod()
                if cur_snap == prev_snap:
                    break
                prev_snap = cur_snap
            return scope_map

        for mod in sorted(all_mods):
            src_path = os.path.join(SRC, f"{mod}.py")
            with open(src_path, "r", encoding="utf-8") as fh:
                tree = ast.parse(fh.read(), filename=src_path)
            scope_map = _build_scopes(tree, mod)
            call_func_ids = {
                id(n.func)
                for n in ast.walk(tree)
                if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
            }

            for node in ast.walk(tree):
                if isinstance(node, ast.ImportFrom) and node.module:
                    tgt_mod = _resolve_internal_mod(node.module, all_mods)
                    if tgt_mod is not None and tgt_mod != mod:
                        for alias in node.names:
                            if _is_private_name(alias.name):
                                _record_priv(mod, tgt_mod, alias.name, "import")

            def _scan_write_target(raw_t, lineno, fqn, label, scope):
                for t in _iter_target_nodes(raw_t):
                    if isinstance(t, ast.Attribute):
                        for tgt_mod in sorted(_resolve_mod_expr_multi(t.value, scope, all_mods)):
                            if tgt_mod != mod:
                                observed_writes.append((mod, fqn, tgt_mod, t.attr))
                    elif isinstance(t, ast.Subscript):
                        for tgt_mod in sorted(_mod_dict_owners_scoped(t.value, scope, all_mods, mod)):
                            forbidden_writes.append(
                                f"{mod}.py:{lineno}: {label} dict subscript write to {tgt_mod}"
                            )

            def _walk(node, stack, scope):
                next_scope = scope_map.get(id(node), scope)
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                    stack = stack + [node.name]
                fqn = ".".join(stack) or "<module>"

                if isinstance(node, ast.Assign):
                    for raw_t in node.targets:
                        _scan_write_target(raw_t, node.lineno, fqn, "assign", scope)
                elif isinstance(node, ast.AugAssign):
                    md_owners = _mod_dict_owners_scoped(node.target, scope, all_mods, mod)
                    if md_owners:
                        for tgt_mod in sorted(md_owners):
                            forbidden_writes.append(
                                f"{mod}.py:{node.lineno}: augassign mutation on {tgt_mod}.__dict__"
                            )
                    else:
                        _scan_write_target(node.target, node.lineno, fqn, "augassign", scope)
                elif isinstance(node, ast.AnnAssign) and node.value is not None:
                    _scan_write_target(node.target, node.lineno, fqn, "annassign", scope)
                elif isinstance(node, (ast.For, ast.AsyncFor)):
                    _scan_write_target(node.target, node.lineno, fqn, "for-target", scope)
                elif isinstance(node, (ast.With, ast.AsyncWith)):
                    for item in node.items:
                        if item.optional_vars is not None:
                            _scan_write_target(item.optional_vars, node.lineno, fqn, "with-target", scope)
                elif isinstance(node, ast.Delete):
                    for raw_t in node.targets:
                        for t in _iter_target_nodes(raw_t):
                            if isinstance(t, ast.Attribute):
                                for tgt_mod in sorted(_resolve_mod_expr_multi(t.value, scope, all_mods)):
                                    if tgt_mod != mod:
                                        forbidden_writes.append(
                                            f"{mod}.py:{node.lineno}: del {tgt_mod}.{t.attr}"
                                        )
                            elif isinstance(t, ast.Subscript):
                                for tgt_mod in sorted(_mod_dict_owners_scoped(t.value, scope, all_mods, mod)):
                                    forbidden_writes.append(
                                        f"{mod}.py:{node.lineno}: del dict entry on {tgt_mod}"
                                    )
                elif isinstance(node, ast.Subscript):
                    if _is_sys_modules_expr_scoped(node.value, scope) and not (
                        isinstance(node.slice, ast.Name) and node.slice.id == "__name__"
                    ):
                        forbidden_writes.append(
                            f"{mod}.py:{node.lineno}: forbidden sys.modules[...] access"
                        )
                    elif (
                        _is_sys_dict_expr_scoped(node.value, scope)
                        and isinstance(node.slice, ast.Constant)
                        and node.slice.value == "modules"
                    ):
                        forbidden_writes.append(
                            f"{mod}.py:{node.lineno}: forbidden vars(sys)/sys.__dict__[\"modules\"] access"
                        )
                elif isinstance(node, ast.Attribute) and isinstance(node.ctx, ast.Load) and id(node) not in call_func_ids:
                    if _is_private_name(node.attr):
                        for tgt_mod in sorted(_resolve_mod_expr_multi(node.value, scope, all_mods)):
                            if tgt_mod != mod:
                                if tgt_mod == "fo4_state" and node.attr in fo4_reg:
                                    continue
                                _record_priv(mod, tgt_mod, node.attr, "load")
                elif isinstance(node, ast.Call):
                    fn = node.func
                    if (
                        isinstance(fn, ast.Name)
                        and fn.id == "getattr"
                        and len(node.args) >= 2
                        and isinstance(node.args[1], ast.Constant)
                    ):
                        attr_val = node.args[1].value
                        if _is_sys_expr_scoped(node.args[0], scope) and attr_val == "modules":
                            forbidden_writes.append(
                                f"{mod}.py:{node.lineno}: forbidden getattr(sys, \"modules\")"
                            )
                        elif attr_val in ("import_module", "__import__"):
                            forbidden_writes.append(
                                f"{mod}.py:{node.lineno}: forbidden getattr(..., {attr_val!r})"
                            )
                    if isinstance(fn, ast.Attribute):
                        if _is_sys_modules_expr_scoped(fn.value, scope):
                            forbidden_writes.append(
                                f"{mod}.py:{node.lineno}: forbidden sys.modules.{fn.attr}(...)"
                            )
                        if fn.attr in ("import_module", "__import__"):
                            forbidden_writes.append(
                                f"{mod}.py:{node.lineno}: forbidden dynamic import .{fn.attr}(...)"
                            )
                        for tgt_mod in sorted(_resolve_mod_expr_multi(fn.value, scope, all_mods)):
                            if tgt_mod != mod:
                                if fn.attr in ("__setattr__", "__delattr__"):
                                    forbidden_writes.append(
                                        f"{mod}.py:{node.lineno}: {tgt_mod}.{fn.attr}(...)"
                                    )
                                elif _is_private_name(fn.attr):
                                    _record_priv(mod, tgt_mod, fn.attr, "call")
                        if fn.attr in _MUTATING_DICT_METHODS:
                            for tgt_mod in sorted(_mod_dict_owners_scoped(fn.value, scope, all_mods, mod)):
                                forbidden_writes.append(
                                    f"{mod}.py:{node.lineno}: dict.{fn.attr} mutation on {tgt_mod}"
                                )
                    elif isinstance(fn, ast.Name):
                        if _is_dyn_import_expr_scoped(fn, scope):
                            forbidden_writes.append(
                                f"{mod}.py:{node.lineno}: forbidden dynamic import {fn.id}(...)"
                            )
                        elif fn.id in ("setattr", "delattr") and node.args:
                            for tgt_mod in sorted(_resolve_mod_expr_multi(node.args[0], scope, all_mods)):
                                if tgt_mod != mod:
                                    forbidden_writes.append(
                                        f"{mod}.py:{node.lineno}: {fn.id}({tgt_mod}, ...)"
                                    )
                        elif fn.id == "getattr" and len(node.args) >= 2:
                            arg1 = node.args[1]
                            for tgt_mod in sorted(_resolve_mod_expr_multi(node.args[0], scope, all_mods)):
                                if tgt_mod != mod:
                                    if isinstance(arg1, ast.Constant) and isinstance(arg1.value, str):
                                        if _is_private_name(arg1.value):
                                            obs_getattr_priv.add((mod, tgt_mod, arg1.value))
                                    else:
                                        forbidden_dynamic_getattr.append(
                                            f"{mod}.py:{node.lineno}: dynamic getattr({tgt_mod}, ...)"
                                        )

                # Default args and decorators are evaluated in the enclosing scope.
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    for dec in node.decorator_list:
                        _walk(dec, stack, scope)
                    for dflt in node.args.defaults:
                        _walk(dflt, stack, scope)
                    for dflt in node.args.kw_defaults:
                        if dflt is not None:
                            _walk(dflt, stack, scope)
                    if node.returns is not None:
                        _walk(node.returns, stack, scope)
                    for stmt in node.body:
                        _walk(stmt, stack, next_scope)
                elif isinstance(node, ast.ClassDef):
                    for dec in node.decorator_list:
                        _walk(dec, stack, scope)
                    for base in node.bases:
                        _walk(base, stack, scope)
                    for kw in node.keywords:
                        _walk(kw, stack, scope)
                    for stmt in node.body:
                        _walk(stmt, stack, next_scope)
                elif isinstance(node, ast.Lambda):
                    for dflt in node.args.defaults:
                        _walk(dflt, stack, scope)
                    for dflt in node.args.kw_defaults:
                        if dflt is not None:
                            _walk(dflt, stack, scope)
                    _walk(node.body, stack, next_scope)
                else:
                    for child in ast.iter_child_nodes(node):
                        _walk(child, stack, next_scope)

            _walk(tree, [], scope_map[id(tree)])

        self.assertEqual(
            forbidden_writes,
            [],
            "Forbidden cross-module global mutations:\n" + "\n".join(forbidden_writes),
        )
        self.assertEqual(
            Counter(observed_writes),
            Counter({k: 1 for k in ALLOWED_HOTSPOT_CROSS_MOD_WRITES}),
            f"Cross-module global writes mismatch: observed={Counter(observed_writes)}",
        )
        self.assertEqual(
            forbidden_dynamic_getattr,
            [],
            "Forbidden dynamic getattr on internal modules:\n" + "\n".join(forbidden_dynamic_getattr),
        )
        self.assertEqual(
            obs_getattr_priv,
            ALLOWED_CROSS_MOD_GETATTR_PRIV,
            f"Cross-module private getattr mismatch: observed={sorted(obs_getattr_priv)}",
        )
        self.assertEqual(
            obs_into_new_priv,
            [],
            "Forbidden private access targeting new modules:\n" + "\n".join(obs_into_new_priv),
        )
        wave_edge_errors = []
        for pair, allowed_names in sorted(WAVE_PRIVATE_EDGES.items()):
            src_m, tgt_m = pair
            if src_m not in new_mods or tgt_m not in LEGACY_MODULES:
                wave_edge_errors.append(f"Invalid WAVE_PRIVATE_EDGES pair {pair}")
                continue
            obs_names = obs_new_mod_priv.get(pair, set())
            if not allowed_names or obs_names != set(allowed_names):
                wave_edge_errors.append(
                    f"WAVE_PRIVATE_EDGES{pair}: allowed={sorted(allowed_names)} observed={sorted(obs_names)}"
                )
        for pair, obs_names in sorted(obs_new_mod_priv.items()):
            if pair not in WAVE_PRIVATE_EDGES:
                wave_edge_errors.append(
                    f"Undeclared new-to-legacy private edge {pair}: {sorted(obs_names)}"
                )
        self.assertEqual(
            wave_edge_errors,
            [],
            "WAVE_PRIVATE_EDGES violations:\n" + "\n".join(wave_edge_errors),
        )
        self.assertEqual(
            dict(obs_cross_calls),
            LEGACY_CROSS_FAMILY_PRIVATE_CALLS,
            "Cross-family private calls diverged from frozen allowlist",
        )
        self.assertEqual(
            dict(obs_cross_imports),
            LEGACY_CROSS_FAMILY_PRIVATE_IMPORTS,
            "Cross-family private imports diverged from frozen allowlist",
        )
        self.assertEqual(
            dict(obs_cross_loads),
            LEGACY_CROSS_FAMILY_PRIVATE_LOADS,
            f"Cross-family private loads diverged from frozen allowlist: observed={dict(obs_cross_loads)}",
        )
        self.assertEqual(
            set(obs_intra_calls.keys()),
            set(LEGACY_INTRA_FAMILY_PRIVATE_CALL_BUDGET.keys()),
            f"Intra-family private call pairs changed: diff={set(obs_intra_calls.keys()) ^ set(LEGACY_INTRA_FAMILY_PRIVATE_CALL_BUDGET.keys())}",
        )
        intra_call_over = [
            f"{pair}: {len(obs_intra_calls[pair])} > {LEGACY_INTRA_FAMILY_PRIVATE_CALL_BUDGET[pair]}"
            for pair in sorted(obs_intra_calls)
            if len(obs_intra_calls[pair]) > LEGACY_INTRA_FAMILY_PRIVATE_CALL_BUDGET[pair]
        ]
        self.assertEqual(
            intra_call_over,
            [],
            "Intra-family private call budgets exceeded:\n" + "\n".join(intra_call_over),
        )
        self.assertEqual(
            set(obs_intra_imports.keys()),
            set(LEGACY_INTRA_FAMILY_PRIVATE_IMPORT_BUDGET.keys()),
            f"Intra-family private import pairs changed: diff={set(obs_intra_imports.keys()) ^ set(LEGACY_INTRA_FAMILY_PRIVATE_IMPORT_BUDGET.keys())}",
        )
        intra_import_over = [
            f"{pair}: {len(obs_intra_imports[pair])} > {LEGACY_INTRA_FAMILY_PRIVATE_IMPORT_BUDGET[pair]}"
            for pair in sorted(obs_intra_imports)
            if len(obs_intra_imports[pair]) > LEGACY_INTRA_FAMILY_PRIVATE_IMPORT_BUDGET[pair]
        ]
        self.assertEqual(
            intra_import_over,
            [],
            "Intra-family private import budgets exceeded:\n" + "\n".join(intra_import_over),
        )
        self.assertEqual(
            set(obs_intra_loads.keys()),
            set(LEGACY_INTRA_FAMILY_PRIVATE_LOAD_BUDGET.keys()),
            f"Intra-family private load pairs changed: diff={set(obs_intra_loads.keys()) ^ set(LEGACY_INTRA_FAMILY_PRIVATE_LOAD_BUDGET.keys())}",
        )
        intra_load_over = [
            f"{pair}: {len(obs_intra_loads[pair])} > {LEGACY_INTRA_FAMILY_PRIVATE_LOAD_BUDGET[pair]}"
            for pair in sorted(obs_intra_loads)
            if len(obs_intra_loads[pair]) > LEGACY_INTRA_FAMILY_PRIVATE_LOAD_BUDGET[pair]
        ]
        self.assertEqual(
            intra_load_over,
            [],
            "Intra-family private load budgets exceeded:\n" + "\n".join(intra_load_over),
        )

    def test_09_ast_mutable_container_globals_factory_only(self):
        import fo4_state

        self.assertIsInstance(fo4_state.STATE_REGISTRY, MappingProxyType)
        self.assertIsInstance(fo4_state.EXTERNAL_STATE_REGISTRY, MappingProxyType)

        all_mods = sorted(LAYER_MAP.keys())
        ast_bare_violations = []
        factory_owner_violations = []
        annotations_refs = []
        ast_factory_fo4 = set()
        ast_factory_ext = set()

        for modname in all_mods:
            src_path = os.path.join(SRC, f"{modname}.py")
            with open(src_path, "r", encoding="utf-8") as fh:
                tree = ast.parse(fh.read(), filename=src_path)
            for node in ast.walk(tree):
                if (
                    (isinstance(node, ast.Name) and node.id == "__annotations__")
                    or (isinstance(node, ast.Attribute) and node.attr == "__annotations__")
                    or (isinstance(node, ast.Constant) and node.value == "__annotations__")
                ):
                    annotations_refs.append(f"{modname}.py:{getattr(node, 'lineno', 0)}: __annotations__")
            for stmt in _iter_module_level_stmts(tree.body):
                val = None
                names = []
                if isinstance(stmt, ast.Assign):
                    val = stmt.value
                    for tgt in stmt.targets:
                        names.extend(_iter_target_names(tgt))
                elif isinstance(stmt, ast.AnnAssign) and stmt.value is not None:
                    val = stmt.value
                    names.extend(_iter_target_names(stmt.target))
                if val is None or not names:
                    continue
                if any(nm != "__all__" for nm in names) and _expr_is_bare_mutable_container(val):
                    ast_bare_violations.append(
                        f"{modname}.py:{stmt.lineno}: bare mutable container global {names}"
                    )
                if isinstance(val, ast.Call):
                    fn = val.func
                    fname = fn.id if isinstance(fn, ast.Name) else (fn.attr if isinstance(fn, ast.Attribute) else None)
                    if fname == "state_var":
                        if modname != "fo4_state":
                            factory_owner_violations.append(
                                f"{modname}.py:{stmt.lineno}: state_var used outside fo4_state"
                            )
                        else:
                            ast_factory_fo4.update(names)
                    elif fname == "external_state_var":
                        if modname == "fo4_state":
                            factory_owner_violations.append(
                                f"{modname}.py:{stmt.lineno}: external_state_var used inside fo4_state"
                            )
                        else:
                            for nm in names:
                                ast_factory_ext.add((modname, nm))

        imported_mods = {modname: importlib.import_module(modname) for modname in all_mods}

        self.assertEqual(
            annotations_refs,
            [],
            "Direct code references to __annotations__ are forbidden:\n"
            + "\n".join(annotations_refs),
        )
        self.assertEqual(
            ast_bare_violations,
            [],
            "Bare mutable container globals found via AST:\n" + "\n".join(ast_bare_violations),
        )
        self.assertEqual(
            factory_owner_violations,
            [],
            "Factory ownership violations:\n" + "\n".join(factory_owner_violations),
        )
        self.assertEqual(
            ast_factory_fo4,
            set(fo4_state.STATE_REGISTRY.keys()),
            f"fo4_state AST factory vs STATE_REGISTRY mismatch: diff={ast_factory_fo4 ^ set(fo4_state.STATE_REGISTRY.keys())}",
        )
        self.assertEqual(
            ast_factory_ext,
            set(fo4_state.EXTERNAL_STATE_REGISTRY.keys()),
            f"external AST factory vs EXTERNAL_STATE_REGISTRY mismatch: diff={ast_factory_ext ^ set(fo4_state.EXTERNAL_STATE_REGISTRY.keys())}",
        )

        mut_rt_types = (dict, list, set, deque, bytearray, UserDict, UserList)
        factory_id_owners = {}
        all_registered_ids = set()
        for nm in ast_factory_fo4:
            reg_obj = fo4_state._REGISTRY.get_object(nm)
            all_registered_ids.add(id(reg_obj))
            if isinstance(reg_obj, mut_rt_types):
                factory_id_owners.setdefault(id(reg_obj), set()).add("fo4_state")
        for mn, nm in ast_factory_ext:
            reg_obj = fo4_state._REGISTRY.get_external_object(mn, nm)
            all_registered_ids.add(id(reg_obj))
            if isinstance(reg_obj, mut_rt_types):
                factory_id_owners.setdefault(id(reg_obj), set()).add(mn)

        rt_violations = []
        rt_instance_violations = []
        for modname in all_mods:
            mod_obj = imported_mods[modname]
            for name in dir(mod_obj):
                if name in ("__builtins__", "__all__", "__annotations__"):
                    continue
                val = getattr(mod_obj, name)
                if isinstance(val, mut_rt_types):
                    if modname == "fo4_state":
                        if name not in ast_factory_fo4:
                            rt_violations.append(f"fo4_state.{name} ({type(val).__name__})")
                        else:
                            reg_obj = fo4_state._REGISTRY.get_object(name)
                            if isinstance(reg_obj, mut_rt_types) and val is not reg_obj:
                                rt_violations.append(
                                    f"fo4_state.{name} rebound away from registry object"
                                )
                    elif (modname, name) in ast_factory_ext:
                        reg_obj = fo4_state._REGISTRY.get_external_object(modname, name)
                        if isinstance(reg_obj, mut_rt_types) and val is not reg_obj:
                            rt_violations.append(
                                f"{modname}.{name} rebound away from registry object"
                            )
                    else:
                        owners = factory_id_owners.get(id(val), set())
                        if not (owners and any(owner != modname for owner in owners)):
                            rt_violations.append(f"{modname}.{name} ({type(val).__name__})")
                elif (
                    name not in ("__loader__", "__spec__")
                    and id(val) not in all_registered_ids
                    and (modname, name) not in _ALLOWED_RUNTIME_SINGLETONS
                    and not _is_allowed_runtime_immutable(val)
                ):
                    rt_instance_violations.append(f"{modname}.{name} ({type(val).__module__}.{type(val).__name__})")
        self.assertEqual(
            rt_violations,
            [],
            "Runtime mutable container globals not created via registry factory:\n"
            + "\n".join(rt_violations),
        )
        self.assertEqual(
            rt_instance_violations,
            [],
            "Non-frozen mutable module-level class instances outside registry:\n"
            + "\n".join(rt_instance_violations),
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
