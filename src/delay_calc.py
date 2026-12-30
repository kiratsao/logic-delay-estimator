import re
import ast as _pyast
import time
import logging
import hashlib
from collections import deque
from types import MappingProxyType
import fo4_state
from bool_opt import (
    find_absorbed_indices,
    flatten_gf2_xor,
    flatten_gf2_xor_terms,
    huffman_xor_tree_delay,
    qm_sop_delay,
    simplify_const_eq_disjunction,
)
from comb_models import (
    _eval_safe_const_int,
    analyze_onehot_decode_or_bit,
    analyze_root_self_hold,
    barrel_shift_delay,
    dadda_csa_cpa_delay,
    match_factored_add_mux,
    match_unsigned_abs_diff,
    naf_nonzero_count,
    priority_mux_envelope,
    prove_mutually_exclusive_predicates,
    simplify_masked_eq,
)
from const_eval import (_eval_const_int, _extract_invocation_args,
                        _extract_sys_name, _r3_eval, _r3_expr_text,
                        _unwrap_prop_seq_expr, _W31_CEVAL_BIN,
                        _W31_CEVAL_TOK, _w31_ceval,
                        contains_unsized_fill_one,
                        eval_safe_unsigned_leaf_int,
                        is_safe_zero_leaf)
from type_algebra import (
    Signedness,
    can_simplify_unsigned_div_mod,
    eval_interval,
    fold_unsigned_add_cmp,
    infer_signedness,
    is_high_slice_provably_zero,
)
from knobs import (env_flag01 as _env_flag01, env_int_cap as _env_int_cap,
                   W31_A_ON as _W31_A_ON, W31_ANY as _W31_ANY,
                   W31_B_ON as _W31_B_ON, W31_C_ON as _W31_C_ON,
                   W31_D_ON as _W31_D_ON, W31_DM_ON as _W31_DM_ON,
                   W31_E_ON as _W31_E_ON, W31_OFF as _W31_OFF,
                   W31_PS_ON as _W31_PS_ON, W31_UNCAP_MAX as _W31_UNCAP_MAX)

_BRACKET_RE = re.compile(r'\[[^\[\]]*\]')
from utils import (_canonical_ast, _log2_ceil, _make_stage, _materialize_stages,
                   _normalize_brackets, _syntax_text, mux_trace_idents,
                   extract_signals, extract_single_name, get_node_name,
                   get_text_safe, strip_top_level_brackets, LazySignal)

# Elab services, injected once per run by cli via set_elab_services(). This
# replaces the old per-call `import hierarchy` shims: it removes the hot-path
# module lookup AND the delay_calc<->hierarchy circular import (delay_calc no
# longer imports hierarchy anywhere; cli, which already imports both, does the
# wiring). cli binds these AFTER any hotspot patch, so the hotspot-wrapped
# versions are captured and the [HOTSPOT] labels still fire. They live at module
# scope (not only in RunCtx) because _node_width and _node_is_const_subtree call
# them from outside the RunCtx path.
_is_parameter_name = None
get_bit_width_from_elaborator = None
_lazy_splice_for = None
# W23-C (ledger 45.0 part C): hierarchy._inst_params, injected the same way
# as the three services above -- gives the R3 layer's pure, ctx-less
# functions (_r3_sel_width, _part_select_width) a way to look up an
# instance's ELABORATED parameters without a delay_calc<->hierarchy import
# cycle. Optional (default None): a caller on the old 3-arg signature (or
# a unit test that never wires it) simply gets no overlay -- every plug
# point checks for None before using it.
_inst_params_svc = None
_inst_all_params_svc = None


def set_elab_services(is_parameter_name, get_bit_width, lazy_splice_for, inst_params=None, inst_all_params=None):
    """Inject the hierarchy-owned elab services once per run (from cli)."""
    global _is_parameter_name, get_bit_width_from_elaborator, _lazy_splice_for, _inst_params_svc, _inst_all_params_svc
    _is_parameter_name = is_parameter_name
    get_bit_width_from_elaborator = get_bit_width
    _lazy_splice_for = lazy_splice_for
    _inst_params_svc = inst_params
    _inst_all_params_svc = inst_all_params


class RunCtx:
    """Bundles the invariant delay-phase state so calculate_tree_delay and
    _aggregate_elem_max take (node, ctx, _depth) instead of a 7-positional
    signature. signal_map / memo / rhs_deps / inst_map are shared across roots;
    current_path is set per root before each top-level call (mutated in place
    during recursion). wmemo (W24-B, ledger 46.1b) is the WALKED-KEY memo --
    see _w4_walk_signal -- shared across roots exactly like `memo`."""
    __slots__ = (
        "signal_map", "memo", "current_path", "rhs_deps", "inst_map", "wmemo",
        "in_icg_en", "dag_memo", "canon_memo", "const_int_memo", "signed_memo",
        "signed_gen", "gf2_skip_ids", "ssa_bind_memo", "ssa_frame_ids", "ssa_frame_seq",
        "sg_target_memo", "ast_has_sg_memo", "gf2_flatten_memo", "dag_memo_ctx",
        "signed_path_memo", "ssa_env_ids", "signed_ssa_memo",
        "opt_sib_memo", "opt_bucket_memo", "opt_scc_map",
        "opt_deeper_memo", "opt_scc_vals", "scc_step", "mux_nosel_memo",
        "agg_self_vals", "agg_self_seq", "agg_self_state_tok",
        "seq_self_active", "seq_self_ref_memo", "bool_opt_memo", "w4_lhs_tok",
    )

    def __init__(self, signal_map, memo, current_path, rhs_deps, inst_map, wmemo=None, in_icg_en=False):
        self.signal_map = signal_map
        self.memo = memo
        self.current_path = current_path
        self.rhs_deps = rhs_deps
        self.inst_map = inst_map
        self.wmemo = wmemo if wmemo is not None else {}
        self.in_icg_en = bool(in_icg_en)
        self.dag_memo = {}
        self.canon_memo = {}
        self.const_int_memo = {}
        self.signed_memo = {}
        self.signed_gen = -1
        self.gf2_skip_ids = set()
        self.ssa_bind_memo = {}
        self.ssa_frame_ids = []
        self.ssa_frame_seq = 0
        self.sg_target_memo = {}
        self.ast_has_sg_memo = {}
        self.gf2_flatten_memo = {}
        self.dag_memo_ctx = None
        self.signed_path_memo = {}
        self.ssa_env_ids = {}
        self.signed_ssa_memo = {}
        self.opt_sib_memo = {}
        self.opt_bucket_memo = {}
        self.opt_scc_map = None
        self.opt_deeper_memo = {}
        self.opt_scc_vals = {}
        self.scc_step = None
        self.mux_nosel_memo = {}
        self.agg_self_vals = {}
        self.agg_self_seq = 0
        self.agg_self_state_tok = None
        self.seq_self_active = None
        self.seq_self_ref_memo = {}
        self.bool_opt_memo = {}
        self.w4_lhs_tok = None


class DepSet(set):
    """W24-B (ledger 46.1b): ctx.current_path is an instance of this class
    instead of a plain set. Every `x in current_path` / `x not in
    current_path` test anywhere in the walk -- the 14-ish DFS-stack
    membership tests enumerated by the B1 audit (identifier-revisit, array-
    base revisit, prefix/enum/struct-member sibling-blocking, the
    nameform/symbolic loop cuts, the M1 en-pin test, the aggregate walk --
    delay_calc.py and nowhere else, per the audit's grep) -- records the
    tested name into the CURRENT _TAINT_STACK frame's slot 1 (TESTED) with
    zero per-site bookkeeping, by overriding just this one dunder. `.add` /
    `.discard` (stack push/pop) are UNCHANGED (inherited from set) -- only
    membership TESTS are dependency-relevant; a push/pop is not itself a
    test of anything. _memo_lookup / _memo_store use plain set algebra
    (`<=`, `.isdisjoint`) on the stored frozensets, which CPython resolves
    via the C-level set-vs-set fast path (bypasses this override) -- so
    computing E/N from an already-recorded TESTED set never inflates it
    further; only the ORIGINAL application-level tests do."""
    __slots__ = ()

    def __contains__(self, item):
        _stack = fo4_state._TAINT_STACK
        if _stack:
            _stack[-1][1].add(item)
        return set.__contains__(self, item)


# W24-B (ledger 46.1b): per-entry and per-key bounds for the dependency
# memo (ctx.memo / ctx.wmemo). The prototype measured |TESTED| unbounded
# (max 1,047 on spr_decode_huge) -- an oversized entry is DROPPED (never
# stored, counted in fo4_state._W22["o1_oversize_drops"]) rather than kept:
# a dropped entry only costs a re-walk on a future read, never a wrong
# number. _O1_MEMO_CAP bounds the per-key entry LIST (multiple valid
# entries -- different (E, N) contexts -- can coexist for one name); a
# list at the cap evicts its OLDEST entry (FIFO, counted in
# fo4_state._W22["o1_key_evictions"]) to make room, per the B1 audit's
# "short per-name entry list (cap 8, FIFO)" recommendation.
#
# W25 (ledger 47.2, section A -- pre-registered, MEASURED not guessed): the
# W24-A field run showed a depth-~210 reconvergent cone whose |TESTED| runs
# an order of magnitude past 512 (spr_decode_huge's fixture, the one the
# 512/8 defaults were calibrated on, is depth 13 and never gets there),
# turning the "dropped entry costs a re-walk" design note into a
# self-sustaining drop-causes-rewalk loop (a 90s TIMEOUT -> 0.98s on the
# depth-214/|TESTED|=913 scratch fixture at cap 512 -> 1024; 2048 and
# unbounded measured IDENTICAL to 1024 -- a step function at the cone's
# own |TESTED|, not a gradient). The per-key axis separately saturates at
# 64 on a loop-cut fixture (63 true (E,N) variants at one key). BOTH caps
# stay FINITE -- unbounded is measurably unsafe: on long-cycle configs the
# per-key list grows to 5,348-6,800 entries and the linear scan in
# _memo_lookup becomes the bottleneck. Raised 512 -> 4096 and 8 -> 64;
# FIFO eviction policy kept (LRU measured real but dominated by capacity:
# 11.9% at cap 8, 0% at cap >= 32). Both remain env-overridable, read once
# at import, so a field run can sweep either cap without a rebuild --
# diagnostic knobs only, not part of the documented CLI surface:
#   LDE_O1_TESTED_CAP  overrides _O1_TESTED_CAP (default 4096)
#   LDE_O1_MEMO_CAP    overrides _O1_MEMO_CAP   (default 64)
# W25 fresh-context verification round, item 9 (V1 minor, hygiene): a
# bad value (e.g. "abc") used to raise an unhandled ValueError AT IMPORT
# -- before any run, any logger, anything -- and 0/negative parsed fine
# but then behaved as an effective cap of 1 (len(...) > 0 is true for
# any non-empty TESTED set / per-key list, so every entry looked
# oversized and was dropped). Same validated-fallback idiom as item 1
# (LDE_PARAM_CENSUS_TOP's shape, cli.py ~3290): a bad or out-of-range
# value falls back to the documented default with ONE loud WARNING
# naming the bad value, never a crash.
_O1_TESTED_CAP = _env_int_cap("LDE_O1_TESTED_CAP", 4096)
_O1_MEMO_CAP = _env_int_cap("LDE_O1_MEMO_CAP", 64)

# W27 (ledger 48.1, the pre-registered resolving measurement) -- OFF by
# default, diagnostic only, never on a shipping path. The feasibility study
# hinges on one question the counters as they stand CANNOT answer: the field
# reports ~900K o1_invalid_hits per terminal, i.e. the same memo key is
# re-entered with a stack state that no stored (E, N) entry satisfies about a
# million times. Two readings, with opposite architectural consequences:
#   (a) the delay at that key genuinely DIFFERS by arrival path -- the (E, N)
#       test is telling the truth, the cone is pervasively path-dependent, and
#       no memo scheme (and no single global propagation) can serve it; or
#   (b) the (E, N) test is CONSERVATIVE -- it rejects an entry whose value the
#       re-walk then recomputes IDENTICALLY, so the path-dependence is an
#       artefact of the dependency bookkeeping, not of the delay model.
# LDE_W27_AGREE=1 decides it by measurement instead of by argument: every
# invalid hit parks the delays it just rejected under that key, and the next
# _memo_store for the SAME key compares the freshly recomputed delay against
# them. Agreement means the rejection was conservative (reading b); a
# different number means the value really is path-dependent (reading a).
# Rejections whose re-walk never reaches a store (the store can still be
# refused by depth_trunc or the TESTED cap) are counted UNRESOLVED rather
# than silently assumed either way. Counters land in fo4_state._W27 and are
# printed on the same per-terminal line as the W22 counters. (That is the
# scheme as first built; the W28-M1 note below supersedes its pairing, its
# verdicts and its counters.)
#
# W26 fresh-context verifier round, THREE FIXES to this instrument (all
# found by measurement, none by reading):
#  V1 -- PARK OVERWRITE WAS SILENT AND BIASED. A second invalid hit on a
#    key overwrites the first key's park, and the first rejection then
#    reached no bucket AND no counter. MEASURED on the depth-34 proxy:
#    1,393 of 4,403 rejections (31.6%) vanished that way, and they were
#    NOT a random sample -- overwritten parks run 27% AGREE against 71%
#    for kept ones, so the loss biased the headline AGREE rate UP. (Net
#    effect once counted: 69.85% unbiased vs 69.23% shipped, so the
#    headline survives, but an uncounted 31.6% is exactly the silent-drop
#    class this project keeps ruling against.) Now counted in
#    w27_park_overwritten, and the accounting closes:
#    agree + differ + park_overwritten + unresolved_rejections ==
#    o1_invalid_hits.
#  V2 -- THE KEY WAS AMBIGUOUS ACROSS TWO MEMO DICTS. There are two
#    (ctx.memo and ctx.wmemo); parking under the bare key let a rejection
#    in one be "resolved" by a store in the other. Measured cross-dict
#    collisions were ZERO on every fixture, i.e. latent not live, but the
#    park key now carries the dict identity so it cannot happen at all.
#  V3 -- THE DIFF SAMPLE CAP SILENTLY BOUNDED THE FIELD TIE-BREAKER. The
#    [W27-DIFF] sample list stops at 20 per terminal, and 48.1's 50-95%
#    tie-breaker ("what fraction of REPORTED-path stages sit at a
#    DIFFERING key") is read off those lines -- so on the field's ~900K
#    rejections it would have been computed from 20 keys and would have
#    undercounted TOWARDS GO. w27_differ_keys now counts DISTINCT
#    differing keys independently of the sample cap, and the cap is
#    env-tunable (LDE_W27_DIFF_SAMPLES).
#
# W28-M1 (ledger 50.0, the measurement that decides A1''), FIVE MORE:
#  P1 -- PAIRING BY EVALUATION (pairing token "eval_frame"). A rejection is
#    judged against the RESULT OF THE EVALUATION THAT MADE IT, whatever exit
#    path that evaluation takes. Round 1 paired a park with a later STORE at
#    the same (dict, key, depth), and a fresh-context verifier measured what
#    that cannot see: an evaluation that rejects and then returns WITHOUT
#    storing. The array-base-revisit LoopBreak below was all 294 unresolved
#    rejections on deep reconvergent stress benchmarks;
#    the other two were a name AND norm_name double rejection where only
#    `name` is stored, and a DynSel rejection whose full name is a map key
#    and falls through to the identifier branch's own lookup of that key.
#    Mechanism: the two functions whose lookup HIT is returned as the call's
#    own result -- calculate_tree_delay (its _impl returns the DynSel and
#    identifier hits as is; the norm_name hit only re-tags the last stage's
#    signal, which moves neither the delay nor the stage count) and
#    _w4_walk_signal (its wmemo hit) -- run their body inside an EVALUATION
#    FRAME (_w27_eval_frame, armed only): an empty park list pushed on
#    _W27_EVAL. _memo_lookup appends each rejection to the TOP list, which
#    is the innermost open evaluation, i.e. the one that made the lookup
#    (all four lookup sites sit directly in those two bodies, and every
#    nested evaluation opens its own frame first). At a normal return the
#    frame pops its list and resolves every park against the returned
#    (delay, len(stages)): "a rejected entry equals the call's result" is
#    then exactly "serving it would have produced this call's result". On
#    an exception exit (budget abort, AstDepthError, KeyboardInterrupt) the
#    frame pops and its parks are counted still_parked -- never dropped,
#    never judged against a value nobody computed. Stores resolve nothing.
#    stale_unpaired and park_overwritten are therefore 0 by construction:
#    the first counts a rejection made with NO open frame (a lookup site
#    outside both framed bodies -- none exists), the second has no
#    mechanism left at all (nothing is keyed, so nothing can be displaced).
#    Both stay on the line, and cli.py logs a LOUD PAIRING DEFECT if either
#    is ever nonzero.
#  P2 -- THREE-WAY VERDICT on (delay, stage count) pairs, never on stage
#    contents (a stage list may hold C1a LazySignal renderers; len() is the
#    only safe read): conservative / partial / necessary, plus delay_only.
#  P3 -- REROUTE BIT: fo4_state._W27_REROUTE is read when a frame opens; a
#    move by the time it closes means one of the four reroute sites
#    (S1/S6/S11/S15, marked below) fired somewhere inside that evaluation.
#  P4 -- the counters are defined, and the identity they satisfy is stated,
#    at fo4_state._W27; cli.py prints and checks it for every terminal.
#  P5 -- COST ([W27-COST] line, fo4_state._w27_cost_line): wall ns spent in
#    the rejecting scans and in every _memo_store, with the sizes that
#    drive them. Sizes are len() only -- a membership test on current_path
#    would go through DepSet.__contains__ and record into TESTED.
#    PERF-2a (ledger 50.13) appends the re-walk remainder: the frame-pop
#    and memo-hit TESTED unions, timed (see _W27_COST, _w27_merge).
# Knob OFF all of this costs one module-global boolean test per
# calculate_tree_delay, _w4_walk_signal and _memo_store call, one per
# _memo_lookup call that finds entries under its key, and one per frame-pop
# merge and per memo hit.
_W27_AGREE_ON = fo4_state._W27_AGREE_ON
# P1 state, armed only, reset per terminal by cli.py. _W27_EVAL holds one
# park list per open evaluation frame (innermost last); a park is
# (key, [(round(delay, 6), len(stages)) of every entry its lookup
# rejected]). _W27_LIVE counts the parks held in open frames and is what
# _W27_PENDING_CAP bounds (a study knob, so a hard ceiling stops a
# pathological run from growing it without bound); _W27_UNWOUND counts the
# parks whose frame exited by exception. still_parked = both. Kept HERE and
# not in fo4_state so the shard capture, which walks fo4_state's containers
# by name, is byte-identical with the knob off.
_W27_EVAL = []
_W27_LIVE = fo4_state._W27_LIVE
_W27_UNWOUND = fo4_state._W27_UNWOUND
_W27_PENDING_CAP = _env_int_cap("LDE_W27_PENDING_CAP", 200000)
_W27_DIFF_SAMPLE_CAP = _env_int_cap("LDE_W27_DIFF_SAMPLES", 20)
# Distinct keys with a non-conservative verdict. Separate from the sample
# list on purpose (V3): the sample list is for reading, this is for counting.
_W27_DIFF_KEYS = set()
# P5, armed only, reset per terminal by cli.py: rejects / reject_scan_ns /
# entries_scanned / sum_entry_n (sum |N|) / sum_path_at_reject (sum
# |current_path|) over the _memo_lookup calls that ended in a rejection;
# stores / store_ns / sum_tested_at_store (sum |TESTED|) over _memo_store.
# PERF-2a (ledger 50.13), the re-walk remainder, appended: merges /
# merge_ns / sum_merged (sum |TESTED| of the popped frame) over the two
# frame-pop TESTED unions (_w4_walk_signal and the calculate_tree_delay
# wrapper; a pop with no caller frame merges nothing and is not counted),
# and hit_merges / hit_merge_ns over the E/N unions into the frame at a
# memo HIT (_memo_lookup and _memo_lookup_armed). Each window brackets the
# union statement(s) only, so it also holds one perf_counter_ns call.
# PERF-2b (ledger 50.24, design alpha), appended: alias_merges counts the
# wrapper pops whose EMPTY parent TESTED took the child's set object instead
# of a copy; merges / merge_ns / sum_merged still count every pop, aliased
# or not, so merge_ns per merge and ns per name stay comparable with the
# PERF-2a lines.
_W27_COST = fo4_state._W27_COST


# ---------------------------------------------------------------------------
# W28-M2 -- THE A2 REGION (ledger 50.5; LDE_M2_REGION=1). Count-only: the
# engine never reads anything in this section. QUESTION: what fraction of
# identifier-branch walk entries occur where none of the eight non-loop-cut,
# value-relevant current_path sites is even TESTED anywhere in the entry's
# subtree (A2 -- a plain memo without (E, N) -- is exact only there)? The
# sites were relocated in HEAD from the 49.1 table at 8979260 by exact line
# content: the ledger's "seven" plus S2, which the code shows is value-
# relevant (a sibling on the stack drops out of the DynSel fallback's
# worst-of):
#   S1  DynSel base on the stack           S2  DynSel fallback sibling filter
#   S6  Bug-3b enum sibling filter         S11 M4-P1b struct-member skip
#   S12 nameform rescue (loop-cut-shaped: on the stack -> LoopBreak)
#   S13 symbolic-index rescue (loop-cut-shaped)
#   S14 C1 en-pin (a ternary node, root-local)
#   S15 _aggregate_elem_max deeper filter
# Not hooked: the loop cuts S3/S5 and the five value-irrelevant sites
# S4/S7/S8/S9/S10. Each hook sits immediately before its test, behind a
# guard that mirrors the test's short-circuit, so it fires iff at least one
# DepSet test at that line runs (one event per visit, not per iteration).
#
# FRAMES (_M2_STACK, frame = [first_all, first_noalias, route]): one per
# identifier-kind node, opened in the calculate_tree_delay wrapper and
# closed there on every exit; route is 0 until the DynSel branch (2) or the
# identifier branch (1) starts, and only route 1/2 frames are counted. One
# more per _w4_walk_signal walk (route 0, never counted) so a wmemo entry
# records only what ITS walk tested. A site marks every frame on the stack
# whose slot is still 0 -- unset frames always form a top suffix, so the
# marking stops at the first set one (amortised O(1)) -- and each frame
# ends up holding the FIRST site tested in its subtree. first_noalias skips
# S12/S13, so an entry whose only sites were those two is still
# loop_cut_only_noalias.
#
# MEMO CARRY: a memo hit replays no site, so the spec's entry/exit snapshot
# misclassifies an entry whose subtree was served from the memo (measured
# on the prototype: 388 of 622 site-tested entries). A memo entry stored by
# a marked evaluation records its (first_all, first_noalias) in
# _M2_ENTRY_SITE, keyed by id() of the entry tuple -- the memo is run-wide
# and the FIFO eviction in _memo_store is the only removal, which drops the
# record, so no id is reused while its entry is live -- and a real HIT on it
# re-marks the stack with the negated site (= reached via the memo).
#
# Kept here and not in fo4_state (only the booleans live there) so the
# shard capture, which walks fo4_state's containers by name, is byte-
# identical with the knob off. Knob off: one module-global boolean test per
# hooked site (the sites M2 shares with M3 test _M23_ON once).
_M2_ON = fo4_state._M2_ON
_M2_SITES = (1, 2, 6, 11, 12, 13, 14, 15)
_M2_ALIAS = frozenset((12, 13))
_M2_ID_KINDS = frozenset(("IdentifierName", "IdentifierSelectName",
                          "MemberAccessExpression", "ElementSelectExpression",
                          "ScopedName"))
_M2_STACK = []
_M2_ENTRY_SITE = {}
# Per-terminal, zeroed by cli.py (_m2_reset). first_S<k> counts a site-
# tested entry by the ABSOLUTE value of its first site (direct or via the
# memo), so the first_S<k> sum equals site_tested; site_tested_via_memo is
# the subset whose first site arrived through a memo hit.
_M2_CNT = {}


def _m2_reset():
    del _M2_STACK[:]
    for _k in ("id_entries", "loop_cut_only", "site_tested",
               "site_tested_via_memo", "unclassified_aborted",
               "aborted_site_tested", "loop_cut_only_noalias",
               "dynsel_entries", "stack_defect"):
        _M2_CNT[_k] = 0
    for _k in _M2_SITES:
        _M2_CNT["first_S%d" % _k] = 0


_m2_reset()


def _m2_mark(k, slot):
    st = _M2_STACK
    i = len(st) - 1
    while i >= 0 and st[i][slot] == 0:
        st[i][slot] = k
        i -= 1


def _m2_site(k):
    _m2_mark(k, 0)
    if k not in _M2_ALIAS:
        _m2_mark(k, 1)


def _m2_carry(ent):
    s = _M2_ENTRY_SITE.get(id(ent))
    if s is not None:
        _m2_mark(-abs(s[0]), 0)
        if s[1]:
            _m2_mark(-abs(s[1]), 1)


def _m2_open():
    f = [0, 0, 0]
    _M2_STACK.append(f)
    return f


def _m2_close(f, aborted):
    c = _M2_CNT
    if not _M2_STACK or _M2_STACK.pop() is not f:
        c["stack_defect"] += 1
    r = f[2]
    if r == 2:
        c["dynsel_entries"] += 1
        return
    if r != 1:
        return
    c["id_entries"] += 1
    if aborted:
        c["unclassified_aborted"] += 1
        if f[0]:
            c["aborted_site_tested"] += 1
        return
    if f[0]:
        c["site_tested"] += 1
        if f[0] < 0:
            c["site_tested_via_memo"] += 1
        c["first_S%d" % abs(f[0])] += 1
    else:
        c["loop_cut_only"] += 1
    if not f[1]:
        c["loop_cut_only_noalias"] += 1


def _m2_region_line(signal, status):
    """The per-terminal [M2-REGION] line (armed only; cli.py prints it on
    every exit path of a terminal). Returns (line, failed identities); a
    failed identity prints reconcile=MISMATCH and n/a fractions -- never a
    clean fraction over an accounting that does not close."""
    c = _M2_CNT
    lco, st, ua = c["loop_cut_only"], c["site_tested"], c["unclassified_aborted"]
    na = c["loop_cut_only_noalias"]
    first = [c["first_S%d" % k] for k in _M2_SITES]
    bad = []
    if lco + st + ua != c["id_entries"]:
        bad.append("loop_cut_only+site_tested+unclassified_aborted=%d!=id_entries=%d"
                   % (lco + st + ua, c["id_entries"]))
    if sum(first) != st:
        bad.append("sum(first_S*)=%d!=site_tested=%d" % (sum(first), st))
    if c["site_tested_via_memo"] > st:
        bad.append("site_tested_via_memo>site_tested")
    if c["aborted_site_tested"] > ua:
        bad.append("aborted_site_tested>unclassified_aborted")
    if not lco <= na <= lco + st:
        bad.append("loop_cut_only_noalias=%d outside [%d,%d]" % (na, lco, lco + st))
    if c["stack_defect"] or _M2_STACK:
        bad.append("frame stack defect=%d left_open=%d"
                   % (c["stack_defect"], len(_M2_STACK)))
    den = lco + st
    if den and not bad and fo4_state._O1_MEMO_ON[0]:
        fr = "%.4f" % (lco / den)
        fr_na = "%.4f" % (na / den)
    else:
        fr = fr_na = "n/a"
    line = ("[M2-REGION] %s: status=%s id_entries=%d loop_cut_only=%d "
            "site_tested=%d site_tested_via_memo=%d unclassified_aborted=%d "
            "aborted_site_tested=%d %s loop_cut_only_noalias=%d "
            "dynsel_entries=%d w22_walk_entries=%d reconcile=%s "
            "a2_region_frac=%s a2_region_frac_noalias=%s"
            % (signal, status, c["id_entries"], lco, st,
               c["site_tested_via_memo"], ua, c["aborted_site_tested"],
               " ".join("first_S%d=%d" % (k, n) for k, n in zip(_M2_SITES, first)),
               na, c["dynsel_entries"], fo4_state._W22["walk_entries"],
               "MISMATCH" if bad else "OK", fr, fr_na))
    return line, bad


# ---------------------------------------------------------------------------
# W28-M3 -- THE (E, N) SHADOW WITH THE A1'' DROP SIMULATED (ledger 50.5;
# LDE_M3_SHADOW=1, which requires LDE_W27_AGREE=1: the soundness leg IS the
# W27 evaluation-frame pairing, and cli.py refuses M3 alone with exit 5).
# Count-only: the real TESTED, E, N, lookups, stores and values are
# untouched, and nothing in this section is ever consulted by the engine.
#
# SHADOW FRAMES (_M3_STACK, lockstep with fo4_state._TAINT_STACK, which
# stays 4 slots -- _memo_store unpacks it as a strict 4-tuple):
#   frame = [SH, KIDS, FIRE0, KEEP, RRT0, SHB, KEEPB]
# SH / SHB are the shadow TESTED sets of columns A/AE and of column B:
# M3DepSet (the current_path class cli.py picks only when armed) records
# every membership test into both, next to the real TESTED. KIDS holds one
# record per child evaluation in call order, (partsA, partsB, delay,
# const_only) -- a popped frame, or a memo hit's own shadow signature.
# FIRE0 / RRT0 are _M3_FIRE / _M3_RRT at the push. KEEP / KEEPB are the
# winner marks set at every max-aggregation site (None = no mark = the
# union of every kid). _m3_final combines the kids once, at the node's
# first store or at its pop:
#   A / AE: only KEEP's kids, unless _M3_FIRE moved inside the node (ledger
#           49.44 as written: winner-only where no reroute fired);
#   B:      KEEPB = the winner + every kid tied with it + every const-only
#           kid (union at the merge-rule muxes, whose rule reads every
#           branch), unless _M3_RRT moved (a reroute site was TESTED).
# THREE COLUMNS, one frame design: A = the literal 49.44 rule (E' and N'
# both from SH); AE = E' is the REAL E, N' from SH; B = the real E, N' from
# SHB.
#
# MEMO-TRANSITIVE FENCE: a memo hit replays no reroute, so a counter
# snapshot fence leaks through every subtree served from the memo. Each
# lockstep entry records whether _M3_FIRE / _M3_RRT moved between its
# storing frame's push and the store (carried moves included), and a real
# HIT on it bumps the counter again, so every enclosing frame sees the
# move. _M3_FIRE is bumped at the four W27 reroute fire sites, beside the
# unchanged _W27_REROUTE bump; _W27_REROUTE itself is never replayed, so
# the W27 lines are the same armed or not.
#
# TWO SHADOW LISTS per column, keyed (id(memo dict), key) and never reset
# per terminal (the memo is run-wide):
#   L (_M3_L, lockstep): one shadow signature per REAL entry, index-aligned
#     with the real per-key list -- appended and evicted exactly where the
#     real list is (a length mismatch is counted `desync` and the line
#     reconciles MISMATCH). At every real lookup the column's first L-valid
#     entry (the order _memo_lookup scans) and every L-valid entry are
#     judged against the real outcome: at a hit at once (against the served
#     value), at a rejection through the W27 evaluation frame that made it
#     (the result it RETURNS). The every-valid-entry counts (L_*_anyvalid_
#     differ) are the order-independent soundness test: the counterfactual
#     list need not keep the real list's order.
#   C (_M3_CL, counterfactual): the list A1'' would have built. It is
#     looked up at every real lookup. A real rejection C can serve is
#     C_rej_serve (judged at the evaluation frame, like W27) and SUSPENDS
#     that column until the frame closes -- counterfactually the re-walk
#     never happens, so its lookups (C_susp) and stores are not simulated.
#     A real hit C cannot serve backfills C with the served entry's own
#     shadow signature (the counterfactual engine re-walked and stored it).
# Kept here and not in fo4_state, for the shard capture (see M2 above).
_M3_ON = fo4_state._M3_ON
_M23_ON = _M2_ON or _M3_ON
_M3_COLS = ("A", "AE", "B")
_M3_STACK = []
_M3_FIRE = [0]    # reroute FIRES at the four W27 sites + memo replays
_M3_RRT = [0]     # reroute-site TESTS evaluated + memo replays
_M3_L = {}
_M3_CL = {_c: {} for _c in _M3_COLS}
_M3_SUSP = {_c: 0 for _c in _M3_COLS}
_M3_EVAL = []     # one set per open W27 evaluation frame: the served columns
# [M3-DIFF] samples, per terminal per column: the first _M3_DIFF_SAMPLE_CAP
# soundness violation EVENTS, one sample each under its most specific kind
# (rej_first_differ / rej_other_differ, hit_div / hit_other_differ,
# rej_unresolved_differ, c_served_differ, c_hit_div), printed with the
# per-terminal lines.
# Samples only -- they never enter an identity; the [M3-SHADOW] counts stay
# authoritative.
_M3_DIFF_SAMPLE_CAP = _env_int_cap("LDE_M3_DIFF_SAMPLES", 20)
_M3_DIFF = {_c: [] for _c in _M3_COLS}
# Run-cumulative: per (id(memo dict), key), the distinct signature hashes
# of the real (E, N) and of each column's (E', N') -- hashes, not sets, to
# bound memory. Cumulative because the memo is run-wide: a key's variant
# count is a property of the run so far, not of the terminal printing it.
_M3_KEYSIG = {}
_M3_HIST_COLS = ("real", "A", "AE", "B")
_M3_COL_KEYS = ("L_hit_same", "L_hit_div", "L_hit_anyvalid_differ",
                "L_rej_none", "L_rej_first_equal",
                "L_rej_first_differ", "L_rej_anyvalid_differ", "L_unresolved",
                "L_unresolved_certain_differ",
                "C_hit_same", "C_hit_div", "C_hit_none", "C_rej_serve",
                "C_rej_none", "C_susp", "served_equal", "served_differ",
                "C_unresolved", "C_stores", "C_evictions")
# Per-terminal, zeroed by cli.py (_m3_reset): shared counters, one counter
# dict per column, and per-column store statistics [sum |E'|, sum |N'|,
# {|N'|: stores}] (the histogram makes the p50/p90/max exact).
_M3C = {}
_M3_COL = {_c: {} for _c in _M3_COLS}
_M3_STORE = {_c: [0, 0, {}] for _c in _M3_HIST_COLS}


def _m3_reset():
    del _M3_STACK[:]
    del _M3_EVAL[:]
    _M3_FIRE[0] = 0
    _M3_RRT[0] = 0
    for _c in _M3_COLS:
        _M3_SUSP[_c] = 0
        del _M3_DIFF[_c][:]
        _d = _M3_COL[_c]
        for _k in _M3_COL_KEYS:
            _d[_k] = 0
    for _k in ("lookups", "hits", "rejects", "real_stores", "real_evictions",
               "desync", "fires_real", "fires_carried", "resolved",
               "any_equal", "any_equal_eligible_carried", "rerouted_carried"):
        _M3C[_k] = 0
    for _c in _M3_HIST_COLS:
        _s = _M3_STORE[_c]
        _s[0] = 0
        _s[1] = 0
        _s[2].clear()


_m3_reset()


def _m23_memo_reset():
    """A new run-wide memo (cli.py, once per _main_impl, armed only): every
    table keyed by id() of a memo dict or entry lives exactly as long as
    that memo, so a second run in one interpreter can never read a record
    whose id a freed object reused -- M2's entry sites, M3's L and C lists
    and its signature hashes."""
    _M2_ENTRY_SITE.clear()
    _M3_L.clear()
    for _d in _M3_CL.values():
        _d.clear()
    _M3_KEYSIG.clear()


class M3DepSet(DepSet):
    """W28-M3 (armed only): cli.py builds current_path from this class only
    when LDE_M3_SHADOW=1, so DepSet.__contains__ -- the hottest test of the
    walk -- carries no knob test. Every membership test is recorded into
    the real TESTED exactly as DepSet does, and into the top shadow frame's
    SH and SHB."""
    __slots__ = ()

    def __contains__(self, item):
        _stack = fo4_state._TAINT_STACK
        if _stack:
            _stack[-1][1].add(item)
            _f = _M3_STACK[-1]
            _f[0].add(item)
            _f[5].add(item)
        return set.__contains__(self, item)


def _m3_fire():
    """One real fire of a W27 reroute site (called inside its W27 gate)."""
    _M3_FIRE[0] += 1
    _M3C["fires_real"] += 1


def _m3_kid():
    return len(_M3_STACK[-1][1]) - 1


def _m3_keep(idx):
    """Column A/AE winner mark: keep only kid `idx`; None = a non-kid
    default won, keep no kid."""
    _M3_STACK[-1][3] = [] if idx is None else [idx]


def _m3_keepB_from(kid_idxs, win_idx, union=False):
    """Column B mark: the winner + every kid tied with it + every const-only
    kid; `union` = keep every kid (a rule that reads all branches)."""
    if union:
        _M3_STACK[-1][6] = None
        return
    kids = _M3_STACK[-1][1]
    wd = 0.0 if win_idx is None else kids[win_idx][2]
    _M3_STACK[-1][6] = [i for i in kid_idxs if i is not None
                        and (i == win_idx or kids[i][2] == wd or kids[i][3])]


def _m3_first_max_real(kid_idxs, chains):
    """The &&/|| const-drop re-pick: among the kids whose chain is not
    const-only, the first with the strictly largest delay (the `if d >
    worst_d` rule, seeded -1.0); None if there is none."""
    kids = _M3_STACK[-1][1]
    best, win = -1.0, None
    for i, ch in zip(kid_idxs, chains):
        if not _is_const_only(ch[1]) and kids[i][2] > best:
            best, win = kids[i][2], i
    return win


def _m3_mark_ternary(candidates, kid_of, kid_idxs):
    """c ? a : b -- the winner is the FIRST max over (cond, left, right),
    exactly as the site's own max(); kid_of maps those to kid indices.
    A helper, so the site's frame gains no closure cell."""
    w = kid_of[max(range(3), key=lambda i: candidates[i][0])]
    _m3_keep(w)
    _m3_keepB_from(kid_idxs, w)


def _m3_new_kid_union(res):
    """A route that returns one NEW kid's result under a rule that reads
    every branch (the accumulate-tree remodel): keep that kid for A/AE,
    the union for B."""
    _m3_keep(_m3_kid())
    _m3_keepB_from([], None, union=True)
    return res


def _m3_final(fr):
    kids = fr[1]
    if kids:
        sh = fr[0]
        keep = fr[3]
        if keep is None or _M3_FIRE[0] != fr[2]:
            for k in kids:
                sh |= k[0]
        else:
            for i in keep:
                sh |= kids[i][0]
        shb = fr[5]
        keepb = fr[6]
        if keepb is None or _M3_RRT[0] != fr[4]:
            for k in kids:
                shb |= k[1]
        else:
            for i in keepb:
                shb |= kids[i][1]
        fr[1] = []
    return fr


def _m3_push():
    _M3_STACK.append([set(), [], _M3_FIRE[0], None, _M3_RRT[0], set(), None])


def _m3_pop_merge(d_st):
    """Pop the top shadow frame and hand it to the parent as a kid record.
    d_st = the node's (delay, stages), or None on an exception exit (the
    record is then never read: the unwind reaches cli.py)."""
    fr = _m3_final(_M3_STACK.pop())
    if _M3_STACK:
        if d_st is None:
            rec = (fr[0], fr[5], -1.0, False)
        else:
            rec = (fr[0], fr[5], d_st[0], _is_const_only(d_st[1]))
        _M3_STACK[-1][1].append(rec)
    return fr


def _m23_open(node):
    """calculate_tree_delay wrapper entry (armed only): the shadow frame,
    and the M2 frame of an identifier-kind node (returned, else None)."""
    if _M3_ON:
        _m3_push()
    if _M2_ON and isinstance(node, dict) and node.get("kind") in _M2_ID_KINDS:
        return _m2_open()
    return None


def _m23_open_w4():
    """_w4_walk_signal walk entry (armed only): shadow frame + route-0 M2
    frame."""
    if _M3_ON:
        _m3_push()
    return _m2_open() if _M2_ON else None


def _m23_abort(m2f):
    """Exception exit of a framed call (armed only)."""
    if m2f is not None:
        _m2_close(m2f, True)
    if _M3_ON:
        _m3_pop_merge(None)


def _m23_close(m2f, delay, stages):
    """Normal exit of the calculate_tree_delay wrapper (armed only)."""
    if m2f is not None:
        _m2_close(m2f, False)
    if _M3_ON:
        _m3_pop_merge((delay, stages))


def _m23_reroute_test(k):
    """A reroute site shared by M2 and M3 was TESTED (S1/S6/S11/S15; the
    caller's guard mirrors the test's short-circuit)."""
    if _M2_ON:
        _m2_site(k)
    if _M3_ON:
        _M3_RRT[0] += 1


def _m3_dir(e_real, n_real, cur):
    """Which REAL test an entry fails at this lookup: E, N, both, or n/a
    (it passes both -- it was refused by the depth-span check)."""
    e_ok = e_real <= cur
    n_ok = cur.isdisjoint(n_real)
    if not (e_ok or n_ok):
        return "both"
    return "E" if not e_ok else "N" if not n_ok else "n/a"


def _m3_sample(col, kind, key, cor, served, dr):
    """One [M3-DIFF] sample (capped per terminal per column); cor is None
    when no result exists (an unresolved rejection)."""
    lst = _M3_DIFF[col]
    if len(lst) < _M3_DIFF_SAMPLE_CAP:
        lst.append((kind, str(key)[:120], cor, served, dr))


def _m3_simulate(memo_dict, key, entries, cur, depth):
    """The L leg of one real lookup: per column, (first L-valid pair,
    {pair: dir} over every L-valid entry, in list order, the dir being that
    of the first entry with the pair -- so the first pair's dir is the
    first entry's), a pair being (round(delay, 6), stage count). None when
    L is out of step with the real list."""
    L = _M3_L.get((id(memo_dict), key))
    if L is None or len(L) != len(entries):
        _M3C["desync"] += 1
        return None
    maxd = fo4_state._DELAY_MAX_DEPTH
    f_a = f_ae = f_b = None
    v_a, v_ae, v_b = {}, {}, {}
    for ent, sg in zip(entries, L):
        if depth + ent[5] > maxd:
            continue
        pair = dr = None
        if sg[0] <= cur and cur.isdisjoint(sg[1]):
            pair = (round(ent[0], 6), len(ent[1]))
            if pair not in v_a:
                dr = _m3_dir(ent[2], ent[3], cur)
                v_a[pair] = dr
            if f_a is None:
                f_a = pair
        if ent[2] <= cur:
            if cur.isdisjoint(sg[1]):
                if pair is None:
                    pair = (round(ent[0], 6), len(ent[1]))
                if pair not in v_ae:
                    if dr is None:
                        dr = _m3_dir(ent[2], ent[3], cur)
                    v_ae[pair] = dr
                if f_ae is None:
                    f_ae = pair
            if cur.isdisjoint(sg[2]):
                if pair is None:
                    pair = (round(ent[0], 6), len(ent[1]))
                if pair not in v_b:
                    if dr is None:
                        dr = _m3_dir(ent[2], ent[3], cur)
                    v_b[pair] = dr
                if f_b is None:
                    f_b = pair
    return {"A": (f_a, v_a), "AE": (f_ae, v_ae), "B": (f_b, v_b)}


def _m3_c_append(col, lk, pair, sig, span, real):
    """`real` = the originating real entry's (E, N): kept only so a
    violation sample can name the real test the C entry fails."""
    d = _M3_CL[col]
    lst = d.get(lk)
    if lst is None:
        lst = d[lk] = []
    lst.append((pair, sig[0], sig[1], span, real[0], real[1]))
    cc = _M3_COL[col]
    cc["C_stores"] += 1
    if len(lst) > _O1_MEMO_CAP:
        del lst[0]
        cc["C_evictions"] += 1


def _m3_c_lookup(lk, cur, depth, hit_pair, hit_ent, hit_sg):
    """The C leg of one real lookup. At a real hit (hit_pair set) C is
    judged against the served value and backfilled when it cannot serve;
    at a rejection, returns {column: served pair} for the columns that
    WOULD serve it -- (pair, dir), parked for the evaluation frame -- and
    suspends them."""
    served = {}
    maxd = fo4_state._DELAY_MAX_DEPTH
    for col in _M3_COLS:
        cc = _M3_COL[col]
        if _M3_SUSP[col] > 0:
            cc["C_susp"] += 1
            continue
        first = fent = None
        lst = _M3_CL[col].get(lk)
        if lst:
            for fent in lst:
                if fent[1] <= cur and cur.isdisjoint(fent[2]) and depth + fent[3] <= maxd:
                    first = fent[0]
                    break
        if hit_pair is not None:
            if first is None:
                cc["C_hit_none"] += 1
                if hit_sg is not None:
                    if col == "A":
                        sig = (hit_sg[0], hit_sg[1])
                    elif col == "AE":
                        sig = (hit_ent[2], hit_sg[1])
                    else:
                        sig = (hit_ent[2], hit_sg[2])
                    _m3_c_append(col, lk, hit_pair, sig, hit_ent[5],
                                 (hit_ent[2], hit_ent[3]))
            elif first == hit_pair:
                cc["C_hit_same"] += 1
            else:
                cc["C_hit_div"] += 1
                _m3_sample(col, "c_hit_div", lk[1], hit_pair, first,
                           _m3_dir(fent[4], fent[5], cur))
        elif first is None:
            cc["C_rej_none"] += 1
        else:
            cc["C_rej_serve"] += 1
            served[col] = (first, _m3_dir(fent[4], fent[5], cur))
            if _M3_EVAL:
                _M3_EVAL[-1].add(col)
                _M3_SUSP[col] += 1
    return served


def _m3_hit(memo_dict, key, entries, i, res, cur, depth, framed):
    """A real HIT on entries[i]: judge each column's first L-valid entry,
    hand the parent frame the hit's shadow pseudo-kid (lockstep with the
    real TESTED merge), replay its fence bits, and run the C leg."""
    _M3C["hits"] += 1
    ent = entries[i]
    cor = (round(ent[0], 6), len(ent[1]))
    lk = (id(memo_dict), key)
    sg = _M3_L[lk][i] if res is not None else None
    if framed:
        if sg is not None:
            kid = (sg[1] if not sg[0] else sg[0] | sg[1],
                   sg[2] if not ent[2] else ent[2] | sg[2],
                   ent[0], _is_const_only(ent[1]))
        else:
            kid = (ent[2] | ent[3], ent[2] | ent[3], ent[0],
                   _is_const_only(ent[1]))
        _M3_STACK[-1][1].append(kid)
    if sg is not None:
        if sg[3]:
            _M3_FIRE[0] += 1
            _M3C["fires_carried"] += 1
        if sg[4]:
            _M3_RRT[0] += 1
        for col in _M3_COLS:
            first, valid = res[col]
            cc = _M3_COL[col]
            if first is not None and first != cor:
                cc["L_hit_div"] += 1
                cc["L_hit_anyvalid_differ"] += 1
                _m3_sample(col, "hit_div", key, cor, first, valid[first])
            else:
                cc["L_hit_same"] += 1
                if len(valid) > 1 or (valid and cor not in valid):
                    cc["L_hit_anyvalid_differ"] += 1
                    p = next(q for q in valid if q != cor)
                    _m3_sample(col, "hit_other_differ", key, cor, p, valid[p])
    _m3_c_lookup(lk, cur, depth, cor, ent, sg)


def _m3_unresolved(m3, key):
    """A rejection that will never be judged (its evaluation unwound, or it
    was not parked). If its L-valid entries already hold two distinct
    (delay, stage count) pairs, at least one differs from whatever the
    result would have been: a certain violation, counted and sampled."""
    res, served = m3
    for col in _M3_COLS:
        cc = _M3_COL[col]
        if res is not None:
            cc["L_unresolved"] += 1
            valid = res[col][1]
            if len(valid) >= 2:
                cc["L_unresolved_certain_differ"] += 1
                p = next(iter(valid))
                _m3_sample(col, "rej_unresolved_differ", key, None, p, valid[p])
        if col in served:
            cc["C_unresolved"] += 1


def _m3_eval_close():
    for _c in _M3_EVAL.pop():
        _M3_SUSP[_c] -= 1


def _m3_eval_unwind(parks):
    _m3_eval_close()
    for _park in parks:
        _m3_unresolved(_park[2], _park[0])


def _m3_resolve(parks, result, carried):
    """The soundness leg: judge every parked rejection of one evaluation
    against the result it returned (the W27 pairing). `carried` = _M3_FIRE
    moved inside the evaluation -- the memo-transitive reroute bit."""
    cor = (round(result[0], 6), len(result[1]))
    c = _M3C
    for _park in parks:
        c["resolved"] += 1
        if carried:
            c["rerouted_carried"] += 1
        if cor in _park[1]:
            c["any_equal"] += 1
            if not carried:
                c["any_equal_eligible_carried"] += 1
        res, served = _park[2]
        for col in _M3_COLS:
            cc = _M3_COL[col]
            if res is not None:
                first, anyv = res[col]
                if first is None:
                    cc["L_rej_none"] += 1
                elif first == cor:
                    cc["L_rej_first_equal"] += 1
                else:
                    cc["L_rej_first_differ"] += 1
                    _m3_sample(col, "rej_first_differ", _park[0], cor, first,
                               anyv[first])
                if len(anyv) > 1 or (anyv and cor not in anyv):
                    cc["L_rej_anyvalid_differ"] += 1
                    if first == cor:
                        p = next(q for q in anyv if q != cor)
                        _m3_sample(col, "rej_other_differ", _park[0], cor, p,
                                   anyv[p])
            if col in served:
                if served[col][0] == cor:
                    cc["served_equal"] += 1
                else:
                    cc["served_differ"] += 1
                    _m3_sample(col, "c_served_differ", _park[0], cor,
                               served[col][0], served[col][1])


def _memo_lookup_armed(memo_dict, key, entries, current_path, _depth):
    """W28-M2/M3 (armed only; _memo_lookup branches here once it has found
    entries, so the knob-off scan is untouched): _memo_lookup's scan,
    verbatim, plus the M2 memo carry on a hit and the M3 simulation of this
    lookup. The W27 scan time excludes the M3 simulation."""
    if _M3_ON:
        _M3C["lookups"] += 1
        _res = _m3_simulate(memo_dict, key, entries, current_path, _depth)
    if _W27_AGREE_ON:
        _t0 = time.perf_counter_ns()
    _stack = fo4_state._TAINT_STACK
    for _i, _ent in enumerate(entries):
        delay, stages, e_set, n_set, taint, span = _ent
        if e_set <= current_path and current_path.isdisjoint(n_set):
            if _depth + span > fo4_state._DELAY_MAX_DEPTH:
                fo4_state._W22["o1_depth_span_rejects"] += 1
                continue
            if taint:
                fo4_state._CAPPED_TAINT |= taint
            if _stack:
                _frame = _stack[-1]
                if taint:
                    _frame[0] |= taint
                if _W27_AGREE_ON:
                    _w27_hit_merge(_frame, e_set, n_set)
                else:
                    _frame[1] |= e_set
                    _frame[1] |= n_set
            if _M2_ON:
                _m2_carry(_ent)
            if _M3_ON:
                _m3_hit(memo_dict, key, entries, _i, _res, current_path,
                        _depth, bool(_stack))
            _dt = fo4_state._DYN_TRACKER[0]
            if _dt is not None:
                _dt.record_memo_hit(memo_dict, key)
            return (delay, stages)
    fo4_state._W22["o1_invalid_hits"] += 1
    if _W27_AGREE_ON:
        _scan_ns = time.perf_counter_ns() - _t0
    _m3 = None
    if _M3_ON:
        _M3C["rejects"] += 1
        _m3 = (_res, _m3_c_lookup((id(memo_dict), key), current_path, _depth,
                                  None, None, None))
    if _W27_AGREE_ON:
        if not _w27_park(key, entries, current_path, _scan_ns, _m3) and _m3:
            _m3_unresolved(_m3, key)
    return None


def _m23_evict(memo_dict, key, old):
    """A real FIFO eviction is about to drop `old` (armed only)."""
    if _M2_ON:
        _M2_ENTRY_SITE.pop(id(old), None)
    if _M3_ON:
        _M3C["real_evictions"] += 1
        L = _M3_L.get((id(memo_dict), key))
        if L:
            del L[0]


def _m23_stored(memo_dict, key, entry, current_path, m3_fr):
    """A REAL store just appended `entry` (armed only; never called for a
    dropped store)."""
    if _M2_ON and _M2_STACK and _M2_STACK[-1][0]:
        _M2_ENTRY_SITE[id(entry)] = (_M2_STACK[-1][0], _M2_STACK[-1][1])
    if _M3_ON:
        _m3_stored(memo_dict, key, entry, current_path, m3_fr)


def _m3_stored(memo_dict, key, entry, current_path, m3_fr):
    fr = m3_fr if m3_fr is not None else _m3_final(_M3_STACK[-1])
    e_r, n_r, span = entry[2], entry[3], entry[5]
    sh = fr[0]
    e_a = frozenset(n for n in sh if set.__contains__(current_path, n))
    n_a = frozenset(n for n in sh if not set.__contains__(current_path, n))
    n_b = frozenset(n for n in fr[5] if not set.__contains__(current_path, n))
    # Memory: share the real (or an already-built) object wherever a shadow
    # set is EQUAL to it (equality is only checked when the lengths match).
    if len(e_a) == len(e_r) and e_a == e_r:
        e_a = e_r
    if len(n_a) == len(n_r) and n_a == n_r:
        n_a = n_r
    if len(n_b) == len(n_a) and n_b == n_a:
        n_b = n_a
    elif len(n_b) == len(n_r) and n_b == n_r:
        n_b = n_r
    lk = (id(memo_dict), key)
    L = _M3_L.get(lk)
    if L is None:
        L = _M3_L[lk] = []
    L.append((e_a, n_a, n_b, _M3_FIRE[0] != fr[2], _M3_RRT[0] != fr[4]))
    _M3C["real_stores"] += 1
    for col, e, n in (("real", e_r, n_r), ("A", e_a, n_a), ("AE", e_r, n_a),
                      ("B", e_r, n_b)):
        s = _M3_STORE[col]
        s[0] += len(e)
        ln = len(n)
        s[1] += ln
        s[2][ln] = s[2].get(ln, 0) + 1
    ks = _M3_KEYSIG.get(lk)
    if ks is None:
        ks = _M3_KEYSIG[lk] = (set(), set(), set(), set())
    ks[0].add(hash((e_r, n_r)))
    ks[1].add(hash((e_a, n_a)))
    ks[2].add(hash((e_r, n_a)))
    ks[3].add(hash((e_r, n_b)))
    pair = (round(entry[0], 6), len(entry[1]))
    for col, sig in (("A", (e_a, n_a)), ("AE", (e_r, n_a)), ("B", (e_r, n_b))):
        if not _M3_SUSP[col]:
            _m3_c_append(col, lk, pair, sig, span, (e_r, n_r))


def _m3_pct(hist, total, p):
    """Nearest-rank percentile of a {value: count} histogram."""
    if not total:
        return 0
    rank = -(-p * total // 100)
    run = 0
    for v in sorted(hist):
        run += hist[v]
        if run >= rank:
            return v
    return 0


def _m3_lines(signal, status):
    """The per-terminal M3 lines (armed only; cli.py prints them on every
    exit path): one [M3-FENCE], one [M3-SHADOW] per column, one [M3-HIST]
    per column, and each column's [M3-DIFF] samples after its [M3-SHADOW]
    line. Returns [(logging level, text)]. sound is four-valued: NO on any
    violation; else yes only when nothing is unresolved; else unjudged; n/a
    when reconcile fails or the memo is off. A [M3-SHADOW] line reconciles
    only if its own identities hold, W27 parked every rejection of the
    terminal (pending_overflow == 0) and [M3-FENCE] reconciled; a failure
    prints reconcile=MISMATCH with sound=n/a and n/a fractions plus a LOUD
    line naming it."""
    import resource
    import sys as _sys
    c = _M3C
    out = []
    memo_on = fo4_state._O1_MEMO_ON[0]
    w = fo4_state._W27
    w27_res = w["conservative"] + w["partial"] + w["necessary"]
    bad = []
    if not c["any_equal_eligible_carried"] <= c["any_equal"] <= c["resolved"]:
        bad.append("any_equal_eligible_carried<=any_equal<=resolved")
    if c["rerouted_carried"] > c["resolved"]:
        bad.append("rerouted_carried>resolved")
    if c["resolved"] != w27_res:
        bad.append("resolved=%d!=w27 conservative+partial+necessary=%d"
                   % (c["resolved"], w27_res))
    if c["fires_real"] != fo4_state._W27_REROUTE[0]:
        bad.append("fires_real=%d!=w27_reroute_fires=%d"
                   % (c["fires_real"], fo4_state._W27_REROUTE[0]))
    if _M3_FIRE[0] != c["fires_real"] + c["fires_carried"]:
        bad.append("fire counter!=fires_real+fires_carried")
    fence_bad = bad
    frac = ("%.4f" % (c["any_equal_eligible_carried"] / c["resolved"])
            if c["resolved"] and memo_on and not bad else "n/a")
    out.append((logging.INFO,
                "[M3-FENCE] %s: status=%s resolved=%d any_equal=%d "
                "any_equal_eligible_carried=%d rerouted_carried=%d "
                "fires_real=%d fires_carried=%d reconcile=%s "
                "any_eligible_frac_carried=%s"
                % (signal, status, c["resolved"], c["any_equal"],
                   c["any_equal_eligible_carried"], c["rerouted_carried"],
                   c["fires_real"], c["fires_carried"],
                   "MISMATCH" if bad else "OK", frac)))
    if bad:
        out.append((logging.ERROR, "[M3-FENCE] RECONCILE MISMATCH at %s: %s"
                    % (signal, "; ".join(bad))))
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if _sys.platform == "darwin":
        rss //= 1024
    inv = fo4_state._W22["o1_invalid_hits"]
    lookups, hits, rejects = c["lookups"], c["hits"], c["rejects"]
    for col in _M3_COLS:
        d = _M3_COL[col]
        wr = d["C_rej_none"] + d["C_hit_none"]
        bad = []
        if hits + rejects != lookups:
            bad.append("hits+rejects!=lookups")
        if d["L_hit_same"] + d["L_hit_div"] != hits:
            bad.append("L_hit_same+L_hit_div!=hits")
        if not d["L_hit_div"] <= d["L_hit_anyvalid_differ"] <= hits:
            bad.append("L_hit_anyvalid_differ out of range")
        if (d["L_rej_none"] + d["L_rej_first_equal"] + d["L_rej_first_differ"]
                + d["L_unresolved"]) != rejects:
            bad.append("L_rej_*+L_unresolved!=rejects")
        if not (d["L_rej_first_differ"] <= d["L_rej_anyvalid_differ"]
                <= d["L_rej_first_equal"] + d["L_rej_first_differ"]):
            bad.append("L_rej_anyvalid_differ out of range")
        if (d["C_hit_same"] + d["C_hit_div"] + d["C_hit_none"]
                + d["C_rej_serve"] + d["C_rej_none"] + d["C_susp"]) != lookups:
            bad.append("C_*!=lookups")
        if d["served_equal"] + d["served_differ"] + d["C_unresolved"] != d["C_rej_serve"]:
            bad.append("served_*+C_unresolved!=C_rej_serve")
        if rejects != inv:
            bad.append("rejects=%d!=o1_invalid_hits=%d" % (rejects, inv))
        if c["real_evictions"] != fo4_state._W22["o1_key_evictions"]:
            bad.append("real_evictions=%d!=o1_key_evictions=%d"
                       % (c["real_evictions"], fo4_state._W22["o1_key_evictions"]))
        if not d["L_unresolved_certain_differ"] <= d["L_unresolved"]:
            bad.append("L_unresolved_certain_differ>L_unresolved")
        if c["desync"]:
            bad.append("L desync=%d" % c["desync"])
        if w["pending_overflow"]:
            bad.append("w27 pending_overflow=%d (M3 needs every rejection "
                       "parked)" % w["pending_overflow"])
        if fence_bad:
            bad.append("[M3-FENCE] reconcile failed")
        ok = memo_on and not bad
        if not ok:
            sound = "n/a"
        elif (d["L_hit_div"] or d["L_hit_anyvalid_differ"]
              or d["L_rej_anyvalid_differ"] or d["L_unresolved_certain_differ"]
              or d["C_hit_div"] or d["served_differ"]):
            sound = "NO"
        elif d["L_unresolved"] or d["C_unresolved"]:
            sound = "unjudged"
        else:
            sound = "yes"
        wfrac = "%.4f" % (wr / rejects) if ok and rejects else "n/a"
        lwfrac = "%.4f" % (d["L_rej_none"] / rejects) if ok and rejects else "n/a"
        efrac = ("%.4f" % (d["C_evictions"] / c["real_evictions"])
                 if ok and c["real_evictions"] else "n/a")
        out.append((logging.INFO,
                    "[M3-SHADOW] %s: col=%s status=%s lookups=%d hits=%d "
                    "rejects=%d %s real_stores=%d real_evictions=%d "
                    "would_reject_C=%d reconcile=%s sound=%s "
                    "would_reject_frac=%s L_would_reject_frac=%s evict_frac=%s "
                    "maxrss_kb=%d"
                    % (signal, col, status, lookups, hits, rejects,
                       " ".join("%s=%d" % (k, d[k]) for k in _M3_COL_KEYS),
                       c["real_stores"], c["real_evictions"], wr,
                       "MISMATCH" if bad else "OK", sound,
                       wfrac, lwfrac, efrac, rss)))
        if bad:
            out.append((logging.ERROR, "[M3-SHADOW] RECONCILE MISMATCH at %s col=%s: %s"
                        % (signal, col, "; ".join(bad))))
        for kind, key, cor, served, dr in _M3_DIFF[col]:
            out.append((logging.WARNING,
                        "[M3-DIFF] %s: col=%s kind=%s key=%s correct=%s "
                        "served=%s/%d dir=%s" % (signal, col, kind, key,
                                                 "%s/%d" % cor if cor else "n/a",
                                                 served[0], served[1], dr)))
    stores = c["real_stores"]
    for ix, col in enumerate(_M3_HIST_COLS):
        bins = [0, 0, 0, 0, 0]
        for ks in _M3_KEYSIG.values():
            n = len(ks[ix])
            bins[0 if n <= 1 else 1 if n <= 4 else 2 if n <= 16
                 else 3 if n <= 64 else 4] += 1
        s = _M3_STORE[col]
        out.append((logging.INFO,
                    "[M3-HIST] %s: col=%s keys=%d var_1=%d var_2_4=%d "
                    "var_5_16=%d var_17_64=%d var_gt64=%d n_p50=%d n_p90=%d "
                    "n_max=%d e_mean=%.1f n_mean=%.1f"
                    % (signal, col, len(_M3_KEYSIG), bins[0], bins[1],
                       bins[2], bins[3], bins[4],
                       _m3_pct(s[2], stores, 50), _m3_pct(s[2], stores, 90),
                       max(s[2]) if s[2] else 0,
                       s[0] / stores if stores else 0.0,
                       s[1] / stores if stores else 0.0)))
    return out


def _w27_eval_frame(fn, *args):
    """P1 (armed only): run `fn(*args)` -- one evaluation -- inside its own
    park list, and judge every rejection it made against what it returns.
    An exception exit counts the parks still_parked and re-raises.
    W28-M3 (armed only): the frame also holds the set of M3 columns whose
    counterfactual list served one of its rejections (suspended until it
    closes) and a _M3_FIRE snapshot (the memo-transitive reroute bit of
    [M3-FENCE]); its parks carry the M3 simulation and are judged against
    the same result."""
    _parks = []
    _W27_EVAL.append(_parks)
    if _M3_ON:
        _M3_EVAL.append(set())
        _f0 = _M3_FIRE[0]
    _rr0 = fo4_state._W27_REROUTE[0]
    try:
        result = fn(*args)
    except BaseException:
        _W27_EVAL.pop()
        if _M3_ON:
            _m3_eval_unwind(_parks)
        if _parks:
            _W27_LIVE[0] -= len(_parks)
            _W27_UNWOUND[0] += len(_parks)
        raise
    _W27_EVAL.pop()
    if _M3_ON:
        _m3_eval_close()
    if _parks:
        _W27_LIVE[0] -= len(_parks)
        _rerouted = fo4_state._W27_REROUTE[0] > _rr0
        for _park in _parks:
            _w27_resolve(_park[0], result, _park[1], _rerouted)
        if _M3_ON:
            _m3_resolve(_parks, result, _M3_FIRE[0] != _f0)
    return result


def _w27_park(key, entries, current_path, scan_ns, m3=None):
    """P1/P5 (armed only; called by _memo_lookup on a rejection): bill the
    rejecting scan and park the rejected (delay, stage count) pairs in the
    innermost open evaluation frame. W28-M3: `m3` (the lookup's shadow
    simulation) rides on the park; returns whether it was parked (an
    unparked rejection is never judged, so M3 counts it unresolved)."""
    _c = _W27_COST
    _c["rejects"] += 1
    _c["reject_scan_ns"] += scan_ns
    _c["entries_scanned"] += len(entries)
    _c["sum_entry_n"] += sum(len(_e[3]) for _e in entries)
    _c["sum_path_at_reject"] += len(current_path)
    if not _W27_EVAL:
        fo4_state._W27["stale_unpaired"] += 1
    elif _W27_LIVE[0] >= _W27_PENDING_CAP:
        fo4_state._W27["pending_overflow"] += 1
    else:
        _pairs = [(round(_e[0], 6), len(_e[1])) for _e in entries]
        _W27_EVAL[-1].append((key, _pairs) if m3 is None
                             else (key, _pairs, m3))
        _W27_LIVE[0] += 1
        return True
    return False


def _w27_merge(parent, tested, alias=False):
    """P5 re-walk remainder (armed only; the two frame-pop sites call this
    instead of running `parent[1] |= tested` themselves): the union, timed,
    counted, and its size summed so ns per name is derivable.
    PERF-2b (ledger 50.24, design alpha): `alias` is True only from the
    calculate_tree_delay wrapper's pop, and there an EMPTY parent TESTED
    takes the child's set object instead of a copy -- the same decision the
    knob-off wrapper makes inline (see it for the invariant). The aliased
    pop is still timed, counted and sized as a merge, and also counted in
    alias_merges; the _w4_walk_signal pop never passes `alias`."""
    _aliased = alias and not parent[1] and not _PERF2B_OFF
    if _aliased and _PERF2B_CHECK:
        _perf2b_alias_check(tested)
    _t0 = time.perf_counter_ns()
    if _aliased:
        parent[1] = tested
    else:
        parent[1] |= tested
    _dt = time.perf_counter_ns() - _t0
    _c = _W27_COST
    _c["merges"] += 1
    _c["merge_ns"] += _dt
    _c["sum_merged"] += len(tested)
    if _aliased:
        _c["alias_merges"] += 1


def _w27_hit_merge(frame, e_set, n_set):
    """P5 re-walk remainder (armed only; both lookups call this at a HIT
    instead of running the two unions themselves): the hit's E and N
    merged into the frame's TESTED, timed and counted."""
    _t0 = time.perf_counter_ns()
    frame[1] |= e_set
    frame[1] |= n_set
    _dt = time.perf_counter_ns() - _t0
    _c = _W27_COST
    _c["hit_merges"] += 1
    _c["hit_merge_ns"] += _dt


def _w27_resolve(key, result, pairs, rerouted):
    """P2: classify one rejection against the result of the evaluation that
    made it (armed only; called by _w27_eval_frame)."""
    _fd = round(result[0], 6)
    _fn = len(result[1])
    _eq = 0
    _donly = False
    for _d, _n in pairs:
        if _d == _fd:
            if _n == _fn:
                _eq += 1
            else:
                _donly = True
    _w = fo4_state._W27
    if rerouted:
        _w["rerouted"] += 1
    if _donly:
        _w["delay_only"] += 1
    if _eq and not rerouted:
        _w["any_equal_eligible"] += 1
    if _eq == len(pairs):
        _w["conservative"] += 1
        if not rerouted:
            _w["conservative_eligible"] += 1
        return
    _verdict = "partial" if _eq else "necessary"
    _w[_verdict] += 1
    # V3: count DISTINCT non-conservative keys independently of the sample
    # cap. 48.1's field tie-breaker is read off these KEYS, so it must not
    # be bounded by how many samples happen to be printed.
    _W27_DIFF_KEYS.add(key)
    _w["nonconservative_keys"] = len(_W27_DIFF_KEYS)
    _smp = fo4_state._W27_DIFF_SAMPLES
    if len(_smp) < _W27_DIFF_SAMPLE_CAP:
        _smp.append((str(key)[:120], _fd, [_p[0] for _p in pairs[:8]],
                     _verdict, _fn, [_p[1] for _p in pairs[:8]]))


def _memo_lookup(memo_dict, key, current_path, _depth):
    """Return the (delay, stages) of the first entry under `key` whose
    dependency is satisfied by `current_path` (S): E <= S (every name the
    writer needed ON the stack is on it) AND S.isdisjoint(N) (every name
    the writer needed OFF the stack is off it) -- the two together are
    EXACT (B1 design note): (S intersect TESTED) == E. `_depth` is the
    CALLER's current recursion depth (threaded in by every call site, which
    all already have it in scope): an entry that passes the E/N check is
    ADDITIONALLY rejected (W24-fresh-context-V1b, counts
    fo4_state._W22["o1_depth_span_rejects"], tries the next entry for this
    key) when `_depth + entry.span > fo4_state._DELAY_MAX_DEPTH` -- serving
    it here would let this walk skip past a depth its own creation never
    had to survive, escaping a cap a fresh walk at this depth would hit
    (see the _TAINT_STACK slot-3 docstring in fo4_state.py). None on a miss
    (no entries, memo disabled, every entry E/N-rejected, or every
    dependency-valid entry span-rejected -- all of the latter cases count
    fo4_state._W22["o1_invalid_hits"], a stale/inapplicable hit that forces
    a re-walk). A HIT restores the entry's taint into
    fo4_state._CAPPED_TAINT and the current frame's taint slot (round-5
    restore-on-hit, unchanged in spirit), and merges E and N into the
    current frame's TESTED slot so a nested hit's dependency is never lost
    to an enclosing memo write."""
    if not fo4_state._O1_MEMO_ON[0]:
        return None
    entries = memo_dict.get(key)
    if not entries:
        return None
    if _M23_ON:
        return _memo_lookup_armed(memo_dict, key, entries, current_path, _depth)
    if _W27_AGREE_ON:
        _t0 = time.perf_counter_ns()
    _stack = fo4_state._TAINT_STACK
    for delay, stages, e_set, n_set, taint, span in entries:
        if e_set <= current_path and current_path.isdisjoint(n_set):
            if _depth + span > fo4_state._DELAY_MAX_DEPTH:
                fo4_state._W22["o1_depth_span_rejects"] += 1
                continue
            if taint:
                fo4_state._CAPPED_TAINT |= taint
            if _stack:
                _frame = _stack[-1]
                if taint:
                    _frame[0] |= taint
                if _W27_AGREE_ON:
                    _w27_hit_merge(_frame, e_set, n_set)
                else:
                    _frame[1] |= e_set
                    _frame[1] |= n_set
            _dt = fo4_state._DYN_TRACKER[0]
            if _dt is not None:
                _dt.record_memo_hit(memo_dict, key)
            return (delay, stages)
    fo4_state._W22["o1_invalid_hits"] += 1
    if _W27_AGREE_ON:
        # Park what we just refused to serve in the innermost open
        # evaluation frame -- the evaluation that made this lookup -- so it
        # is judged against that evaluation's own result (P1 above).
        _w27_park(key, entries, current_path, time.perf_counter_ns() - _t0)
    return None


# PERF-2a CHECKING MODE (ledger 50.13, neutrality proof item 1) --
# LDE_PERF2A_CHECK=1, diagnostic only, OFF by default, read once at import.
# Every real store ALSO computes E and N the pre-PERF-2a way and raises
# RuntimeError naming the key on any difference (set equality, and both
# sets of type frozenset). _PERF2A_CHECKED = [stores checked, mismatches]:
# the mismatch is counted before the raise, so a caller that swallows the
# exception still cannot hide it from an in-process reader
# (scripts/perf_2a_tests.py). A bad value falls back to off with ONE loud
# WARNING naming it, never a crash (the W25 item-9 idiom of _env_int_cap).
# Knob off: one module-global boolean test per store.
_PERF2A_CHECK = _env_flag01("LDE_PERF2A_CHECK")
_PERF2A_CHECKED = [0, 0]


def _perf2a_check(key, tested, current_path, e_set, n_set):
    """The checking mode's comparison (called only when _PERF2A_CHECK):
    the old E/N split, verbatim, against the new one. The old form reads
    current_path with the base set.__contains__, so the check itself never
    records into TESTED."""
    e_old = frozenset(n for n in tested if set.__contains__(current_path, n))
    n_old = frozenset(tested) - e_old
    _PERF2A_CHECKED[0] += 1
    if (type(e_set) is frozenset and type(n_set) is frozenset
            and e_set == e_old and n_set == n_old):
        return
    _PERF2A_CHECKED[1] += 1
    raise RuntimeError(
        "[PERF2A-CHECK] E/N mismatch at key %r: E %s |%d| vs old |%d| "
        "(equal=%s), N %s |%d| vs old |%d| (equal=%s)"
        % (key, type(e_set).__name__, len(e_set), len(e_old), e_set == e_old,
           type(n_set).__name__, len(n_set), len(n_old), n_set == n_old))


# PERF-2b (ledger 50.24, design alpha) -- two diagnostic knobs, OFF by
# default, read once at import, validated like LDE_PERF2A_CHECK (a bad value
# falls back to 0 with ONE loud WARNING naming it, never a crash):
#   LDE_PERF2B_OFF=1    the calculate_tree_delay wrapper's pop copies into an
#                       empty parent TESTED as it did before PERF-2b -- a
#                       permanent A/B switch, so alias-on and alias-off can
#                       be shown to produce the IDENTICAL store stream in
#                       one build.
#   LDE_PERF2B_CHECK=1  (i) at every aliasing pop, before the assignment: the
#                       child's TESTED is exactly a `set` and no live
#                       _TAINT_STACK frame holds it (an id scan) --
#                       RuntimeError naming the terminal otherwise; (ii) every
#                       PERFORMED store folds (key, sorted E, sorted N, span,
#                       repr(delay), len(stages)) into the terminal's sha256,
#                       printed by cli.py as `[PERF2B-CHECK] <terminal>:
#                       stores=<n> aliases=<n> digest=<hex>` on every exit
#                       path of a terminal (the three [W27-COST] sites).
# _PERF2B_TERM = [stores, aliases, sha256] of the open terminal (reset by
# cli.py at its start); _PERF2B_RUN = [stores, aliases, violations] for the
# process -- a violation is counted before the raise, so a caller that
# swallows the exception still cannot hide it from an in-process reader
# (scripts/perf_2b_tests.py). Kept HERE and not in fo4_state, so the shard
# capture never sees them. Knob off: one module-global boolean test per
# performed store and per aliasing pop.
_PERF2B_OFF = _env_flag01("LDE_PERF2B_OFF", "PERF2B", "aliasing on")
_PERF2B_CHECK = _env_flag01("LDE_PERF2B_CHECK", "PERF2B", "checking off")
_PERF2B_TERM = [0, 0, hashlib.sha256()]
_PERF2B_RUN = [0, 0, 0]


def _perf2b_reset():
    """Open a terminal's check-mode window (cli.py, at its start)."""
    _PERF2B_TERM[:] = [0, 0, hashlib.sha256()]


def _perf2b_line(signal):
    """The per-terminal check-mode line (cli.py, on every exit path)."""
    return ("[PERF2B-CHECK] %s: stores=%d aliases=%d digest=%s"
            % (signal, _PERF2B_TERM[0], _PERF2B_TERM[1],
               _PERF2B_TERM[2].hexdigest()))


def _perf2b_alias_check(tested):
    """Check mode (i), called at an aliasing pop BEFORE the assignment: the
    object about to become the parent's TESTED is a plain set (never a memo
    entry's frozenset, never the DepSet path itself) and no live frame holds
    it -- the popped child frame must have been its only holder."""
    _PERF2B_TERM[1] += 1
    _PERF2B_RUN[1] += 1
    _why = None
    if type(tested) is not set:
        _why = "the child TESTED is a %s, not a set" % type(tested).__name__
    else:
        _id = id(tested)
        for _i, _f in enumerate(fo4_state._TAINT_STACK):
            if id(_f[1]) == _id:
                _why = ("live frame %d of %d already holds the child TESTED"
                        % (_i, len(fo4_state._TAINT_STACK)))
                break
    if _why is None:
        return
    _PERF2B_RUN[2] += 1
    raise RuntimeError("[PERF2B-CHECK] unsafe alias at terminal %s: %s"
                       % (fo4_state._CUR_ROOT[0], _why))


def _perf2b_fold(key, entry):
    """Check mode (ii): one PERFORMED store into the terminal's digest."""
    _PERF2B_TERM[0] += 1
    _PERF2B_RUN[0] += 1
    _PERF2B_TERM[2].update(repr((
        key, sorted(map(repr, entry[2])), sorted(map(repr, entry[3])),
        entry[5], repr(entry[0]), len(entry[1]))).encode())


def _intern_frozenset(fs, _cap=65536):
    """Intern small exact frozensets in fo4_state._FS_INTERN_CACHE."""
    if len(fs) <= 32:
        pool = fo4_state._FS_INTERN_CACHE
        cached = pool.get(fs)
        if cached is not None:
            return cached
        if len(pool) < _cap:
            pool[fs] = fs
    return fs


def _memo_store(memo_dict, key, value, current_path, _depth, frame=None,
                _w27_timed=False, m3_fr=None, dyn_frame=None):
    """Store `value` = (delay, stages) under `key`, tagged with the
    dependency the frame recorded while `value` was computed: E = TESTED
    intersect current_path (C-level frozenset algebra, never through
    DepSet.__contains__ -- PERF-2a below -- so this computation cannot
    inflate TESTED itself),
    N = TESTED - E, taint = the frame's own taint slot, span = the frame's
    max_depth_seen slot MINUS `_depth` (W24-fresh-context-V1b: `_depth` is
    THIS identifier's own recursion depth at the moment of the store,
    threaded in by every call site -- every identifier-branch site already
    has `_depth` in scope; _w4_walk_signal passes the `depth` it was called
    at). `frame` defaults to the CURRENT _TAINT_STACK[-1] (every
    identifier-branch call site: the caller has already discarded every
    push it made, so the top frame is exactly this evaluation's own) --
    _w4_walk_signal's wmemo write passes its OWN isolated frame explicitly,
    since by the time it stores, that frame has already been popped and
    merged into the (now top-of-stack) caller's frame. A no-op when the
    memo is disabled (LDE_O1_MEMO=0), when TESTED exceeds _O1_TESTED_CAP
    (counted, never stored oversized), or when the frame's depth_trunc slot
    is set (W24-fresh-context-V1: this evaluation touched a DEPTH_LIMIT
    truncation somewhere underneath it -- counted in o1_depth_drops, never
    stored truncated; see the _TAINT_STACK slot-2 docstring in
    fo4_state.py for why a value billed 0.0 by the depth cap must never be
    memoized under a name a shallower caller could reach). The depth_trunc
    refusal and the stored span are complementary, not redundant: refusal
    stops a TRUNCATED value from being served anywhere; span stops a
    perfectly VALID, untruncated value from being served somewhere its own
    creation never had to survive (see _memo_lookup).

    W28-M1 P5 (armed only): the whole call is timed for the [W27-COST]
    line -- the same call re-entered with `_w27_timed=True` does the work.
    A store resolves no W27 rejection (P1: rejections are judged against
    their evaluation's result, stored or not).

    W28-M2/M3 (armed only): a real store records the storing evaluation's
    M2 site and M3 shadow signature (`m3_fr` = _w4_walk_signal's popped
    shadow frame, the analogue of `frame`); a FIFO eviction drops both.
    With M3 armed the timed call includes that shadow work."""
    if not fo4_state._O1_MEMO_ON[0]:
        return
    if _W27_AGREE_ON and not _w27_timed:
        _t0 = time.perf_counter_ns()
        _memo_store(memo_dict, key, value, current_path, _depth, frame, True,
                    m3_fr, dyn_frame)
        _dt = time.perf_counter_ns() - _t0
        _c = _W27_COST
        _c["stores"] += 1
        _c["store_ns"] += _dt
        _f = frame
        if _f is None and fo4_state._TAINT_STACK:
            _f = fo4_state._TAINT_STACK[-1]
        if _f is not None:
            _c["sum_tested_at_store"] += len(_f[1])
        return
    if frame is None:
        if not fo4_state._TAINT_STACK:
            return
        frame = fo4_state._TAINT_STACK[-1]
    _taint, _tested, _depth_trunc, _max_depth_seen = frame
    if _depth_trunc:
        fo4_state._W22["o1_depth_drops"] += 1
        return
    if len(_tested) > _O1_TESTED_CAP:
        fo4_state._W22["o1_oversize_drops"] += 1
        return
    # PERF-2a (ledger 50.13, candidate "v3"): E and N by C-level set algebra.
    # The old form -- E = frozenset(n for n in TESTED if set.__contains__(
    # current_path, n)), N = frozenset(TESTED) - E -- spent ~75 % of a store
    # at field size in that Python generator (50.9). Nothing is mutated:
    # _tested and current_path are only read.
    # NO TESTED INFLATION: frozenset.intersection with a set-subclass
    # argument (DepSet / M3DepSet) takes CPython's PyAnySet_Check branch,
    # which probes the hash tables with set_contains_entry in C and never
    # dispatches to the type's __contains__; .difference's argument is E, a
    # frozenset. So this cannot record into TESTED any more than the old
    # base-class set.__contains__ could (pinned by scripts/perf_2a_tests.py
    # (b): a counting DepSet subclass records 0 calls here, 1 on a real
    # `in` test).
    # NEUTRALITY -- E and N are the SAME SETS as before (the checking mode
    # below proves it store by store); only their hash-table layout, i.e.
    # iteration order, may differ. The 50.13 order audit, every consumer of
    # E, N and TESTED (lines at 1519048; the function named is where each
    # lives now), none of which observes iteration order:
    #   L83 add        DepSet.__contains__ / M3DepSet.__contains__ record
    #                  into TESTED -- a set add.
    #   L304/L453 len  _w27_park's sum |N| and the armed store's |TESTED|
    #                  (plus the TESTED-cap test above and the armed pop
    #                  merge's |TESTED|) -- sizes only.
    #   L385           _memo_lookup / _memo_lookup_armed: E <= S and
    #                  S.isdisjoint(N) -- membership only.
    #   L395-396, L1827, L2092  in-place unions into the frame's TESTED: the
    #                  lookup HIT merge (both lookups) and the two frame-pop
    #                  merges (_w4_walk_signal, the calculate_tree_delay
    #                  wrapper) -- the result's CONTENTS are order-free;
    #                  TESTED's own layout may differ, and TESTED reaches
    #                  nothing but len, this split and further unions.
    #   L466           this line: membership, now C-level.
    #   M2/M3 (armed only) read E and N by len, <=, isdisjoint, |, == and
    #                  hash() of a frozenset (order-independent by
    #                  construction); M2 keys by id(entry), unchanged.
    # No consumer iterates E or N to pick a first element, print a member
    # or build an ordered result, and neither reaches any report file.
    _ft = frozenset(_tested)
    _e_set = _intern_frozenset(_ft.intersection(current_path))
    _n_set = _intern_frozenset(_ft.difference(_e_set))
    if _PERF2A_CHECK:
        _perf2a_check(key, _tested, current_path, _e_set, _n_set)
    _span = _max_depth_seen - _depth
    entry = (value[0], value[1], _e_set, _n_set, _intern_frozenset(frozenset(_taint)), _span)
    _lst = memo_dict.get(key)
    if _lst is None:
        memo_dict[key] = [entry]
    else:
        _lst.append(entry)
        if len(_lst) > _O1_MEMO_CAP:
            if _M23_ON:
                _m23_evict(memo_dict, key, _lst[0])
            del _lst[0]
            # W25 (ledger 47.2, section A): this FIFO eviction used to be
            # completely silent -- the per-key axis was unmeasured in the
            # field. Count it so a future run can say whether the per-key
            # cap is also binding, instead of the axis staying invisible.
            fo4_state._W22["o1_key_evictions"] += 1
    _dt = fo4_state._DYN_TRACKER[0]
    if _dt is not None:
        _dt.record_memo_store(memo_dict, key, dyn_frame)
    if _PERF2B_CHECK:
        _perf2b_fold(key, entry)
    if _M23_ON:
        _m23_stored(memo_dict, key, entry, current_path, m3_fr)


# W30 guard bookkeeping (ledger 50.36 condition 1; fo4_state._W30_HW /
# _W30_XSPAN_CACHE / _W30_GUARD). _memo_lookup / _memo_store stay verbatim
# (scripts/perf_3_tests.py (g) pins their text); every call site stores
# through _memo_store_x and calls _w30x_hit after a hit. Nothing here
# changes what is stored, served or billed.
_W30_XSPAN = fo4_state._W30_XSPAN_CACHE
_W30_HW = fo4_state._W30_HW


def _w30x_hit(key, _depth):
    """A ctx.memo / wmemo HIT at `_depth`: the deepest point a fresh walk of
    the served value could reach is at most `_depth` + the key's extent
    bound; raise the terminal's high-water mark to it and flag the terminal
    when it crosses the depth guard (a key with no recorded bound counts as
    crossing)."""
    b = _depth + _W30_XSPAN.get(key, fo4_state._DELAY_MAX_DEPTH + 1)
    if b > fo4_state._DELAY_MAX_DEPTH:
        fo4_state._W30_GUARD[0] = True
    if b > _W30_HW[0]:
        _W30_HW[0] = b


def _memo_store_x(memo_dict, key, value, current_path, _depth, frame=None,
                  m3_fr=None, dyn_frame=None):
    """_memo_store, after recording an extent bound for the value under its
    key: the terminal's high-water mark (raised to the storing frame's
    max_depth_seen) minus `_depth` -- everything this evaluation reached,
    directly or through a hit, is at or above the mark. W31 (e): a store
    made while a W30 pass 2 is on the stack marks the storing frame with the
    W30 provenance mark (the entry keeps it, a hit restores it); the bound is
    recorded only while the bookkeeping is armed (_W30_BOOKL)."""
    if _W30_IN[0]:
        _mf = frame
        if _mf is None and fo4_state._TAINT_STACK:
            _mf = fo4_state._TAINT_STACK[-1]
        if _mf is not None:
            _mf[0].add(_W30_MARK)
    if _W30_BOOKL[0] and fo4_state._O1_MEMO_ON[0]:
        f = frame
        if f is None and fo4_state._TAINT_STACK:
            f = fo4_state._TAINT_STACK[-1]
        if f is not None and not f[2]:
            hw = _W30_HW[0]
            if f[3] > hw:
                hw = _W30_HW[0] = f[3]
            if hw - _depth > _W30_XSPAN.get(key, -1):
                _W30_XSPAN[key] = hw - _depth
    _memo_store(memo_dict, key, value, current_path, _depth, frame,
                m3_fr=m3_fr, dyn_frame=dyn_frame)


# ---------------------------------------------------------------------------
# W31-UNDER (ledger docs/WIDTH_PROVENANCE_DIAG.md 50.40 charter, 50.41
# pre-code decisions): remove walk UNDER-counts, so numbers may only RISE.
# LDE_W31_OFF=1 (master) restores the W30 build byte for byte; per item
# LDE_W31_A_OFF / _B_OFF / _C_OFF / _E_OFF=1 (all read once). Attribution:
# an item that raises a value at a site adds a taint tag "<W31-...>" to the
# current frame's slot 0 and to fo4_state._CAPPED_TAINT; the round-5 taint
# machinery carries it through frame pops, memo entries and memo hits, and
# cli.py hands every terminal to _w31_close_terminal BEFORE its per-root
# capped-taint snapshot, which strips the W31 tags -- so they never reach
# [UNROLL-CAP-IN-REPORT] or _RUN_FAILURES (exit codes unchanged) -- and
# names the endpoint in the item's census (fo4_state._DIAG_W31).
# ---------------------------------------------------------------------------
# Every W31 taint tag starts with _W31_TAG; one tag per item (the sites are
# named in the census, the endpoints by the tag), so a frame's taint grows
# by at most three names.
_W31_TAG = "<W31"
# Item (a)'s structural cost guard: an enumerated read whose map holds more
# elements than this (before stack filtering -- a pure function of the
# frozen map, so shard- and memo-safe) keeps today's cap, LOUD through
# [PORT-CAP32]. Diagnostic knob LDE_W31_UNCAP_MAX (default 4096).
# item -> the item changed a walk in this process (the guard rule, below).
_W31_RAN = {"uncap": False, "slice2d": False, "looplp": False,
            "slice1d": False, "portslice": False}
_W31_ITEM_TAGS = (("uncap", "<W31-UNCAP"), ("slice2d", "<W31-SLICE2D"),
                  ("looplp", "<W31-LOOPLP"), ("slice1d", "<W31-SLICE1D"))
# R1 = (i) (ledger 50.43): the FALL tags -- a value W31 billed BELOW today's
# route for that read, by mechanism: P-4 (a false LoopBreak + spurious gate
# over a slice-written vector's merged / whole-bucket driver removed) and
# port-slice (a port slice read billed by the slice's own elements).
_W31_COVER_TAGS = (("cover_p4", "<W31-COVER-P4>"), ("cover_p4c", "<W31-COVER-P4C>"),
                   ("cover_ps", "<W31-COVER-PS>"))
# read name -> the keys of its base provably outside the read's selects.
_W31_OUTSIDE = {}
# Item (b): the map keys a localparam-substituted generate walk wrote (their
# nodes carry `__w31lp`, ast_extract._w31_stamp), and every key of a bucket
# whose base today's walk merged and the (b) walk does not (`__w31um`):
# today a read of it went through that merged driver -- a read of one now
# carries the P-4 fall tag (a superset: the engine cannot evaluate the
# merged driver that no longer exists).
_W31_LP_KEYS = set()
_W31_UM_KEYS = set()
# Item (e), [W30-HEALED] precision (ledger 50.40 (e), 50.41 decision 3).
# PROVENANCE: the slot-0 mark _W30_MARK is added to the current frame and
# the terminal's taint set when W30's pass 2 starts walking and on a W30
# aggregate hit, and to the storing frame of every ctx.memo / wmemo store
# made while a pass 2 is on the stack (_W30_IN = its nesting depth); memo
# entries keep it and hits restore it, so it reaches every value that
# consumed W30's work. cli.py names a terminal only when W30 is active AND
# the mark is in its taint AND it touched the guard (still a superset;
# completeness is empirical -- G5 -- the mark cannot see W30 changing which
# entries EXIST), and discards the mark before the capped-taint snapshot.
# COST, PRE-SCAN ARMED: the guard bookkeeping (_W30_BOOKL: the extent bounds
# _memo_store_x records and _w30x_hit reads) runs only when a structural
# scan of the frozen map finds a W30 chain candidate or a W31 candidate
# (_w31_book_arm); a pass 2 or a W31 change that finds it unarmed arms it
# then and poisons the terminal (_w30_book_late: complete, imprecise,
# counted). With (e) off it is always armed (the W30 build).
_W30_MARK = "<W31-W30PROV>"
_W30_IN = [0]
_W30_BOOKL = [True]
_W31_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_$]*(?:\.[A-Za-z_][A-Za-z0-9_$]*)*")


def _w31_reset(gmap, em=None):
    """cli.py, once per run, before the delay loop (after the map is frozen
    and _ARRAY_BASE_INDEX is built); `em` = the elaborated instance map (the
    R2 census's parameter-evaluated selects, the parked markers'
    declarations)."""
    for _k in _W31_RAN:
        _W31_RAN[_k] = False
    _W31_OUTSIDE.clear()
    _W31_PS_CHAIN.clear()
    _W31_PM.clear()
    _W31_SIG.clear()
    _W31_SEEDIX.clear()
    _W31_R2_WD.clear()
    _W31_DSM_REC.clear()
    _W31_SG_REFS.clear()
    _W31_SG_LEAF.clear()
    _W31_SG_KR.clear()
    _W31_SG_OV.clear()
    _W31_DT.clear()
    _W31_DLEAF.clear()
    _W31_DOUT.clear()
    _W31_DOUT_STAT[:] = [0.0, 0]
    _W31_DK.clear()
    _W31_DREAD.clear()
    for _v in _W31_PARKED.values():
        _v.clear()
    _W31B.clear()
    _W31B_KEYS.clear()
    _W31C_MUTE[0] = 0
    if _W31_C_ON or _W31_D_ON:
        _w31b_build(gmap)
    if not _W31_OFF:
        _prev_em = fo4_state._R3_ELABMAP[0]
        if em is not None:
            fo4_state._R3_ELABMAP[0] = em
        try:
            _t0 = time.time()
            _w31_r2_static(gmap)
            _W31_R2_STAT[:] = [time.time() - _t0, len(_W31_SG_REFS)]
            _w31_parked_scan(gmap, em)
            if _W31_D_ON:
                _w31_dguard_build(gmap)
        finally:
            fo4_state._R3_ELABMAP[0] = _prev_em
    _W31_LP_KEYS.clear()
    _W31_UM_KEYS.clear()
    if _W31_B_ON and fo4_state._DIAG_W31["looplp_sites"]:
        _W31_LP_KEYS.update(k for k, v in gmap.items()
                            if type(v) is dict and v.get("__w31lp"))
        # every key of a bucket (b) un-merged: today read it through the
        # merged base driver
        for k in _W31_LP_KEYS:
            if gmap[k].get("__w31um") and '[' in k:
                _W31_UM_KEYS.update(fo4_state._ARRAY_BASE_INDEX.get(
                    k[:k.find('[') + 1], ()))


def _w31_um_read(name):
    """Item (b): a key of a bucket the (b) walk un-merged is walked -- today
    it was read through the merged base driver (a false LoopBreak + gate):
    the P-4 fall tag, the key a [W31-COVER] site."""
    s = fo4_state._DIAG_W31["cover_sites"]
    if name not in s:
        s[name] = "P-4"
    _w31_tag("<W31-COVER-P4>")


def _w31_lp_read(name):
    """Item (b): a key only a localparam-substituted generate walk wrote is
    being walked -- its readers carry "<W31-LOOPLP>"."""
    _w31_tag("<W31-LOOPLP>")
    _w31_ran("looplp")


def _w31_tag(tag):
    """The value being computed was raised by a W31 change: the tag into the
    current frame's taint slot (memo entries keep it, hits restore it) and
    into the terminal's taint set."""
    fo4_state._CAPPED_TAINT.add(tag)
    if fo4_state._TAINT_STACK:
        fo4_state._TAINT_STACK[-1][0].add(tag)


# [DYNSEL-MEMO] (ledger 50.57), PRE-EXISTING (W30 and earlier; W32): the
# dynamic-select result is memoised under one key per read NAME,
# extract_single_name(node) -- for a runtime index often the base's ('w[?]'
# for a ternary index), so in a multi-root run a runtime-indexed read reuses
# the result a read with a DIFFERENT index stored (tcv y[4] 10.2 multi-root
# vs 13.8 single-root, 50.56 FAIL 2). In every W31 run (as [DEPTHMEMO]) a
# dynamic-select memo HIT whose served entry was not stored by a read of the
# same text (_w31_dsm_text; an entry stored by any other route counts as
# different: a superset) tags "<W31-DYNSEL>" -- the round-5 taint machinery
# carries it through memo entries, hits and frame pops -- and cli.py names
# the terminal (fo4_state._DIAG_DYNSELMEMO) and strips the tag before the
# capped-taint snapshot. The entry is the read NAME's, so the identifier
# route reaches it too (`w[P ? 4 : 5]` with P a parameter is not runtime-
# indexed, yet names 'w[?]' like `w[s ? 2 : 3]`): its two ctx.memo lookups
# tag a hit on an entry the dynamic-select path stored unless a read of the
# same text stored it (_w31_dsm_ident) -- with the dynamic-select lookup,
# every lookup of ctx.memo, the only dict that path stores into.
# Bookkeeping only: nothing stored, served or billed changes.
_W31_DSM_ON = not _W31_OFF
_W31_DSM_TAG = "<W31-DYNSEL>"
# id(a stored dynamic-select stages list) -> (that list, the storing read's
# node); the list is held, so its id cannot be reused while recorded
_W31_DSM_REC = {}


def _w31_dsm_store(node, stages):
    """[DYNSEL-MEMO]: a dynamic-select result `stages` was stored under its
    read's name by the read `node`."""
    _W31_DSM_REC[id(stages)] = (stages, node)


def _w31_dsm_hit(node, stages):
    """[DYNSEL-MEMO]: a dynamic-select memo hit served `stages` to the read
    `node` -- tag the value unless a read of the same text stored it."""
    rec = _W31_DSM_REC.get(id(stages))
    if rec is not None:
        if rec[1] is node:
            return
        t = _w31_dsm_text(rec[1])
        if t is not None and t == _w31_dsm_text(node):
            return
    _w31_tag(_W31_DSM_TAG)


def _w31_dsm_ident(node, stages):
    """[DYNSEL-MEMO]: an identifier-route memo hit served `stages` to the
    read `node` -- tag the value iff the dynamic-select path stored that
    entry from a read of a different text (an entry any other route stored
    is that route's own)."""
    rec = _W31_DSM_REC.get(id(stages))
    if rec is None or rec[1] is node:
        return
    t = _w31_dsm_text(rec[1])
    if t is None or t != _w31_dsm_text(node):
        _w31_tag(_W31_DSM_TAG)


def _w31_dsm_text(node):
    """[DYNSEL-MEMO]: a read node's structure as text -- kind, token text
    and children, keys sorted, trivia skipped (_canonical_ast's content),
    iterative, so a deep index cannot reach the interpreter's recursion
    limit inside a walk; None past 4,096 nodes (unknown: different)."""
    out, todo, n = [], [node], 0
    while todo:
        x = todo.pop()
        if type(x) is str:
            out.append(x)
            continue
        n += 1
        if n > 4096:
            return None
        if isinstance(x, dict):
            out.append("%s{" % x.get("kind", ""))
            t = x.get("text")
            if isinstance(t, str):
                out.append("text:%r," % t)
            todo.append("}")
            for k in sorted((k for k, v in x.items() if k != "trivia"
                             and isinstance(v, (dict, list))), reverse=True):
                todo.append(x[k])
                todo.append("%s:" % k)
        elif isinstance(x, list):
            out.append("[")
            todo.append("]")
            todo.extend(reversed(x))
    return "".join(out)


def _w31_ran(item):
    """Item `item` changed a walk in this process: from here on every
    terminal whose walk touches the depth guard is named by the item's guard
    rule (a memo state the item changed can move it -- D-DEPTHMEMO)."""
    if not _W31_RAN[item]:
        _W31_RAN[item] = True
        if not _W30_BOOKL[0]:
            _w30_book_late()


def _w30_book_late():
    """Item (e): a W30 pass 2 or a W31 change met the guard bookkeeping
    unarmed (the pre-scan found no candidate): arm it from here on and
    poison this terminal (keys stored before have no bound, so every later
    hit on them counts as crossing -- complete, imprecise), counted LOUD in
    fo4_state._DIAG_W31["book_late"]."""
    _W30_BOOKL[0] = True
    _W30_HW[0] = 2 * fo4_state._DELAY_MAX_DEPTH + 2
    fo4_state._W30_GUARD[0] = True
    fo4_state._DIAG_W31["book_late"].add(fo4_state._CUR_ROOT[0])


def _w30_book_prescan(gmap):
    """Item (e): True iff some map key B[k] has an RHS root (parentheses
    off) with an & | ^ operand that is literally B[k-1] -- what every W30
    pass 2 needs (_w30_link_at's link)."""
    for key, node in gmap.items():
        if not isinstance(key, str) or not key.endswith("]"):
            continue
        m = _W30_KEY_RE.match(key)
        if m is None:
            continue
        inner = _w30_unparen(node)
        if _w30_opof(inner) not in _W30_OPS:
            continue
        kp = str(int(m.group(2)) - 1)
        base = m.group(1)
        if (_w30_is_self(inner.get("left"), base, kp)
                or _w30_is_self(inner.get("right"), base, kp)):
            return True
    return False


def _w31_book_arm(gmap):
    """cli.py, once per run after the map is frozen and the W31 indexes are
    built: item (e)'s cost variant arms the guard bookkeeping only for a
    design with a candidate -- a W30 chain, or a structure a W31 item can
    change (an enumeration over more than 32 elements, an eligible 2-D base,
    a key only a W31-unrolled loop produced). Returns the reasons (empty =
    unarmed), or None with (e) off (always armed). [DEPTHMEMO] (ledger 50.45
    R2 (i)) reads the same bookkeeping on EVERY terminal of every W31 run, so
    it arms it unconditionally (reason "depthmemo"): an entry stored before
    a late arming has no extent, and the hidden depth of hits beneath it is
    exactly what the census must see (D-DEPTHMEMO)."""
    if not _W31_E_ON:
        _W30_BOOKL[0] = True
        return None
    why = ["depthmemo"] if _W31_DM_ON else []
    if not _W30_OFF and _w30_book_prescan(gmap):
        why.append("w30-chain")
    if _W31_A_ON and (
            any(len(v) > 32 for v in fo4_state._ARRAY_BASE_INDEX.values())
            or any(len(v) > 32 for v in fo4_state._STRUCT_MEMBER_CHILDREN.values())):
        why.append("w31-uncap")
    if _W31B:
        why.append("w31-slice2d")
    if _W31_LP_KEYS:
        why.append("w31-looplp")
    _W30_BOOKL[0] = bool(why)
    return why


def _w31_close_terminal(signal_name, w30_tr):
    """cli.py, per terminal, right before the capped-taint snapshot: strip the
    W31 tags from fo4_state._CAPPED_TAINT and name the endpoint -- by tag
    (its value carries an item's raise), else by the item's guard rule
    (a DEPTH_LIMIT truncation in this walk, or a guard-crossing memo hit,
    after the item first changed a walk)."""
    ct = fo4_state._CAPPED_TAINT
    tags = [t for t in ct if t.startswith(_W31_TAG)] if ct else ()
    if tags:
        ct.difference_update(tags)
    guard = w30_tr or fo4_state._W30_GUARD[0]
    d = fo4_state._DIAG_W31
    if _W31_LP_KEYS and signal_name in _W31_LP_KEYS:
        d["looplp_eps"].add(signal_name)    # the root's own key
    if _W31_UM_KEYS and signal_name in _W31_UM_KEYS:
        d["cover_p4"].add(signal_name)      # ... a key of an un-merged base
    for item, tag in _W31_COVER_TAGS:
        if tags and tag in tags:
            d[item].add(signal_name)
    for item, pfx in _W31_ITEM_TAGS:
        if tags and any(t.startswith(pfx) for t in tags):
            d[item + "_eps"].add(signal_name)
        elif guard and _W31_RAN[item]:
            d[item + "_guard"].add(signal_name)


def _w31_uncap_walked(kind, base):
    """Item (a): an enumeration walked past the old cap -- counted per site
    (the wide-read cache's evidence: with the memo on, a wide read is walked
    once, not once per reader)."""
    _w31_ran("uncap")
    site = kind + ":" + base
    w = fo4_state._DIAG_W31["uncap_walks"]
    w[site] = w.get(site, 0) + 1


def _w31_uncap_hit(kind, base, n):
    """Item (a): an enumeration walked past the old cap and its worst element
    lies past it -- the site's value rose."""
    site = kind + ":" + base
    s = fo4_state._DIAG_W31["uncap_sites"]
    if site not in s:
        s[site] = n
    _w31_tag("<W31-UNCAP>")


def _w31_still_capped(kind, base, n):
    """Item (a): the read keeps today's cap (the structural guard tripped, or
    the capped elements produced nothing to extend) -- [PORT-CAP32] names
    it, LOUD, exactly as it names every capped read with W31 off."""
    _pc = fo4_state._DIAG_PORTCAP32
    if kind + ":" + base not in _pc:
        _pc[kind + ":" + base] = n


# R2 (ledger 50.43), WITHDRAWN TO W32 (ledger 50.57, ruling (D)): the ROOT
# SIBLING SEED. cli.py starts every root's walk with each key of the root's
# `base[` bucket on the stack, so that `pend_cnt_nx[g_id]` (symbolic) and
# `pend_cnt_nx[0]` (literal) -- two spellings of ONE element -- cannot
# re-enter each other (a duplicate Compound+Mux layer). It also cuts every
# PROVABLY DIFFERENT element: an internal chain-element root (acc[39] =
# acc[38] | x[39]) bills LoopBreak + one gate -- a possible UNDER-count. R2
# seeded only the siblings NOT provably distinct from the root
# (_provably_distinct_elems: both all-literal, a selector pair provably
# disjoint -- the acceptance spec of scripts/invariant_tests.py), under a
# static per-array depth guard whose W is not an upper bound of the walk
# (50.56). Withdrawn: every array keeps the OLD seed in every mode (HEAD's;
# the LDE_W31_R2_OFF=1 path of 50.56), and the arrays R2 would have
# narrowed are named by a LOUD structural census instead ([W31-SEED]
# r2_withdrawn= / [W31-SEED-WD], cli.py) -- W32's field target list.
_W31_SIG = {}            # key -> _literal_elem_sig(key) (per run)
# The seed split per bucket (_w31_seed_split): prefix -> (bucket frozenset,
# keys with no literal signature, {literal signature: keys} when every
# literal key is a point select of one shape -- non-distinct iff equal --,
# else None: the pairwise rule).
_W31_SEEDIX = {}
# THE R2 CENSUS (ledger 50.57), computed by R2's STATIC per-array guard
# (ledger 50.47, ruling (B)), unchanged: for each array bucket B R2 would
# narrow (a root of B whose seed would leave a provably distinct sibling
# off), from the design alone, the sibling-dependency graph -- a link
# B[k] -> B[j] when B[j] is reachable from B[k]'s driver through signals
# that are not elements of B (structural driver walk, every signal's
# references resolved once); L = the longest chain of links, d = the
# largest number of walk levels one link spends beyond the identifier
# route's 2 (the driver expression's nesting along the link as the walk
# counts it: one level per nested expression node, one per parenthesis
# layer, plus the identifier route of every non-B signal the link
# crosses), and (ledger 50.49, ruling (B')) D_out(B) = the deepest walk of
# the cones B's chain elements read OUTSIDE B (levels to the operand's root
# + its D_out depth, _w31_dout; a chain element's own leaf level -- a read
# of a top input / undriven name at e + 1, a constant at its e -- included,
# 50.52 (2)); W = L x (2 + d) + D_out(B) (NOT an upper bound of the walk,
# 50.56: the numbers are W32's, not a decision). Computed once before the
# walk (_w31_reset), deterministic and independent of run composition, memo
# state, root order and sharding. A link's levels saturate at
# _DELAY_MAX_DEPTH + 1, so a d of _DELAY_MAX_DEPTH - 1 is a lower bound.
# _W31_R2_WD: prefix -> (L, d, D_out, W) for EVERY array R2 would narrow
# that has a sibling chain (L >= 1), whatever its W; an array with L = 0 is
# not listed (no element reaches a sibling, so withdrawing R2 changes
# nothing there).
_W31_R2_WD = {}
_W31_R2_STAT = [0.0, 0]  # the static guard's seconds, signals resolved
# D_out (ledger 50.49): the depth of the signal-dependency graph, a bounded
# STRUCTURAL estimate -- memoised per signal, computed once before the walk,
# never a delay walk (_w31_dout) -- over the driver references the static
# guard resolves (_w31_refs: no name extraction of its own); a signal's own
# driver levels count down to its leaves (top inputs, undriven names,
# constants; ledger 50.52 (2)); W is not an upper bound of the walk (50.56).
_W31_DOUT = {}            # signal -> depth, capped at _DELAY_MAX_DEPTH + 1
_W31_DOUT_STAT = [0.0, 0]  # D_out's seconds, signals whose depth was computed
# ITEM (d) PER COVERED READ (ledger 50.49): W = 2 + d_r + D_out(r), d_r the
# levels the covering write's own expression spends beyond the identifier
# route, D_out(r) the deepest cone it reads (an operand's identifier route 2
# + its depth; a leaf of the write's own expression an operand with an
# empty cone), both the max over the read's covering writes; the 1-D
# covering rung applies iff W <= _DELAY_MAX_DEPTH, else the read takes
# today's non-covering route (the P-4 over-count kept), named LOUDLY
# ([W31-COVER-SKIP] d_not_applied=, cli.py; _DIAG_W31["dskip_sites"]).
_W31_DK = {}              # 1-D covering-write key -> (d_k, D_k), before the walk
_W31_DREAD = {}           # read name -> the rung reverted (static, cached)
# LOUD markers for three PRE-EXISTING under-counts the W31 fixtures found,
# PARKED BY NAME (ledger 50.47), each detected structurally where it occurs
# (one scan of every driver before the walk; cli.py prints one ERROR line
# per site + a header flag): kind -> {site: reads}.
#   U1 a parenthesised sibling index (o[(i-1)]): the name form loses the
#      index ('[?]'), so the read never resolves to its element;
#   U2 a per-element child instance in a generate-for: its OUTPUT lands on
#      ONE symbolic key ('o[i]': a PortCrossing from a child signal the
#      child drives, under a genvar index) and the child instance reads an
#      element of that same array (o[i-1]): the read resolves to no key, the
#      sibling chain collapses onto the one symbolic key;
#   U3 a bit read of an unpacked array element (m[59][0]) from outside the
#      array: the read reaches the element only through the whole-bucket
#      enumeration, every sibling blocked, so the element's chain is cut at
#      once (a constant / startpoint / one gate).
_W31_PARKED = {"U1": {}, "U2": {}, "U3": {}}
_W31_IDENT_ONLY = re.compile(r"\[([A-Za-z_][A-Za-z0-9_]*)\]$")


_W31_PARKED_LEAF_KINDS = frozenset((
    "IntegerLiteralExpression", "IdentifierName", "RealLiteralExpression",
    "StringLiteralExpression", "UnbasedUnsizedLiteralExpression",
    "IntegerVectorExpression",
))
_W31_LIT_EXPR_KINDS = frozenset((
    "IntegerLiteralExpression",
    "UnbasedUnsizedLiteralExpression",
    "RealLiteralExpression",
    "StringLiteralExpression",
    "TimeLiteralExpression",
))


def _w31_parked_scan(gmap, em):
    """_W31_PARKED for the frozen map (see the block comment)."""
    unp = {}

    def unpacked(base):
        if base not in unp:
            r = False
            i = base.rfind('.')
            if em and i > 0 and base[:i] in em:
                try:
                    sym = em[base[:i]].find(base[i + 1:])
                    r = bool(getattr(getattr(sym, "type", None),
                                     "isUnpackedArray", False))
                except Exception:
                    r = False
            unp[base] = r
        return unp[base]

    def genvar_index(scope, ident):
        """`ident` is no member of the instance scope `scope`, or a genvar:
        a loop index the per-element instances did not unroll."""
        if not em or scope not in em:
            return False
        try:
            sym = em[scope].find(ident)
        except Exception:
            return False
        return sym is None or "Genvar" in str(getattr(sym, "kind", ""))

    sym2 = {}    # U2 candidates: array base -> (symbolic key, child scope)
    unres = {}   # array base -> the readers of an element resolving to no key
    sorted_keys = sorted(gmap)
    for key in sorted_keys:
        node = gmap[key]
        if not isinstance(node, dict):
            continue
        m = _W31_IDENT_ONLY.search(key)
        src = (extract_single_name(node.get("expr") or {})
               if m and node.get("kind") == "PortCrossing" else None)
        if (src and src in gmap and isinstance(gmap[src], dict)
                and gmap[src].get("kind") != "PortCrossing"
                and key.count('[') == 1 and '.' in key
                and genvar_index(key[:key.find('[')].rsplit('.', 1)[0],
                                 m.group(1))):
            sym2[key[:key.find('[')]] = (key, src.rsplit('.', 1)[0] + '.')
    dead_ids = set()
    for key in sorted_keys:
        node = gmap[key]
        if not isinstance(node, dict):
            continue
        kbase = key.split('[')[0]
        local_hit = {}
        in_progress = set()
        val_stack = []
        cycle_flags = []
        frames = [(0, node)]
        while frames:
            st, n = frames.pop()
            if st == 0:
                nid = id(n)
                if nid in dead_ids:
                    val_stack.append(False)
                    continue
                if nid in local_hit:
                    val_stack.append(local_hit[nid])
                    continue
                if nid in in_progress:
                    val_stack.append(False)
                    if cycle_flags:
                        cycle_flags[-1] = True
                    continue
                self_hit = False
                ch = []
                if isinstance(n, list):
                    for it in n:
                        if isinstance(it, (dict, list)):
                            ch.append(it)
                elif isinstance(n, dict):
                    k = n.get("kind")
                    if not k or k in _W31_PARKED_LEAF_KINDS or "text" in n:
                        ch = []
                    else:
                        if k == "IdentifierSelectName":
                            _raw_sels = n.get("selectors")
                            if (not sym2 and isinstance(_raw_sels, list)
                                    and len(_raw_sels) == 1
                                    and isinstance(_raw_sels[0], dict)
                                    and _raw_sels[0].get("kind") == "ElementSelect"):
                                _es_sel = _raw_sels[0].get("selector")
                                if (isinstance(_es_sel, dict)
                                        and _es_sel.get("kind") == "BitSelect"
                                        and isinstance(_es_sel.get("expr"), dict)
                                        and _es_sel["expr"].get("kind") == "IntegerLiteralExpression"):
                                    local_hit[nid] = False
                                    dead_ids.add(nid)
                                    val_stack.append(False)
                                    continue
                            sels = [x for x in (_raw_sels or ())
                                    if isinstance(x, dict)]
                            nm = extract_single_name(n) or ""
                            if nm and nm not in gmap:
                                base = nm.split('[')[0]
                                unres.setdefault(base, []).append(key)
                                if base in sym2:
                                    self_hit = True
                                for x in sels:
                                    sl = x.get("selector") or {}
                                    if (sl.get("kind") == "BitSelect"
                                            and (sl.get("expr") or {}).get("kind")
                                            == "ParenthesizedExpression" and '?' in nm):
                                        d = _W31_PARKED["U1"]
                                        d[nm] = d.get(nm, 0) + 1
                                        self_hit = True
                                        break
                                if len(sels) == 2:
                                    self_hit = True
                                    sl = sels[0].get("selector") or {}
                                    lit = (sl.get("expr") or {}) if sl.get("kind") == \
                                        "BitSelect" else {}
                                    if (lit.get("kind") == "IntegerLiteralExpression"
                                            and (sels[1].get("selector") or {}).get("kind")
                                            == "BitSelect" and base != kbase
                                            and "%s[%s]" % (base, get_text_safe(
                                                lit.get("literal"))) in gmap
                                            and unpacked(base)):
                                        d = _W31_PARKED["U3"]
                                        d[nm] = d.get(nm, 0) + 1
                        for kk, v in n.items():
                            if kk in _W31_PURE_TOKEN_KEYS:
                                continue
                            if isinstance(v, list):
                                ch.append(v)
                            elif isinstance(v, dict):
                                _vk = v.get("kind")
                                if _vk and _vk not in _W31_PARKED_LEAF_KINDS and "text" not in v:
                                    ch.append(v)
                else:
                    val_stack.append(False)
                    continue
                if not ch:
                    local_hit[nid] = self_hit
                    if not self_hit:
                        dead_ids.add(nid)
                    val_stack.append(self_hit)
                    continue
                in_progress.add(nid)
                cycle_flags.append(False)
                frames.append((1, (nid, len(ch), self_hit)))
                for it in reversed(ch):
                    frames.append((0, it))
            else:
                nid, n_ch, self_hit = n
                in_progress.discard(nid)
                hit_cycle = cycle_flags.pop()
                if hit_cycle and cycle_flags:
                    cycle_flags[-1] = True
                vals = val_stack[len(val_stack) - n_ch:]
                del val_stack[len(val_stack) - n_ch:]
                sub_hit = self_hit or any(vals)
                if not hit_cycle:
                    local_hit[nid] = sub_hit
                    if not sub_hit:
                        dead_ids.add(nid)
                val_stack.append(sub_hit)
    for base, (key, scope) in sym2.items():
        n = sum(1 for r in unres.get(base, ()) if r.startswith(scope))
        if n:
            _W31_PARKED["U2"][key] = n


_W31_SG_REFS = {}        # signal -> its driver's references (see _w31_sg_refs)
_W31_SG_LEAF = {}        # signal -> its driver's own leaf level (_w31_refs)
_W31_SG_KR = {}          # bucket key -> its selects' ranges (_w31_sg_overlap)
_W31_SG_OV = {}          # (bucket, read tail) -> the keys it touches
_W31_DT = {}             # signal -> D_out's edges (_w31_dtargets)
_W31_DLEAF = {}          # signal -> D_out's leaf level (_w31_dtargets)
_W31_SG_EXPR = ("PortCrossing", "ArtificialMux", "InlinedStructReturn", "ArtificialCoverMax",
                 "ArtificialExprSelect", "ArtificialExprMember", "ArtificialDynWriteSel",
                 "ArtificialSeqGraph", "ArtificialSsaSlot")
_W31_SG_NAMES = ("IdentifierName", "IdentifierSelectName",
                 "MemberAccessExpression", "ElementSelectExpression",
                 "ScopedName")


_W31_PURE_TOKEN_KEYS = frozenset((
    "trivia", "operatorToken", "openBrace", "closeBrace",
    "openParen", "closeParen", "openBracket", "closeBracket",
    "comma", "question", "colon", "dot", "member_tag", "slot_tag",
    "semicolon", "equals", "keyword", "ifKeyword", "elseKeyword",
    "begin", "end", "forKeyword", "attributes", "label", "separator",
    "openParenthesis", "closeParenthesis",
))


def _w31_sg_refs(node, _sel_cache=None, _dag_cache=None):
    """The names a driver expression reads, each with the walk levels it
    sits at: (name, e) with e = the number of expression nodes from the
    driver's root (exclusive) to the name node (inclusive) -- iterative
    O(|V|+|E|) bottom-up DAG longest-path DP (cacheable across signals via
    `_dag_cache` when shared DAGs occur). A name node's own index
    expressions sit one level below it (a dynamic select's selector walk).
    Returns (names, deep): deep = the level of the deepest LEAF that is no
    name -- an expression node with no expression or name below it (a
    constant), at its e -- or of a name node with no name (at e + 1, its
    identifier route); -1 when there is none."""
    if not isinstance(node, (dict, list)):
        return [], -1

    sel_cache = _sel_cache if _sel_cache is not None else {}
    dag_cache = _dag_cache if _dag_cache is not None else {}
    sel_active = set()

    def _run_dag(root, in_sel_group=False):
        rid = id(root)
        if in_sel_group:
            cached = sel_cache.get(rid)
            if cached is not None:
                return cached
            if rid in sel_active:
                return False, -1, {}
            sel_active.add(rid)
        dc = dag_cache.get(rid)
        if dc is not None and dc[0] is root:
            res = dc[1]
            if in_sel_group:
                sel_active.discard(rid)
                sel_cache[rid] = (res[0], res[2], res[3])
            return (res[0], res[2], res[3]) if in_sel_group else res

        step_of = {}
        is_name = {}
        local_res = {}
        in_progress = set()
        cycle_flags = []
        frames = [(0, root)]
        while frames:
            st, cur = frames.pop()
            if st == 0:
                cid = id(cur)
                if cid in local_res:
                    continue
                d_ent = dag_cache.get(cid)
                if d_ent is not None and d_ent[0] is cur:
                    local_res[cid] = d_ent[1]
                    is_name[cid] = d_ent[2]
                    step_of[cid] = d_ent[3]
                    continue
                if cid in in_progress:
                    if cycle_flags:
                        cycle_flags[-1] = True
                    continue
                in_progress.add(cid)
                cycle_flags.append(False)
                if isinstance(cur, dict):
                    k = cur.get("kind")
                    if not k or "text" in cur:
                        nm_flag = False
                        s_flag = 0
                        ch = []
                    elif k in _W31_SG_NAMES:
                        is_name[cid] = True
                        step_of[cid] = 0
                        in_progress.discard(cid)
                        cycle_flags.pop()
                        if k == "IdentifierName":
                            _id_d = cur.get("identifier")
                            nm = _id_d.get("text", "") if isinstance(_id_d, dict) else ""
                        else:
                            nm = extract_single_name(cur)
                        if nm:
                            local_nm = {nm: 0}
                            local_deep = -1
                        else:
                            local_nm = {}
                            local_deep = 1
                        for key in ("selectors", "select"):
                            v = cur.get(key)
                            if isinstance(v, (dict, list)):
                                if (isinstance(v, list) and len(v) == 1
                                        and isinstance(v[0], dict)
                                        and v[0].get("kind") == "ElementSelect"):
                                    _es_s = v[0].get("selector")
                                    if (isinstance(_es_s, dict)
                                            and _es_s.get("kind") == "BitSelect"
                                            and isinstance(_es_s.get("expr"), dict)
                                            and _es_s["expr"].get("kind") == "IntegerLiteralExpression"):
                                        if 1 > local_deep:
                                            local_deep = 1
                                        continue
                                sg_has, sg_deep, sg_nm = _run_dag(v, in_sel_group=True)
                                if sg_nm:
                                    if not local_nm:
                                        local_nm = {snm: se + 1 for snm, se in sg_nm.items()}
                                    else:
                                        for snm, se in sg_nm.items():
                                            nse = se + 1
                                            if nse > local_nm.get(snm, -1):
                                                local_nm[snm] = nse
                                if sg_has and sg_deep >= 0 and sg_deep + 1 > local_deep:
                                    local_deep = sg_deep + 1
                        val = (True, True, local_deep, local_nm)
                        local_res[cid] = val
                        if _dag_cache is not None:
                            dag_cache[cid] = (cur, val, True, 0)
                        continue
                    elif k in _W31_LIT_EXPR_KINDS:
                        is_name[cid] = False
                        step_of[cid] = 1
                        in_progress.discard(cid)
                        cycle_flags.pop()
                        val = (False, False, 0, {})
                        local_res[cid] = val
                        dag_cache[cid] = (cur, val, False, 1)
                        continue
                    else:
                        nm_flag = False
                        s_flag = 1 if (
                            isinstance(k, str)
                            and (k.endswith("Expression") or k in _W31_SG_EXPR)
                        ) else 0
                        ch = [
                            v for key, v in cur.items()
                            if key not in _W31_PURE_TOKEN_KEYS
                            and (
                                isinstance(v, list)
                                or (isinstance(v, dict) and v.get("kind") and "text" not in v)
                            )
                        ]
                else:
                    nm_flag = False
                    s_flag = 0
                    ch = [x for x in cur if isinstance(x, (dict, list))]
                is_name[cid] = nm_flag
                step_of[cid] = s_flag
                if not ch:
                    in_progress.discard(cid)
                    cycle_flags.pop()
                    val = (False, False, 0 if s_flag == 1 else -1, {})
                    local_res[cid] = val
                    dag_cache[cid] = (cur, val, False, s_flag)
                    continue
                frames.append((1, (cid, cur, s_flag, [id(x) for x in ch])))
                for x in reversed(ch):
                    frames.append((0, x))
            else:
                cid, cur, s_flag, ch_ids = cur
                in_progress.discard(cid)
                hit_cycle = cycle_flags.pop()
                if hit_cycle and cycle_flags:
                    cycle_flags[-1] = True
                saw_name = False
                has_en = False
                local_deep = -1
                non_empty = []
                for vc in ch_ids:
                    cres = local_res.get(vc)
                    if cres is None:
                        continue
                    c_saw, c_en, c_deep, c_nm = cres
                    if c_saw:
                        saw_name = True
                    if is_name.get(vc) or step_of.get(vc) == 1 or c_en:
                        has_en = True
                    if c_deep >= 0:
                        nd = c_deep + s_flag
                        if nd > local_deep:
                            local_deep = nd
                    if c_nm:
                        non_empty.append(c_nm)
                if s_flag == 1 and not has_en and 0 > local_deep:
                    local_deep = 0
                if not non_empty:
                    local_nm = {}
                elif len(non_empty) == 1 and s_flag == 0:
                    local_nm = non_empty[0]
                else:
                    local_nm = {}
                    for d_nm in non_empty:
                        for snm, se in d_nm.items():
                            nse = se + s_flag
                            if nse > local_nm.get(snm, -1):
                                local_nm[snm] = nse
                val = (saw_name, has_en, local_deep, local_nm)
                local_res[cid] = val
                if not hit_cycle:
                    dag_cache[cid] = (cur, val, False, s_flag)

        res = local_res.get(rid, (False, False, -1, {}))
        if in_sel_group:
            sel_active.discard(rid)
            out3 = (res[0], res[2], res[3])
            sel_cache[rid] = out3
            return out3
        return res

    _, _, deep, best_nm = _run_dag(node, in_sel_group=False)
    return list(best_nm.items()), deep


def _w31_sg_resolve(name, gmap):
    """Where a read of `name` goes, as the walk resolves it: [(key, hops)]
    for map keys (the exact / normalized key; a dotted-prefix field read; a
    stripped array base), or [("[", prefix, tail)] for an enumerated read of
    an array bucket; [] when nothing resolves (a startpoint)."""
    if name in gmap:
        return [(name, 1)]
    nn = _normalize_brackets(name) if '[' in name else name
    if nn in gmap:
        return [(nn, 1)]
    parts = name.split('.')
    for i in range(len(parts) - 1, 0, -1):
        pre = '.'.join(parts[:i])
        if pre in gmap:
            return [(pre, 2)]
    if '[' in name:
        base = name.split('[')[0]
        if base in gmap:
            return [(base, 1)]
        pfx = base + "["
        if pfx in fo4_state._ARRAY_BASE_INDEX:
            return [("[", pfx, name[len(base):])]
    elif (name + "[") in fo4_state._ARRAY_BASE_INDEX:
        return [("[", name + "[", "")]
    return []


def _w31_sg_overlap(pfx, tail, keys):
    """The bucket keys a read `pfx[:-1] + tail` can touch: every key whose
    selects overlap the read's (an unresolved select overlaps everything;
    a whole read touches all). The keys' own ranges are parsed once per
    key per run (_W31_SG_KR)."""
    rg = _w31_groups(tail) if tail else None
    if not rg:
        return list(keys)
    whole = keys is fo4_state._ARRAY_BASE_INDEX.get(pfx)
    if whole:
        hit = _W31_SG_OV.get((pfx, tail))
        if hit is not None:
            return hit
    pm = _w31_pm(pfx[:-1])
    rr = [_w31_range(g, pm) for g in rg]
    kr_of = _W31_SG_KR
    cut = len(pfx) - 1
    out = []
    for k in keys:
        krs = kr_of.get(k)
        if krs is None:
            kg = _w31_groups(k[cut:])
            krs = kr_of[k] = [_w31_range(g, pm) for g in (kg or ())]
        ok = True
        for r, kr in zip(rr, krs):
            if r is None:
                continue
            if kr is not None and (kr[1] < r[0] or kr[0] > r[1]):
                ok = False
                break
        if ok:
            out.append(k)
    if whole:
        _W31_SG_OV[(pfx, tail)] = out
    return out


def _w31_refs(sig, gmap, _sel_cache=None, _dag_cache=None):
    """`sig`'s driver references, resolved as the walk resolves them:
    [(target, e)] with target (key, hops) or ("[", prefix, tail) -- built once
    per signal per run (_W31_SG_REFS), shared by the static R2 guard and
    D_out (ledger 50.49: the third scan adds no name extraction of its own).
    The same pass records the driver's own leaf level for D_out
    (_W31_SG_LEAF): _w31_sg_refs' deep, and a name that resolves to nothing
    (a top input, an undriven name: a startpoint) at e + 1 -- the identifier
    route of a read whose cone is empty."""
    r = _W31_SG_REFS.get(sig)
    if r is None:
        node = gmap.get(sig)
        r = []
        deep = -1
        if isinstance(node, dict):
            names, deep = _w31_sg_refs(node, _sel_cache=_sel_cache, _dag_cache=_dag_cache)
            for nm, e in names:
                res = _w31_sg_resolve(nm, gmap)
                if not res and e + 1 > deep:
                    deep = e + 1
                for t in res:
                    r.append((t, e))
        _W31_SG_REFS[sig] = r
        _W31_SG_LEAF[sig] = deep
    return r


def _w31_dtargets(sig, gmap):
    """D_out's edges out of `sig`: (signal, levels from sig's driver root to
    its root) -- an identifier read e + hops; a read of an array bucket the
    keys its selects can touch (_w31_sg_overlap: an unresolved select
    touches every key, a whole read all of them -- the static guard's rule
    for a bucket's own reads, 50.47), each e + 1. A self-read is the root's
    own LoopBreak (no level). Also records sig's leaf level (_W31_DLEAF,
    ledger 50.49 / 50.52 (2)): its driver's own (_W31_SG_LEAF) and a bucket
    read touching no key (an undriven element: a startpoint) at e + 1."""
    out = _W31_DT.get(sig)
    if out is not None:
        return out
    out = _W31_DT[sig] = []
    refs = _w31_refs(sig, gmap)
    leaf = _W31_SG_LEAF[sig]
    for t, e in refs:
        if t[0] == "[":
            keys = fo4_state._ARRAY_BASE_INDEX.get(t[1], ())
            hit = _w31_sg_overlap(t[1], t[2], keys)
            if not hit and e + 1 > leaf:
                leaf = e + 1
            for k in hit:
                if k != sig:
                    out.append((k, e + 1))
        elif t[0] != sig:
            out.append((t[0], e + t[1]))
    _W31_DLEAF[sig] = leaf
    return out


def _w31_dout(sig, gmap):
    """D_out's depth of `sig` (ledger 50.49): the levels of the deepest walk
    under sig's driver root -- the max of its own leaf level (_W31_DLEAF: a
    leaf driver over top inputs or constants counts its levels, ledger
    50.52 (2)) and, over its edges, levels + depth of the target; 0 with
    neither -- memoised per signal (_W31_DOUT), capped at
    _DELAY_MAX_DEPTH + 1 ('exceeds'); a signal that reaches a cycle of the
    dependency graph is 'exceeds' too. Iterative DFS: on a back edge every
    signal on the stack reaches the cycle. A structural estimate, never a
    delay walk."""
    dep = _W31_DOUT
    v = dep.get(sig)
    if v is not None:
        return v
    cap = fo4_state._DELAY_MAX_DEPTH + 1
    # frame: [signal, its edge iterator, best so far (from its leaf level),
    #         reaches a cycle, the levels of the edge its parent took to it]
    it = iter(_w31_dtargets(sig, gmap))
    stack = [[sig, it, min(max(_W31_DLEAF[sig], 0), cap), False, 0]]
    on = {sig}
    while stack:
        fr = stack[-1]
        pushed = False
        if fr[2] < cap and not fr[3]:
            for t, lv in fr[1]:
                v = dep.get(t)
                if v is not None:
                    if lv + v > fr[2]:
                        fr[2] = min(lv + v, cap)
                        if fr[2] >= cap:
                            break
                elif t in on:
                    for f in stack:
                        f[3] = True
                    break
                elif t in gmap:
                    on.add(t)
                    it = iter(_w31_dtargets(t, gmap))
                    stack.append([t, it, min(max(_W31_DLEAF[t], 0), cap),
                                  False, lv])
                    pushed = True
                    break
        if pushed:
            continue
        stack.pop()
        on.discard(fr[0])
        v = dep[fr[0]] = cap if fr[3] else fr[2]
        _W31_DOUT_STAT[1] += 1
        if stack:
            par = stack[-1]
            par[2] = min(max(par[2], fr[4] + v), cap)
    return dep[sig]


def _w31_r2_static(gmap):
    """_W31_R2_WD for the frozen map (the R2 census, see the block
    comment)."""
    cap = fo4_state._DELAY_MAX_DEPTH + 1
    _r2_sel_cache = {}
    _r2_dag_cache = {}
    _r2_refs_cache = {}

    def refs(sig):
        r = _r2_refs_cache.get(sig)
        if r is None:
            r = _w31_refs(sig, gmap, _sel_cache=_r2_sel_cache, _dag_cache=_r2_dag_cache)
            _r2_refs_cache[sig] = r
        return r

    for pfx in sorted(fo4_state._ARRAY_BASE_INDEX):
        keys = fo4_state._ARRAY_BASE_INDEX[pfx]
        if len(keys) < 2 or not any(_w31_seed_split(pfx, k)[1] for k in keys):
            continue            # R2 would narrow no root of this array
        bset = set(keys)
        reach = {}              # non-B signal -> {B key: levels from its root}
        state = {}              # 1 = on the DFS stack, 2 = done

        def targets(sig):
            """(B key, levels) and (non-B signal, levels to its root) a
            signal's driver reaches in one hop."""
            for t, e in refs(sig):
                if t[0] == "[":
                    hit = (_w31_sg_overlap(t[1], t[2], keys) if t[1] == pfx
                           else fo4_state._ARRAY_BASE_INDEX.get(t[1], ()))
                    for k in hit:
                        yield k, e + 1
                else:
                    yield t[0], e + t[1]

        def reach_of(sig):
            """{B key: max levels} from `sig`'s driver root through non-B
            signals (iterative two-phase post-order DFS; a signal still on
            the stack is a cut, as the walk's revisit LoopBreak)."""
            todo = [(sig, False)]
            while todo:
                cur, done = todo.pop()
                if done:
                    a = {}
                    for t, lv in targets(cur):
                        if t in bset:
                            if lv > a.get(t, -1):
                                a[t] = min(lv, cap)
                        elif t in reach:
                            for bk, bl in reach[t].items():
                                v = min(lv + bl, cap)
                                if v > a.get(bk, -1):
                                    a[bk] = v
                    reach[cur] = a
                    state[cur] = 2
                    continue
                if cur in reach or state.get(cur) == 1:
                    continue
                state[cur] = 1
                todo.append((cur, True))
                for t, _lv in targets(cur):
                    if (t not in bset and t in gmap and t not in reach
                            and state.get(t) != 1):
                        todo.append((t, False))
            return reach.get(sig, {})

        links = {}
        dmax = 0
        for k in sorted(keys):
            lk = {}
            for t, lv in targets(k):
                if t in bset:
                    if lv > lk.get(t, -1):
                        lk[t] = min(lv, cap)
                elif t in gmap:
                    for bk, bl in reach_of(t).items():
                        v = min(lv + bl, cap)
                        if v > lk.get(bk, -1):
                            lk[bk] = v
            lk.pop(k, None)
            links[k] = lk
            for v in lk.values():
                dmax = max(dmax, v - 2)
        # L: the longest chain of links (iterative DFS; a cycle is cut)
        lp, st = {}, {}
        for k0 in sorted(keys):
            if k0 in lp:
                continue
            stack = [(k0, iter(sorted(links[k0])))]
            st[k0] = 1
            best = {k0: 0}
            while stack:
                cur, it = stack[-1]
                pushed = False
                for t in it:
                    if t in lp:
                        best[cur] = max(best[cur], 1 + lp[t])
                    elif st.get(t) != 1:
                        st[t] = 1
                        best[t] = 0
                        stack.append((t, iter(sorted(links[t]))))
                        pushed = True
                        break
                if pushed:
                    continue
                stack.pop()
                st[cur] = 2
                lp[cur] = best[cur]
                if stack:
                    par = stack[-1][0]
                    best[par] = max(best[par], 1 + lp[cur])
        L = max(lp.values()) if lp else 0
        if not L:
            continue            # no sibling chain: withdrawing R2 changes nothing
        # D_out(B) (ledger 50.49): the deepest cone a chain element (a key
        # with a link, or one a link reaches) reads outside B -- its own
        # leaf level included (an input-only sub-expression, 50.52 (2))
        chain = {k for k in keys if links[k]}
        for lk in links.values():
            chain.update(lk)
        dout = 0
        _t0 = time.time()
        for k in sorted(chain):
            for t, lv in _w31_dtargets(k, gmap):
                if t not in bset:
                    dout = max(dout, min(lv + _w31_dout(t, gmap), cap))
            dout = max(dout, min(_W31_DLEAF[k], cap))
        _W31_DOUT_STAT[0] += time.time() - _t0
        _W31_R2_WD[pfx] = (L, dmax, dout, L * (2 + dmax) + dout)
    # the cones of item (d)'s covering writes (ledger 50.49): their
    # reference lists are resolved here, by this first scan, so D_out (the
    # third) builds none of its own
    todo = [k for pfx in sorted(_W31B) if _W31B[pfx][1] < 2
            for lst in _W31B[pfx][0].values() for _a, _b, k in lst]
    seen = set()
    while todo:
        sig = todo.pop()
        if sig not in seen:
            seen.add(sig)
            todo.extend(t for t, _lv in _w31_dtargets(sig, gmap)
                        if t not in seen and t in gmap)


def _w31_dguard_build(gmap):
    """_W31_DK for every key of every 1-D covering base (item (d), ledger
    50.49): its d_k and D_k, before the walk. The key's own leaf level
    (_W31_DLEAF, 50.52 (2)) counts as an operand with an empty cone."""
    cap = fo4_state._DELAY_MAX_DEPTH + 1
    _t0 = time.time()
    for pfx in sorted(_W31B):
        rows, dims = _W31B[pfx]
        if dims >= 2:
            continue
        for lst in rows.values():
            for _a, _b, k in lst:
                dk = Dk = 0
                for t, lv in _w31_dtargets(k, gmap):
                    dk = max(dk, lv - 2)
                    Dk = max(Dk, min(2 + _w31_dout(t, gmap), cap))
                if _W31_DLEAF[k] >= 0:
                    dk = max(dk, _W31_DLEAF[k] - 2)
                    Dk = max(Dk, 2)
                _W31_DK[k] = (dk, Dk)
    _W31_DOUT_STAT[0] += time.time() - _t0


def _w31_dskip(name, keys):
    """Item (d)'s static guard for one covered read (see _W31_DK): True =
    W > _DELAY_MAX_DEPTH, the read takes today's non-covering route (named
    in _DIAG_W31["dskip_sites"] the first time it is met)."""
    r = _W31_DREAD.get(name)
    if r is None:
        d = max(_W31_DK[k][0] for k in keys)
        D = max(_W31_DK[k][1] for k in keys)
        W = 2 + d + D
        r = _W31_DREAD[name] = W > fo4_state._DELAY_MAX_DEPTH
        if r:
            fo4_state._DIAG_W31["dskip_sites"][name] = (d, D, W)
    return r


def _w31_seed_split(prefix, root):
    """The root seed R2 would give `root` (the R2 census's eligibility test,
    ledger 50.57): (the keys of `root`'s bucket that are NOT provably
    distinct from it, whether any key was left off).
    Same answer as _provably_distinct_elems over every pair, without the
    pairwise loop for a bucket of point selects of one shape."""
    ix = _W31_SEEDIX.get(prefix)
    keys = fo4_state._ARRAY_BASE_INDEX.get(prefix, ())
    if ix is None:
        nonlit, by, shape = [], {}, None
        for k in keys:
            sg = _w31_sig(k)
            if sg is None:
                nonlit.append(k)
                continue
            toks = _W31_SIGTOK.findall(sg)
            sh = tuple(p if p else None for p, r in toks)
            if by is not None and (any(':' in r for p, r in toks if not p)
                                   or (shape is not None and sh != shape)):
                by = None
            elif by is not None:
                shape = sh
                by.setdefault(sg, []).append(k)
        ix = _W31_SEEDIX[prefix] = (frozenset(keys), tuple(nonlit), by)
    bucket, nonlit, by = ix
    rs = _w31_sig(root)
    if rs is None:
        return keys, False
    if by is not None and rs in by:
        seed = list(nonlit) + by[rs]
        return seed, len(seed) < len(keys)
    seed = [k for k in keys if k == root or not _provably_distinct_elems(k, root)]
    return seed, len(seed) < len(keys)


def _literal_elem_sig(key):
    """The canonical all-literal selector signature of a key (`x[1-1]` ->
    `x[0]`, `v[2:2]` -> `v[2]`, `s.f[3-2]` -> `s.f[1]`), or None for
    anything not provably literal: no bracket, a nested or symbolic select,
    a based literal, a negative index, an indexed part-select."""
    if not key or '[' not in key:
        return None
    br = key.find('[')
    out, i, n = [key[:br]], br, len(key)
    while i < n:
        c = key[i]
        if c == '[':
            j = key.find(']', i)
            if j < 0:
                return None
            t = key[i + 1:j]
            if '[' in t or '+:' in t or '-:' in t:
                return None
            if ':' in t:
                h, _, l = t.partition(':')
                h, l = _fold_literal_int(h), _fold_literal_int(l)
                if h is None or l is None:
                    return None
                out.append('[%s]' % h if h == l else '[%s:%s]' % (h, l))
            else:
                v = _fold_literal_int(t)
                if v is None:
                    return None
                out.append('[%s]' % v)
            i = j + 1
        elif c == '.':
            j = i + 1
            while j < n and key[j] not in '[.':
                j += 1
            out.append(key[i:j])
            i = j
        else:
            return None
    return ''.join(out)


def _w31_sig(key):
    s = _W31_SIG.get(key, _W30_MISS)
    if s is _W30_MISS:
        s = _W31_SIG[key] = _literal_elem_sig(key)
    return s


def _provably_distinct_elems(a, b):
    """True only when keys `a` and `b` are provably DIFFERENT elements: both
    all-literal, the same path, and some selector pair (at the same depth)
    provably disjoint. Aliases (`v[2]` / `v[2:2]`), containment (`r[0]` /
    `r[0][1]`, `arr[0]` / `arr[0].f`), overlap (`v[1:0]` / `v[0]`) and any
    symbolic spelling are NOT -- the blocking must stand there."""
    sa, sb = _w31_sig(a), _w31_sig(b)
    if sa is None or sb is None:
        return False
    ta, tb = _W31_SIGTOK.findall(sa), _W31_SIGTOK.findall(sb)
    for (pa, ra), (pb, rb) in zip(ta, tb):
        if pa or pb:
            if pa != pb:
                return False
            continue
        la, _, ha = ra.partition(':')
        lb, _, hb = rb.partition(':')
        a0, a1 = sorted((int(la), int(ha or la)))
        b0, b1 = sorted((int(lb), int(hb or lb)))
        if a1 < b0 or b1 < a0:
            return True
    return False


_W31_SIGTOK = re.compile(r"([^\[\]]+)|\[([^\]]*)\]")


# Item (a)'s enumerations (and (c)'s rung entry and ancestor markers) live in
# these helpers, NOT in the walk functions that call them: W31 adds no local
# to _calculate_tree_delay_impl, _w4_walk_signal or _aggregate_elem_max,
# whose frames sit tens to hundreds deep on the recursion stack (measured:
# nine extra locals in the impl and one in _w4_walk_signal, with no other
# change, added +2.15 % instructions and +1.07M page reclaims on deep-recursion benchmarks --
# the interpreter's frame stack re-crossing its chunk boundaries).
def _w31_uncap(n_struct):
    """Item (a): walk every element of an enumeration over `n_struct` map
    elements (structural guard; False = today's cap)."""
    return _W31_A_ON and n_struct <= _W31_UNCAP_MAX


# Item (a)'s WIDE-READ CACHE (ledger 50.43 pre-ship). An uncapped read's
# TESTED set grows with its element count; past _O1_TESTED_CAP (4,096) the
# store dropped it, so every reader re-walked every element (readers x n).
# The port-agg / struct-member / aggregate helpers record whether their
# walk went past the old cap (_W31_WIDE, assigned on every return), and
# the store that immediately follows each helper (_w31_store -- no walk in
# between) then caches the result EXACTLY (the same E/N validity check) up
# to _W31_WIDE_CAP tested names. Every other store is today's.
_W31_WIDE = [False]
_W31_WIDE_CAP = _env_int_cap("LDE_W31_WIDE_CAP", 1 << 18)


def _w31_store(memo_dict, key, value, current_path, _depth):
    """_memo_store_x, with _O1_TESTED_CAP lifted to _W31_WIDE_CAP when the
    enumeration helper just before walked past the old cap."""
    global _O1_TESTED_CAP
    if not _W31_WIDE[0]:
        _memo_store_x(memo_dict, key, value, current_path, _depth)
        return
    cap = _O1_TESTED_CAP
    _O1_TESTED_CAP = max(cap, _W31_WIDE_CAP)
    try:
        _memo_store_x(memo_dict, key, value, current_path, _depth)
    finally:
        _O1_TESTED_CAP = cap


def _w31_dynsel_walk(base, indexed, enum_keys, ctx, _depth, m3ix, m3w):
    """The dynamic-select fallback's enumeration: today's 32 elements, or
    every element (W31(a)) -> (worst_d, worst_st, M3 winner kid)."""
    current_path = ctx.current_path
    gmap = ctx.signal_map
    worst_d, worst_st = -1.0, []
    cw = None
    _scc_step = ctx.scc_step
    _smap = _opt_dense_scc_info(ctx)[0]
    _ds_ready = _scc_step[3] if _scc_step is not None else None
    _ds_ext_cache = _scc_step[9] if (_scc_step is not None and len(_scc_step) > 9) else None
    _ds_fast = (_scc_step is not None and not (_M3_ON or _W27_AGREE_ON or _M23_ON or _M2_ON))
    for i, k in enumerate(enum_keys if (len(enum_keys) > 32 and
                                        _w31_uncap(len(indexed)))
                          else enum_keys[:32]):
        if i == 32:
            cw = worst_d
        if _scc_step is not None and k in _scc_step[1] and not _scc_is_ready(k, current_path, _ds_ready, _scc_step[11], _scc_step[12]):
            continue
        if _ds_fast:
            if k in _ds_ready:
                d, st = _ds_ready[k]
                if d > worst_d:
                    worst_d, worst_st = d, st
                continue
            if (_ds_ext_cache is not None and (k, "full") in _ds_ext_cache
                    and k not in fo4_state._OPTIONAL_WRITE_KEYS):
                d, st, _cspan = _ds_ext_cache[(k, "full")]
                if fo4_state._TAINT_STACK and _depth + 1 + _cspan > fo4_state._TAINT_STACK[-1][3]:
                    fo4_state._TAINT_STACK[-1][3] = _depth + 1 + _cspan
                if d > worst_d:
                    worst_d, worst_st = d, st
                continue
        _k_start = len(_M3_STACK[-1][1]) if (m3ix is not None and _M3_STACK) else 0
        current_path.add(k)
        try:
            d, st = _w4_walk_signal(k, gmap[k], ctx, _depth + 1)
            _k_win = _m3_kid() if (m3ix is not None and _M3_STACK and len(_M3_STACK[-1][1]) > _k_start) else None
            if k in fo4_state._OPTIONAL_WRITE_KEYS and not k.endswith("_dpin") and k not in _smap:
                d, st, _k_win = _walk_optional_write_fallback_m3(k, ctx, _depth, d, st, _k_win)
        finally:
            current_path.discard(k)
        if m3ix is not None and _M3_STACK:
            m3ix.extend(range(_k_start, len(_M3_STACK[-1][1])))
        if d > worst_d:
            worst_d, worst_st = d, st
            if m3ix is not None: m3w = _k_win
    if cw is not None:          # walked past the old cap
        _w31_uncap_walked("dynsel", base)
        if worst_d > cw:
            _w31_uncap_hit("dynsel", base, len(indexed))
    return worst_d, worst_st, m3w


def _w31_portagg_walk(name, base, indexed, enum_keys, blocks, ctx, _depth,
                      m3ix, agg_on, agg_win, agg_best_in, agg_inside, node,
                      block_per_elem=False):
    """Bug-3b's enumeration: today's 32 elements, or (W31(a)) every element
    -- a select read: today's 32 plus the in-range ones -- with the blocked
    set `blocks` pushed ONCE around the walks (the hoist) -> (worst_d,
    worst_st, M3 winner kid, the W15 diag state)."""
    current_path = ctx.current_path
    gmap = ctx.signal_map
    worst_d, worst_st, m3w = -1.0, [], None
    walk = (_w31_in_range(name, base, indexed, enum_keys, node)
            if len(enum_keys) > 32 and _w31_uncap(len(indexed))
            else enum_keys[:32])  # the cap: today's pathological-scan guard
    _scc_step = ctx.scc_step
    for s in blocks: current_path.add(s)
    cw = None
    try:
        for i, k in enumerate(walk):
            if i == 32:
                if not worst_st:
                    # nothing to extend: today's fall-through
                    _w31_still_capped("port-agg", base, len(enum_keys))
                    break
                cw = worst_d
            if _scc_step is not None and k in _scc_step[1] and not _scc_is_ready(k, current_path, _scc_step[3], _scc_step[11], _scc_step[12]):
                continue
            if block_per_elem:
                current_path.add(k)
                try:
                    d, st = _w4_walk_signal(k, gmap[k], ctx, _depth + 1)
                finally:
                    current_path.discard(k)
            else:
                d, st = _w4_walk_signal(k, gmap[k], ctx, _depth + 1)
            if m3ix is not None: m3ix.append(_m3_kid())
            if d > worst_d:
                worst_d, worst_st = d, st
                if m3ix is not None: m3w = _m3_kid()
                if agg_on:
                    agg_win = k
            if agg_on:
                rel = _agg_relation(name, k)
                if rel == "inside":
                    agg_inside = True
                if d > agg_best_in and rel != "outside":
                    agg_best_in = d
    finally:
        for s in blocks: current_path.discard(s)
    if cw is not None:          # walked past the old cap
        _w31_uncap_walked("port-agg", base)
        if worst_d > cw:
            _w31_uncap_hit("port-agg", base, len(indexed))
    _W31_WIDE[0] = cw is not None
    return worst_d, worst_st, m3w, agg_win, agg_best_in, agg_inside


def _w31_smc_walk(name, smc, blocks, ctx, _depth, m3ix):
    """The whole-struct read's member-children enumeration (from its S11
    reroute-site hook on): today's 32 children, or (W31(a)) every child,
    the blocked set pushed ONCE around the walks -> (worst_d, worst_st, M3
    winner kid)."""
    current_path = ctx.current_path
    gmap = ctx.signal_map
    if _M23_ON:
        _m23_reroute_test(11)
    uncap = len(smc) > 32 and _w31_uncap(len(smc))
    if len(smc) > 32 and not uncap:
        # P-1 (ledger 50.36), struct-member-children kind.
        _pc = fo4_state._DIAG_PORTCAP32
        if "struct-member:" + name not in _pc:
            _pc["struct-member:" + name] = len(smc)
    # The children walked: those off the caller's stack, tested on it
    # before the blocks go up (the S11 site's DepSet test; the caller's
    # blocked list already recorded every child, so TESTED is as today's).
    walk, ncap = [], 0
    for j, _c in enumerate(smc if uncap else smc[:32]):
        if _c in current_path:
            continue
        walk.append(_c)
        if j < 32:
            ncap += 1
    if uncap and not ncap and walk:
        # nothing to extend: today's fall-through
        _w31_still_capped("struct-member", name, len(smc))
        walk = []
    worst_d, worst_st, m3w = -1.0, [], None
    if walk:
        for _b in blocks:
            current_path.add(_b)
        current_path.add(name)
    cw = None
    try:
        for i, _c in enumerate(walk):
            if i == ncap:
                if not worst_st:
                    _w31_still_capped("struct-member", name, len(smc))
                    break
                cw = worst_d
            _d, _st = _w4_walk_signal(_c, gmap[_c], ctx, _depth + 1)
            if m3ix is not None: m3ix.append(_m3_kid())
            if _d > worst_d:
                worst_d, worst_st = _d, _st
                if m3ix is not None: m3w = _m3_kid()
    finally:
        if walk:
            current_path.discard(name)
            for _b in blocks:
                current_path.discard(_b)
    if cw is not None:          # walked past the old cap
        _w31_uncap_walked("struct-member", name)
        if worst_d > cw:
            _w31_uncap_hit("struct-member", name, len(smc))
    _W31_WIDE[0] = cw is not None
    return worst_d, worst_st, m3w


def _w31_agg_walk(base, deeper_prefix, cand, deeper, ctx, _depth, m3ix,
                  agg_on, agg_win, agg_best_in, agg_inside):
    """The per-element aggregate's enumeration: today's 64 elements, or
    (W31(a)) every element -> (worst_d, worst_st, M3 winner kid, the W15
    diag state)."""
    current_path = ctx.current_path
    gmap = ctx.signal_map
    worst_d, worst_st, m3w = -1.0, [], None
    uncap, n = False, 0
    if len(deeper) > 64 and _W31_A_ON:
        n = len(cand)
        uncap = _w31_uncap(n)
    if len(deeper) > 64 and not uncap:
        # P-1 (ledger 50.36), the per-element aggregate's 64-element kind.
        _pc = fo4_state._DIAG_PORTCAP32
        if "agg64:" + base not in _pc:
            _pc["agg64:" + base] = len(deeper)
    cw = None
    _smap = _opt_dense_scc_info(ctx)[0]
    for i, k in enumerate(deeper if uncap else deeper[:64]):
        if i == 64:
            if not worst_st:
                # nothing to extend: today's fall-through
                _w31_still_capped("agg64", base, len(deeper))
                break
            cw = worst_d
        _k_start = len(_M3_STACK[-1][1]) if (m3ix is not None and _M3_STACK) else 0
        current_path.add(k)
        try:
            d, st = _w4_walk_signal(k, gmap[k], ctx, _depth + 1)
            _k_win = _m3_kid() if (m3ix is not None and _M3_STACK and len(_M3_STACK[-1][1]) > _k_start) else None
            if k in fo4_state._OPTIONAL_WRITE_KEYS and not k.endswith("_dpin") and k not in _smap:
                d, st, _k_win = _walk_optional_write_fallback_m3(k, ctx, _depth, d, st, _k_win)
        finally:
            current_path.discard(k)
        if m3ix is not None and _M3_STACK:
            m3ix.extend(range(_k_start, len(_M3_STACK[-1][1])))
        if d > worst_d:
            worst_d, worst_st = d, st
            if m3ix is not None: m3w = _k_win
            if agg_on:
                agg_win = k
        if agg_on:
            rel = _agg_relation(base, k)
            if rel == "inside":
                agg_inside = True
            if d > agg_best_in and rel != "outside":
                agg_best_in = d
    if cw is not None:          # walked past the old cap
        _w31_uncap_walked("agg64", base)
        if worst_d > cw:
            _w31_uncap_hit("agg64", base, n)
    _W31_WIDE[0] = cw is not None
    return worst_d, worst_st, m3w, agg_win, agg_best_in, agg_inside


def _w31b_rung(node, name, norm_name, ctx, _depth):
    """Item (c)'s rung check for a read (the impl's frame keeps HEAD's
    locals): its covering writes, then the floor marker -- a DepSet test, so
    the memo keeps the floor's context apart -- then _w31b_resolve; None =
    not eligible, or today's route."""
    cov = _w31b_cover(name)
    if cov is None and norm_name != name:
        cov = _w31b_cover(norm_name)
    if cov and _W31B_OFFM not in ctx.current_path:
        if cov[1] < 2 and _w31_dskip(name, cov[0]):
            return None         # item (d)'s static guard: today's route
        return _w31b_resolve(node, name, cov[0], ctx, _depth, cov[1])
    return None


# Item (c)'s ancestor markers pushed by _w4_walk_signal: the marker added
# for each eligible key walked, or None where it was already on the stack.
_W31B_MSTACK = []


def _w31b_enter(name, ctx):
    m = _W31B_ANC + name
    if set.__contains__(ctx.current_path, m):
        _W31B_MSTACK.append(None)
    else:
        ctx.current_path.add(m)
        _W31B_MSTACK.append(m)


def _w31b_exit(ctx):
    m = _W31B_MSTACK.pop()
    if m is not None:
        ctx.current_path.discard(m)


def _w31b_unmarked(keys, current_path):
    """An enumeration of an eligible base's bucket skips the keys whose
    ancestor marker is on the stack: the covering rung walks a key unpushed
    (its marker instead), and today's enumeration skips the keys on the
    path -- an ancestor is skipped the same way (one lap round a cycle)."""
    return [k for k in keys if (_W31B_ANC + k) not in current_path]


def _w31_groups(tail):
    """'[a][b:c]...' -> ['a', 'b:c', ...] (balanced brackets: a nested
    select stays inside its group's text), None if `tail` is not exactly a
    run of bracket groups."""
    out, i, n = [], 0, len(tail)
    while i < n:
        if tail[i] != '[':
            return None
        depth, j = 0, i
        while j < n:
            if tail[j] == '[':
                depth += 1
            elif tail[j] == ']':
                depth -= 1
                if depth == 0:
                    break
            j += 1
        if j >= n:
            return None
        out.append(tail[i + 1:j])
        i = j + 1
    return out


# W31 constant evaluator (item (b)'s generate-scope localparams, ast_extract;
# item (a)'s read bounds, _w31_int): $clog2, **, SV truncating / and %,
# shifts, comparisons, ternary -- never a guess.
def _w31_int(txt, pm):
    """The value of a select expression: literal + - * arithmetic
    (_fold_literal_int), else _w31_ceval (/ % ** $clog2 >> ...) with the
    identifiers from the instance's elaborated parameters `pm` (_w31_pm: a
    dotted name by its last component); None when anything does not
    resolve -- never a guess."""
    t = txt.strip()
    v = _fold_literal_int(t)
    if v is not None:
        return int(v)
    return _w31_ceval(t, pm)


def _w31_range(txt, pm):
    """(lo, hi) of one select (N, h:l, a+:w, a-:w), None if not resolved."""
    if '::' in txt or '?' in txt:
        return None
    for sep in ("+:", "-:"):
        if sep in txt:
            a, _, w = txt.partition(sep)
            a, w = _w31_int(a, pm), _w31_int(w, pm)
            if a is None or w is None or w < 1:
                return None
            return (a, a + w - 1) if sep == "+:" else (a - w + 1, a)
    if ':' in txt:
        h, _, l = txt.partition(':')
        h, l = _w31_int(h, pm), _w31_int(l, pm)
        if h is None or l is None:
            return None
        return (min(h, l), max(h, l))
    v = _w31_int(txt, pm)
    return None if v is None else (v, v)


# Item (c), D-SLICEKEY2D (ledger 50.40 (c), 50.41 decision 5). A 2-D packed
# array's writes are registered under their literal spellings only
# (stage_out[1][0+:1]); a read whose slice differs (a +:2w read over two +:w
# writes, a 1-bit read of a whole-row write) matches no key, and today only
# the whole-bucket Bug-3b rung -- under the sibling blocks -- can reach it
# (it truncates). The COVERING-WRITE rung, placed just before Bug-3b,
# resolves such a read of an ELIGIBLE base (every key all-literal: D >= 2
# bracket groups, or D-1 for a whole-row write, never both in one row, the
# slices of a row pairwise disjoint) to the writes of its row that overlap
# its bits: each walked even when a sibling block holds it, except one whose
# ANCESTOR marker is on the stack (its own RHS is being walked: a real
# cycle; marker pushed by _w4_walk_signal and cli's root seed). G1 FLOOR,
# at the OUTERMOST rung only (the floor never feeds the cover chain: a read
# met inside a covering walk -- the marker _W31B_INM on the stack, a DepSet
# test -- bills its cover as is): today's resolution of the same read is
# walked too, with the rung off (the marker _W31B_OFFM on the stack -- a
# DepSet test, so the memo keeps the contexts apart) and its truncations
# NOT booked (_W31C_MUTE); the read bills the cover only where it is
# strictly above that floor (tagged "<W31-SLICE2D>"), or below it over a
# false cut (P-4), else today's result byte for byte. Hot path: one dict
# truth test per rung visit and one set truth test per walk while no base is
# eligible (the index is built only for buckets holding a 2-group key).
_W31B = {}           # 'base[' -> {row tuple: [(lo, hi, key), ...]}, D
_W31B_KEYS = set()   # every key of an eligible base
_W31B_ANC = "\x01w31anc:"
_HOLD_PAR_ACTIVE = "\x01holdpar:"
_W31B_OFFM = "\x01w31off"
_W31B_INM = "\x01w31in"
_W31C_MUTE = [0]


def _w31b_build(gmap):
    """The eligible bases of the frozen map (see the block comment): D >= 2
    for item (c), D = 1 for item (d) -- a 1-D vector whose bare base is no
    key (a merged base is read through today's strip route)."""
    big = 1 << 30
    for pfx, keys in fo4_state._ARRAY_BASE_INDEX.items():
        cut = len(pfx) - 1
        two = any(k.find('][', cut) >= 0 for k in keys)
        if (not _W31_C_ON) if two else (not _W31_D_ON or pfx[:-1] in gmap):
            continue
        parsed = []
        for k in keys:
            g = _w31_groups(k[cut:])
            if not g:
                break
            parsed.append((k, g))
        else:
            dims = max(len(g) for _, g in parsed)
            rows = {}
            ok = dims >= 2 if two else dims == 1
            for k, g in parsed:
                if not ok:
                    break
                if len(g) == dims:
                    rw = [_w31_int(t, None) for t in g[:-1]]
                    rg = _w31_range(g[-1], None)
                    if rg is None or None in rw:
                        ok = False
                        break
                    rows.setdefault(tuple(rw), []).append((rg[0], rg[1], k))
                elif len(g) == dims - 1:
                    rw = [_w31_int(t, None) for t in g]
                    if None in rw:
                        ok = False
                        break
                    rows.setdefault(tuple(rw), []).append((0, big, k))
                else:
                    ok = False
            if ok:
                for lst in rows.values():
                    lst.sort()
                    if any(c <= b for (_a, b, _k), (c, _d, _k2)
                           in zip(lst, lst[1:])):
                        ok = False
                        break
            if ok:
                _W31B[pfx] = (rows, dims)
                _W31B_KEYS.update(keys)


def _w31b_cover(name):
    """(the covering writes of a read of an eligible base, in bit order, the
    base's D), or None: same group count as the base, literal row, a literal
    last select overlapping at least one write of that row."""
    br = name.find('[')
    if br < 0:
        return None
    ent = _W31B.get(name[:br + 1])
    if ent is None:
        return None
    rows, dims = ent
    g = _w31_groups(name[br:])
    if not g or len(g) != dims:
        return None
    rw = [_w31_int(t, None) for t in g[:-1]]
    rg = _w31_range(g[-1], None)
    if rg is None or None in rw:
        return None
    lst = rows.get(tuple(rw))
    if not lst:
        return None
    lo, hi = rg
    cov = [k for a, b, k in lst if a <= hi and b >= lo]
    if cov and sum(min(b, hi) - max(a, lo) + 1
                   for a, b, k in lst if a <= hi and b >= lo) < hi - lo + 1:
        fo4_state._DIAG_W31["slice2d_partial"].add(name)
    return (cov, dims) if cov else None


def _w31_false_cut(stage):
    """A chain's first stage is a false cut: a LoopBreak, or a startpoint
    whose name did not resolve (stop class TRUNCATION) -- never a real
    input port or flop Q."""
    op = stage.get("operator")
    return op == "LoopBreak" or (
        op == "Startpoint" and (stage.get("_stop") or {}).get("cls") == "TRUNCATION")


def _w31b_resolve(node, name, cov, ctx, _depth, dims):
    """The covering-write rung for one read (`cov` = its covering writes):
    the covering writes' worst against TODAY'S resolution of the same read
    (walked with the rung off, its truncations not booked):
      cover > today          -> the cover (a rise; [W31-SLICE2D] / -1D);
      cover < today, and today's winning chain starts at a FALSE CUT -- a
        LoopBreak, or a TRUNCATION startpoint (a sibling-blocked name that
        did not resolve): spurious gate(s) over the vector's whole-bucket /
        merged driver, the P-4 class -> the cover (a FALL, ruled R1 = (i),
        tagged for [W31-COVER] 'P-4');
      otherwise              -> today's result byte for byte (a genuine
        deeper element today's bucket reached stays: the G1 floor).
    The floor is walked at the OUTERMOST rung only: a read met inside a
    covering walk (_W31B_INM on the stack) bills its cover as is, so the
    floor never feeds the cover chain. A covering write whose ancestor
    marker is on the stack is a real cycle and is refused; the cover key
    itself is NOT pushed (only the read name), so the walks under sibling
    covers share one memo context (linear on DAG-shared slice chains).
    None = today's route (every write refused, or nothing walked produced
    a stage)."""
    current_path = ctx.current_path
    gmap = ctx.signal_map
    if _M3_ON: _m3w = None; _m3ix = []
    outer = _W31B_INM not in current_path
    if outer: current_path.add(_W31B_INM)
    wd, wst, anc = -1.0, [], False
    try:
        for ck in cov:
            if (_W31B_ANC + ck) in current_path:      # a real cycle
                anc = True
                continue
            addn = not set.__contains__(current_path, name)
            if addn: current_path.add(name)
            try:
                cd, cst = _w4_walk_signal(ck, gmap[ck], ctx, _depth + 1)
            finally:
                if addn: current_path.discard(name)
            if _M3_ON: _m3ix.append(_m3_kid())
            if cd > wd:
                wd, wst = cd, cst
                if _M3_ON: _m3w = _m3_kid()
    finally:
        if outer: current_path.discard(_W31B_INM)
    if anc:
        fo4_state._DIAG_W31["slice2d_anc"].add(name)
    if not wst:
        return None
    item = "slice2d" if dims >= 2 else "slice1d"
    _w31_ran(item)
    if not outer:
        result = (max(0.0, wd), _with_signal(wst, name))
        if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
        _memo_store_x(ctx.memo, name, result, current_path, _depth)
        return result
    current_path.add(_W31B_OFFM)
    _W31C_MUTE[0] += 1
    try:
        td, tst = calculate_tree_delay(node, ctx, _depth)
    finally:
        _W31C_MUTE[0] -= 1
        current_path.discard(_W31B_OFFM)
    if _M3_ON: _m3f = _m3_kid(); _m3ix.append(_m3f)
    cv = max(0.0, wd)
    if cv > td:
        s = fo4_state._DIAG_W31[item + "_sites"]
        if name not in s:
            s[name] = len(cov)
        _w31_tag("<W31-SLICE2D>" if dims >= 2 else "<W31-SLICE1D>")
        result = (cv, _with_signal(wst, name))
    elif cv < td and tst and _w31_false_cut(tst[0]):
        # the mechanism is P-4's; a 2-D base's rung is item (c) (ruled 50.47)
        s = fo4_state._DIAG_W31["cover_sites"]
        if name not in s:
            s[name] = "P-4" if dims < 2 else "P-4 via (c)"
        _w31_tag("<W31-COVER-P4>" if dims < 2 else "<W31-COVER-P4C>")
        result = (cv, _with_signal(wst, name))
    else:
        if cv < td:
            fo4_state._DIAG_W31["slice2d_floor"].add(name)
        result = (td, tst)
        if _M3_ON: _m3w = _m3f
    if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
    _memo_store_x(ctx.memo, name, result, current_path, _depth)
    return result


def _w31_sel_tail(name, base, node):
    """The bracket groups of a read `name` of `base`: the name's own, or --
    where the name printer dropped an expression ('?', 'func(...)') -- the
    read node's token text; None if neither is usable."""
    t = name[len(base):]
    if '?' not in t and '(...)' not in t:
        return t
    s = _syntax_text(node) if node is not None else ""
    return s[len(base):] if s.startswith(base + "[") else None


def _w31_in_range(name, base, indexed, enum_keys, node):
    """Item (a), RANGE-RESTRICTED enumeration (ledger 50.41 decision 2): the
    port-agg walk of a SELECT read of `base` walks today's first 32 elements
    (the G1 floor: max over a superset of today's walk) plus every later
    element not provably outside the read's selects -- the module's
    parameters evaluated in the read's index (_w31_pm: module scope only;
    _w31_ceval folds / % ** $clog2 >>), a key outside the range only when
    both selects resolve and are disjoint. A whole-vector read walks
    everything."""
    if '[' not in name:
        return enum_keys
    tail = _w31_sel_tail(name, base, node)
    if tail is None:
        return enum_keys
    out = _W31_OUTSIDE.get(base + tail)
    if out is None:
        out = frozenset()
        rg = _w31_groups(tail)
        if rg:
            pm = _w31_pm(base)
            rr = [_w31_range(g, pm) for g in rg]
            if any(r is not None for r in rr):
                o = []
                for k in indexed:
                    kg = _w31_groups(k[len(base):])
                    if not kg:
                        continue
                    for r, g in zip(rr, kg):
                        if r is None:
                            continue
                        kr = _w31_range(g, pm)
                        if kr is not None and (kr[1] < r[0] or kr[0] > r[1]):
                            o.append(k)
                            break
                out = frozenset(o)
        _W31_OUTSIDE[base + tail] = out
    if not out:
        return enum_keys
    return enum_keys[:32] + [k for k in enum_keys[32:] if k not in out]


_W31_PM = {}         # instance path -> _w31_pm's parameters (per run)


def _w31_pm(base):
    """The elaborated MODULE-scope parameters of `base`'s instance, minus
    every name a generate scope of its body declares as a parameter: a
    read's bracket identifier is printed module-prefixed whatever scope
    declared it, so a shadowing generate localparam must not be evaluated
    as the module parameter (it stays unresolved: the read walks every
    element). None if the instance body is unknown."""
    if ('.' not in base or _inst_params_svc is None
            or fo4_state._R3_ELABMAP[0] is None):
        return None
    ip = base.rsplit('.', 1)[0]
    if ip in _W31_PM:
        return _W31_PM[ip]
    em = fo4_state._R3_ELABMAP[0]
    body = em.get(ip)
    if body is None:
        body = fo4_state._PSIG_WIDTH_BODIES.get(ip)
    pm = None
    if body is not None:
        inst_p = _inst_params_svc(ip, em)
        if not inst_p:
            _W31_PM[ip] = {}
            return {}
        try:
            import pyslang.ast as _pa
            _sym_cls = _pa.Symbol
            _gb_cls = _pa.GenerateBlockSymbol
            _gba_cls = _pa.GenerateBlockArraySymbol
            _p_cls = _pa.ParameterSymbol
            _tp_cls = _pa.TypeParameterSymbol
        except Exception:
            _sym_cls = _gb_cls = _gba_cls = _p_cls = _tp_cls = None
        gen, stack = set(), [(m, False) for m in body]
        while stack:
            sym, ingen = stack.pop()
            tp = type(sym)
            if tp is _gb_cls:
                if not getattr(sym, "isUninstantiated", False):
                    stack.extend((m, True) for m in sym)
            elif tp is _gba_cls:
                if not getattr(sym, "isUninstantiated", False):
                    for _ge in sym.entries:
                        if not getattr(_ge, "isUninstantiated", False):
                            stack.extend((m, True) for m in _ge)
            elif tp is _p_cls or tp is _tp_cls:
                if ingen:
                    gen.add(str(sym.name))
            elif _sym_cls is None or not isinstance(sym, _sym_cls):
                k = str(getattr(sym, "kind", ""))
                if k.endswith(("GenerateBlock", "GenerateBlockArray")):
                    stack.extend((m, True) for m in sym)
                elif ingen and k.endswith("Parameter"):
                    gen.add(str(sym.name))
        pm = {n: v for n, v in inst_p.items() if n not in gen}
    _W31_PM[ip] = pm
    return pm


# Item (4), PORT SLICE (ledger 50.43 pre-ship, a DIRECTION CHANGE). A
# parent's slice read of a child port (`o[7:0]`, o wired to the child's
# `out`, `out = v`, v written per element) strips to the whole name and
# reaches Bug-3b's whole-bucket enumeration of v: since (a) uncapped it, the
# read billed the WHOLE child vector's worst element (the capped W31-off
# build did the same over its first 32 elements). The strip route now
# carries the slice through bare whole-name aliases only (PortCrossing /
# IdentifierName, at most 8 hops) to a 1-D bucket whose every key is one
# resolved element (literal, or the instance's parameters), every name of
# the chain declared with the same range: the read bills the worst
# of the slice's own elements (walked under Bug-3b's blocks; today's cap
# kept when (a) is off) wherever that is BELOW today's whole-name result --
# a fall, named 'port-slice' by [W31-COVER] -- else today's result byte for
# byte. LDE_W31_PS_OFF=1 restores today's route.
_W31_PS_CHAIN = {}   # strip base -> (bucket, {index: key}, decl range) | None


def _w31_decl_range(abs_name, inst_map):
    """(lower, upper) of a packed declaration from the elaborated scope,
    None when it does not resolve -- never a guess."""
    i = abs_name.rfind('.')
    if i < 0 or not inst_map or abs_name[:i] not in inst_map:
        return None
    try:
        sym = inst_map[abs_name[:i]].find(abs_name[i + 1:])
        r = getattr(getattr(sym, "type", None), "range", None)
        return None if r is None else (int(r.lower), int(r.upper))
    except Exception:
        return None


def _w31_ps_chain(base, gmap, inst_map):
    """The bucket a strip base aliases (see the block comment), cached."""
    if base in _W31_PS_CHAIN:
        return _W31_PS_CHAIN[base]
    out = None
    names, node = [base], gmap[base]
    for _ in range(8):
        cur = names[-1]
        if (fo4_state._ARRAY_BASE_INDEX.get(cur + "[", ())
                or cur in fo4_state._DOT_CHILD_BASES
                or fo4_state._STRUCT_MEMBER_CHILDREN.get(cur, ())
                or cur in fo4_state._OPTIONAL_WRITE_KEYS):
            break
        if node.get("kind") == "PortCrossing":
            node = node.get("expr") or {}
        if node.get("kind") != "IdentifierName":
            break
        nm = extract_single_name(node)
        if not nm or '[' in nm or nm in names:
            break
        names.append(nm)
        if nm in gmap:
            node = gmap[nm]
            continue
        idx, pm = {}, _w31_pm(nm)
        for key in fo4_state._ARRAY_BASE_INDEX.get(nm + "[", ()):
            g = _w31_groups(key[len(nm):])
            v = _w31_range(g[0], pm) if g and len(g) == 1 else None
            if v is None or v[0] != v[1] or v[0] in idx:
                idx = None
                break
            idx[v[0]] = key
        if idx:
            rg = {_w31_decl_range(n, inst_map) for n in names}
            if len(rg) == 1 and None not in rg:
                indexed = fo4_state._ARRAY_BASE_INDEX[nm + "["]
                out = (nm, idx, rg.pop(), names,
                       frozenset(names).union(indexed))
        break
    _W31_PS_CHAIN[base] = out
    return out


def _w31_ps_slice(name, base, node, result, ctx, _depth):
    """Item (4) at the strip route: `result` is today's whole-name result
    for the read `name` (node `node`) of `base`; returns it, or the worst of
    the slice's own elements where that is below it. The slice's elements
    are walked as Bug-3b walks them -- every bucket key and the chain's names
    on the stack (pushed by C-level set algebra: per read, the cost is the
    slice's, not the vector's), today's first-32 cap when (a) is off. A rise
    against the W31-off build is impossible here without the whole route's
    own [W31-UNCAP] tag (its worst then lay past the cap)."""
    ch = _w31_ps_chain(base, ctx.signal_map, ctx.inst_map)
    if ch is None:
        return result
    bucket, idx, (dlo, dhi), names, blk = ch
    tail = _w31_sel_tail(name, base, node)
    rg = _w31_groups(tail) if tail is not None else None
    r = _w31_range(rg[0], _w31_pm(base)) if rg and len(rg) == 1 else None
    if r is None or r[0] < dlo or r[1] > dhi:
        return result
    inside = [idx[i] for i in sorted(idx) if r[0] <= i <= r[1]]
    if not inside or len(inside) == len(idx):
        return result
    _w31_ran("portslice")
    current_path = ctx.current_path
    gmap = ctx.signal_map
    pfx = bucket + "["
    indexed = fo4_state._ARRAY_BASE_INDEX[pfx]
    if _w31_uncap(len(indexed)):
        walk = [k for k in inside if k not in current_path]
    else:                       # today's cap: the first 32 walked
        ins = set(inside)
        walk = [k for k in indexed if k not in current_path]
        if _W31B and walk and pfx in _W31B:
            walk = _w31b_unmarked(walk, current_path)
        walk = [k for k in walk[:32] if k in ins]
    if _W31B and walk and pfx in _W31B:
        walk = _w31b_unmarked(walk, current_path)
    if not walk:
        return result
    add = blk.difference(current_path)
    if not set.__contains__(current_path, name):
        add = add.union((name,))
    if _M3_ON: _m3b = _m3_kid(); _m3w = None; _m3ix = [_m3b]
    wd, wst = -1.0, []
    current_path.update(add)
    try:
        for k in walk:
            d, st = _w4_walk_signal(k, gmap[k], ctx, _depth + 1)
            if _M3_ON: _m3ix.append(_m3_kid())
            if d > wd:
                wd, wst = d, st
                if _M3_ON: _m3w = _m3_kid()
    finally:
        current_path.difference_update(add)
    if wst and max(0.0, wd) < result[0]:
        s = fo4_state._DIAG_W31["cover_sites"]
        if name not in s:
            s[name] = "port-slice"
        _w31_tag("<W31-COVER-PS>")
        result = (max(0.0, wd), _with_signal(wst, name))
    elif _M3_ON:
        _m3w = _m3b
    if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
    return result


__all__ = ['op_fo4', 'calculate_tree_delay', 'RunCtx', 'DepSet', 'set_elab_services', '_node_width', '_part_select_width', '_has_part_select', '_node_is_const_subtree', '_eval_const_int', '_operand_snippet', '_compound_snippet', '_snippet_cap', '_op_label', '_with_signal', '_hotspot_wrap', '_is_const_only', '_node_binop_text', '_selfref_accumulate_op', '_is_decoded_select_chain', '_is_const_init_entry', '_aggregate_elem_max', '_ast_equal', '_eq_const_operand']


def op_fo4(op, width):
    """Bit-width-aware FO4 delay for combinational ops.
    Width is the operand width (or output width for shifts/arith)."""
    w = max(1, int(width))
    if op in ("&", "|"):           return 1.0
    if op in ("^", "~^", "^~"):    return 1.6
    if op == "~":                  return 0.5
    if op in ("+", "-"):           return max(1, _log2_ceil(w)) * 2.0  # C4 (step-10): 1-bit floor (w=1 add is a full-adder ~2.0, was 0.0->dropped). W1 first ensures only GENUINE 1-bit reaches here.
    if op == "*":
        # m4 (W2-C2): 1-bit floor per the C4 convention -- a 1x1 multiplier
        # IS a single AND gate (1.0, the And coefficient); was 0.0->dropped.
        if w <= 1:
            fo4_state._DIAG_M4M5["mult_floor"] += 1
            return 1.0
        return _log2_ceil(w) * 4.0
    if op in ("/", "%"):           return w * 2.0
    if op in ("<", ">", "<=", ">="): return max(1, _log2_ceil(w)) * 2.0  # C4 (step-10): 1-bit relational floor (was 0.0->dropped)
    if op in ("==", "!="):         return max(_log2_ceil(w) * 1.5, 1.6 + _log2_ceil(w) * 1.0)  # C6 (step-10): crossover-safe == (XNOR 1.6 + AND-tree); max() never LOWERS wide == (>=9b stays 1.5-form). NAIVE 1.6+log2*1.0 forbidden.
    if op in ("===", "!==", "==?", "!=?"):
        # B3 (W2-C2, ruled): case/wildcard equality bill exactly like == --
        # XNOR-reduce with the C6 crossover guard. (X/Z-aware semantics don't
        # change the synthesized comparator structure.)
        fo4_state._DIAG_B3_OPS[op] = fo4_state._DIAG_B3_OPS.get(op, 0) + 1
        return max(_log2_ceil(w) * 1.5, 1.6 + _log2_ceil(w) * 1.0)
    if op == "**":
        # B3 (W2-C2, ruled): no model exists for a general power operator --
        # billing it as anything would silently mis-count. LOUD refusal.
        fo4_state._DIAG_B3_OPS[op] = fo4_state._DIAG_B3_OPS.get(op, 0) + 1
        raise RuntimeError("[B3] unmodeled operator '**' -- no FO4 model for "
                           "a general power; refusing to bill it silently "
                           "(const-exponent power should const-fold before "
                           "reaching the delay walk)")
    if op in ("<<", ">>", "<<<", ">>>"):
        # m5 (W2-C2): 1-bit floor per the C4/C7 convention -- a 1-bit barrel
        # with a live shift amount is still ONE 2:1 mux row (1.7); was
        # 0.0->dropped. Wide widths keep the C7 log2(w)-row model.
        if w <= 1:
            fo4_state._DIAG_M4M5["shift_floor"] += 1
            return fo4_state.MUX_DELAY
        return _log2_ceil(w) * fo4_state.MUX_DELAY  # C7 (step-10): barrel = log2(w) rows of 2:1 mux (was *1.0 under-count)
    if op == "?":                  return fo4_state.MUX_DELAY
    if op == "ArtificialMux":      return fo4_state.MUX_DELAY
    return 1.0


def _diag_record_miss(cls, name, norm_name, global_signal_map):
    """[DIAG] log-only: count a delay-loop lookup miss by class, and sample the
    first 20 per class. Counting is O(1); the same-leaf nearest-key scan (O(map))
    runs ONLY while a class still has <20 samples, so it is bounded per run.
    ETA T1: for the INPUT_PORT class the sample carries ALL same-leaf keys
    (cap 8) instead of first-only, so the paste-back exposes the exact
    lookup-string vs registered-key diff (M1 prefix drift vs M1' relative
    name vs decoration) -- see docs/EPSILON_f2_keyform_audit.md sec 4.
    M4 discriminator (2026-07-06): INPUT_PORT samples additionally carry
    CHILD keys (map keys under `<normname>.`, cap 8) so the real rows show
    the m4p1_v2 signature directly -- whole-struct key ABSENT while
    per-field sibling keys are PRESENT (docs/M4_registration_trace.md
    sec 5). Same bounded-scan discipline: one pass, only while the class
    has <20 samples."""
    fo4_state._DIAG_MISS_CLASS[cls] += 1
    _samps = fo4_state._DIAG_MISS_SAMPLES[cls]
    if len(_samps) < 20:
        _nn = norm_name or name or ""
        _leaf = _nn.rsplit('.', 1)[-1].split('[')[0]
        if not _leaf:
            _near = ""
        elif cls == "INPUT_PORT":
            _pref = _nn + "."
            _near = []
            _children = []
            for k in global_signal_map:
                if len(_near) < 8 and k.rsplit('.', 1)[-1].split('[')[0] == _leaf:
                    _near.append(k)
                if len(_children) < 8 and k.startswith(_pref):
                    _children.append(k)
                if len(_near) >= 8 and len(_children) >= 8:
                    break
            _samps.append((name, _near, _children))
            return
        else:
            _ck = (id(global_signal_map), len(global_signal_map))
            _lmap = fo4_state._MISS_LEAF_FIRST_CACHE.get(_ck)
            if _lmap is None:
                _lmap = {}
                for _gk in global_signal_map:
                    _gl = _gk.rsplit('.', 1)[-1].split('[')[0]
                    if _gl not in _lmap:
                        _lmap[_gl] = _gk
                fo4_state._MISS_LEAF_FIRST_CACHE[_ck] = _lmap
            _near = _lmap.get(_leaf, "")
        _samps.append((name, _near))


_LIT_ONLY_RE = re.compile(r"^[\s0-9+\-*()]+$")


def _fold_literal_int(txt):
    """ITEM-1 (i) (ruled 2026-08-11): the VALUE of a bracket expression
    whose every operand is an INTEGER LITERAL, as a decimal string, or
    None. Anything symbolic (`WCnt-1`, `mod.N-1`, a based literal `2'd1`)
    returns None -- the deliberate preservation of SYMBOLIC arithmetic is
    untouched. `/` and `%` are refused on purpose: SV integer division and
    Python's disagree on negative operands, and the family in evidence
    needs only `+ - *`. Negative results are refused (no registered key
    has a negative index)."""
    if not txt:
        return None
    t = txt.strip()
    if not _LIT_ONLY_RE.match(t) or not any(c.isdigit() for c in t):
        return None
    if t.isdigit():
        # Fast path: a plain decimal index is by far the commonest bracket
        # content, and it needs no parse at all.
        return str(int(t))
    try:
        tree = _pyast.parse(t, mode="eval")
    except (SyntaxError, ValueError, MemoryError, RecursionError):
        return None

    def _ev(n):
        if isinstance(n, _pyast.Expression):
            return _ev(n.body)
        if isinstance(n, _pyast.Constant):
            return n.value if (isinstance(n.value, int)
                               and not isinstance(n.value, bool)) else None
        if isinstance(n, _pyast.UnaryOp) and isinstance(
                n.op, (_pyast.UAdd, _pyast.USub)):
            v = _ev(n.operand)
            if v is None:
                return None
            return v if isinstance(n.op, _pyast.UAdd) else -v
        if isinstance(n, _pyast.BinOp) and isinstance(
                n.op, (_pyast.Add, _pyast.Sub, _pyast.Mult)):
            a, b = _ev(n.left), _ev(n.right)
            if a is None or b is None:
                return None
            if isinstance(n.op, _pyast.Add):
                return a + b
            return a - b if isinstance(n.op, _pyast.Sub) else a * b
        return None

    v = _ev(tree)
    if v is None or v < 0:
        return None
    return str(v)


def _agg_sig(key):
    """W15 sizing instrument: the fully-folded LITERAL selector signature of
    a map key, or None if ANY part of the selector chain is not decidable.

    Built on _fold_brackets (below) DELIBERATELY: that helper already applies
    the `[N:N] -> [N]` collapse whose absence was S1 -- the round-2 defect
    where two functions in one file disagreed about the same normalisation.
    Reusing it sidesteps S1 rather than re-deriving it.

    None is returned for: nested selectors (`acc[idx[0]]` -- the round-1
    hole), symbolic indices, based literals, indexed part-selects. All of
    those land in the UNDECIDABLE bucket, which is the default."""
    if not key:
        return None
    _c = fo4_state._AGG_SIG_CACHE
    if key in _c:
        return _c[key]
    if '[' not in key:
        _c[key] = key
        return key
    _d = 0
    for _ch in key:                     # any nesting at all is undecidable
        if _ch == '[':
            _d += 1
            if _d > 1:
                _c[key] = None
                return None
        elif _ch == ']':
            _d -= 1
    out = _fold_brackets(key)
    for _m in fo4_state._BRACKET_RE.finditer(out):
        _t = _m.group(1).strip()
        if not re.fullmatch(r"\d+(?::\d+)?", _t):
            out = None                  # symbolic / +: / based literal / ...
            break
    _c[key] = out
    return out


def _agg_tokens(sig):
    """(literal-text, (lo, hi)) pairs for a folded signature, or None."""
    if sig is None:
        return None
    toks, pos = [], 0
    for _m in fo4_state._BRACKET_RE.finditer(sig):
        _t = _m.group(1).strip()
        if ':' in _t:
            _a, _, _b = _t.partition(':')
            _lo, _hi = int(_a), int(_b)
            if _lo > _hi:
                _lo, _hi = _hi, _lo
        else:
            _lo = _hi = int(_t)
        toks.append((sig[pos:_m.start()], (_lo, _hi)))
        pos = _m.end()
    return toks, sig[pos:]


def _agg_relation(request, winner):
    """Is `winner` INSIDE what a read of `request` touches, provably OUTSIDE
    it, or UNDECIDABLE?

    THIS IS THE PREDICATE S2 GOT WRONG, so it is deliberately conservative:
    UNDECIDABLE IS THE DEFAULT and every answer other than a proof lands
    there. A phantom `outside` would manufacture evidence for a residual that
    is not firing and send the next wave chasing nothing; an undercounted
    `outside` only makes the reported size a LOWER BOUND, which is stated
    wherever the number is printed.

      inside      winner is a bracket-boundary sub-path of request AND every
                  corresponding selector of the winner is CONTAINED in the
                  request's.
      outside     the literal path matches up to some bracket, and there the
                  two selectors are provably DISJOINT.
      undecidable everything else -- differing field paths, partial overlap
                  (v[2:1] vs v[1:0]), a request narrower than the winner, or
                  any selector that _agg_sig could not decide.
    """
    _rs, _ws = _agg_sig(request), _agg_sig(winner)
    if _rs is None or _ws is None:
        return "undecidable"
    _rt, _wt = _agg_tokens(_rs), _agg_tokens(_ws)
    if _rt is None or _wt is None:
        return "undecidable"
    _rtoks, _rtail = _rt
    _wtoks, _wtail = _wt
    if len(_wtoks) < len(_rtoks):
        return "undecidable"            # request deeper than the winner
    for _i, (_rtext, (_rlo, _rhi)) in enumerate(_rtoks):
        _wtext, (_wlo, _whi) = _wtoks[_i]
        if _rtext != _wtext:
            return "undecidable"        # different field path: not proven
        if _whi < _rlo or _wlo > _rhi:
            return "outside"            # provably disjoint bits
        if not (_rlo <= _wlo and _whi <= _rhi):
            return "undecidable"        # partial overlap: NOT distinct (S2)
    # every selector contained; the winner may carry a deeper tail/path
    _rest = _wtoks[len(_rtoks)][0] if len(_wtoks) > len(_rtoks) else _wtail
    if _rtail and not (_rest == _rtail or _rest.startswith(_rtail)):
        return "undecidable"
    return "inside"


# The classifier's OWN acceptance table (ruled: the instrument must not run
# without it passing). S1 rows pin the [N:N] collapse; the six S2 rows pin
# alias / containment / overlap as NOT-outside. The POSITIVE rows are what
# stop a classifier that answers "undecidable" to everything from passing
# vacuously -- the w13_foldneg lesson.
_AGG_SELFTEST_SIG = [
    ("v[2:2]", "v[2]"), ("tgt_sel[0][1-1:0]", "tgt_sel[0][0]"),
    ("v[1-1]", "v[0]"), ("r[1-1][0]", "r[0][0]"),
    ("acc[idx[0]]", None), ("acc[g]", None), ("x[1 +: 2]", None),
    ("x[2'd1]", None),
]
_AGG_SELFTEST_NOT_OUTSIDE = [
    ("v[2]", "v[2:2]"), ("x[0]", "x[0:0]"),          # ALIAS: same bit
    ("r[0]", "r[0][1]"), ("arr[0]", "arr[0].f"),     # CONTAINMENT
    ("v[1:0]", "v[0]"), ("v[2:1]", "v[1:0]"),        # OVERLAP
]
_AGG_SELFTEST_OUTSIDE = [
    ("v[1:0]", "v[3]"), ("r[0][0]", "r[1][0]"), ("v[0]", "v[1]"),
    ("v[1:0]", "v[3:2]"),
]


def _agg_selftest():
    """Fail LOUD before the instrument produces a single number."""
    if fo4_state._AGG_SELFTEST_DONE[0]:
        return
    bad = []
    for _k, _want in _AGG_SELFTEST_SIG:
        _got = _agg_sig(_k)
        if _got != _want:
            bad.append(f"_agg_sig({_k!r}) = {_got!r}, expected {_want!r}")
    for _a, _b in _AGG_SELFTEST_NOT_OUTSIDE:
        if _agg_relation(_a, _b) == "outside":
            bad.append(f"_agg_relation({_a!r}, {_b!r}) = 'outside' -- alias/"
                       f"containment/overlap is NOT provably outside (S2)")
    for _a, _b in _AGG_SELFTEST_OUTSIDE:
        if _agg_relation(_a, _b) != "outside":
            bad.append(f"_agg_relation({_a!r}, {_b!r}) = "
                       f"{_agg_relation(_a, _b)!r}, expected 'outside' -- "
                       f"a classifier that never proves 'outside' would pass "
                       f"the S2 rows vacuously and size residual (a) as zero")
    if bad:
        raise RuntimeError(
            "[AGG-REACH] classifier self-test FAILED; refusing to emit "
            "sizing numbers from a predicate that cannot be trusted. This is "
            "the same predicate S2 got wrong, so a bug here would manufacture "
            "phantom OUTSIDE counts. Failures:\n  " + "\n  ".join(bad))
    fo4_state._AGG_SELFTEST_DONE[0] = True


def _agg_note(site, request, winner, worst_d, best_inside_d, relation,
              inside_seen=False):
    """Book one aggregate resolution. LOG-ONLY: nothing here touches billing.
    Counts are NEVER capped (W10); only the printed samples are."""
    fo4_state._AGG_COUNTS[site][relation] += 1
    if relation != "outside":
        return
    # TRIAGE FIELD, and it matters: `outside` proves the winner is a
    # DIFFERENT element from the one read -- it does NOT prove an over-count,
    # because the winner may still sit in the read's transitive fan-in (a
    # non-unrolled `acc[g] = acc[g-1] | a` chain is exactly that: a read of
    # acc[3] winning on acc[0] is NOT inflated, acc[0] really is upstream).
    # The discriminator is whether a candidate the read PROVABLY DOES touch
    # was available and lost: then a lossy max was preferred over a covered
    # answer, which is the unambiguous sub-class.
    # (A first cut asked instead whether an EXACT key for the read existed.
    # That was wrong for precisely the family that matters: a RANGE request
    # folds to `v[1:0]`, which is never itself a key even though every bit it
    # covers is one -- it graded the strongest witness as weak.)
    fo4_state._AGG_RECORDS.append({
        "inside_candidate_available": bool(inside_seen),
        "site": site,
        "endpoint_cut": fo4_state._CUR_ROOT[0],
        "request": request,
        "winner": winner,
        "request_sig": _agg_sig(request),
        "winner_sig": _agg_sig(winner),
        "worst_d": round(worst_d, 4),
        "best_inside_d": round(best_inside_d, 4),
        "delta": round(worst_d - best_inside_d, 4),
    })


def _fold_brackets(name):
    """ITEM-1 (i)+(ii): fold ALL-LITERAL bracket arithmetic and collapse a
    single-bit part-select to a bit-select. `tgt_sel[0][1-1:0]` -> `[0:0]`
    -> `[0]`, which is the form the design actually REGISTERS. `+:` / `-:`
    indexed part-selects are never touched (their two halves are a base and
    a WIDTH, not two endpoints). Pure string transform -- no map access, no
    acceptance decision; the caller does both.

    PRECISION (adversarial review): rung (i) never evaluates a symbolic
    operand -- that is the W12-A family and stays verbatim. Rung (ii) is
    orthogonal to symbol-vs-literal and DOES apply to a symbolic endpoint
    pair: `[n:n]` -> `[n]`. That is deliberate and value-preserving (a
    part-select whose two endpoints are the SAME expression selects exactly
    the bit that the bit-select selects); the collapse fires only on
    TEXTUAL equality of the two sides, so `[n:m]` with n and m spelled
    differently is left alone even if they happen to be equal."""
    if not name or '[' not in name:
        return name

    def _item(p):
        p = p.strip()
        if '+:' in p or '-:' in p:
            return p                       # indexed part-select: leave alone
        if ':' in p:
            _l, _sep, _r = p.partition(':')
            if ':' in _r:
                return p                   # not a 2-part range: leave alone
            _lf = _fold_literal_int(_l)
            _rf = _fold_literal_int(_r)
            _l2 = _lf if _lf is not None else _l.strip()
            _r2 = _rf if _rf is not None else _r.strip()
            if _l2 == _r2:
                return _l2                 # (ii) [N:N] -> [N]
            return _l2 + ':' + _r2
        _f = _fold_literal_int(p)
        return _f if _f is not None else p

    def _repl(m):
        return '[' + ','.join(_item(x) for x in m.group(1).split(',')) + ']'

    return fo4_state._BRACKET_RE.sub(_repl, name)


def _strip_trailing_bracket_group(s):
    """Strip the final balanced `[...]` group from `s`, or return None."""
    if not s or not s.endswith(']'):
        return None
    depth = 0
    for idx in range(len(s) - 1, -1, -1):
        ch = s[idx]
        if ch == ']':
            depth += 1
        elif ch == '[':
            depth -= 1
            if depth == 0:
                return s[:idx] if idx > 0 else None
    return None


def _miss_rescue_nameform(name, global_signal_map):
    """ITEM-1 (ruled 2026-08-11): the 122 were NAME-FORM misses on COMPOSED
    instances -- the design registers `tgt_sel[0][0]` while the reader's
    text is `tgt_sel[0][1-1:0]`. Returns (key, status):
      'hit'      -- the folded name IS a registered key: rescued, walk it.
      'arrayrow' -- the folded name is a ROW of a registered array (only
                    `<cand>[...]` keys exist, e.g. `tgt_sel[1-1]` over
                    `tgt_sel[0][*]`). Row semantics is a SEPARATE question
                    per the ruling: counted named, never guessed (M4-P1b).
      'ambiguous'-- the raw and bracket-normalized forms fold to two
                    DIFFERENT registered keys; picking one is a guess.
      'nohit'    -- folded, nothing matches.
      'nofold'   -- nothing to fold.
    Membership in the map is the only acceptance test; nothing is ever
    fabricated, and a non-'hit' status keeps the pre-wave behaviour."""
    if not name or '[' not in name:
        return (None, "nofold")
    _skip = {name}
    _norm = _normalize_brackets(name)
    _skip.add(_norm)
    _cands = []
    for _n in (name, _norm):
        _f = _fold_brackets(_n)
        if _f and _f not in _skip and _f not in _cands:
            _cands.append(_f)
    if not _cands:
        return (None, "nofold")
    # "unique exact hit" taken literally: the raw name and its
    # bracket-normalized form can fold to two DIFFERENT registered keys, and
    # picking one of those would be a guess.
    _hits = [_c for _c in _cands if _c in global_signal_map]
    if len(_hits) > 1:
        return (None, "ambiguous")
    if _hits:
        return (_hits[0], "hit")
    _rows = fo4_state._MAP_ROW_PARENTS[0]
    if _rows is None:
        _rows = {k.rsplit('[', 1)[0] for k in global_signal_map if '[' in k}
        fo4_state._MAP_ROW_PARENTS[0] = _rows
    for _c in _cands:
        if _c in _rows:
            return (None, "arrayrow")
    return (None, "nohit")


def _miss_rescue_nx(name, global_signal_map):
    """W12-B (ruled): the Q side of a STRUCT-typed flop carries no key of
    its own -- only `<base>_nx.<field>` is registered -- so the walk could
    not recognise a legitimate flop-Q boundary and truncated instead of
    billing the FF launch. `<base>_nx<rest>` EXISTING is the proof that
    `<base><rest>` is that boundary, exactly as the `_dpin` rung already
    treats its own suffix. Returns the proving key or None. Membership in
    the map is the guard: nothing is fabricated."""
    if not name:
        return None
    # ADVERSARIAL-REVIEW FIX (confirmed defect): a `_nx` sibling is a
    # NAMING CONVENTION, not evidence of a register. Reviewer's repro: a
    # design with NO always_ff anywhere, `assign a_nx = b ^ 4'h5` and a
    # top input `a`, billed a fabricated 2.0 FF launch on `a`; and on the
    # standard `cur_q <= cur_nx` pair the heuristic fired on the COMB
    # `cur` while missing the genuine Q. So require STRUCTURAL proof of
    # flop-ness first -- _p1_is_ff_q resolves a real `_dpin` key through
    # the same probe ladder the QPIN classifier uses. The `_nx` key then
    # only says WHICH register; it never decides THAT it is one.
    if not _p1_is_ff_q(name, global_signal_map):
        return None
    _segs = name.split('.')
    # Longest prefix first so the innermost register wins. The bracket
    # split must be taken on the LAST SEGMENT of the head (the reviewer
    # found that splitting the whole head at its first bracket collapsed
    # every iteration onto the same outermost candidate, which is the one
    # the comment warns against).
    for _i in range(len(_segs), 0, -1):
        _head = '.'.join(_segs[:_i])
        _rest = name[len(_head):]
        _last = _segs[_i - 1]
        _lbase = _last.split('[', 1)[0]
        _lsel = _last[len(_lbase):]
        _cand = ('.'.join(_segs[:_i - 1] + [_lbase + "_nx" + _lsel])
                 + _rest)
        if _cand != name and _cand in global_signal_map:
            return _cand
    return None


def _miss_rescue_symbolic(name, global_signal_map):
    """W12-A (ruled, conservative): a loop body reads `x[n-1]` while the
    registration for the same array carries the UNDECREMENTED SYMBOLIC
    form `x[n]` (n is a loop variable with no single value, so this is
    NOT a folding problem). Strip the arithmetic off each bracket down to
    its leading identifier and accept the result ONLY if that exact key
    exists. A bracket with no leading identifier (a literal index) is
    left alone; zero matches keep the current behaviour. Returns the key
    or None -- never a fabricated one."""
    if not name or '[' not in name:
        return None
    import re as _re

    def _strip(m):
        # ADVERSARIAL-REVIEW FIX: the first cut took "the leading
        # identifier", which also rewrote x[n+1] (a FORWARD reference),
        # x[a+b], x[i*2], x[s.f], x[n?1:2] and x[HI:LO] (a part-select
        # turned into a bit-select) -- all of them a different bit or a
        # different element. Restrict to the RULED shape and nothing
        # else: an identifier minus a LITERAL offset, optionally with a
        # `:0` tail (`[n-1]`, `[w-1]`, `[g_idx-1:0]`).
        _txt = m.group(1)
        _m = _re.fullmatch(r"\s*([A-Za-z_]\w*)\s*-\s*\d+\s*(?::\s*0\s*)?",
                           _txt)
        if not _m:
            return '[' + _txt + ']'
        return '[' + _m.group(1) + ']'
    _cand = fo4_state._BRACKET_RE.sub(_strip, name)
    if _cand != name and _cand in global_signal_map:
        return _cand
    return None


def _other_subclass(name, global_signal_map):
    """ITEM-2 (c): name the old catch-all OTHER bucket. An unnamed class is
    the same silent-skip pattern the project keeps removing, so every miss
    that lands there is split by two cheap, decidable facts: does ANY key
    in the map carry this leaf (prefix/scope drift -- actionable), and is
    the reference hierarchical or bare. The leaf index is built ONCE per
    run (the per-miss alternative is an O(map) scan)."""
    idx = fo4_state._MAP_LEAF_INDEX[0]
    if idx is None:
        idx = {k.rsplit('.', 1)[-1].split('[')[0] for k in global_signal_map}
        fo4_state._MAP_LEAF_INDEX[0] = idx
    leaf = (name or "").rsplit('.', 1)[-1].split('[')[0]
    where = "leaf-elsewhere" if leaf in idx else "leaf-absent"
    shape = "hier" if "." in (name or "") else "bare"
    return f"other-{where}-{shape}"


def _miss_dump_common(name, global_signal_map):
    """Shared record skeleton for the LDE_MISS_DUMP roster. One shape for
    every outcome so the JSONL stays uniform for downstream tooling."""
    _nm = name or ""
    _norm = _normalize_brackets(_nm) if '[' in _nm else _nm
    _base = _nm.split('[', 1)[0]
    _leaf = _base.rsplit('.', 1)[-1]
    _near = []
    for _k in global_signal_map:
        if _k.rsplit('.', 1)[-1].split('[')[0] == _leaf:
            _near.append(_k)
            if len(_near) >= 8:
                break
    return {
        "name": _nm,
        "normalized": _norm,
        "base": _base,
        "leaf": _leaf,
        "scope": _nm.rsplit('.', 1)[0] if '.' in _nm else "",
        "endpoint_cut": fo4_state._CUR_ROOT[0],
        "same_leaf_keys": sorted(_near),
        "base_in_map": _base in global_signal_map,
        "norm_in_map": _norm in global_signal_map,
        "base_dpin_in_map": (_base + "_dpin") in global_signal_map,
    }


def _diag_record_rescue(kind, name, key, global_signal_map):
    """ITEM-3 (ruled 2026-08-11): close the residual I named at the end of
    W12 -- a RESCUED site left the truncation roster AND the MISS_DUMP, so
    the LOUD ledger went blind on exactly the sites a rescue can mis-bill
    (measured gap 214 - 183 = 31). Rescues are now written into the same
    dump under outcome='rescued', carrying the kind and the key that was
    accepted, so every accepted key is auditable by name."""
    if fo4_state._MISS_DUMP is None or global_signal_map is None:
        return
    _rec = _miss_dump_common(name, global_signal_map)
    _rec.update({"outcome": "rescued", "ladder": "", "reason": kind,
                 "accepted_key": key or "", "fold": ""})
    fo4_state._MISS_RECORDS.append(_rec)


def _note_rescue(kind, name, key, global_signal_map):
    """The ONE place a rescue is booked: dedupe, count, sample, dump.

    ADVERSARIAL-REVIEW FIX (confirmed defect). The first cut booked every
    VISIT. A truncation result is memoized, so it is booked once per NAME;
    the two loop-cut branches are deliberately NOT memoized (a loop verdict
    is path-dependent), so their sites were booked TWICE and the ledger
    over-counted -- measured on w13_nameform as `3 truncation + 2 rescued`
    = 5 against a pre-wave roster of 4, and on w12_nxq as 1 + 4 = 5 against
    4. Rescues are now deduped by (name, kind, key): a repeat visit to the
    same site under the same verdict is booked once, while a site that
    genuinely resolves DIFFERENTLY in two contexts still shows both,
    because that is a real signal and not a double count."""
    _seen = fo4_state._RESCUED_SEEN
    _k = (name or "", kind, key or "")
    if _k in _seen:
        return
    _seen.add(_k)
    _mf = fo4_state._DIAG_MISS_FIX
    _mf[kind] += 1
    if len(_mf["samples"]) < 20:
        _mf["samples"].append((kind, name, key))
    _diag_record_rescue(kind.replace("_", "-"), name, key, global_signal_map)


def _diag_record_outcome(outcome, name, ladder_cls=None,
                         global_signal_map=None, fold=""):
    """ITEM-2 (a)/(b): count what the walk actually DID at this leaf, as
    opposed to what the ladder heuristic guessed. 'truncation' is the only
    class that cuts a cone and therefore under-reports a total, so it also
    keeps a named roster (full name, scope, endpoint) for the LOUD line.
    W31(c): nothing is booked for a truncation inside the covering-write
    rung's floor sub-walk (_W31C_MUTE) -- it re-walks today's resolution
    only to compare against."""
    if _W31C_MUTE[0] and outcome == "truncation":
        return
    fo4_state._DIAG_MISS_OUTCOME[outcome] = \
        fo4_state._DIAG_MISS_OUTCOME.get(outcome, 0) + 1
    if outcome != "truncation":
        return
    _sub = ladder_cls or "?"
    if _sub == "OTHER" and global_signal_map is not None:
        _sub = _other_subclass(name, global_signal_map)
        fo4_state._DIAG_OTHER_SPLIT[_sub] = \
            fo4_state._DIAG_OTHER_SPLIT.get(_sub, 0) + 1
    _l = fo4_state._DIAG_TRUNC_LADDER
    _l[_sub] = _l.get(_sub, 0) + 1
    _nm = name or ""
    _scope = _nm.rsplit('.', 1)[0] if '.' in _nm else ""
    _sites = fo4_state._DIAG_TRUNC_SITES
    if len(_sites) < 40:
        _sites.append((_nm, _scope, fo4_state._CUR_ROOT[0], _sub))
    # W11 (opt-in): the FULL roster, uncapped and undeduped. Each record
    # carries the exact lookup string, its normalized form, the bracket-
    # stripped base, and the same-leaf keys that DO exist in the map --
    # i.e. the lookup-vs-registered-key diff, which is what identifies
    # the family. (Nothing here changes billing.)
    if fo4_state._MISS_DUMP is not None and global_signal_map is not None:
        _rec = _miss_dump_common(_nm, global_signal_map)
        # ITEM-1: `fold` names why the literal-fold rung did NOT rescue this
        # site (arrayrow / nohit / nofold), so the remaining name-form
        # families are sizeable straight out of the dump.
        _rec.update({"outcome": outcome, "ladder": ladder_cls or "",
                     "reason": _sub, "accepted_key": "", "fold": fold or ""})
        fo4_state._MISS_RECORDS.append(_rec)


def _diag_record_migration(old_cls, new_cls):
    """[DIAG] log-only: (old_class -> new_class) migration counter. Row sums per
    old class reproduce the delta-baseline (pre-refinement) counts, keeping the
    real-design numbers comparable across classifier versions."""
    _mig = fo4_state._DIAG_MISS_MIGRATION
    _mig[(old_cls, new_cls)] = _mig.get((old_cls, new_cls), 0) + 1


def _classify_miss_old(name):
    """Delta-baseline classifier (d5a38ac), kept verbatim for the migration
    table only. Precedence: INPUT_PORT > NAMEFORM > STARTPOINT > OTHER."""
    _leaf = name.rsplit('.', 1)[-1].split('[')[0]
    if _leaf and _leaf in fo4_state._INPUT_PORT_LEAVES and _leaf not in fo4_state._TOP_INPUT_LEAVES:
        return "INPUT_PORT"
    if fo4_state._NAMEFORM_RE.search(name):
        return "NAMEFORM"
    if _leaf and _leaf in fo4_state._TOP_INPUT_LEAVES:
        return "STARTPOINT"
    return "OTHER"


def _qpin_probe_candidates(name):
    """EPSILON R2/R3 name forms whose _dpin flop key the raw probe cannot see:
    the raw name, its bracket-normalized form, and both again after stripping a
    trailing struct-field path (segments after the last ']', or one trailing
    dotted segment for unbracketed struct-flop reads)."""
    cands = [name]
    if '[' in name:
        _norm = _normalize_brackets(name)
        if _norm != name:
            cands.append(_norm)
    _rb = name.rfind(']')
    if _rb >= 0:
        if '.' in name[_rb:]:
            _base = name[:_rb + 1]
            cands.append(_base)
            _bn = _normalize_brackets(_base)
            if _bn != _base:
                cands.append(_bn)
    elif '.' in name:
        cands.append(name.rsplit('.', 1)[0])
    return cands


# W8-W1: operators whose FO4 model actually scales with width. A defaulted
# width on anything outside this set cannot move a number (`&`/`|` are flat
# 1.0, `^` flat 1.6, mux flat 1.7) -- keeping the LOUD line to this subset is
# what stops ~400 harmless corpus sites from drowning the signal.
_WIDTH_SENSITIVE_OPS = frozenset((
    "+", "-", "*", "/", "%", "<<", ">>", "<<<", ">>>",
    "==", "!=", "===", "!==", "==?", "!=?", "<", ">", "<=", ">=",
))


def _r2_norm_operand(nm):
    """W8-W R2b: strip, inside every bracket, prefixes that match the
    operand's own scope chain (prefix_identifiers prefixes params INSIDE
    selector brackets -- the E1 dump corruption). Pure string transform,
    no pinned helper involved. Returns (normalized, base, select_text)."""
    base = nm.split("[", 1)[0]
    parts = base.split(".")
    prefixes = [".".join(parts[:k]) + "."
                for k in range(len(parts) - 1, 0, -1)]
    out, buf, depth = [], [], 0
    for ch in nm:
        if ch == "[":
            depth += 1
            (out if depth == 1 else buf).append(ch)
            continue
        if ch == "]":
            depth -= 1
            if depth < 0:
                return nm, base, nm[len(base):]
            if depth == 0:
                content = "".join(buf)
                for _p in prefixes:
                    content = content.replace(_p, "")
                out.append(content)
                out.append(ch)
                buf = []
            else:
                buf.append(ch)
            continue
        (buf if depth >= 1 else out).append(ch)
    if depth != 0:
        return nm, base, nm[len(base):]
    norm = "".join(out)
    nbase = norm.split("[", 1)[0]
    return norm, nbase, norm[len(nbase):]


def _r3_sel_width(sel_text, mod):
    """Width of one bracket-select TEXT: int for ranges/+:N/-:N (bounds via
    the module's elaborated params, then the global scalar table), None for
    a single index, 'UNEVAL' when bounds do not evaluate."""
    pm = dict(_uncollided_global_params() or {})
    pm.update(fo4_state._R3_PARAMS.get("<packages>", {}))
    pm.update(fo4_state._R3_PARAMS.get(mod, {}))
    # W23-C (ledger 45.0 part C): layer the CURRENT instance's ELABORATED
    # parameters (header + body localparams alike) over the module-default
    # table above -- an instance override wins where the syntax-default
    # text fold left the name unresolved or silently folded the default.
    # fo4_state._R3_INST[0] is set by _r3_resolve from the SAME instance
    # prefix this sel_text's operand was scoped under; '' / no injected
    # service / no elaborator map means no overlay (unchanged behavior).
    st = sel_text.strip()
    if fo4_state._R3_INST[0]:
        # prefix_identifiers prepends the instance path onto EVERY
        # identifier in an RHS subtree, including ones inside a bracket
        # select ('WP' -> 'top.u16.WP') -- strip it so a bare-name lookup
        # (either table) matches. A no-op when st carries no such prefix.
        st = st.replace(fo4_state._R3_INST[0] + ".", "")
    _ovs = ()
    if fo4_state._R3_INST[0] and fo4_state._R3_ELABMAP[0] is not None:
        if _inst_all_params_svc is not None:
            _ovs = _inst_all_params_svc(fo4_state._R3_INST[0], fo4_state._R3_ELABMAP[0]) or ()
        elif _inst_params_svc is not None:
            _ov0 = _inst_params_svc(fo4_state._R3_INST[0], fo4_state._R3_ELABMAP[0])
            _ovs = (_ov0,) if _ov0 else ()
    if len(_ovs) > 1:
        _rk = tuple(sorted(set(fo4_state._IDENT_RE.findall(st))))
        if _rk:
            _seen_ov = set()
            _dedup_ovs = []
            for _ovi in _ovs:
                _ok = tuple(_ovi.get(k) for k in _rk)
                if _ok not in _seen_ov:
                    _seen_ov.add(_ok)
                    _dedup_ovs.append(_ovi)
            _ovs = tuple(_dedup_ovs)
        else:
            _ovs = _ovs[:1]
    _ov_pms = []
    if _ovs:
        for _ovi in _ovs:
            _pmi = dict(pm)
            _pmi.update(_ovi)
            _ov_pms.append((_ovi, _pmi))
    else:
        _ov_pms.append((None, pm))
    if "+:" in st or "-:" in st:
        _bt = st.split("+:" if "+:" in st else "-:")[1]
        _best_n = None
        _best_ov = None
        for _ovi, _pmi in _ov_pms:
            _n = _r3_eval(_bt, _pmi)
            if _n is not None and (_best_n is None or _n > _best_n):
                _best_n = _n
                _best_ov = _ovi
        # W25-C (ledger 47.2 part C): census reference recording -- `mod`
        # is already this function's formal parameter, so no extra lookup
        # is needed.
        fo4_state._census_record_ref(
            fo4_state._PARAM_REF_WIDTH, "sel-width", mod, _bt, _best_n is None)
        if _best_n is not None:
            # W24-C (hygiene C.i): census-mark by name, only the
            # identifiers THIS successful eval actually consumed FROM the
            # overlay (never the module-default table above).
            fo4_state._census_mark_overlay(_best_ov, fo4_state._R3_INST[0],
                                            fo4_state._IDENT_RE.findall(_bt))
        return _best_n if _best_n is not None else "UNEVAL"
    if ":" in st:
        a_t, b_t = st.split(":", 1)
        _best_w = None
        _best_ov = None
        _any_a = False
        _any_b = False
        for _ovi, _pmi in _ov_pms:
            _a = _r3_eval(a_t, _pmi)
            _b = _r3_eval(b_t, _pmi)
            if _a is not None:
                _any_a = True
            if _b is not None:
                _any_b = True
            if _a is not None and _b is not None:
                _w = abs(_a - _b) + 1
                if _best_w is None or _w > _best_w:
                    _best_w = _w
                    _best_ov = _ovi
        _pair_unres = (_best_w is None and _any_a and _any_b)
        fo4_state._census_record_ref(
            fo4_state._PARAM_REF_WIDTH, "sel-width", mod, a_t, not _any_a or _pair_unres)
        fo4_state._census_record_ref(
            fo4_state._PARAM_REF_WIDTH, "sel-width", mod, b_t, not _any_b or _pair_unres)
        if _best_w is None:
            return "UNEVAL"
        fo4_state._census_mark_overlay(
            _best_ov, fo4_state._R3_INST[0],
            fo4_state._IDENT_RE.findall(a_t) + fo4_state._IDENT_RE.findall(b_t))
        return _best_w
    return None


def _r3_lookup_type(tname, mod):
    """_R3_TYPES entry for tname: module scope first, then <packages>."""
    if not tname:
        return None
    for sc in (mod, "<packages>"):
        if not sc:
            continue
        t = fo4_state._R3_TYPES.get(sc, {}).get(tname)
        if t is not None:
            return t
    return None


def _r3_type_width(tname, mod, depth=0):
    """Effective packed width of a NAMED type (alias chains followed,
    struct = sum of members, union = max). None when anything in the
    chain does not resolve (never-guess)."""
    if depth > 8:
        return None
    t = _r3_lookup_type(tname, mod)
    if t is None:
        return None
    if t.get("upd"):
        return None       # typedef'd unpacked array: total is unknowable
    k = t.get("k")
    if k == "alias":
        base_w = 1
        if t.get("base"):
            base_w = _r3_type_width(t["base"], mod, depth + 1)
            if base_w is None:
                return None
        dims = t.get("dims")
        if dims is None:
            return None
        w = base_w
        for x in dims:
            w *= x
        return w
    if k in ("struct", "union"):
        total, mx = 0, 0
        for me in t.get("members", {}).values():
            mw = _r3_entry_width(me, mod, depth + 1)
            if mw is None:
                return None
            total += mw
            mx = max(mx, mw)
        base_w = mx if k == "union" else total
        if "dims" in t:
            dims = t["dims"]
            if dims is None:
                return None
            for x in dims:
                base_w *= x
        return base_w
    return None                    # "conflict" sentinel


def _r3_entry_width(entry, mod, depth=0):
    """Effective packed width of a (dims, upd, tname) entry. An unpacked
    dimension makes the TOTAL unknowable (only the dim COUNT is stored),
    so upd > 0 resolves to None here."""
    dims, upd, tname = entry
    if depth > 8 or dims is None or upd > 0:
        return None
    w = 1
    if tname is not None:
        tw = _r3_type_width(tname, mod, depth + 1)
        if tw is None:
            return None
        w = tw
    for x in dims:
        w *= x
    return w


def _r3_materialize(state, mod):
    """Expand ALIAS levels of state's type into indexable dims. R3c: a
    typedef's OWN unpacked dims (`typedef ctl_t ctl_arr_t[4]`) transfer
    into the state's upd -- both for alias levels and for a struct/union
    typedef reached at the end (the S1 over-indexed death). None when an
    alias level does not resolve."""
    dims, upd, tname = state
    depth = 0
    while (not dims) and upd == 0 and tname is not None and depth < 8:
        t = _r3_lookup_type(tname, mod)
        if t is None:
            break
        if t.get("k") != "alias":
            upd = t.get("upd", 0)     # struct/union typedef'd as an array
            break
        adims = t.get("dims")
        if adims is None:
            return None
        dims = list(adims)
        upd = t.get("upd", 0)
        tname = t.get("base")
        depth += 1
    return (dims, upd, tname)


def _r3_to_struct(tname, mod):
    """Follow dimension-free alias levels to a struct/union type entry,
    else None. A type level carrying its own unpacked dims cannot be
    descended without an index."""
    depth = 0
    while depth < 8:
        t = _r3_lookup_type(tname, mod)
        if t is None or t.get("upd"):
            return None
        k = t.get("k")
        if k in ("struct", "union"):
            return t
        if k == "alias" and not t.get("dims") and t.get("base"):
            tname = t["base"]
            depth += 1
            continue
        return None
    return None


def _r3_consume_index(dims, upd, tname, mod):
    """One single-index consumption step (materializing alias/typedef
    dims on demand). -> (dims, upd, tname, None) or (None,)*3+(reason,)."""
    if upd == 0 and not dims:
        mat = _r3_materialize((dims, upd, tname), mod)
        if mat is None:
            return None, None, None, "dims-unresolved"
        dims, upd, tname = list(mat[0]), mat[1], mat[2]
    if upd > 0:
        return dims, upd - 1, tname, None
    if dims:
        return dims[1:], upd, tname, None
    return None, None, None, "over-indexed"


def _r3_apply_indexes(state, sels, mod):
    """Consume INDEX selects mid-chain (unpacked dims first, then packed,
    alias dims materialized on demand). Range selects are unruled before
    a member step. -> (state, None) or (None, reason)."""
    dims, upd, tname = state
    if dims is None:
        return None, "dims-unresolved"
    dims = list(dims)
    for st in sels:
        sw = _r3_sel_width(st, mod)
        if sw == "UNEVAL":
            return None, "select-unresolved"
        if isinstance(sw, int):
            return None, "range-mid-chain"
        dims, upd, tname, reason = _r3_consume_index(dims, upd, tname, mod)
        if reason is not None:
            return None, reason
    return (dims, upd, tname), None


def _r3_apply(state, sels, mod):
    """Terminal width of state after its selects: a RANGE/+:N select is
    exact and final; indexes consume dims. -> (width, None) or
    (None, reason)."""
    dims, upd, tname = state
    if dims is None:
        return None, "dims-unresolved"
    dims = list(dims)
    for st in sels:
        sw = _r3_sel_width(st, mod)
        if sw == "UNEVAL":
            return None, "select-unresolved"
        if isinstance(sw, int):
            return sw, None
        dims, upd, tname, reason = _r3_consume_index(dims, upd, tname, mod)
        if reason is not None:
            return None, reason
    if upd > 0:
        return None, "unpacked-array-read"
    w = _r3_entry_width((tuple(dims), 0, tname), mod)
    if w is None:
        return None, "type-unresolved"
    return w, None


def _r3_chain_from(state, data, mod):
    """Descend a DATA-segment chain [(name, [sels])...] from an already-
    resolved base state: per-segment select consumption, struct-member
    descent. -> (width, None) or (None, reason)."""
    idx = 0
    while True:
        sels = data[idx][1]
        if idx == len(data) - 1:
            return _r3_apply(state, sels, mod)
        state, reason = _r3_apply_indexes(state, sels, mod)
        if state is None:
            return None, reason
        dims, upd, tname = state
        if upd > 0:
            return None, "member-of-unpacked"
        if dims:
            return None, "member-of-packed-array"
        t = _r3_to_struct(tname, mod)
        if t is None:
            return None, "member-not-in-type" if tname else "type-unresolved"
        idx += 1
        member = t.get("members", {}).get(data[idx][0])
        if member is None:
            return None, "member-not-in-type"
        state = (member[0], member[1], member[2])


def _r3_chain(mod, data):
    """Resolve a DATA-segment chain in module scope: base DECLARATION,
    then _r3_chain_from. -> (width, None) or (None, reason)."""
    entry = fo4_state._R3_DECL.get(mod, {}).get(data[0][0])
    if entry is None:
        return None, "base-not-found"
    if entry == "__CONFLICT__":
        return None, "module-decl-conflict"
    return _r3_chain_from((entry[0], entry[1], entry[2]), data, mod)


def _r3_member_chain(data):
    """R3c S2: resolve a dotted chain whose BASE is itself a struct
    MEMBER (the dropped-formal residue, e.g. enc.reenc_opc): every
    global candidate for the base descends the full chain in its HOME
    scope; a single resolved width wins (never-guess).
    -> (width>1, None) or (None, reason)."""
    cands = fo4_state._R3_MEMBER.get(data[0][0])
    if not cands:
        return None, "member-chain-no-candidate"
    ws = set()
    for (dims, upd, tname, home) in cands:
        w, _r = _r3_chain_from((dims, upd, tname), data, home)
        if w is None:
            return None, "member-chain-unresolvable"
        ws.add(w)
    if len(ws) != 1:
        return None, "member-chain-conflict"
    w = ws.pop()
    return (w, None) if w > 1 else (None, "member-chain-declared-1b")


def _r3_1b_reason(parsed, mod, home=None):
    """R3-E: a width-1 verdict is only 'declared-1b' when the SOURCE says
    one bit -- a scalar declaration, a literal [n:n] range, or an index
    select into a vector (an element is one bit by construction). When the
    1 was COMPUTED from an expression range (parameters, arithmetic,
    $clog2 ...) it gets its own reason and is reported LOUD: conflating
    "genuinely one bit" with "my arithmetic landed on 1" is exactly the
    silent-skip failure mode this project has been removing."""
    import re as _re
    _indexed = False
    for _leaf, sels in parsed:
        for st in sels:
            if ":" in (st or "") or "+:" in (st or "") or "-:" in (st or ""):
                # A range whose bounds are not plain integers was COMPUTED.
                if not _re.fullmatch(r"[\d\s:]+", st or ""):
                    return "computed-1b-from-expr-range"
            else:
                _indexed = True
    if _indexed:
        # An INDEX select into a vector yields one bit BY CONSTRUCTION --
        # `num_nx[NEnt]` is the ruled example of a correct declared-1b,
        # however the declaration's own bounds were written.
        return "declared-1b"
    scope = home if home is not None else mod
    if scope and fo4_state._R3_EXPRDIM.get((scope, parsed[0][0])):
        return "computed-1b-from-expr-range"
    return "declared-1b"


def _r3_note_computed_1b(operand, reason, mod):
    """Roster the LOUD class so cli can name every site (uncapped operand
    text -- the 60-char sample truncation hid exactly this evidence once)."""
    if reason != "computed-1b-from-expr-range":
        return
    _c = fo4_state._DIAG_R3["computed1b"]
    if len(_c) < 40:
        _c.append((operand, mod or "(scope unresolved)"))


def _r3_unique(cands, sels, which):
    """Width via a GLOBAL uniqueness table (bare-name / struct-member).
    Uniqueness is judged on the RESOLVED widths, each candidate resolved
    in its HOME scope -- two textually different declarations that agree
    on width still count as unique. -> (width>1, None) or (None, reason)."""
    if not cands:
        return None, which + "-no-candidate"
    ws = set()
    for (dims, upd, tname, home) in cands:
        w, _r = _r3_apply((dims, upd, tname), sels, home)
        if w is None:
            return None, which + "-unresolvable"
        ws.add(w)
    if len(ws) != 1:
        return None, which + "-conflict"
    w = ws.pop()
    if w > 1:
        return w, None
    _home = next(iter(cands))[3] if cands else None
    _leaf = None
    for (_d, _u, _t, _h) in cands:
        _home = _h
        break
    _r = _r3_1b_reason([("", sels)], None, _home)
    return None, which + "-" + _r


def _r3_scope_module():
    """Defining module of the CURRENT endpoint (its instance-path prefix
    walked through inst_map) -- the scope a BARE operand belongs to, per
    the endpoint-scope rule R2's dump/joiner validated. '' = unknown."""
    cur = fo4_state._R3_TOP[0]
    if not cur:
        return ""
    segs = [x.split("[", 1)[0]
            for x in fo4_state._R3_SCOPE[0].split(".") if x]
    if segs and segs[0] == cur:
        segs = segs[1:]
    for sg in segs:
        nxt = None
        for _inst in fo4_state._R3_INSTMAP.get(cur, []):
            if _inst.get("name") == sg:
                nxt = _inst.get("type")
                break
        if nxt is None:
            return ""
        cur = nxt
    return cur


def _r3_resolve(full_name):
    """-> (width, kind, None) or (None, None, reason)."""
    if not full_name:
        return None, None, "empty-operand"
    norm, _base, _sel = _r2_norm_operand(full_name)
    segs, buf, depth = [], [], 0
    for ch in norm:
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
        if ch == "." and depth == 0:
            segs.append("".join(buf))
            buf = []
        else:
            buf.append(ch)
    if buf:
        segs.append("".join(buf))
    if not segs:
        return None, None, "empty-operand"
    import re as _re
    parsed = []
    for sg in segs:
        m = _re.match(r"(\w+)", sg)
        if not m:
            return None, None, "unparsed-segment"
        sels = []
        pos = m.end()
        slen = len(sg)
        while pos < slen:
            if sg[pos] != "[":
                return None, None, "unparsed-segment"
            depth = 1
            start = pos + 1
            pos += 1
            while pos < slen and depth > 0:
                if sg[pos] == "[":
                    depth += 1
                elif sg[pos] == "]":
                    depth -= 1
                pos += 1
            if depth != 0:
                return None, None, "unparsed-segment"
            sels.append(sg[start:pos - 1])
        parsed.append((m.group(1), sels))
    # Phase A: greedily consume an instance-path prefix (the LAST segment
    # is always data). R3b: a walk miss no longer aborts -- the remaining
    # segments are retried as a DATA chain in the best-known module.
    top = fo4_state._R3_TOP[0]
    cur, i = top, 0
    if len(parsed) > 1 and parsed[0][0] == top:
        i = 1
    while i < len(parsed) - 1:
        nxt = None
        for _inst in fo4_state._R3_INSTMAP.get(cur, []):
            if _inst.get("name") == parsed[i][0]:
                nxt = _inst.get("type")
                break
        if nxt is None:
            break
        cur = nxt
        i += 1
    if i > 0:
        mod, kind0 = cur, "scoped"
        # W23-C: the instance-path PREFIX just walked (NAME segments only,
        # indices dropped -- same normalization _R3_SCOPE below uses),
        # absolute from the design top exactly like elab_inst_map's keys.
        fo4_state._R3_INST[0] = ".".join(sg[0] for sg in parsed[:i])
    else:
        mod, kind0 = _r3_scope_module(), "endpoint-scoped"
        # W23-C: a BARE operand belongs to the endpoint's own instance --
        # _R3_SCOPE[0] is already that absolute, index-stripped prefix.
        fo4_state._R3_INST[0] = fo4_state._R3_SCOPE[0]
    data = parsed[i:]
    if mod:
        w, reason = _r3_chain(mod, data)
        if w is not None and w > 1:
            return w, kind0, None
        if w is not None:
            reason = _r3_1b_reason(data, mod)
            _r3_note_computed_1b(norm, reason, mod)
    else:
        reason = "module-unresolved"
    # R3c S2 leg (a): package-scoped declarations -- FORMALS of PACKAGE
    # functions land in _R3_DECL["<packages>"] (package-function formal parameters), a
    # scope the module chain never consulted. Deterministic, collision-
    # poisoned namespace: not a guess.
    wp, rp = _r3_chain("<packages>", data)
    if wp is not None and wp > 1:
        return wp, "package-scoped", None
    # Global fallbacks (v1 ladder, now type-aware and home-scoped).
    if len(parsed) == 1:
        w2, r2 = _r3_unique(fo4_state._R3_GLOBAL.get(parsed[0][0]),
                            parsed[0][1], "bare")
        if w2 is not None:
            return w2, "bare-unique", None
    else:
        r2 = None
    lf, lsels = parsed[-1]
    w3, r3 = _r3_unique(fo4_state._R3_MEMBER.get(lf), lsels, "member")
    if w3 is not None:
        return w3, "member-unique", None
    # R3c S2 leg (b): the chain's BASE resolved as a UNIQUE-width struct
    # member (the dropped-formal residue enc.reenc_opc).
    if len(parsed) > 1:
        w4, r4 = _r3_member_chain(data)
        if w4 is not None:
            return w4, "member-chain", None
    else:
        r4 = None
    return None, None, reason or r2 or r3 or r4


def _w2_sized_literal_width(node):
    """W-2: size of a sized literal that IS one whole direct operand
    (`x == 2'd1` -> 2). SV max-of-operands semantics make that size a
    LOWER BOUND on the operation width: UP versus the width-1 default,
    never above truth. STRUCTURAL on purpose (adversarial-review fix):
    a whole-subtree text scan leaked SELF-DETERMINED literals -- index
    bounds (`x[2'd1]`), replication counts, shift amounts -- which do
    NOT widen the operation. Only the direct left/right operands are
    inspected, each stripped of outer parens, and only a FULL-match
    sized literal counts. Local token-text only (no pinned helpers)."""
    import re as _re
    best = 0
    for side in ("left", "right"):
        txt = (_r3_expr_text(node.get(side)) or "").strip()
        while txt.startswith("(") and txt.endswith(")"):
            txt = txt[1:-1].strip()
        m = _re.fullmatch(r"(\d+)\s*'\s*[sS]?[dDhHbBoO]\s*"
                          r"[0-9a-fA-F_xzXZ?]+", txt)
        if m:
            best = max(best, int(m.group(1)))
    return best if best > 1 else None


def _w19_enum_const_name(n):
    """W19 item 3: the normalized text of a direct operand that is a bare
    or scoped NAME (parens unwrapped). Local token-text only -- calls no
    pinned hotspot helper (same discipline as _w2_sized_literal_width)."""
    while isinstance(n, dict) and n.get("kind") == "ParenthesizedExpression":
        n = n.get("expression") or n.get("expr")
    if not isinstance(n, dict):
        return None
    if n.get("kind") not in ("IdentifierName", "ScopedName"):
        return None
    # RAW text: '::' is the discriminator between a genuinely
    # package-SCOPED reference and a dotted hierarchical read (W19c
    # verifier F1: an INSTANCE named like a package makes the two
    # indistinguishable after normalization -- 'p1.kGo' the hierarchical
    # field read leaked the enum width). Keep the raw form.
    txt = (_r3_expr_text(n) or "").strip()
    return txt or None


def _w19_decl_leaf_blocklist():
    """Lazy union of every leaf name declared as a SIGNAL in any module's
    R3 decl table. The BARE enum-member key must never fire for a name
    that is also a declared signal anywhere in the corpus -- the bugb
    genvar-collision lesson (a global leaf-set matching a bare name
    misclassified real signals). Built once per run, invalidated by the
    run-state reset (the cache lives beside the tables it derives from)."""
    bl = fo4_state.__dict__.get("_W19_DECL_LEAVES")
    if bl is None:
        bl = set()
        for _m in fo4_state._R3_DECL.values():
            if isinstance(_m, dict):
                bl.update(_m.keys())
        # W19 review fix (BLOCKING): parameters/localparams join the
        # blocklist -- a same-named param must never inherit a foreign
        # enum's base width (measured over-bill above SV truth).
        bl.update(fo4_state._W19_PARAM_LEAVES)
        fo4_state._W19_DECL_LEAVES = bl
    return bl


def _w19_enum_lookup(n):
    """-> the registered enum-member width (int) or None. Exact scoped
    key first (collision-safe: the full dotted text must match); the
    BARE leaf only under TWO never-guess guards -- the table's own
    width-conflict marker AND the declared-signal blocklist above."""
    txt = _w19_enum_const_name(n)
    if not txt:
        return None
    tab = fo4_state._ENUM_MEMBER_W
    if "::" in txt:
        # GENUINELY SCOPED reference (the '::' is preserved from the raw
        # token text; the walker's dotted module-path prefix may precede
        # it -- measured 't5_a.t5_pkg::kCollide'). The <pkg>::<member>
        # pair around the LAST '::' is the exact key; explicit scoping
        # needs no blocklist. A dotted-only text NEVER takes this
        # channel (W19c verifier F1: 'p1.kGo' the hierarchical FIELD
        # read of an instance named like a package must not match).
        _pre, _mem = txt.rsplit("::", 1)
        _scope = _pre.split(".")[-1]
        w = tab.get(f"{_scope}.{_mem}")
        if isinstance(w, int):
            return w
        leaf = _mem
    elif "." in txt:
        leaf = txt.rsplit(".", 1)[1]
    else:
        leaf = txt
    w = tab.get(leaf)
    if isinstance(w, int) and leaf not in _w19_decl_leaf_blocklist():
        return w
    return None


def _w19_is_enum_const(n):
    """W19 item 3 (ruled): scoped/imported enum members ARE constants.
    The bare form already classified const via the param-leaf index; the
    scoped/dotted form walked as a signal, was width-probed, defaulted,
    and defaulted to 1-bit width. Additive-only:
    can only turn a not-recognized constant INTO a constant."""
    return _w19_enum_lookup(n) is not None


def _w19_enum_const_width(n):
    """W19 item 3: the enum base width as the operation-width floor --
    the W-2 analogue for enum constants. SV max-of-operands semantics
    make the member's self-determined width (its enum's base width) a
    LOWER BOUND on the comparison width: UP versus the width-1 default,
    never above truth. Widths <= 1 return None (no useful floor)."""
    w = _w19_enum_lookup(n)
    return w if isinstance(w, int) and w > 1 else None


def _w4_walk_signal(name, node, ctx, depth, _w27_framed=False):
    """W-4b: descend into another signal's RHS with the CURRENT
    assignment target set to that signal (exact -- the caller already
    holds the name). Restored on the way out, including on the
    AstDepthError / _SignalTimeout unwind.

    W24-B (ledger 46.1b) walked-key memo: every caller of this function
    pushes `name` onto ctx.current_path before calling and discards it
    after (the identifier branch's exact-key / prefix / array-base-strip /
    enum-fallback / struct-member-children / nameform / symbolic routes,
    the DynSel base + enumerated-sibling walks, and _aggregate_elem_max's
    per-element walk -- all 10 call sites the B1 audit named), so `name`'s
    own evaluation is exactly the isolated subtree calculate_tree_delay
    walks here. Memoizing it under ctx.wmemo (a SEPARATE namespace from
    ctx.memo: keyed by the WALKED signal, not the READ spelling) catches
    reuse ACROSS different read spellings that resolve to the same
    underlying signal (two struct-field reads of the same prefix instance,
    two array readers landing on the same enum-fallback sibling, ...) --
    something a read-spelling-keyed memo alone cannot see. An isolated
    _TAINT_STACK frame is pushed around the call so the wmemo entry's E/N
    reflect only what THIS walk tested; it is unconditionally merged into
    the caller's frame in the finally (same discipline as the wrapper
    below), and the wmemo write -- using the isolated frame explicitly,
    since by then the caller's (already-merged) frame is back on top --
    only runs when the call returned normally.

    W28-M1 P1 (armed only): a wmemo hit IS this call's result, so the call
    is an evaluation and runs inside its own W27 evaluation frame (the
    frame re-enters it with `_w27_framed=True`); its wmemo rejection is
    judged against what it returns.

    W28-M2/M3 (armed only): the walk also gets its own M2 frame (route 0,
    never counted: it gives the wmemo entry its own site bit) and shadow
    frame, both closed after the wmemo store."""
    if _W27_AGREE_ON and not _w27_framed:
        return _w27_eval_frame(_w4_walk_signal, name, node, ctx, depth, True)
    fo4_state._W22["w4_calls"] += 1
    if _W31_LP_KEYS and name in _W31_LP_KEYS:
        _w31_lp_read(name)
    if _W31_UM_KEYS and name in _W31_UM_KEYS:
        _w31_um_read(name)
    _seq_susp = _suspend_seq_self(ctx)
    try:
        _prev = fo4_state._W4_LHS[0]
        _prev_root = fo4_state._W4_RHS_ROOT[0]
        fo4_state._W4_LHS[0] = name or ""
        fo4_state._W4_RHS_ROOT[0] = node
        if name:
            _hit = _memo_lookup(ctx.wmemo, name, ctx.current_path, depth)
            if _hit is not None:
                if _W30_BOOKL[0]: _w30x_hit(name, depth)
                fo4_state._W4_LHS[0] = _prev
                fo4_state._W4_RHS_ROOT[0] = _prev_root
                return _hit
        if _M23_ON:
            _m23f = _m23_open_w4()
        fo4_state._TAINT_STACK.append([set(), set(), False, 0])
        _dt = fo4_state._DYN_TRACKER[0]
        if _dt is not None:
            _dt.push_frame()
        _entered_w31b = False
        _lhs_tok_fr = _swap_w4_lhs_tok(ctx, name, node)
        try:
            result = _w4_scc_dispatch(name, node, ctx, depth) if name else None
            if result is None:
                # W31(c): a key of an eligible 2-D base is an ANCESTOR while its own
                # RHS is walked (the covering-write rung refuses it: a real cycle).
                if _W31B_KEYS and name in _W31B_KEYS:
                    _w31b_enter(name, ctx)
                    _entered_w31b = True
                result = calculate_tree_delay(node, ctx, depth, _ctx_signed=True)
        except BaseException:
            if _M23_ON:
                _m23_abort(_m23f)
            raise
        finally:
            _restore_w4_lhs_tok(ctx, _lhs_tok_fr)
            if _entered_w31b:
                _w31b_exit(ctx)
            _dyn_frame = _dt.pop_frame() if _dt is not None else None
            _frame = fo4_state._TAINT_STACK.pop()
            if fo4_state._TAINT_STACK:
                fo4_state._TAINT_STACK[-1][0] |= _frame[0]
                if _W27_AGREE_ON:
                    _w27_merge(fo4_state._TAINT_STACK[-1], _frame[1])
                else:
                    fo4_state._TAINT_STACK[-1][1] |= _frame[1]
                fo4_state._TAINT_STACK[-1][2] = fo4_state._TAINT_STACK[-1][2] or _frame[2]
                fo4_state._TAINT_STACK[-1][3] = max(fo4_state._TAINT_STACK[-1][3], _frame[3])
            fo4_state._W4_LHS[0] = _prev
            fo4_state._W4_RHS_ROOT[0] = _prev_root
        if name and result[1]:
            result = (result[0], _tag_walk_sig(result[1], name))
        if _M23_ON:
            _m3fr = _m3_pop_merge(result) if _M3_ON else None
            if name:
                _memo_store_x(ctx.wmemo, name, result, ctx.current_path, depth,
                              frame=_frame, m3_fr=_m3fr, dyn_frame=_dyn_frame)
            if _m23f is not None:
                _m2_close(_m23f, False)
            return result
        if name:
            _memo_store_x(ctx.wmemo, name, result, ctx.current_path, depth,
                          frame=_frame, dyn_frame=_dyn_frame)
        return result
    finally:
        _resume_seq_self(ctx, _seq_susp)


def _w4_shift_data_width(node, l_w, l_const, l_defaulted):
    """W-4 (T4, ruled): the width that feeds a shift's C7 barrel model
    is the DATA operand's (left), never the AMOUNT's. Ladder: MEASURED
    left width (a DEFAULTED probe is NOT a measurement -- adversarial-
    review finding 2 -- it falls through to the declaration rung) ->
    sized-literal const data (33'd1 << idx: the decoder idiom; size>1
    only, and the CALLER clamps it to max(size, old) -- SV 11.6.1
    context widening means a lexically narrow literal must never LOWER
    the billing, review finding 1) -> R3 declaration fallback on the
    left operand text (funnel site "shift"; junk dies as
    unparsed-segment). -> (width, how) or (None, None) = UNRESOLVED
    (caller keeps the pre-W-4 billing verbatim -- never-guess)."""
    if not l_const and not l_defaulted and l_w > 0:
        return l_w, "data_measured"
    import re as _re
    txt = (_r3_expr_text(node.get("left")) or "").strip()
    while txt.startswith("(") and txt.endswith(")"):
        txt = txt[1:-1].strip()
    m = _re.fullmatch(r"(\d+)\s*'\s*[sS]?[dDhHbBoO]\s*"
                      r"[0-9a-fA-F_xzXZ?]+", txt)
    if m and int(m.group(1)) > 1:
        return int(m.group(1)), "data_const_literal"
    if not l_const and txt:
        w, _k = _r3_width_fallback(txt, "shift")
        if w:
            return w, "data_decl_fallback"
        return None, "lhs-skip-nonconst-data"
    # W-4b (ruled follow-up): CONST data (`1'b1 << amt` -- the real
    # one-hot-decoder idiom; the size<=1 guard above correctly refuses
    # its lexical width) takes its width from the ASSIGNMENT CONTEXT
    # (SV 11.6.1). The current assignment target is exact (_W4_LHS, set
    # at every walk descent), and its DECLARED width comes from the R3
    # machinery. Scoped to the shift-data rung: the general
    # context-width blindness stays FILED.
    if l_const:
        # Review fix (CONFIRMED regression): SV 11.6.1 propagation stops
        # at SELF-DETERMINED operands -- a const-data shift inside a
        # concat/replication member, a shift AMOUNT, a ?: condition, a
        # call argument or an assignment-pattern member does NOT take
        # the target's width (the reviewer measured 6x over-bills, some
        # of them regressions vs W-4). Fire only where the shift IS the
        # whole RHS of the current assignment -- an identity check
        # against the walked root, never an inference about position.
        _root = fo4_state._W4_RHS_ROOT[0]
        # Pure parentheses are the ONLY pass-through unwrapped here: they
        # carry no width semantics. A CAST (`33'(x)`) deliberately does,
        # so it is never unwrapped -- its width is the cast's, not the
        # target's.
        for _ in range(8):
            if (isinstance(_root, dict)
                    and _root.get("kind") == "ParenthesizedExpression"
                    and isinstance(_root.get("expression"), dict)):
                _root = _root["expression"]
            else:
                break
        if node is not _root:
            return None, "lhs-not-rhs-root"
        lhs = fo4_state._W4_LHS[0]
        if not lhs:
            return None, "lhs-unknown"
        w, _k = _r3_width_fallback(lhs, "shift-lhs")
        if w:
            return w, "data_lhs_context"
        # Registered targets carry the tool's synthetic D-pin suffix
        # (`oh <= ...` registers oh_dpin); the DECLARED context is the
        # flop's own signal. Exact suffix strip, never a fuzzy match.
        if lhs.endswith("_dpin"):
            w, _k = _r3_width_fallback(lhs[:-5], "shift-lhs")
            if w:
                return w, "data_lhs_context"
        return None, "lhs-unresolved"
    return None, "no-rung"


def _r3_width_fallback(full_name, site):
    """W8-W R3 (R3b coverage fix): AST-declaration width fallback for the
    two instrumented default-to-1 consumer sites. Resolution ladder:
    instance-path-scoped declaration chain (struct-member descent through
    _R3_TYPES) -> endpoint-scoped chain for BARE operands -> bare-name
    global-unique -> struct-member unique. Select arithmetic per segment
    (range/+:N exact via that scope's elaborated params; single index
    consumes one dim, alias dims materialized). NEVER-GUESS: conflicts
    and unevaluable bounds skip, with the death reason counted in the
    per-hook funnel (site is "red" or "op").
    Returns (width>1, kind) or (None, None)."""
    hooks = fo4_state._DIAG_R3["hooks"][site]
    hooks["attempted"] += 1
    w, kind, reason = _r3_resolve(full_name)
    if w is not None:
        hooks["resolved"] += 1
        kd = fo4_state._DIAG_R3["kinds"]
        kd[kind] = kd.get(kind, 0) + 1
        return w, kind
    reason = reason or "no-candidate"
    hooks["skips"][reason] = hooks["skips"].get(reason, 0) + 1
    if len(fo4_state._DIAG_R3["skip_samples"]) < 8:
        fo4_state._DIAG_R3["skip_samples"].append(
            (site, (full_name or "")[:60], reason))
    return None, None


_GEN_MANGLED_HEAD_RE = re.compile(r"^S\d+_(?:[NB]\d+_|[ACK]\d+_)")
_GENBLK_ANON_RE = re.compile(r"^genblk\d+$")


def _parse_gen_mangled_leaf(leaf):
    """Parse S<d>_(N<len>_<lbl>|B<len>_<lbl>|[ACK]<seq>)_<idx>_..._<sig> into (steps, sig_name)."""
    if not leaf or not _GEN_MANGLED_HEAD_RE.match(leaf):
        return None
    n_len = len(leaf)
    pos = 1
    d_start = pos
    while pos < n_len and leaf[pos].isdigit():
        pos += 1
    if pos == d_start or pos >= n_len or leaf[pos] != "_":
        return None
    depth_cnt = int(leaf[d_start:pos])
    if depth_cnt < 1:
        return None
    pos += 1
    steps = []
    for _ in range(depth_cnt):
        if pos >= n_len:
            return None
        tag = leaf[pos]
        pos += 1
        if tag in ("N", "B"):
            step_kind = "arr" if tag == "N" else "blk"
            ls = pos
            while pos < n_len and leaf[pos].isdigit():
                pos += 1
            if pos == ls or pos >= n_len or leaf[pos] != "_":
                return None
            lbl_len = int(leaf[ls:pos])
            pos += 1
            lbl_end = pos + lbl_len
            if lbl_len < 1 or lbl_end >= n_len or leaf[lbl_end] != "_":
                return None
            label = leaf[pos:lbl_end]
            pos = lbl_end + 1
        elif tag in ("A", "C", "K"):
            step_kind = "arr" if tag == "A" else ("kblk" if tag == "K" else "blk")
            as_ = pos
            while pos < n_len and leaf[pos].isdigit():
                pos += 1
            if pos == as_ or pos >= n_len or leaf[pos] != "_":
                return None
            label = None
            pos += 1
        else:
            return None
        neg = False
        if pos < n_len and leaf[pos] == "m":
            neg = True
            pos += 1
        ix_s = pos
        while pos < n_len and leaf[pos].isdigit():
            pos += 1
        if pos == ix_s or pos >= n_len or leaf[pos] != "_":
            return None
        idx_val = int(leaf[ix_s:pos])
        if neg:
            idx_val = -idx_val
        steps.append((step_kind, label, idx_val))
        pos += 1
    if pos >= n_len:
        return None
    # Collapse runs of synthetic K<seq> wrappers (IEEE 1800 sec. 27.5: directly
    # nested if/case generates share one GenerateBlock): drop all leading K
    # steps before a B/C block and collapse adjacent K steps to one.
    norm_steps = []
    for st in steps:
        if st[0] == "blk":
            while norm_steps and norm_steps[-1][0] == "kblk":
                norm_steps.pop()
            norm_steps.append(st)
        elif st[0] == "kblk":
            if not norm_steps or norm_steps[-1][0] != "kblk":
                norm_steps.append(st)
        else:
            norm_steps.append(st)
    return norm_steps, leaf[pos:]


def _is_gen_block_array(sym):
    tp_name = type(sym).__name__
    if "GenerateBlockArray" in tp_name:
        return True
    return "GenerateBlockArray" in str(getattr(sym, "kind", ""))


def _is_gen_block(sym):
    tp_name = type(sym).__name__
    if "GenerateBlock" in tp_name:
        return "GenerateBlockArray" not in tp_name
    mkind = str(getattr(sym, "kind", ""))
    return "GenerateBlock" in mkind and "GenerateBlockArray" not in mkind


def _is_var_or_net(sym):
    tp_name = type(sym).__name__
    if "Variable" in tp_name or "Net" in tp_name:
        return True
    mkind = str(getattr(sym, "kind", ""))
    return "Variable" in mkind or "Net" in mkind


def _slot_at_gen_index(gba, target_idx):
    """Return the instantiated GenerateBlock entry of `gba` matching `target_idx`."""
    if getattr(gba, "isUninstantiated", False):
        return None
    cache = fo4_state._GEN_SLOT_INDEX_CACHE
    gid = id(gba)
    cent = cache.get(gid)
    if cent is not None and cent[0] is gba:
        return cent[1].get(target_idx)
    entries = getattr(gba, "entries", None)
    if entries is None:
        try:
            entries = [e for e in gba if _is_gen_block(e) and not getattr(e, "isUninstantiated", False)]
        except TypeError:
            return None
    idx_map = {}
    for ent in entries:
        if getattr(ent, "isUninstantiated", False):
            continue
        try:
            ai = int(ent.arrayIndex)
        except (AttributeError, TypeError, ValueError):
            continue
        if ai not in idx_map:
            idx_map[ai] = ent
    cache[gid] = (gba, idx_map)
    return idx_map.get(target_idx)


def _find_gen_slot_scopes(scope, steps, step_idx=0, _depth=0):
    """Walk elaborated generate block scopes according to parsed mangling steps."""
    if scope is None or _depth > 16:
        return []
    if step_idx >= len(steps):
        return [scope]
    step_kind, label, target_idx = steps[step_idx]
    if step_kind in ("blk", "kblk"):
        if step_kind == "blk" and label is not None:
            if hasattr(scope, "find"):
                try:
                    m = scope.find(label)
                except Exception:
                    m = None
                if m is not None and _is_gen_block(m):
                    if getattr(m, "isUninstantiated", False):
                        return []
                    return _find_gen_slot_scopes(m, steps, step_idx + 1, _depth + 1)
            out = []
            try:
                members = list(scope)
            except TypeError:
                return out
            for m in members:
                if _is_gen_block(m) and not getattr(m, "isUninstantiated", False):
                    out.extend(_find_gen_slot_scopes(m, steps, step_idx, _depth + 1))
            return out
        genblk_hits = []
        other_hits = []
        try:
            members = list(scope)
        except TypeError:
            return []
        for m in members:
            if _is_gen_block(m) and not getattr(m, "isUninstantiated", False):
                res = _find_gen_slot_scopes(m, steps, step_idx + 1, _depth + 1)
                if res:
                    if _GENBLK_ANON_RE.match(str(getattr(m, "name", ""))):
                        genblk_hits.extend(res)
                    else:
                        other_hits.extend(res)
        if genblk_hits:
            return genblk_hits
        if other_hits:
            return other_hits
        if step_kind == "kblk":
            return _find_gen_slot_scopes(scope, steps, step_idx + 1, _depth + 1)
        return []
    if label is not None:
        if hasattr(scope, "find"):
            try:
                m = scope.find(label)
            except Exception:
                m = None
            if m is not None and _is_gen_block_array(m):
                slot = _slot_at_gen_index(m, target_idx)
                if slot is None:
                    return []
                return _find_gen_slot_scopes(slot, steps, step_idx + 1, _depth + 1)
        out = []
        try:
            members = list(scope)
        except TypeError:
            return out
        for m in members:
            if _is_gen_block(m) and not getattr(m, "isUninstantiated", False):
                out.extend(_find_gen_slot_scopes(m, steps, step_idx, _depth + 1))
        return out
    genblk_hits = []
    other_hits = []
    try:
        members = list(scope)
    except TypeError:
        return []
    for m in members:
        if getattr(m, "isUninstantiated", False):
            continue
        if _is_gen_block_array(m):
            slot = _slot_at_gen_index(m, target_idx)
            if slot is not None:
                res = _find_gen_slot_scopes(slot, steps, step_idx + 1, _depth + 1)
                if res:
                    if _GENBLK_ANON_RE.match(str(getattr(m, "name", ""))):
                        genblk_hits.extend(res)
                    else:
                        other_hits.extend(res)
        elif _is_gen_block(m):
            sub = _find_gen_slot_scopes(m, steps, step_idx, _depth + 1)
            if sub:
                other_hits.extend(sub)
    return genblk_hits if genblk_hits else other_hits


def _find_var_in_gen_slot(slot_scope, sig_name, _depth=0):
    """Locate Variable/Net `sig_name` within `slot_scope` (descending into GenerateBlocks only)."""
    if slot_scope is None or _depth > 16:
        return None
    if hasattr(slot_scope, "find"):
        try:
            sym = slot_scope.find(sig_name)
        except Exception:
            sym = None
        if sym is not None and _is_var_or_net(sym):
            return sym
    try:
        members = list(slot_scope)
    except TypeError:
        return None
    for m in members:
        if _is_gen_block(m) and not getattr(m, "isUninstantiated", False):
            found = _find_var_in_gen_slot(m, sig_name, _depth + 1)
            if found is not None:
                return found
    return None


def _type_bit_width_for_mangled(sym, member_tail, nesting, saw_range):
    """Resolve bit width of `sym` after member drill and trailing index unwraps."""
    t = getattr(sym, "type", None)
    if t is None:
        return None
    rem = nesting
    for nm in member_tail:
        ct = getattr(t, "canonicalType", t)
        while True:
            is_array = getattr(ct, "isPackedArray", False) or getattr(ct, "isUnpackedArray", False)
            if not is_array:
                break
            elem = getattr(ct, "arrayElementType", None) or getattr(ct, "elementType", None)
            if elem is None:
                break
            if rem > 0:
                rem -= 1
            t = elem
            ct = getattr(t, "canonicalType", t)
        found = False
        try:
            for m in ct:
                if getattr(m, "name", "") == nm:
                    t = getattr(m, "type", t)
                    found = True
                    break
        except Exception:
            pass
        if not found:
            return None
    for _ in range(rem):
        ct = getattr(t, "canonicalType", t)
        elem = (
            getattr(ct, "arrayElementType", None)
            or getattr(ct, "elementType", None)
            or getattr(t, "arrayElementType", None)
            or getattr(t, "elementType", None)
        )
        if elem is None:
            _bw = getattr(ct, "bitWidth", None)
            if _bw is None:
                _bw = getattr(t, "bitWidth", None)
            if (
                not saw_range
                and _bw is not None
                and int(_bw) >= 1
                and (getattr(ct, "isIntegral", False) or getattr(t, "isIntegral", False))
            ):
                return 1
            return None
        t = elem
    bw = getattr(t, "bitWidth", None)
    return int(bw) if bw is not None else None


def _gen_mangled_r3_width(nm, elaborator_inst_map=None):
    """Resolve width of a generate-mangled local signal from the exact elaborated slot first."""
    if not nm or "S" not in nm:
        return 0
    cleaned, nesting, saw_range = strip_top_level_brackets(nm)
    cache = fo4_state._GEN_MANGLED_WIDTH_CACHE
    ck = (
        id(elaborator_inst_map),
        fo4_state._W1_GENERATION[0],
        cleaned,
        nesting,
        saw_range,
        fo4_state._R3_SCOPE[0],
        fo4_state._R3_TOP[0],
    )
    if ck in cache:
        cv = cache[ck]
        if cv is not None:
            return cv
        w, _k, _r = _r3_resolve(nm)
        return w if isinstance(w, int) and w > 1 else 0
    parts = cleaned.split(".")
    parsed = None
    m_idx = -1
    for k in range(len(parts) - 1, -1, -1):
        cand = _parse_gen_mangled_leaf(parts[k])
        if cand is not None:
            parsed = cand
            m_idx = k
            break
    if parsed is None:
        cache[ck] = 0
        return 0
    steps, sig_name = parsed
    inst_path = ".".join(parts[:m_idx]) or fo4_state._R3_SCOPE[0] or fo4_state._R3_TOP[0]
    member_tail = parts[m_idx + 1:]
    primary_body = None
    if inst_path:
        if elaborator_inst_map is not None:
            primary_body = elaborator_inst_map.get(inst_path)
        if primary_body is None:
            primary_body = fo4_state._PSIG_WIDTH_BODIES.get(inst_path)
    bodies = []
    pdname = ""
    if primary_body is not None:
        bodies.append(primary_body)
        seen_ids = {id(primary_body)}
        _pdefn = getattr(primary_body, "definition", None)
        pdname = getattr(_pdefn, "name", "") if _pdefn is not None else ""
        _alts = fo4_state._SITEFOLD_ALT_BODIES.get(inst_path)
        _path_bodies = fo4_state._PATH_PSIG_BODIES.get((inst_path, pdname)) if pdname else None
        for _src in (_alts or (), _path_bodies or ()):
            for _b in _src:
                if _b is None or id(_b) in seen_ids:
                    continue
                if pdname:
                    _bdn = getattr(getattr(_b, "definition", None), "name", "")
                    if _bdn and _bdn != pdname:
                        continue
                seen_ids.add(id(_b))
                bodies.append(_b)
    if bodies:
        all_named = all(lbl is not None for _kt, lbl, _ix in steps)
        resolved_widths = []
        for _b in bodies:
            b_ws = []
            for slot_scope in _find_gen_slot_scopes(_b, steps):
                sym = _find_var_in_gen_slot(slot_scope, sig_name)
                if sym is not None:
                    bw = _type_bit_width_for_mangled(sym, member_tail, nesting, saw_range)
                    if bw is not None:
                        b_ws.append(bw)
            if not b_ws:
                continue
            if all_named:
                resolved_widths.append(max(b_ws))
            elif len(set(b_ws)) == 1:
                resolved_widths.append(b_ws[0])
        if resolved_widths:
            w = max(resolved_widths)
            res_w = w if w > 1 else 0
            cache[ck] = res_w
            return res_w
        if pdname:
            if pdname in fo4_state._PSIG_LAZY_RECIPES:
                cache[ck] = 0
                return 0
            spec_cnt = sum(
                1 for _k in fo4_state._PSIG_MODULE_MAP
                if isinstance(_k, tuple) and _k and _k[0] == pdname
            )
            if spec_cnt > 1:
                cache[ck] = 0
                return 0
    cache[ck] = None
    w, _k, _r = _r3_resolve(nm)
    return w if isinstance(w, int) and w > 1 else 0


def _p1_is_ff_q(name, global_signal_map):
    """W2-C1 (P1 billing split): is this startpoint signal a flop Q? Fast
    path is the exact self+'_dpin' probe; otherwise reuse the QPIN probe
    ladder (bracket / struct-field / array-base aware) so billing agrees
    with the miss classifier's notion of "flop Q read"."""
    if not name:
        return False
    if (name + "_dpin") in global_signal_map:
        return True
    return _classify_miss_new(name, global_signal_map) == "QPIN"


def _classify_miss_new(name, global_signal_map):
    """EPSILON refined classifier (log-only; A3). Precedence:
    QPIN (bracket/struct-field-aware) > INPUT_PORT > STARTPOINT (incl.
    input-struct-field, and above NAMEFORM) > NAMEFORM > OTHER."""
    for _cand in _qpin_probe_candidates(name):
        if (_cand + "_dpin") in global_signal_map:
            return "QPIN"                      # normalized / field-stripped exact
        _base = _cand.split('[')[0]
        if (_base + "_dpin") in global_signal_map:
            return "QPIN"                      # brackets-stripped scalar flop
        if _base in fo4_state._DPIN_ARRAY_BASES:
            return "QPIN"                      # base[gv]_dpin sibling (symbolic site)
    _leaf = name.rsplit('.', 1)[-1].split('[')[0]
    if _leaf and _leaf in fo4_state._INPUT_PORT_LEAVES and _leaf not in fo4_state._TOP_INPUT_LEAVES:
        return "INPUT_PORT"
    if _leaf and _leaf in fo4_state._TOP_INPUT_LEAVES:
        return "STARTPOINT"                    # R1: above NAMEFORM
    # R4: input-struct-field -- the FIELD leaf misses the port sets, but a
    # base segment (up to 3 trailing segments stripped) is a top input port.
    _head = name
    for _ in range(3):
        if '.' not in _head:
            break
        _head = _head.rsplit('.', 1)[0]
        _hleaf = _head.rsplit('.', 1)[-1].split('[')[0]
        if _hleaf and _hleaf in fo4_state._TOP_INPUT_LEAVES:
            return "STARTPOINT"
    if fo4_state._NAMEFORM_RE.search(name):
        return "NAMEFORM"
    return "OTHER"


def _big_mux_census(node, branches, label, capped_site, signal=""):
    """W23-LOOPFORM section B item 6: log-only, once per SITE, for every
    priority/decoded/case mux stage with >= 64 branches -- helps the field
    adjudicate a large fan-in mux that is NOT a cap hit (a cap hit mints
    exactly fo4_state._UNROLL_CAP arms; a big mux under the cap is genuine
    RTL structure, e.g. the ~948-arm variant in ledger 45.0). Cheap: scans
    only the first 8 branches for loop-induction identifiers.
    Verifier fix V2c: `__key` (set by register_assignment's merge path) is
    ABSENT for a top-level, unconditioned case-statement's first write
    (register_assignment's plain-store branch never stamps a key) -- every
    such case mux shared the literal '?' dedup key and only the FIRST one
    in the whole run ever logged. Dedup key is `__key` when present, else
    (label, signal) -- the stage's own rendered text.
    Round-3 fix: (label, signal) alone still collides when two case muxes
    share the SAME select/signal rendering but write DIFFERENT lhs (the
    select is what the rendered snippet shows, not the lhs) -- e.g. two
    70-way case statements on the same `sel` writing to different
    variables. fo4_state._W4_LHS[0] (the terminal cli.py is CURRENTLY
    computing -- set once per root, unchanged for the whole walk of that
    root's RHS, so it is still correct here deep inside the recursion) is
    now part of the key when `__key` is absent, and is also what prints in
    the `lhs=` field instead of the honest-but-uninformative '?'."""
    if len(branches) < 64:
        return
    # C1a: the dedup key is the stage's RENDERED text, so force the lazy
    # signal here -- the census is one of the few EAGER consumers (it fires
    # only for >= 64-arm muxes, so this costs nothing on the common path).
    if type(signal) is LazySignal:
        signal = signal.render()
    _key_field = node.get("__key")
    lhs = _key_field or fo4_state._W4_LHS[0] or "?"
    dedup_key = _key_field if _key_field else (label, signal, fo4_state._W4_LHS[0])
    if dedup_key in fo4_state._BIG_MUX_LOGGED:
        return
    fo4_state._BIG_MUX_LOGGED.add(dedup_key)
    loop_idents = set()
    for b in branches[:8]:
        for ident in mux_trace_idents(b):
            if ident in fo4_state._LOOPVAR_LEAVES:
                loop_idents.add(ident)
    logging.getLogger(__name__).info(
        "[BIG-MUX] lhs=%s branches=%d label=%s capped=%s loop_vars=%s",
        lhs, len(branches), label, "yes" if capped_site else "no",
        ",".join(sorted(loop_idents)) if loop_idents else "-")


def _bill_power_op(left_node, l_d, l_st, r_d, r_st, width, sig):
    """Shared billing for PowerExpression and binary '**'."""
    if _eval_const_int_scoped(left_node) == 2:
        op_delay = op_fo4("<<", max(width, 2))
        label = "Pow2Shift"
        out = list(r_st)
        out.append(_make_stage(op_delay, label, bit_width=width, signal=sig))
        return (r_d + op_delay, out)
    fo4_state._DIAG_B3_OPS["**"] = fo4_state._DIAG_B3_OPS.get("**", 0) + 1
    if fo4_state._DIAG_B3_OPS["**"] == 1:
        logging.getLogger(__name__).warning(
            "[B3-POWER] non-constant general exponent '**' -- "
            "conservative multiply fallback billed (width=%d)", width)
    op_delay = op_fo4("*", width)
    out = list(l_st if l_d >= r_d else r_st)
    out.append(_make_stage(op_delay, "PowerFallback", bit_width=width, signal=sig))
    return (max(l_d, r_d) + op_delay, out)


def _make_signed_lookup(elaborator_inst_map, path_cache=None, ssa_memo=None):
    """Build a fail-closed IEEE 1800 signedness lookup from elaborated symbols."""
    def _compute(path):
        cleaned, nesting, _saw_rng = strip_top_level_brackets(path)
        if _saw_rng:
            return Signedness.UNSIGNED
        parts = cleaned.split(".")
        if len(parts) < 2:
            return Signedness.UNKNOWN
        for split_at in range(len(parts) - 1, 0, -1):
            inst_path = ".".join(parts[:split_at])
            member_path = parts[split_at:]
            body = elaborator_inst_map.get(inst_path)
            if body is None:
                body = fo4_state._PSIG_WIDTH_BODIES.get(inst_path)
            if body is None:
                continue
            try:
                sym = body.find(member_path[0])
                if sym is None:
                    continue
                t = getattr(sym, "type", None)
                if t is None:
                    continue
                rem = nesting
                for nm in member_path[1:]:
                    ct = getattr(t, "canonicalType", t)
                    while getattr(ct, "isPackedArray", False) or getattr(ct, "isUnpackedArray", False):
                        elem = getattr(ct, "arrayElementType", None) or getattr(ct, "elementType", None)
                        if elem is None:
                            return Signedness.UNKNOWN
                        if rem > 0:
                            rem -= 1
                        t = elem
                        ct = getattr(t, "canonicalType", t)
                    found = False
                    for mem in ct:
                        if getattr(mem, "name", "") == nm:
                            t = getattr(mem, "type", t)
                            found = True
                            break
                    if not found:
                        return Signedness.UNKNOWN
                ct = getattr(t, "canonicalType", t)
                while rem > 0:
                    if getattr(ct, "isUnpackedArray", False):
                        elem = getattr(ct, "arrayElementType", None) or getattr(ct, "elementType", None)
                        if elem is None:
                            return Signedness.UNKNOWN
                        rem -= 1
                        t = elem
                        ct = getattr(t, "canonicalType", t)
                    elif getattr(ct, "isPackedArray", False):
                        return Signedness.UNSIGNED
                    else:
                        return Signedness.UNKNOWN
                if getattr(ct, "isIntegral", False):
                    is_s = getattr(ct, "isSigned", None)
                    if is_s is True:
                        return Signedness.SIGNED
                    if is_s is False:
                        return Signedness.UNSIGNED
                return Signedness.UNKNOWN
            except Exception:
                return Signedness.UNKNOWN
        return Signedness.UNKNOWN

    _active_sids = set()

    def _lookup(node_or_name):
        if isinstance(node_or_name, dict) and node_or_name.get("kind") == "ArtificialSsaSlot":
            _sid = (node_or_name.get("slot_tag") or {}).get("text", "")
            if _sid and ssa_memo is not None:
                _sc = ssa_memo.get(("__slot__", _sid))
                if _sc is not None:
                    return _sc
            if _sid and _sid not in _active_sids:
                for _env in reversed(fo4_state._SSA_EXPR_STACK):
                    if _sid in _env:
                        _active_sids.add(_sid)
                        try:
                            _sres = infer_signedness(_env[_sid], signed_lookup=_lookup, _memo=ssa_memo)
                        finally:
                            _active_sids.discard(_sid)
                        if ssa_memo is not None and len(ssa_memo) < 4096:
                            ssa_memo[("__slot__", _sid)] = _sres
                        return _sres
            _ds = node_or_name.get("__decl_signed")
            if _ds is True:
                return Signedness.SIGNED
            if _ds is False:
                return Signedness.UNSIGNED
            return Signedness.UNKNOWN
        path = node_or_name if isinstance(node_or_name, str) else extract_single_name(node_or_name)
        if not path or "[?]" in path or not elaborator_inst_map:
            return Signedness.UNKNOWN
        if path_cache is not None:
            cached = path_cache.get(path)
            if cached is not None:
                return cached
        res = _compute(path)
        if path_cache is not None and len(path_cache) < 16384:
            path_cache[path] = res
        return res

    return _lookup


def _safe_param_map():
    """Return global param map excluding collided, overridable, signal, non-param, and port names."""
    cm = fo4_state._GLOBAL_PARAM_VALUES
    coll = fo4_state._PARAM_COLLISION_DEFAULTED
    over = fo4_state._OVERRIDABLE_PARAM_NAMES
    nonp = fo4_state._NONPARAM_LEAF_NAMES
    sigs = fo4_state._SIGNAL_LEAF_NAMES
    ports = fo4_state._KNOWN_PORTS
    if not coll and not over and not nonp and not sigs and not ports:
        return cm
    key = (
        id(cm), len(cm),
        id(coll), len(coll),
        id(over), len(over),
        id(nonp), len(nonp),
        id(sigs), len(sigs),
        id(ports), len(ports),
    )
    cache = fo4_state._SAFE_PARAM_MAP_CACHE
    if cache.get("key") == key:
        return cache["map"]
    excl = coll | over | nonp | sigs | ports
    res = {k: v for k, v in cm.items() if k not in excl and k.rsplit(".", 1)[-1] not in excl}
    cache["key"] = key
    cache["map"] = res
    return res


def _uncollided_global_params():
    """Return global param map excluding collided parameter names (KEEP-56)."""
    cm = fo4_state._GLOBAL_PARAM_VALUES
    coll = fo4_state._PARAM_COLLISION_DEFAULTED
    if not coll:
        return cm
    key = (id(cm), len(cm), id(coll), len(coll))
    cache = fo4_state._SAFE_PARAM_MAP_CACHE
    if cache.get("uncollided_key") == key:
        return cache["uncollided_map"]
    res = {k: v for k, v in cm.items() if k not in coll and k.rsplit(".", 1)[-1] not in coll}
    cache["uncollided_key"] = key
    cache["uncollided_map"] = res
    return res


def _eval_const_int_scoped(node):
    """Evaluate a constant int expression via safe global map, instance overlay, then uncollided global."""
    safe_pm = _safe_param_map()
    val = _eval_const_int(node, safe_pm)
    if val is not None:
        return val
    if isinstance(node, dict) and node.get("kind") == "IdentifierName":
        nm = get_text_safe(node.get("identifier", {}))
        leaf = nm.rsplit(".", 1)[-1] if "." in nm else nm
        if (leaf not in fo4_state._GLOBAL_PARAM_VALUES
                and leaf not in fo4_state._PARAM_COLLISION_DEFAULTED
                and leaf not in fo4_state._OVERRIDABLE_PARAM_NAMES):
            return None
    pm = _inst_overlay_pm_for_node(node)
    if pm is not None:
        val = _eval_const_int(node, pm)
        if val is not None:
            return val
    ugp = _uncollided_global_params()
    if ugp is not safe_pm:
        return _eval_const_int(node, ugp)
    return None


def _safe_const_int(node):
    """Evaluate unsigned leaf const int failing closed on '1, casts, signed, compound, and excluded params."""
    return eval_safe_unsigned_leaf_int(node, _safe_param_map())


def _all_literal_int_brackets(suffix):
    """True iff suffix consists solely of canonical decimal integer bracket groups."""
    return bool(suffix) and re.fullmatch(r"(?:\[(?:0|[1-9][0-9]*)\])+", suffix) is not None


_LIT_ZERO_CAND_KINDS = frozenset((
    "UnbasedUnsizedLiteralExpression",
    "IntegerLiteralExpression",
    "IntegerVectorExpression",
    "IdentifierName",
    "ParenthesizedExpression",
    "OrderedArgument",
    "SimplePropertyExpr",
    "SimpleSequenceExpr",
))


def _is_lit_zero_node(n):
    """True only for literal '0 or a safe unsigned leaf const equal to 0."""
    if not isinstance(n, dict) or n.get("kind", "") not in _LIT_ZERO_CAND_KINDS:
        return False
    return is_safe_zero_leaf(n, _safe_param_map())


def _has_partial_or_member_override(nm, global_signal_map):
    """True when any element ([...]) or struct-member (.field) override exists for `nm`."""
    if fo4_state._ARRAY_BASE_INDEX.get(nm + "[") or (nm in fo4_state._DOT_CHILD_BASES):
        return True
    if not fo4_state._ARRAY_BASE_INDEX and not fo4_state._DOT_CHILD_BASES:
        pfx_a = nm + "["
        pfx_s = nm + "."
        return any(
            not k.endswith("_dpin") and (k.startswith(pfx_a) or k.startswith(pfx_s))
            for k in global_signal_map
        )
    return False


def _leading_int_brackets(tail):
    """Parse consecutive leading [nonneg_int] tokens from `tail` -> (tuple_of_ints, rest)."""
    idxs = []
    pos = 0
    n = len(tail)
    while pos < n and tail[pos] == "[":
        close = tail.find("]", pos + 1)
        if close < 0:
            break
        tok = tail[pos + 1:close].strip()
        if not tok.isdigit():
            break
        idxs.append(int(tok))
        pos = close + 1
    return tuple(idxs), tail[pos:]


def _has_conflicting_signal_map_write(nm, global_signal_map):
    """True when any descendant, non-zero ancestor, or overlapping non-zero sibling exists."""
    if _has_partial_or_member_override(nm, global_signal_map):
        return True
    # Ancestor check: walk '.' and '[' boundaries at bracket depth 0.
    depth = 0
    first_br = -1
    br_sites = []
    idx_active = bool(fo4_state._ARRAY_BASE_INDEX)
    dot_active = bool(fo4_state._DOT_CHILD_BASES)
    for i, ch in enumerate(nm):
        if ch == "[":
            if depth == 0:
                if first_br < 0:
                    first_br = i
                br_sites.append(i)
                anc = nm[:i]
                if anc in global_signal_map:
                    anc_drv = global_signal_map[anc]
                    if not (isinstance(anc_drv, dict) and _is_lit_zero_node(anc_drv)):
                        return True
                if dot_active:
                    if anc in fo4_state._DOT_CHILD_BASES:
                        pfx_d = anc + "."
                        for k, v in global_signal_map.items():
                            if (not k.endswith("_dpin") and k.startswith(pfx_d)
                                    and not (isinstance(v, dict) and _is_lit_zero_node(v))):
                                return True
                else:
                    pfx_d = anc + "."
                    if any(
                        not k.endswith("_dpin") and k.startswith(pfx_d)
                        and not (isinstance(v, dict) and _is_lit_zero_node(v))
                        for k, v in global_signal_map.items()
                    ):
                        return True
            depth += 1
        elif ch == "]":
            if depth > 0:
                depth -= 1
        elif ch == "." and depth == 0:
            anc = nm[:i]
            if anc in global_signal_map:
                anc_drv = global_signal_map[anc]
                if not (isinstance(anc_drv, dict) and _is_lit_zero_node(anc_drv)):
                    return True
            anc_pfx = anc + "["
            if idx_active:
                _abi_key = anc[:anc.index("[") + 1] if "[" in anc else anc_pfx
                anc_entries = (
                    k for k in fo4_state._ARRAY_BASE_INDEX.get(_abi_key, ())
                    if k.startswith(anc_pfx)
                )
            else:
                anc_entries = (k for k in global_signal_map if k.startswith(anc_pfx))
            for k in anc_entries:
                if k.endswith("_dpin"):
                    continue
                k_drv = global_signal_map.get(k)
                if not (isinstance(k_drv, dict) and _is_lit_zero_node(k_drv)):
                    return True
    if first_br < 0:
        return False
    # Sibling check for every array prefix in `nm`.
    for br_i in br_sites:
        arr_base = nm[:br_i]
        nm_tail = nm[br_i:]
        nm_idxs, _ = _leading_int_brackets(nm_tail)
        if idx_active:
            entries = fo4_state._ARRAY_BASE_INDEX.get(nm[:first_br + 1], ())
        else:
            pfx_a = arr_base + "["
            entries = [k for k in global_signal_map if k.startswith(pfx_a)]
        arr_pfx = arr_base + "["
        for k in entries:
            if k == nm or k.endswith("_dpin") or not k.startswith(arr_pfx):
                continue
            k_drv = global_signal_map.get(k)
            if isinstance(k_drv, dict) and _is_lit_zero_node(k_drv):
                continue
            if (
                k.startswith(nm + "[")
                or k.startswith(nm + ".")
                or nm.startswith(k + "[")
                or nm.startswith(k + ".")
            ):
                return True
            k_tail = k[br_i:]
            k_idxs, _ = _leading_int_brackets(k_tail)
            if not any(a != b for a, b in zip(nm_idxs, k_idxs)):
                return True
    return False


def _is_proven_const_zero(expr, st, global_signal_map):
    """True when expr is proven identically zero (literal '0/0 or literal-0 driver)."""
    if _is_lit_zero_node(expr):
        return True
    if not _is_const_only(st):
        return False
    if (len(st) == 1 and isinstance(st[0], dict)
            and st[0].get("operator") == "Const/Param"
            and st[0].get("signal") == "[high-slice-0]"):
        return True
    cur = _unwrap_parens_shallow(expr)
    if not isinstance(cur, dict) or cur.get("kind") not in (
        "IdentifierName", "IdentifierSelectName",
        "MemberAccessExpression", "ElementSelectExpression", "ScopedName",
    ):
        return False
    nm = get_node_name(cur)
    if nm and nm in global_signal_map:
        if _has_conflicting_signal_map_write(nm, global_signal_map):
            return False
        drv = global_signal_map.get(nm)
        return isinstance(drv, dict) and _is_lit_zero_node(drv)
    if nm and "[" in nm and "[?]" not in nm:
        base = nm.split("[", 1)[0]
        blen = len(base)
        if not _all_literal_int_brackets(nm[blen:]):
            return False
        if _has_conflicting_signal_map_write(nm, global_signal_map):
            return False
        drv = global_signal_map.get(base)
        if isinstance(drv, dict) and _is_lit_zero_node(drv):
            return True
    return False


def _is_proven_1b(expr_node, elaborator_inst_map):
    """True iff expr_node is an elaborated 1-bit signal (not a defaulted probe)."""
    cur = expr_node
    for _ in range(6):
        cur = _unwrap_prop_seq_expr(cur)
        if isinstance(cur, dict) and cur.get("kind") == "ParenthesizedExpression":
            nxt = cur.get("expression") or cur.get("expr")
            if isinstance(nxt, dict):
                cur = nxt
                continue
        break
    if not isinstance(cur, dict):
        return False
    if cur.get("kind") in ("IdentifierSelectName", "ElementSelectExpression") and _has_part_select(cur):
        return False
    if cur.get("kind") not in (
            "IdentifierName", "IdentifierSelectName",
            "MemberAccessExpression", "ScopedName", "ElementSelectExpression"):
        return False
    nm = extract_single_name(cur)
    if not nm or "[?]" in nm or ":" in nm:
        return False
    w = get_bit_width_from_elaborator(elaborator_inst_map, nm)
    return bool(w == 1 and not fo4_state._LAST_WIDTH_DEFAULTED[0])


def _is_self_q_expr(arm, current_path):
    """True iff arm directly reads this root endpoint's own register Q."""
    an = arm
    for _ in range(6):
        an = _unwrap_prop_seq_expr(an)
        if isinstance(an, dict) and an.get("kind") == "ParenthesizedExpression":
            an = an.get("expression") or an.get("expr") or {}
        else:
            break
    if isinstance(an, dict) and an.get("kind") in (
            "IdentifierName", "IdentifierSelectName",
            "MemberAccessExpression", "ScopedName"):
        xn = extract_single_name(an)
        if xn and (xn + "_dpin") in current_path:
            return True
    return False


def _has_incomplete_stop(st):
    """True iff stage chain contains LoopBreak or any non-INPUT_PORT stop."""
    if not st:
        return False
    s = st[0]
    if not isinstance(s, dict):
        return False
    if s.get("operator") == "LoopBreak":
        return True
    stop = s.get("stop")
    return isinstance(stop, dict) and stop.get("cls") != "INPUT_PORT"


def _has_loopbreak_or_trunc(st):
    """True iff stage chain contains LoopBreak or TRUNCATION/LOOP_BREAK/TIMEOUT stop."""
    if not st:
        return False
    s = st[0]
    if not isinstance(s, dict):
        return False
    if s.get("operator") == "LoopBreak":
        return True
    stop = s.get("stop")
    return isinstance(stop, dict) and stop.get("cls") in ("TRUNCATION", "LOOP_BREAK", "TIMEOUT")


_INTRINSIC_1B_KINDS = frozenset((
    "EqualityExpression", "InequalityExpression",
    "CaseEqualityExpression", "CaseInequalityExpression",
    "WildcardEqualityExpression", "WildcardInequalityExpression",
    "LessThanExpression", "GreaterThanExpression",
    "LessThanEqualExpression", "GreaterThanEqualExpression",
    "LogicalAndExpression", "LogicalOrExpression",
    "LogicalImplicationExpression", "LogicalEquivalenceExpression",
    "UnaryLogicalNotExpression",
    "UnaryBitwiseAndExpression", "UnaryBitwiseOrExpression",
    "UnaryBitwiseXorExpression", "UnaryBitwiseNandExpression",
    "UnaryBitwiseNorExpression", "UnaryBitwiseXnorExpression",
))
_INTRINSIC_1B_BINOPS = frozenset(("==", "!=", "===", "!==", "==?", "!=?", "<", ">", "<=", ">=", "&&", "||", "->", "<->"))
_INTRINSIC_1B_UNOPS = frozenset(("!", "|", "&", "^", "~|", "~&", "~^", "^~"))


def _make_strict_width_fn(global_signal_map, elaborator_inst_map):
    """Width lookup immune to stale defaulted flags on _NODE_WIDTH_CACHE hits (D1)."""
    def _w(_nd):
        cur = _unwrap_parens_shallow(_nd)
        if not isinstance(cur, dict):
            return None
        ck = cur.get("kind", "")
        if ck == "IntegerVectorExpression":
            sz = cur.get("size")
            stxt = (sz.get("text", "") if isinstance(sz, dict) else "").strip()
            return int(stxt) if (stxt.isdigit() and int(stxt) > 0) else None
        if ck in _INTRINSIC_1B_KINDS:
            return 1
        tok = cur.get("operatorToken")
        op_txt = (get_text_safe(tok) if isinstance(tok, dict) else (cur.get("operator") or "")).strip()
        if isinstance(cur.get("left"), dict) and isinstance(cur.get("right"), dict) and op_txt in _INTRINSIC_1B_BINOPS:
            return 1
        if isinstance(cur.get("operand"), dict) and cur.get("left") is None and cur.get("right") is None and op_txt in _INTRINSIC_1B_UNOPS:
            return 1
        if ck in (
            "IdentifierName", "IdentifierSelectName",
            "MemberAccessExpression", "ScopedName", "ElementSelectExpression",
        ):
            nm = extract_single_name(cur)
            if nm and "[?]" not in nm and ":" not in nm and not _has_part_select(cur):
                ew = get_bit_width_from_elaborator(elaborator_inst_map, nm)
                if ew > 0 and not fo4_state._LAST_WIDTH_DEFAULTED[0]:
                    return ew
            return 1 if _is_proven_1b(cur, elaborator_inst_map) else None
        w = _node_width(cur, global_signal_map, elaborator_inst_map)
        if w >= 2:
            return w
        if w == 1 and _is_proven_1b(cur, elaborator_inst_map):
            return 1
        return None
    return _w


def _expr_exact_width(node, strict_w_fn):
    """Return exact self-determined bit-width for literals, concats, and signals."""
    n = _unwrap_parens_shallow(node)
    if not isinstance(n, dict):
        return None
    if contains_unsized_fill_one(n):
        return None
    k = n.get("kind", "")
    if k == "IntegerVectorExpression":
        sz = n.get("size")
        stxt = (sz.get("text", "") if isinstance(sz, dict) else "").strip()
        if stxt.isdigit() and int(stxt) > 0:
            return int(stxt)
        return None
    if k == "ConcatenationExpression":
        total = 0
        items = [
            e for e in (n.get("expressions") or [])
            if isinstance(e, dict) and e.get("kind") not in ("Comma", "CommaToken")
        ]
        if not items:
            return None
        for e in items:
            ew = _expr_exact_width(e, strict_w_fn)
            if ew is None:
                return None
            total += ew
        return total if total > 0 else None
    return strict_w_fn(n)


def _is_lsb0_packed_vector(elaborator_inst_map, nm):
    """Return (True, width) iff nm resolves to a simple LSB-0 packed [W-1:0] vector."""
    if not nm or not elaborator_inst_map or "[" in nm or "." not in nm:
        return (False, 0)
    _lkey = (id(elaborator_inst_map), fo4_state._W1_GENERATION[0], nm)
    _lc = fo4_state._LSB0_VEC_CACHE.get(_lkey)
    if _lc is not None and _lc[0] is elaborator_inst_map:
        return _lc[1]
    res = (False, 0)
    inst_path, sig = nm.rsplit(".", 1)
    body = elaborator_inst_map.get(inst_path)
    if body is not None:
        try:
            sym = body.find(sig)
            if sym is not None:
                t = getattr(sym, "type", None)
                if t is not None and getattr(t, "isIntegral", False) and getattr(t, "isSimpleBitVector", False):
                    fr = getattr(t, "fixedRange", None)
                    if fr is not None:
                        left = getattr(fr, "left", None)
                        right = getattr(fr, "right", None)
                        lower = getattr(fr, "lower", None)
                        if (
                            isinstance(left, int)
                            and isinstance(right, int)
                            and isinstance(lower, int)
                            and right == 0
                            and lower == 0
                            and left >= 0
                        ):
                            res = (True, left + 1)
        except Exception:
            res = (False, 0)
    fo4_state._LSB0_VEC_CACHE[_lkey] = (elaborator_inst_map, res)
    return res


def _parse_static_bit_select(name):
    """Parse `base[k]` with canonical decimal int k; return (base, k) or None."""
    if not name or "[" not in name or not name.endswith("]"):
        return None
    base, rest = name.split("[", 1)
    m = re.fullmatch(r"(0|[1-9][0-9]*)\]", rest)
    if not m or not base:
        return None
    return (base, int(m.group(1)))


def _parse_static_slice_bounds(name):
    """Parse `base[hi:lo]` or `base[k]` with canonical decimal ints; return (base, hi, lo) or None."""
    if not name or "[" not in name or not name.endswith("]"):
        return None
    base, rest = name.split("[", 1)
    if not base:
        return None
    inner = rest[:-1]
    if ":" not in inner:
        if inner and inner.isascii() and inner.isdigit() and (len(inner) == 1 or inner[0] != "0"):
            b = int(inner)
            return (base, b, b)
        return None
    hi_s, sep, lo_s = inner.partition(":")
    if (sep and ":" not in lo_s
            and hi_s and hi_s.isascii() and hi_s.isdigit() and (len(hi_s) == 1 or hi_s[0] != "0")
            and lo_s and lo_s.isascii() and lo_s.isdigit() and (len(lo_s) == 1 or lo_s[0] != "0")):
        hi, lo = int(hi_s), int(lo_s)
        if hi >= lo:
            return (base, hi, lo)
    return None


def _unwrap_parens_shallow(node, limit=6):
    cur = node
    for _ in range(limit):
        cur = _unwrap_prop_seq_expr(cur)
        if isinstance(cur, dict) and cur.get("kind") == "ParenthesizedExpression":
            nxt = cur.get("expression") or cur.get("expr")
            if isinstance(nxt, dict):
                cur = nxt
                continue
        break
    return cur


_FLIP_CMP_OP = MappingProxyType({
    "<": ">",
    "<=": ">=",
    ">": "<",
    ">=": "<=",
    "==": "==",
    "!=": "!=",
})


def _match_add_const_cmp(op, left, right, const_map):
    """Match `(x + C1) <op> C2` (or commutative/flipped) with safe unsigned consts."""
    if op not in _FLIP_CMP_OP:
        return None
    l_c = _eval_safe_const_int(left, const_map, allow_signed=False)
    r_c = _eval_safe_const_int(right, const_map, allow_signed=False)
    if r_c is not None and l_c is None:
        add_n, c2_n, c2, eff_op = _unwrap_parens_shallow(left), right, r_c, op
    elif l_c is not None and r_c is None:
        add_n, c2_n, c2, eff_op = _unwrap_parens_shallow(right), left, l_c, _FLIP_CMP_OP[op]
    else:
        return None
    if not isinstance(add_n, dict):
        return None
    a_tok = add_n.get("operatorToken")
    a_op = (get_text_safe(a_tok) if isinstance(a_tok, dict) else (add_n.get("operator") or "")).strip()
    if a_op != "+":
        return None
    al = add_n.get("left")
    ar = add_n.get("right")
    if not isinstance(al, dict) or not isinstance(ar, dict):
        return None
    alc = _eval_safe_const_int(al, const_map, allow_signed=False)
    arc = _eval_safe_const_int(ar, const_map, allow_signed=False)
    if arc is not None and alc is None:
        return (add_n, al, ar, arc, c2_n, c2, eff_op)
    if alc is not None and arc is None:
        return (add_n, ar, al, alc, c2_n, c2, eff_op)
    return None


def _is_bool_or_1b_en(pred_node, elaborator_inst_map, global_signal_map):
    """True iff pred_node is proven 1-bit or a boolean predicate expression."""
    p = _unwrap_parens_shallow(pred_node)
    if not isinstance(p, dict):
        return False
    if _is_proven_1b(p, elaborator_inst_map):
        return True
    pk = p.get("kind", "")
    if pk in ("EqualityExpression", "InequalityExpression", "LogicalAndExpression", "LogicalOrExpression"):
        return True
    tok = p.get("operatorToken")
    op = (get_text_safe(tok) if isinstance(tok, dict) else (p.get("operator") or "")).strip()
    if op in ("==", "!=", "===", "!==", "<", "<=", ">", ">=", "&&", "||", "!"):
        return True
    return _make_strict_width_fn(global_signal_map, elaborator_inst_map)(p) == 1


def _try_onehot_decode_or(terms, raw_d, ctx, _depth, sig):
    """Attempt consumer-side one-hot decode OR materialization (data cone only)."""
    if ctx.in_icg_en or not terms or len(terms) < 2:
        return None
    gsm = ctx.signal_map
    emap = ctx.inst_map
    strict_w = _make_strict_width_fn(gsm, emap)
    sgn_fn = _make_signed_lookup(emap, path_cache=ctx.signed_path_memo)
    cmap = _safe_param_map()

    def _resolve_bit_sel(term):
        t = _unwrap_parens_shallow(term)
        if not isinstance(t, dict) or t.get("kind") not in ("IdentifierSelectName", "ElementSelectExpression"):
            return None
        nm = extract_single_name(t)
        parsed = _parse_static_bit_select(nm)
        if parsed is None:
            return None
        base_nm, bit_idx = parsed
        if base_nm in ctx.current_path:
            return None
        if fo4_state._ARRAY_BASE_INDEX.get(base_nm + "[", ()):
            return None
        ok_vec, dec_w = _is_lsb0_packed_vector(emap, base_nm)
        if not ok_vec:
            return None
        drv = gsm.get(base_nm)
        if not isinstance(drv, dict):
            return None
        return (drv, bit_idx, dec_w)

    matched = analyze_onehot_decode_or_bit(
        terms,
        _resolve_bit_sel,
        const_map=cmap,
        signed_fn=lambda n: infer_signedness(n, signed_lookup=sgn_fn),
        width_fn=strict_w,
        en_ok_fn=lambda p: _is_bool_or_1b_en(p, emap, gsm),
    )
    if not matched:
        return None

    port_ds = []
    win_d, win_st = -1.0, []
    for item in matched:
        ed, est = calculate_tree_delay(item["en"], ctx, _depth + 1)
        ad, ast = calculate_tree_delay(item["addr"], ctx, _depth + 1)
        if _has_incomplete_stop(est) or _has_incomplete_stop(ast):
            return None
        ed = max(0.0, ed)
        ad = max(0.0, ad)
        en_inv = item["en_inverted"]
        en_total = ed + (0.5 if en_inv else 0.0)
        cmp_d = op_fo4("==", item["addr_width"])
        cmp_total = ad + cmp_d
        if en_total >= cmp_total:
            p_base_d, p_base_st = en_total, list(est)
            if en_inv:
                p_base_st.append(_make_stage(0.5, "Unary LogNot", signal="!en"))
        else:
            p_base_d, p_base_st = cmp_total, list(ast)
            p_base_st.append(_make_stage(cmp_d, "Eq (onehot-dec)", bit_width=item["addr_width"], signal=f"addr=={item['bit_idx']}"))
        p_d = p_base_d + 1.0
        p_st = p_base_st + [_make_stage(1.0, "And (onehot-en)", bit_width=1, signal=f"en&&addr=={item['bit_idx']}")]
        port_ds.append(p_d)
        if p_d > win_d:
            win_d, win_st = p_d, p_st
    mat_d = huffman_xor_tree_delay(port_ds, xor_delay=1.0)
    if mat_d >= raw_d:
        return None
    or_d = round(max(0.0, mat_d - win_d), 6)
    out = list(win_st)
    out.append(_make_stage(or_d, f"OneHotDecOr {len(matched)}-p", bit_width=1, signal=sig))
    return (win_d + or_d, out)


def _flatten_gf2_cached(node, ctx):
    """Memoize flatten_gf2_xor(node) (including overflow None) within ctx.gf2_flatten_memo."""
    memo = ctx.gf2_flatten_memo
    nid = id(node)
    ent = memo.get(nid)
    if ent is not None and ent[0] is node:
        return ent[1]
    res = flatten_gf2_xor(
        node, const_map=_safe_param_map(), max_nodes=256,
        _canon_memo=fo4_state._NODE_CANON_CACHE,
    )
    if len(memo) < 16384:
        memo[nid] = (node, res)
    return res


def _try_gf2_xor(gf2_res, raw_d, ctx, _depth, sig, width):
    """Price a flattened GF(2) XOR result with stop-safety and min(gf2, raw)."""
    if gf2_res is None:
        return None
    surv = gf2_res["surviving"]
    canc = gf2_res["cancelled"]
    had_cancel = gf2_res["had_cancellation"]
    if gf2_res.get("had_raw"):
        return None
    if not had_cancel and len(surv) < 3:
        return None
    for c_leaf in canc:
        _, cst = calculate_tree_delay(c_leaf, ctx, _depth + 1)
        if _has_incomplete_stop(cst):
            return None
    if not surv:
        return (0.0, [_make_stage(0.0, "Const/Param", signal="[gf2-xor-0]")])
    surv_arrs = []
    worst_d, worst_st = -1.0, []
    for s_leaf in surv:
        sd, sst = calculate_tree_delay(s_leaf, ctx, _depth + 1)
        if _has_loopbreak_or_trunc(sst):
            return None
        sd = max(0.0, sd)
        surv_arrs.append(sd)
        if (sd > worst_d
                or (sd == worst_d and _is_const_only(worst_st) and not _is_const_only(sst))):
            worst_d, worst_st = sd, sst
    if len(surv) == 1:
        out = list(worst_st)
        out.append(_make_stage(0.0, "GF2-Xor (cancel)", bit_width=width, signal=sig))
        return (max(0.0, worst_d), out)
    gf2_d = huffman_xor_tree_delay(surv_arrs, xor_delay=1.6)
    if gf2_d > raw_d or (not had_cancel and gf2_d >= raw_d):
        return None
    worst_d = max(0.0, worst_d)
    step_d = round(max(0.0, gf2_d - worst_d), 6)
    out = list(worst_st)
    out.append(_make_stage(step_d, f"GF2-Xor {len(surv)}-op", bit_width=width, signal=sig))
    return (worst_d + step_d, out)


def _subtree_contains_obj(root, target):
    """Iterative identity check: True iff exact dict `target` appears anywhere inside `root`."""
    if root is target:
        return True
    if not isinstance(root, (dict, list)) or not isinstance(target, dict):
        return False
    stack = [root]
    seen = set()
    while stack:
        cur = stack.pop()
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        if isinstance(cur, dict):
            if cur is target:
                return True
            if cur.get("kind") in ("ArtificialSsaSlot", "IdentifierName"):
                continue
            for v in cur.values():
                if isinstance(v, (dict, list)):
                    stack.append(v)
        else:
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
    return False


def _lookup_ssa_expr(sid):
    """Return the bound AST dict for `sid` from the innermost active SSA expr frame."""
    if not sid:
        return None
    for env in reversed(fo4_state._SSA_EXPR_STACK):
        expr = env.get(sid)
        if expr is not None:
            return expr
    return None


def _ssa_width_sig_update(parent_sig, fnarg_items):
    """Update top entry of fo4_state._SSA_WIDTH_SIG from parent_sig and __fnarg_ bindings."""
    if not fo4_state._SSA_WIDTH_SIG or not fnarg_items:
        return
    if len(fnarg_items) <= 32 and len(fo4_state._SSA_WIDTH_CANON) < 4096:
        ckey = (parent_sig, fnarg_items)
        sig = fo4_state._SSA_WIDTH_CANON.get(ckey)
        if sig is None:
            fo4_state._SSA_WIDTH_SEQ[0] += 1
            sig = fo4_state._SSA_WIDTH_SEQ[0]
            fo4_state._SSA_WIDTH_CANON[ckey] = sig
    else:
        fo4_state._SSA_WIDTH_SEQ[0] += 1
        sig = fo4_state._SSA_WIDTH_SEQ[0]
    fo4_state._SSA_WIDTH_SIG[-1] = sig


def _subtrees_use_ssa_slot(roots, target_sid):
    """Iterative check: True iff any root reaches `ArtificialSsaSlot(target_sid)`."""
    if not target_sid or not roots:
        return False
    stack = list(roots)
    seen_ids = set()
    seen_sids = set()
    while stack:
        cur = stack.pop()
        if not isinstance(cur, (dict, list)):
            continue
        cid = id(cur)
        if cid in seen_ids:
            continue
        seen_ids.add(cid)
        if isinstance(cur, dict):
            kind = cur.get("kind")
            if kind == "IdentifierName":
                continue
            if kind == "ArtificialSsaSlot":
                sid = (cur.get("slot_tag") or {}).get("text", "")
                if sid == target_sid:
                    return True
                if sid and sid not in seen_sids:
                    seen_sids.add(sid)
                    bexpr = _lookup_ssa_expr(sid)
                    if isinstance(bexpr, dict):
                        stack.append(bexpr)
                continue
            for v in cur.values():
                if isinstance(v, (dict, list)):
                    stack.append(v)
        else:
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
    return False


def _ast_has_seq_graph(node, memo=None):
    """Iterative check: True iff `node` contains an ArtificialSeqGraph before crossing identifiers."""
    if not isinstance(node, (dict, list)):
        return False
    if memo is not None and isinstance(node, dict):
        ent = memo.get(id(node))
        if ent is not None and ent[0] is node:
            return ent[1]
    stack = [node]
    seen = set()
    res = False
    while stack:
        cur = stack.pop()
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        if isinstance(cur, dict):
            k = cur.get("kind", "")
            if k == "ArtificialSeqGraph":
                res = True
                break
            if k in ("ArtificialSsaSlot", "IdentifierName", "IdentifierSelectName"):
                continue
            for kk, vv in cur.items():
                if kk not in _W31_PURE_TOKEN_KEYS and isinstance(vv, (dict, list)):
                    stack.append(vv)
        else:
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
    if memo is not None and isinstance(node, dict) and len(memo) < 16384:
        memo[id(node)] = (node, res)
    return res


def _collect_seq_graph_targets(bindings, gmap, sg_memo=None, has_sg_memo=None):
    """Collect signal keys in `gmap` referenced by `bindings` whose drivers contain ArtificialSeqGraph."""
    out = []
    seen_targets = set()
    for b in bindings:
        if not isinstance(b, dict):
            continue
        bexpr = b.get("expr")
        if not isinstance(bexpr, dict):
            continue
        bid = id(bexpr)
        b_targets = None
        if sg_memo is not None:
            ent = sg_memo.get(bid)
            if ent is not None and ent[0] is bexpr:
                b_targets = ent[1]
        if b_targets is None:
            found = []
            seen_b = set()
            seen_nodes = set()
            stack = [bexpr]
            while stack:
                cur = stack.pop()
                cid = id(cur)
                if cid in seen_nodes:
                    continue
                seen_nodes.add(cid)
                if isinstance(cur, dict):
                    k = cur.get("kind", "")
                    if k == "ArtificialSsaSlot":
                        continue
                    if k in ("IdentifierName", "IdentifierSelectName", "MemberAccessExpression", "ScopedName"):
                        nm = extract_single_name(cur)
                        if nm:
                            cand = nm if nm in gmap else _normalize_brackets(nm)
                            if cand not in gmap and "[" in nm:
                                p = nm.rfind("[")
                                if p > 0 and nm[:p] in gmap:
                                    cand = nm[:p]
                            if cand in gmap and cand not in seen_b:
                                seen_b.add(cand)
                                if _ast_has_seq_graph(gmap[cand], memo=has_sg_memo):
                                    found.append(cand)
                        continue
                    for kk, vv in cur.items():
                        if kk not in _W31_PURE_TOKEN_KEYS and isinstance(vv, (dict, list)):
                            stack.append(vv)
                else:
                    for it in cur:
                        if isinstance(it, (dict, list)):
                            stack.append(it)
            b_targets = tuple(found)
            if sg_memo is not None and len(sg_memo) < 16384:
                sg_memo[bid] = (bexpr, b_targets)
        for cand in b_targets:
            if cand not in seen_targets:
                seen_targets.add(cand)
                out.append(cand)
    return out


def _flatten_priority_ternary(node, is_self_q_fn):
    """Flatten a right-nested ConditionalExpression chain with no inner self-Q.

    Returns (sels, datas) with len(datas) == len(sels) + 1, or None if not a
    pure N>=3 chain.
    """
    sels = []
    datas = []
    seen_sids = set()
    cur = node
    while isinstance(cur, dict):
        for _ in range(6):
            cur = _unwrap_prop_seq_expr(cur)
            if isinstance(cur, dict) and cur.get("kind") == "ParenthesizedExpression":
                nxt = cur.get("expression") or cur.get("expr")
                if isinstance(nxt, dict):
                    cur = nxt
                    continue
            break
        if isinstance(cur, dict) and cur.get("kind") == "ArtificialSsaSlot":
            sid = (cur.get("slot_tag") or {}).get("text", "")
            if not sid or sid in seen_sids:
                break
            s_expr = _lookup_ssa_expr(sid)
            if not isinstance(s_expr, dict):
                break
            for _ in range(6):
                s_expr = _unwrap_prop_seq_expr(s_expr)
                if isinstance(s_expr, dict) and s_expr.get("kind") == "ParenthesizedExpression":
                    nxt = s_expr.get("expression") or s_expr.get("expr")
                    if isinstance(nxt, dict):
                        s_expr = nxt
                        continue
                break
            if not isinstance(s_expr, dict) or s_expr.get("kind") != "ConditionalExpression":
                break
            if _subtrees_use_ssa_slot(sels + datas, sid):
                return None
            seen_sids.add(sid)
            cur = s_expr
        if not isinstance(cur, dict) or cur.get("kind") != "ConditionalExpression":
            break
        pred = cur.get("predicate")
        left = cur.get("left")
        right = cur.get("right")
        if pred is None or not isinstance(left, dict) or not isinstance(right, dict):
            return None
        if is_self_q_fn(left) or is_self_q_fn(right):
            return None
        r_unw = right
        for _ in range(6):
            r_unw = _unwrap_prop_seq_expr(r_unw)
            if isinstance(r_unw, dict) and r_unw.get("kind") == "ParenthesizedExpression":
                nxt = r_unw.get("expression") or r_unw.get("expr")
                if isinstance(nxt, dict):
                    r_unw = nxt
                    continue
            break
        if isinstance(r_unw, dict) and r_unw.get("kind") == "ConditionalExpression":
            if _subtree_contains_obj(left, r_unw):
                return None
        elif isinstance(r_unw, dict) and r_unw.get("kind") == "ArtificialSsaSlot":
            rsid = (r_unw.get("slot_tag") or {}).get("text", "")
            if rsid and _subtrees_use_ssa_slot([pred, left], rsid):
                return None
        sels.append(pred)
        datas.append(left)
        cur = right
    if len(sels) < 2 or not isinstance(cur, dict):
        return None
    if is_self_q_fn(cur):
        return None
    datas.append(cur)
    return (sels, datas)


_DAG_MEMO_SKIP_KINDS = frozenset((
    "IdentifierName", "IdentifierSelectName", "MemberAccessExpression",
    "ElementSelectExpression", "ScopedName",
    "IntegerLiteralExpression", "IntegerVectorExpression",
    "UnbasedUnsizedLiteralExpression", "RealLiteralExpression",
    "TimeLiteralExpression", "StringLiteralExpression",
    "ArtificialSsaSlot", "ParenthesizedExpression",
))
_DAG_MEMO_CAP = 4
_EMPTY_FS = frozenset()


def _collect_dyn_sels_from_sel(sel_node, depth=0):
    """Unwrap nested selector AST nodes and return potentially dynamic index expressions."""
    if depth > 8 or not isinstance(sel_node, dict):
        return []
    sk = sel_node.get("kind", "")
    if sk in ("BitSelect", "ElementSelect"):
        inner = sel_node.get("expr") or sel_node.get("selector") or {}
        return _collect_dyn_sels_from_sel(inner, depth + 1)
    if sk in ("AscendingRangeSelect", "DescendingRangeSelect"):
        l = sel_node.get("left", {})
        return [l] if isinstance(l, dict) else []
    if sk in ("SimpleRangeSelect", "RangeSelect"):
        return []
    return [sel_node]


def _is_runtime_selector_expr(expr, elaborator_inst_map):
    """Conservative runtime-selector check shared by IdentifierSelectName and ArtificialExprSelect."""
    if not isinstance(expr, dict):
        return False
    if expr.get("__uninit_decl"):
        return True
    if expr.get("kind") == "IntegerLiteralExpression":
        _lt = expr.get("literal")
        if isinstance(_lt, dict):
            _txt = _lt.get("text", "")
            if _txt and _txt.isascii() and _txt.isdigit():
                return False
    if _eval_const_int(expr) is not None:
        return False
    _stk = [expr]
    _seen = set()
    while _stk:
        _cur = _stk.pop()
        _cid = id(_cur)
        if _cid in _seen:
            continue
        _seen.add(_cid)
        if isinstance(_cur, dict):
            if _cur.get("kind") == "ArtificialSsaSlot" or _cur.get("__uninit_decl"):
                return True
            for _kk, _vv in _cur.items():
                if _kk not in ("trivia", "operatorToken", "identifier", "literal") and isinstance(_vv, (dict, list)):
                    _stk.append(_vv)
        elif isinstance(_cur, list):
            for _it in _cur:
                if isinstance(_it, (dict, list)):
                    _stk.append(_it)
    nm0 = extract_single_name(expr)
    if nm0 and _is_parameter_name(nm0, elaborator_inst_map):
        return False
    if nm0 and '[' in nm0 and _is_parameter_name(nm0.split('[')[0], elaborator_inst_map):
        return False
    for nm in extract_signals(expr):
        cleaned = nm
        while '[' in cleaned:
            nxt = _BRACKET_RE.sub('', cleaned, count=1)
            if nxt == cleaned:
                break
            cleaned = nxt
        parts = cleaned.split(".")
        if len(parts) < 2:
            continue
        sig = parts[-1]
        inst_path = ".".join(parts[:-1])
        if inst_path not in elaborator_inst_map:
            continue
        try:
            sym = elaborator_inst_map[inst_path].find(sig)
            if sym is None:
                continue
            sk_str = str(getattr(sym, "kind", ""))
            if any(k in sk_str for k in ("Port", "Net", "Variable")):
                return True
            continue
        except Exception as _e:
            fo4_state._DYNSEL_PROBE_EXC[0] += 1
            logging.getLogger(__name__).debug(
                "[DynSel] selector probe raised (%r) -- treated as static", _e)
            continue
    return False


def calculate_tree_delay(node, ctx, _depth=0, _ctx_signed=None):
    """Recursively bill an expression-AST `node` and return (delay, stages).

    THE numeric core: dispatches on node['kind'] (identifiers -> signal-map
    lookup with memoization + LoopBreak self-reference cut; binary/unary ops ->
    op_fo4(op, width); ternary -> mux model incl. the C1 en-pin case; concat /
    select / reduction / compound-adder / decoded-vs-priority mux dispatch;
    const folding), walking operands depth-first and keeping the WORST operand
    chain. `ctx` is the per-run RunCtx (signal map, shared memo, per-root
    current_path seed, elab services); `_depth` guards runaway recursion
    (DEPTH_LIMIT -> truncation counted via fo4_state._DEPTH_LIMIT_HITS).
    Returns (comb_delay_LD: float, stages: list of _make_stage dicts, worst
    chain first-to-last).

    W23-LOOPFORM round-4 fix 1(a) (memo-safe stamp -- closes the round-3
    taint-vs-memo BLOCKER): this is now a thin wrapper around
    _calculate_tree_delay_impl (the original body, moved verbatim below,
    unchanged). ctx.memo caches (delay, stages) keyed by signal name for
    the WHOLE run; a LATER terminal that hits the memo for a name whose
    evaluation touched a capped site never re-enters this function for
    that subtree, so adding the site to fo4_state._CAPPED_TAINT alone
    (round-3) is invisible to it. Tagging the FIRST stage of THIS call's
    own return value with `_capped=<site>` when `node` itself carries
    `__capped` means the memoized STAGES list carries the mark forever --
    the in-report scan's stamp check (cli.py) reads stage `_capped`
    regardless of how the stage got into the path (fresh walk or memo
    hit), so no wrapper restructuring of the memo read/write sites is
    needed for this half of the fix (see fix 1(b), the companion restore-
    on-hit half -- folded into MemoEntry.taint and _memo_lookup by W24-B,
    ledger 46.1b, replacing the original round-4/5 _MEMO_TAINT dict).

    W23-LOOPFORM round-5 fix 1 (BLOCKER, frame stack): the wrapper also
    pushes/pops fo4_state._TAINT_STACK, one frame per node visited (a
    strict superset of "identifier evaluation" -- see the docstring on
    _TAINT_STACK in fo4_state.py for why a non-identifier node's frame is
    a harmless pass-through). Push happens unconditionally before calling
    the impl; the try/finally guarantees the matching pop fires even on
    an exception unwind (_SignalTimeout/_GlobalTimeout), and the popped
    frame is merged into the new top-of-stack (the caller's frame) so
    taint recorded arbitrarily deep in a subtree surfaces at every
    enclosing identifier's own memo-taint snapshot.

    W24-B (ledger 46.1b): each frame is now `[taint_set, tested_set]`
    (slot 0 unchanged from round-5; slot 1 is the new TESTED set DepSet.
    __contains__ records into) -- the merge-on-pop below ORs BOTH slots,
    so a dependency-memo write anywhere in this subtree sees everything
    tested underneath it, exactly like taint already did.

    W28-M1 P1 (armed only): _impl returns its DynSel / identifier memo hit
    as this call's result, so every call is a W27 evaluation and _impl runs
    inside its own evaluation frame; knob off this costs the one test.

    W28-M2/M3 (armed only): the call also opens its shadow frame and, for an
    identifier-kind node, its M2 frame; both close on every exit (an
    exception exit closes the M2 frame as aborted). Knob off: two tests."""
    _capped_tag = node.get("__capped") if isinstance(node, dict) else None
    if _depth == 0:
        _cur_dm_ctx = (
            fo4_state._R3_SCOPE[0],
            fo4_state._W1_GENERATION[0],
            fo4_state._FEATAB_FROM[0],
            len(ctx.signal_map),
        )
        if ctx.dag_memo_ctx != _cur_dm_ctx:
            ctx.dag_memo.clear()
            ctx.ssa_env_ids.clear()
            ctx.ssa_bind_memo.clear()
            ctx.gf2_flatten_memo.clear()
            ctx.sg_target_memo.clear()
            ctx.ast_has_sg_memo.clear()
            ctx.bool_opt_memo.clear()
            ctx.dag_memo_ctx = _cur_dm_ctx
        else:
            if ctx.dag_memo:
                ctx.dag_memo.clear()
            if ctx.ssa_env_ids:
                ctx.ssa_env_ids.clear()
        if ctx.canon_memo:
            ctx.canon_memo.clear()
        if ctx.const_int_memo:
            ctx.const_int_memo.clear()
        if ctx.signed_gen != fo4_state._W1_GENERATION[0] or len(ctx.signed_memo) > 65536:
            if ctx.signed_memo:
                ctx.signed_memo.clear()
            if ctx.signed_path_memo:
                ctx.signed_path_memo.clear()
            if ctx.signed_ssa_memo:
                ctx.signed_ssa_memo.clear()
            if ctx.signed_gen != fo4_state._W1_GENERATION[0] and ctx.bool_opt_memo:
                ctx.bool_opt_memo.clear()
        elif len(ctx.signed_ssa_memo) > 256:
            ctx.signed_ssa_memo.clear()
        if ctx.gf2_skip_ids:
            ctx.gf2_skip_ids.clear()
        if ctx.ssa_frame_ids:
            ctx.ssa_frame_ids.clear()
        ctx.signed_gen = fo4_state._W1_GENERATION[0]
    _use_dag_memo = (
        _depth > 0
        and not _M2_ON
        and isinstance(node, dict)
        and node is not _W30_RR[0]
        and node is not _W30_PI[0]
        and node.get("kind", "") not in _DAG_MEMO_SKIP_KINDS
        and not (node is fo4_state._W4_RHS_ROOT[0] and node.get("kind") == "ArtificialMux" and node.get("__seq_non_else"))
    )
    if _use_dag_memo:
        _eff_s = (_depth == 0) if _ctx_signed is None else bool(_ctx_signed)
        _ssa_fid = ctx.ssa_frame_ids[-1] if ctx.ssa_frame_ids else 0
        _dkey = (id(node), _eff_s, ctx.in_icg_en, _ssa_fid)
    if _M23_ON:
        _m23f = _m23_open(node)
    fo4_state._TAINT_STACK.append([set(), set(), False, 0])
    _dt = fo4_state._DYN_TRACKER[0]
    if _dt is not None:
        _dt.push_frame()
    _root_seq_susp = _suspend_seq_self(ctx) if (_depth == 0 and ctx.scc_step is None) else None
    _root_lhs_fr = _swap_w4_lhs_tok(ctx, fo4_state._W4_LHS[0], node) if (_depth == 0 and ctx.scc_step is None) else None
    try:
        _dag_hit = False
        if _use_dag_memo:
            _cur_p = ctx.current_path
            _max_d = fo4_state._DELAY_MAX_DEPTH
            _hit_ent = None
            _hit_trunc = False
            _dm_entries = ctx.dag_memo.get(_dkey)
            if _dm_entries:
                for _ent in _dm_entries:
                    if (_ent[0] is node and _ent[3] <= _cur_p
                            and _cur_p.isdisjoint(_ent[4])
                            and _depth + _ent[6] <= _max_d):
                        _hit_ent = _ent
                        break
            if _hit_ent is None:
                _dm_t_entries = ctx.dag_memo.get((id(node), _eff_s, ctx.in_icg_en, _ssa_fid, _depth))
                if _dm_t_entries:
                    for _ent in _dm_t_entries:
                        if (_ent[0] is node and _ent[3] <= _cur_p
                                and _cur_p.isdisjoint(_ent[4])):
                            _hit_ent = _ent
                            _hit_trunc = True
                            break
            if _hit_ent is not None:
                (_dn_obj, _dv, _dst, _de, _dn, _dtaint, _dspan,
                 _ddh, _ddm, _m3sh, _m3shb, _m3fi, _m3rr) = _hit_ent
                _fr_top = fo4_state._TAINT_STACK[-1]
                if _hit_trunc:
                    _fr_top[2] = True
                if _dtaint:
                    fo4_state._CAPPED_TAINT |= _dtaint
                    _fr_top[0] |= _dtaint
                if _W27_AGREE_ON:
                    _w27_hit_merge(_fr_top, _de, _dn)
                else:
                    _fr_top[1] |= _de
                    _fr_top[1] |= _dn
                if _depth + _dspan > _fr_top[3]:
                    _fr_top[3] = _depth + _dspan
                if _W30_BOOKL[0] and _depth + _dspan > _W30_HW[0]:
                    _W30_HW[0] = _depth + _dspan
                if _dt is not None:
                    if _ddh:
                        _dt._hits |= _ddh
                        _dt._stack[-1][0] |= _ddh
                    if _ddm:
                        _dt._misses |= _ddm
                        _dt._stack[-1][1] |= _ddm
                if _M3_ON:
                    _m3_top = _M3_STACK[-1]
                    _m3_top[0] |= _m3sh
                    _m3_top[5] |= _m3shb
                    if _m3fi:
                        _M3_FIRE[0] += 1
                        _M3C["fires_carried"] += 1
                    if _m3rr:
                        _M3_RRT[0] += 1
                delay, stages = _dv, _dst
                _dag_hit = True
        if not _dag_hit and _depth == 0 and ctx.scc_step is None and not fo4_state._FEATAB_FROM[0]:
            _root_lhs = fo4_state._W4_LHS[0]
            if _root_lhs and node is ctx.signal_map.get(_root_lhs):
                _rs_smap, _, _rs_cbt, _, _ = _opt_dense_scc_info(ctx)
                _rs_tag = _rs_smap.get(_root_lhs) if _rs_smap else None
                if _rs_tag is not None:
                    _rs_comp = _rs_cbt[_rs_tag][0]
                    if len(_rs_comp) > len(ctx.current_path) or not all(set.__contains__(ctx.current_path, _u) for _u in _rs_comp):
                        _root_scc = _w4_scc_dispatch(_root_lhs, node, ctx, 0)
                        if _root_scc is not None:
                            delay, stages = _root_scc
                            _dag_hit = True
        if not _dag_hit:
            if _W27_AGREE_ON:
                delay, stages = _w27_eval_frame(_calculate_tree_delay_impl,
                                                node, ctx, _depth, _ctx_signed)
            else:
                delay, stages = _calculate_tree_delay_impl(node, ctx, _depth, _ctx_signed)
            if _use_dag_memo:
                _fr_cur = fo4_state._TAINT_STACK[-1]
                if len(_fr_cur[1]) <= _O1_TESTED_CAP:
                    if _fr_cur[1]:
                        _ft = frozenset(_fr_cur[1])
                        _de = _intern_frozenset(_ft.intersection(ctx.current_path))
                        _dn = _intern_frozenset(_ft.difference(_de))
                    else:
                        _de = _dn = _EMPTY_FS
                    _dtaint = _intern_frozenset(frozenset(_fr_cur[0])) if _fr_cur[0] else _EMPTY_FS
                    _dspan = max(0, _fr_cur[3] - _depth)
                    _ddh = (frozenset(_dt._stack[-1][0])
                            if (_dt is not None and _dt._stack and _dt._stack[-1][0])
                            else frozenset())
                    _ddm = (frozenset(_dt._stack[-1][1])
                            if (_dt is not None and _dt._stack and _dt._stack[-1][1])
                            else frozenset())
                    if _M3_ON:
                        _m3f = _m3_final(_M3_STACK[-1])
                        _m3sh = frozenset(_m3f[0])
                        _m3shb = frozenset(_m3f[5])
                        _m3fi = (_M3_FIRE[0] != _m3f[2])
                        _m3rr = (_M3_RRT[0] != _m3f[4])
                    else:
                        _m3sh = _m3shb = frozenset()
                        _m3fi = _m3rr = False
                    _dm_ent = (node, delay, stages, _de, _dn, _dtaint, _dspan,
                               _ddh, _ddm, _m3sh, _m3shb, _m3fi, _m3rr)
                    _store_key = (id(node), _eff_s, ctx.in_icg_en, _ssa_fid, _depth) if _fr_cur[2] else _dkey
                    _dm_lst = ctx.dag_memo.get(_store_key)
                    if _dm_lst is None:
                        ctx.dag_memo[_store_key] = [_dm_ent]
                    else:
                        _dm_lst.append(_dm_ent)
                        if len(_dm_lst) > _DAG_MEMO_CAP:
                            del _dm_lst[0]
    except BaseException:
        if _M23_ON:
            _m23_abort(_m23f)
        raise
    finally:
        if _root_lhs_fr is not None:
            _restore_w4_lhs_tok(ctx, _root_lhs_fr)
        if _root_seq_susp is not None:
            _resume_seq_self(ctx, _root_seq_susp)
        if _dt is not None:
            _dt.pop_frame()
        _frame = fo4_state._TAINT_STACK.pop()
        if fo4_state._TAINT_STACK:
            _p = fo4_state._TAINT_STACK[-1]
            if _frame[0]:
                _p[0] |= _frame[0]
            if _W27_AGREE_ON:
                _w27_merge(_p, _frame[1], True)
            elif _frame[1]:
                # PERF-2b (ledger 50.24, design alpha): when the parent's
                # TESTED is EMPTY it takes the child's set OBJECT instead of
                # a copy (the same contents; LDE_PERF2B_OFF=1 copies).
                # INVARIANT: the popped child frame is dead after this pop,
                # and nothing else holds its TESTED object; nothing holds
                # the parent's old (empty) one either -- every reader
                # indexes the frame at use. Audited readers: DepSet /
                # M3DepSet.__contains__ and the two lookups' HIT unions
                # re-read _stack[-1][1] each time; _w4_walk_signal's
                # isolated frame is only read by its _memo_store (len,
                # frozenset) and its own pop still copies; _memo_store
                # builds fresh frozensets and keeps no TESTED; the shard
                # capture excludes _TAINT_STACK by name. NEVER alias at a
                # memo HIT: E and N are frozensets shared with memo entries.
                # LDE_PERF2B_CHECK=1 asserts the invariant at every alias.
                if _p[1] or _PERF2B_OFF:
                    _p[1] |= _frame[1]
                else:
                    if _PERF2B_CHECK:
                        _perf2b_alias_check(_frame[1])
                    _p[1] = _frame[1]
            if _frame[2]:
                _p[2] = True
            if _frame[3] > _p[3]:
                _p[3] = _frame[3]
    if _M23_ON:
        _m23_close(_m23f, delay, stages)
    if _capped_tag and stages and not stages[0].get("_capped"):
        stages = [dict(stages[0], _capped=_capped_tag)] + list(stages[1:])
    return (delay, stages)


def _calculate_tree_delay_impl(node, ctx, _depth=0, _ctx_signed=None):
    """Original calculate_tree_delay dispatch body (unchanged), called
    through the calculate_tree_delay() wrapper above (round-4 fix 1a)."""
    _eff_ctx_signed = (_depth == 0) if _ctx_signed is None else bool(_ctx_signed)
    # W24-fresh-context-V1b (depth-span half of the memo-hole fix): stamp
    # the CURRENT frame's max_depth_seen slot with `_depth` UNCONDITIONALLY,
    # before anything else (including the depth-limit check below), so the
    # deepest point reached is recorded even on the call that trips the
    # cap. See the _TAINT_STACK slot-3 docstring in fo4_state.py.
    if fo4_state._TAINT_STACK:
        _top_frame = fo4_state._TAINT_STACK[-1]
        if _depth > _top_frame[3]:
            _top_frame[3] = _depth
    # W22 A1 (log-only instrument): every entry into the walk.
    fo4_state._W22["walk_entries"] += 1
    # RunCtx (step 8): unpack the invariant delay-phase state into the local
    # names the body already uses, so the body is unchanged and only the
    # recursive calls thread `ctx`. current_path is a shared mutable set (add/
    # discard during recursion); the others are shared across roots.
    global_signal_map = ctx.signal_map
    memo = ctx.memo
    current_path = ctx.current_path
    rhs_dependencies = ctx.rhs_deps
    elaborator_inst_map = ctx.inst_map
    # Cooperative timeout check, throttled to one branch per N entries to keep
    # the per-call overhead negligible. Either the per-signal deadline or the
    # global timeout flag triggers a typed exception that the main loop catches.
    fo4_state._ABORT_COUNTER[0] += 1
    if fo4_state._ABORT_COUNTER[0] >= fo4_state._ABORT_CHECK_PERIOD:
        fo4_state._ABORT_COUNTER[0] = 0
        if fo4_state._GLOBAL_TIMED_OUT[0]: raise fo4_state._GlobalTimeout()
        if fo4_state._SIGNAL_DEADLINE[0] > 0.0 and time.time() > fo4_state._SIGNAL_DEADLINE[0]:
            raise fo4_state._SignalTimeout()
        # W22 A3(iii): heartbeat, in the SAME already-throttled window
        # (zero extra time.time() calls in the common non-firing case beyond
        # the one this branch already pays).
        fo4_state._w22_heartbeat_check(_depth)

    if _depth > fo4_state._DELAY_MAX_DEPTH:
        # m6 (throttled warn): everything below this depth is billed 0.0 --
        # an under-count. Warn on the FIRST hit; total count reported at end
        # of run so a truncated number is never log-silent.
        fo4_state._DEPTH_LIMIT_HITS[0] += 1
        if fo4_state._DEPTH_LIMIT_HITS[0] == 1:
            logging.getLogger(__name__).warning(
                "[DEPTH-LIMIT] expression recursion exceeded %d -- deeper "
                "logic TRUNCATED to 0.0 (under-count); total count reported "
                "at end of run", fo4_state._DELAY_MAX_DEPTH)
        # W24-fresh-context-V1 (memo hole, verifier V1): stamp the CURRENT
        # frame's depth_trunc slot so _memo_store refuses to cache whatever
        # identifier/walked-key evaluation encloses this truncated subtree --
        # a memo entry has no per-entry depth to gate a later, SHALLOWER
        # reader on, so a stored truncated value would silently serve a
        # wrong 0.0 to a caller that never should have hit the cap.
        if fo4_state._TAINT_STACK:
            fo4_state._TAINT_STACK[-1][2] = True
        return (0.0, [_make_stage(0.0, "DEPTH_LIMIT",
                                  signal=f"recursion_limit_hit (>{fo4_state._DELAY_MAX_DEPTH})")])
    if not isinstance(node, dict):
        return (0.0, [_make_stage(0.0, "Unknown", signal=str(node))])

    # W23-LOOPFORM round-3 fix (V1, taint propagation -- replaces the
    # refuted substring name-based fallback). ANY node walked while
    # computing the CURRENT terminal's delay that carries `__capped` (the
    # "module:var" cap-hit site id, stamped at every unroll site: V2a's
    # ArtificialMux, the ArtificialPopcount handler below, and the
    # fn-inline unroller's returned expr tree) marks the whole terminal as
    # touched by that capped loop -- regardless of how deep this node sits
    # or what shape wraps it (an identifier lookup, a struct field, a
    # renamed endpoint stage). cli.py's terminal loop clears
    # fo4_state._CAPPED_TAINT before each root and snapshots it right after
    # calculate_tree_delay returns, so the end-of-run in-report scan can
    # attribute a capped loop to a path structurally instead of by text.
    _capped_tag = node.get("__capped")
    if _capped_tag:
        fo4_state._CAPPED_TAINT.add(_capped_tag)
        # W23-LOOPFORM round-5 fix 1 (BLOCKER): unconditional ADD to the
        # CURRENT frame's own set -- never a diff against a snapshot, so
        # this records the touch even when _CAPPED_TAINT already had the
        # site from an earlier, unrelated part of the same terminal.
        if fo4_state._TAINT_STACK:
            fo4_state._TAINT_STACK[-1][0].add(_capped_tag)

    kind = node.get("kind", "")
    text = node.get("text", "")

    # UNIVERSAL const-binop / const-unary collapse. Any expression whose entire
    # subtree resolves to compile-time constants (parameters, genvars, enum values,
    # literals) folds to 0 delay regardless of operator. Syntactic check only -- no
    # recursion through calculate_tree_delay -- so this is a cheap defensive backstop
    # for paths that bypass the per-handler const-fold checks below.
    if isinstance(node.get("left"), dict) and isinstance(node.get("right"), dict):
        if _node_is_const_subtree(node, elaborator_inst_map):
            return (0.0, [_make_stage(0.0, "Const/Param",
                                      signal=LazySignal(_sig_operand, node))])
    elif isinstance(node.get("operand"), dict):
        if _node_is_const_subtree(node, elaborator_inst_map):
            return (0.0, [_make_stage(0.0, "Const/Param",
                                      signal=LazySignal(_sig_operand, node))])

    # Numeric literals -- compile-time constants; emit a single Const/Param stage so
    # parent ops can detect "all-const" subtrees and collapse delay.
    if kind in ("IntegerLiteralExpression", "IntegerVectorExpression",
                "UnbasedUnsizedLiteralExpression", "RealLiteralExpression",
                "TimeLiteralExpression", "StringLiteralExpression"):
        if node.get("__uninit_decl"):
            return (0.0, [_make_stage(0.0, "Startpoint",
                                      signal=LazySignal(_sig_operand, node),
                                      stop={"cls": "TRUNCATION", "raw": "<uninit_decl>"})])
        return (0.0, [_make_stage(0.0, "Const/Param",
                                  signal=LazySignal(_sig_operand, node))])

    if kind == "PortCrossing":
        port_name = node.get("port_name", "unknown_port")
        expr = node.get("expr")
        d, st = calculate_tree_delay(expr, ctx, _depth + 1)
        out = list(st)
        out.append(_make_stage(0.0, "Wire", signal=f"-> .{port_name}"))
        return (d, out)

    if kind == "ArtificialSeqGraph":
        _bindings = node.get("bindings") or ()
        _can_opt_ssa = (
            not _M2_ON
            and not _M3_ON
            and not _W27_AGREE_ON
            and fo4_state._O1_MEMO_ON[0]
            and fo4_state._DYN_TRACKER[0] is None
            and not _PERF2B_CHECK
        )
        if _can_opt_ssa and _bindings and _depth < fo4_state._DELAY_MAX_DEPTH - 64:
            _pw_targets = _collect_seq_graph_targets(
                _bindings, global_signal_map,
                sg_memo=ctx.sg_target_memo, has_sg_memo=ctx.ast_has_sg_memo,
            )
            if _pw_targets:
                _cur_p = ctx.current_path
                _max_d = fo4_state._DELAY_MAX_DEPTH
                for _t in _pw_targets:
                    if set.__contains__(_cur_p, _t):
                        continue
                    _t_ents = ctx.memo.get(_t)
                    _t_hit = False
                    if _t_ents:
                        for _te in _t_ents:
                            if (_te[2] <= _cur_p and _cur_p.isdisjoint(_te[3])
                                    and _depth + 64 + _te[5] <= _max_d):
                                _t_hit = True
                                break
                    if _t_hit:
                        continue
                    _saved_deps = set(ctx.rhs_deps)
                    _saved_ct = set(fo4_state._CAPPED_TAINT)
                    fo4_state._TAINT_STACK.append([set(), set(), False, 0])
                    try:
                        calculate_tree_delay(
                            {"kind": "IdentifierName", "identifier": {"text": _t}},
                            ctx,
                            _depth + 1,
                        )
                    finally:
                        fo4_state._TAINT_STACK.pop()
                        fo4_state._CAPPED_TAINT.clear()
                        fo4_state._CAPPED_TAINT.update(_saved_ct)
                        ctx.rhs_deps.clear()
                        ctx.rhs_deps.update(_saved_deps)
        _val_env = {}
        _wid_env = {}
        _expr_env = {}
        _is_top_ssa = not fo4_state._SSA_VAL_STACK
        _use_sb_memo = _can_opt_ssa and _is_top_ssa
        _prev_sig = ()
        _prev_refs = []
        _r3_sc = fo4_state._R3_SCOPE[0]
        _w1_gen = fo4_state._W1_GENERATION[0]
        _ab_f = fo4_state._FEATAB_FROM[0]
        if _M3_ON:
            _m3ix = []
        ctx.ssa_frame_seq += 1
        ctx.ssa_frame_ids.append(ctx.ssa_frame_seq)
        _parent_wsig = fo4_state._SSA_WIDTH_SIG[-1] if fo4_state._SSA_WIDTH_SIG else 0
        _fnarg_w = []
        fo4_state._SSA_VAL_STACK.append(_val_env)
        fo4_state._SSA_WIDTH_STACK.append(_wid_env)
        fo4_state._SSA_WIDTH_SIG.append(_parent_wsig)
        fo4_state._SSA_EXPR_STACK.append(_expr_env)
        try:
            _any_btrunc = False
            for _bnd in _bindings:
                if not isinstance(_bnd, dict):
                    continue
                _sid = (_bnd.get("slot_tag") or {}).get("text", "")
                _bexpr = _bnd.get("expr")
                if not _sid or not isinstance(_bexpr, dict):
                    continue
                _expr_env[_sid] = _bexpr
                _sb_hit = False
                _sb_key = None
                _bw = 0
                _bnd_dw = _decl_node_width(_bnd)
                if _use_sb_memo and len(_prev_sig) <= 64:
                    _sb_key = (id(_bexpr), _prev_sig, _bnd_dw, ctx.in_icg_en, _r3_sc, _w1_gen, _ab_f)
                    _sb_ents = ctx.ssa_bind_memo.get(_sb_key)
                    if _sb_ents:
                        _cur_p = ctx.current_path
                        _max_d = fo4_state._DELAY_MAX_DEPTH
                        for _se in _sb_ents:
                            if (_se[0] is _bexpr and _se[5] <= _cur_p
                                    and _cur_p.isdisjoint(_se[6])
                                    and _depth + 1 + _se[7] <= _max_d):
                                _bd, _bst, _btaint, _btested, _btrunc = _se[1], _se[2], _se[3], _se[4], False
                                _bw = _se[8]
                                if _btaint:
                                    fo4_state._CAPPED_TAINT |= _btaint
                                if fo4_state._TAINT_STACK:
                                    _pt = fo4_state._TAINT_STACK[-1]
                                    if _btaint:
                                        _pt[0] |= _btaint
                                    if _btested:
                                        _pt[1] |= _btested
                                    if _depth + 1 + _se[7] > _pt[3]:
                                        _pt[3] = _depth + 1 + _se[7]
                                if _W30_BOOKL[0] and _depth + 1 + _se[7] > _W30_HW[0]:
                                    _W30_HW[0] = _depth + 1 + _se[7]
                                _val_env[_sid] = (_bd, _bst, _btaint, _btested, _btrunc)
                                _sb_hit = True
                                break
                if not _sb_hit:
                    fo4_state._TAINT_STACK.append([set(), set(), False, 0])
                    try:
                        _bd, _bst = calculate_tree_delay(_bexpr, ctx, _depth + 1)
                        if _M3_ON:
                            _m3ix.append(_m3_kid())
                    finally:
                        _bf = fo4_state._TAINT_STACK.pop()
                        if fo4_state._TAINT_STACK:
                            _pt = fo4_state._TAINT_STACK[-1]
                            _pt[0] |= _bf[0]
                            _pt[1] |= _bf[1]
                            if _bf[2]:
                                _pt[2] = True
                            if _bf[3] > _pt[3]:
                                _pt[3] = _bf[3]
                    _btaint = frozenset(_bf[0])
                    _btested = frozenset(_bf[1])
                    _btrunc = bool(_bf[2])
                    if _btrunc:
                        _any_btrunc = True
                    _val_env[_sid] = (_bd, _bst, _btaint, _btested, _btrunc)
                    _bw = max(_bnd_dw, _node_width(
                        _bexpr, global_signal_map, elaborator_inst_map
                    ))
                    if (_sb_key is not None and not _btrunc
                            and len(_btested) <= _O1_TESTED_CAP
                            and len(ctx.ssa_bind_memo) < 4096):
                        _be = _intern_frozenset(_btested.intersection(ctx.current_path))
                        _bn = _intern_frozenset(_btested.difference(_be))
                        _bspan = max(0, _bf[3] - (_depth + 1))
                        _sb_ent = (_bexpr, _bd, _bst, _intern_frozenset(_btaint),
                                   _intern_frozenset(_btested), _be, _bn, _bspan, _bw)
                        _sb_lst = ctx.ssa_bind_memo.get(_sb_key)
                        if _sb_lst is None:
                            ctx.ssa_bind_memo[_sb_key] = [_sb_ent]
                        else:
                            _sb_lst.append(_sb_ent)
                            if len(_sb_lst) > _DAG_MEMO_CAP:
                                del _sb_lst[0]
                if _use_sb_memo:
                    _prev_sig = _prev_sig + ((id(_bexpr), _sid, _bw),)
                    _prev_refs.append(_bexpr)
                _wid_env[_sid] = _bw
                if _sid.startswith("__fnarg_"):
                    _fnarg_w.append((_sid, _bw))
                    _ssa_width_sig_update(_parent_wsig, tuple(_fnarg_w))
            if (_use_sb_memo and not _any_btrunc and len(_prev_sig) <= 64
                    and not _W30_IN[0] and _W30_PI[0] is None):
                _se_ent = ctx.ssa_env_ids.get(_prev_sig)
                if (_se_ent is not None
                        and all(a is b for a, b in zip(_se_ent[0], _prev_refs))):
                    ctx.ssa_frame_ids[-1] = _se_ent[1]
                elif len(ctx.ssa_env_ids) < 4096:
                    ctx.ssa_env_ids[_prev_sig] = (tuple(_prev_refs), ctx.ssa_frame_ids[-1])
            _rd, _rst = calculate_tree_delay(
                node.get("result"), ctx, _depth + 1, _ctx_signed=_eff_ctx_signed
            )
            if _M3_ON:
                _rk = _m3_kid()
                _m3ix.append(_rk)
                _m3_keep(_rk)
                _m3_keepB_from(_m3ix, _rk, union=True)
            return (_rd, _rst)
        finally:
            fo4_state._SSA_EXPR_STACK.pop()
            fo4_state._SSA_WIDTH_SIG.pop()
            fo4_state._SSA_WIDTH_STACK.pop()
            fo4_state._SSA_VAL_STACK.pop()
            ctx.ssa_frame_ids.pop()

    if kind == "ArtificialSsaSlot":
        _sid = (node.get("slot_tag") or {}).get("text", "")
        _slot_ent = None
        for _env in reversed(fo4_state._SSA_VAL_STACK):
            if _sid in _env:
                _slot_ent = _env[_sid]
                break
        if _slot_ent is not None:
            _sd, _sst, _staint, _stested, _strunc = _slot_ent
            if _staint:
                fo4_state._CAPPED_TAINT |= _staint
            if fo4_state._TAINT_STACK:
                _fr = fo4_state._TAINT_STACK[-1]
                if _staint:
                    _fr[0] |= _staint
                if _stested:
                    _fr[1] |= _stested
                if _strunc:
                    _fr[2] = True
            return (_sd, _sst)
        return (0.0, [_make_stage(0.0, "Const/Param", signal="[ssa-missing]")])

    if kind == "InlinedStructReturn":
        # Whole-struct read of a struct field-return inline result (B): the
        # struct's critical timing is its deepest field. Field reads resolve
        # directly via the per-field keys registered at assignment time; this
        # branch handles a read of the whole struct value.
        fields = node.get("fields", {})
        best_d, best_st = -1.0, None
        if _M3_ON: _m3w = None; _m3ix = []
        _base_expr = node.get("base_expr")
        if isinstance(_base_expr, dict):
            d, st = calculate_tree_delay(_base_expr, ctx, _depth + 1, _ctx_signed=_eff_ctx_signed)
            if _M3_ON: _m3ix.append(_m3_kid())
            if (best_st is None or d > best_d
                    or (d == best_d and _is_const_only(best_st) and not _is_const_only(st))):
                best_d, best_st = d, st
                if _M3_ON: _m3w = _m3_kid()
        for _fnode in fields.values():
            d, st = calculate_tree_delay(_fnode, ctx, _depth + 1, _ctx_signed=_eff_ctx_signed)
            if _M3_ON: _m3ix.append(_m3_kid())
            if (best_st is None or d > best_d
                    or (d == best_d and _is_const_only(best_st) and not _is_const_only(st))):
                best_d, best_st = d, st
                if _M3_ON: _m3w = _m3_kid()
        if best_st is None:
            best_d, best_st = 0.0, [_make_stage(0.0, "Startpoint", signal=node.get("base", "struct"),
                                                stop={"cls": "TRUNCATION",
                                                      "raw": node.get("base", "struct")})]
        if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
        return (best_d, best_st)

    if kind == "ArtificialCoverMax":
        arms = node.get("arms") or ()
        if not arms:
            return (0.0, [_make_stage(0.0, "Const/Param", signal="0")])
        best_d, best_st = -1.0, None
        if _M3_ON: _m3w = None; _m3ix = []
        for _arm in arms:
            if not isinstance(_arm, dict):
                continue
            d, st = calculate_tree_delay(_arm, ctx, _depth + 1, _ctx_signed=_eff_ctx_signed)
            if _M3_ON: _m3ix.append(_m3_kid())
            if (best_st is None or d > best_d
                    or (d == best_d and _is_const_only(best_st) and not _is_const_only(st))):
                best_d, best_st = d, st
                if _M3_ON: _m3w = _m3_kid()
        if (best_st is None or _is_const_only(best_st)) and node.get("loop_conds"):
            for _lc in node["loop_conds"]:
                if not isinstance(_lc, dict):
                    continue
                d, st = calculate_tree_delay(_lc, ctx, _depth + 1, _ctx_signed=_eff_ctx_signed)
                if _M3_ON: _m3ix.append(_m3_kid())
                if (best_st is None or d > best_d
                        or (d == best_d and _is_const_only(best_st) and not _is_const_only(st))):
                    best_d, best_st = d, st
                    if _M3_ON: _m3w = _m3_kid()
        if best_st is None:
            return (0.0, [_make_stage(0.0, "Const/Param", signal="0")])
        if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
        return (best_d, best_st)

    if kind == "ArtificialDynWriteSel":
        inner = node.get("expr")
        if _M3_ON: _m3w = None; _m3s = None; _m3ix = []
        if isinstance(inner, dict):
            data_d, data_st = calculate_tree_delay(inner, ctx, _depth + 1, _ctx_signed=_eff_ctx_signed)
            if _M3_ON:
                _m3w = _m3_kid()
                _m3ix.append(_m3w)
        else:
            data_d, data_st = 0.0, [_make_stage(0.0, "Const/Param", signal="0")]
        target_base = node.get("target_base", "") or ""
        sel_exprs = node.get("selectors") or ()
        dynamic_sels = [s for s in sel_exprs if _is_runtime_selector_expr(s, elaborator_inst_map)]
        if not dynamic_sels:
            if _M3_ON:
                _m3_keep(_m3w)
                _m3_keepB_from(_m3ix, _m3w)
            return (data_d, data_st)
        _mw_hint = node.get("__mux_width")
        if isinstance(_mw_hint, int) and _mw_hint > 1:
            mux_w = _mw_hint
        else:
            tw = get_bit_width_from_elaborator(elaborator_inst_map, target_base) if target_base else 0
            if tw < 1 and target_base and '[' in target_base:
                tw = get_bit_width_from_elaborator(elaborator_inst_map, target_base.split('[', 1)[0] + "[0]")
            if tw < 1 and isinstance(inner, dict):
                tw = _node_width(inner, global_signal_map, elaborator_inst_map)
            mux_w = tw if tw > 1 else 2
        _dyn_elem_dec = bool(node.get("__dyn_elem_decode"))
        sel_max_d, sel_max_st = 0.0, []
        for s in dynamic_sels:
            sd, sst = calculate_tree_delay(s, ctx, _depth + 1)
            if _M3_ON: _m3ix.append(_m3_kid())
            if _dyn_elem_dec:
                _sw = max(1, _node_width(s, global_signal_map, elaborator_inst_map))
                _dec_d = op_fo4("==", _sw)
                sd = sd + _dec_d
                sst = list(sst) + [_make_stage(_dec_d, f"DynWriteDec ({_sw}b)",
                                               signal=_operand_snippet(s), bit_width=_sw)]
            if sd > sel_max_d:
                sel_max_d, sel_max_st = sd, sst
                if _M3_ON: _m3s = _m3_kid()
        mux_levels = max(1, _log2_ceil(mux_w))
        mux_delay = mux_levels * fo4_state.MUX_DELAY
        if sel_max_d > data_d and sel_max_st:
            chosen = list(sel_max_st)
            if _M3_ON:
                _m3_keep(_m3s)
                _m3_keepB_from(_m3ix, _m3s)
        else:
            chosen = list(data_st)
            if _M3_ON:
                _m3_keep(_m3w)
                _m3_keepB_from(_m3ix, _m3w)
        chosen.append(_make_stage(mux_delay, f"DynWriteSel {mux_w}:1", signal=target_base or None, bit_width=mux_w))
        return (max(data_d, sel_max_d) + mux_delay, chosen)

    if kind in ("ArtificialExprSelect", "ArtificialExprMember"):
        inner = node.get("expr")
        if (kind == "ArtificialExprSelect"
                and isinstance(inner, dict)
                and inner.get("kind") == "ArtificialSsaSlot"
                and node.get("selectors")):
            _slot_id = (inner.get("slot_tag") or {}).get("text", "")
            _bound_e = _lookup_ssa_expr(_slot_id)
            if isinstance(_bound_e, dict) and _bound_e.get("kind") in (
                "IdentifierName", "ScopedName", "MemberAccessExpression"
            ):
                _b_nm = get_node_name(_bound_e)
                if _b_nm and (_b_nm not in global_signal_map or _is_const_init_entry(global_signal_map[_b_nm])):
                    _sel_cand = {
                        "kind": "IdentifierSelectName",
                        "identifier": {"kind": "Identifier", "text": _b_nm},
                        "selectors": node.get("selectors"),
                    }
                    _sel_nm = get_node_name(_sel_cand)
                    _sel_norm = _normalize_brackets(_sel_nm) if _sel_nm else ""
                    if _sel_nm and (_sel_nm in global_signal_map or _sel_norm in global_signal_map):
                        return calculate_tree_delay(_sel_cand, ctx, _depth + 1, _ctx_signed=_eff_ctx_signed)
        _eval_inner = inner
        if (kind == "ArtificialExprMember"
                and isinstance(inner, dict)
                and inner.get("kind") in ("IdentifierName", "IdentifierSelectName", "ScopedName", "MemberAccessExpression")):
            _m_tag_chk = (node.get("member_tag") or {}).get("text", "")
            _inner_nm = get_node_name(inner) if _m_tag_chk else ""
            _cand_mem = f"{_inner_nm}.{_m_tag_chk}" if _inner_nm else ""
            if _cand_mem:
                _cand_norm = _normalize_brackets(_cand_mem)
                _is_real_mem = (
                    _cand_mem in global_signal_map
                    or _cand_norm in global_signal_map
                    or (_cand_mem + "_dpin") in global_signal_map
                    or (_cand_norm + "_dpin") in global_signal_map
                    or _cand_mem in fo4_state._STRUCT_MEMBER_CHILDREN
                    or _cand_norm in fo4_state._STRUCT_MEMBER_CHILDREN
                    or _member_width_from_expr(inner, _m_tag_chk, elaborator_inst_map, bare_fallback=False) > 0
                )
                if _is_real_mem:
                    _sels_m = node.get("selectors")
                    _inner_head = inner
                    for _ in range(8):
                        if isinstance(_inner_head, dict) and _inner_head.get("kind") == "ScopedName":
                            _inner_head = _inner_head.get("left")
                        else:
                            break
                    _head_has_dyn = False
                    if isinstance(_inner_head, dict) and _inner_head.get("kind") in ("IdentifierSelectName", "ElementSelectExpression"):
                        _h_sels = []
                        if _inner_head.get("kind") == "IdentifierSelectName":
                            for _hs in (_inner_head.get("selectors") or ()):
                                _h_sels.extend(_collect_dyn_sels_from_sel(_hs))
                        else:
                            _eh = _inner_head
                            for _ in range(8):
                                if isinstance(_eh, dict) and _eh.get("kind") == "ElementSelectExpression":
                                    _h_sels.extend(_collect_dyn_sels_from_sel(_eh.get("selector")))
                                    _eh = _eh.get("left") or _eh.get("value") or _eh.get("expr")
                                else:
                                    break
                        _head_has_dyn = any(
                            _is_runtime_selector_expr(_se, elaborator_inst_map)
                            for _se in _h_sels
                        )
                    if _head_has_dyn:
                        _m_node = inner
                        for _seg in _m_tag_chk.split("."):
                            if _seg:
                                _m_node = {
                                    "kind": "ScopedName",
                                    "left": _m_node,
                                    "separator": {"kind": "Dot", "text": "."},
                                    "right": {
                                        "kind": "IdentifierName",
                                        "identifier": {"kind": "Identifier", "text": _seg},
                                    },
                                }
                        if not _sels_m:
                            return calculate_tree_delay(_m_node, ctx, _depth + 1, _ctx_signed=_eff_ctx_signed)
                        _eval_inner = _m_node
                    else:
                        if _sels_m:
                            _m_node = {
                                "kind": "IdentifierSelectName",
                                "identifier": {"kind": "Identifier", "text": _cand_mem},
                                "selectors": _sels_m,
                            }
                        else:
                            _m_node = {
                                "kind": "IdentifierName",
                                "identifier": {"kind": "Identifier", "text": _cand_mem},
                            }
                        return calculate_tree_delay(_m_node, ctx, _depth + 1, _ctx_signed=_eff_ctx_signed)
        if _M3_ON: _m3w = None; _m3s = None; _m3ix = []
        if isinstance(_eval_inner, dict):
            base_d, base_st = calculate_tree_delay(_eval_inner, ctx, _depth + 1, _ctx_signed=_eff_ctx_signed)
            if _M3_ON:
                _m3w = _m3_kid()
                _m3ix.append(_m3w)
        else:
            base_d, base_st = 0.0, [_make_stage(0.0, "Const/Param", signal="0")]
        sel_exprs = []
        for s in (node.get("selectors") or ()):
            sel_exprs.extend(_collect_dyn_sels_from_sel(s))
        dynamic_sels = [s for s in sel_exprs if _is_runtime_selector_expr(s, elaborator_inst_map)]
        if not dynamic_sels:
            if _M3_ON:
                _m3_keep(_m3w)
                _m3_keepB_from(_m3ix, _m3w)
            return (base_d, base_st)
        _mw_hint = node.get("__mux_width")
        if kind == "ArtificialExprMember" and not (isinstance(_mw_hint, int) and _mw_hint > 1):
            _m_tag = (node.get("member_tag") or {}).get("text", "")
            _mw = (
                (_member_width_from_expr(inner, _m_tag, elaborator_inst_map, bare_fallback=False) if _m_tag else 0)
                or _decl_field_width(node, _m_tag)
                or (_member_width_from_expr(inner, _m_tag, elaborator_inst_map, bare_fallback=True) if _m_tag else 0)
            )
            if _mw > 1:
                base_width = _mw
            else:
                _bw = _node_width(inner, global_signal_map, elaborator_inst_map) if isinstance(inner, dict) else 2
                base_width = _bw if _bw > 1 else 2
        elif isinstance(_mw_hint, int) and _mw_hint > 1:
            base_width = _mw_hint
            if kind == "ArtificialExprSelect":
                _arr_dims = node.get("__array_dims") or 0
                _all_sels = node.get("selectors") or ()
                if _arr_dims > 0 and len(_all_sels) > _arr_dims:
                    _tail_dyn = any(
                        _is_runtime_selector_expr(_se, elaborator_inst_map)
                        for _ts in _all_sels[_arr_dims:]
                        for _se in _collect_dyn_sels_from_sel(_ts)
                    )
                    if _tail_dyn:
                        _ew = _node_width(inner, global_signal_map, elaborator_inst_map) if isinstance(inner, dict) else 2
                        base_width = _mw_hint * (_ew if _ew > 1 else 2)
        else:
            _bw = _node_width(inner, global_signal_map, elaborator_inst_map) if isinstance(inner, dict) else 2
            base_width = _bw if _bw > 1 else 2
        sel_max_d, sel_max_st = 0.0, []
        for s in dynamic_sels:
            d, st = calculate_tree_delay(s, ctx, _depth + 1)
            if _M3_ON: _m3ix.append(_m3_kid())
            if d > sel_max_d:
                sel_max_d, sel_max_st = d, st
                if _M3_ON: _m3s = _m3_kid()
        mux_levels = max(1, _log2_ceil(base_width))
        mux_delay = mux_levels * fo4_state.MUX_DELAY
        if sel_max_d > base_d and sel_max_st:
            chosen = list(sel_max_st)
            if _M3_ON:
                _m3_keep(_m3s)
                _m3_keepB_from(_m3ix, _m3s)
        else:
            chosen = list(base_st)
            if _M3_ON:
                _m3_keep(_m3w)
                _m3_keepB_from(_m3ix, _m3w)
        _sig_lbl = extract_single_name(inner) if isinstance(inner, dict) else ""
        chosen.append(_make_stage(mux_delay, f"DynSel {base_width}:1", signal=_sig_lbl, bit_width=base_width))
        return (max(base_d, sel_max_d) + mux_delay, chosen)

    # Concatenation `{a, b, c, ...}` and `MultipleConcatenation` `{N{x}}`.
    # Walk only the operand list and pick the worst chain. Without this,
    # the generic-children walker further down iterates the node's keys
    # in `openBrace, expressions, closeBrace` order -- it hits openBrace
    # first, emits a Passthrough fallback with text='{', sets worst_d=0,
    # and the real operand Startpoints (also delay=0) can't displace
    # worst_st via `d > worst_d`. Result: the path stage shows
    # `Passthrough  {` with no real signal. Real-world hit: Path #24
    # stage 0 had signal == '{' on a hazard-detect concat.
    if kind in ("ConcatenationExpression", "MultipleConcatenation", "MultipleConcatenationExpression"):
        # `expressions` holds the operand list (interleaved with Comma
        # tokens, exactly like ArgumentList). MultipleConcatenation also
        # has `concatenation.expressions` plus a `replicate` count expr.
        operand_lists = []
        if "expressions" in node:
            operand_lists.append(node.get("expressions") or [])
        inner = node.get("concatenation")
        if isinstance(inner, dict) and "expressions" in inner:
            operand_lists.append(inner.get("expressions") or [])
        operands = []
        for lst in operand_lists:
            for it in lst:
                if isinstance(it, dict) and it.get("kind") not in ("Comma", "Token"):
                    operands.append(it)
        # W6a-C1 CONST re-anchor (ruled): on an EQUAL-delay tie, a chain that
        # starts at a non-const stop point displaces a const-literal start --
        # `{1'b0, ff_q[...]}` anchors the path at the flop read, not at 1'b0
        # (e.g. concat with constant padding). Delay is unchanged; only the origin
        # (and therefore launch billing + [S] display) moves. The winning
        # chain's head is COPIED before flagging so memoized sibling readers
        # are never mutated.
        def _starts_const(st):
            return bool(st) and st[0].get("operator") == "Const/Param"
        worst_d, worst_st = -1.0, []
        if _M3_ON: _m3w = None; _m3ix = []
        for o in operands:
            d, st = calculate_tree_delay(o, ctx, _depth + 1)
            if _M3_ON: _m3ix.append(_m3_kid())
            if d > worst_d or (d == worst_d and st
                               and _starts_const(worst_st)
                               and not _starts_const(st)):
                if d == worst_d and _starts_const(worst_st):
                    fo4_state._DIAG_CONST_REANCH[0] += 1
                    _h = dict(st[0])
                    _h["_stop"] = dict(_h.get("_stop") or {"cls": "TRUNCATION"})
                    _h["_stop"]["reanchored"] = True
                    st = [_h] + list(st[1:])
                worst_d, worst_st = d, st
                if _M3_ON: _m3w = _m3_kid()
        # Render the concat itself as one logical Wire stage so the
        # path stays readable.
        snip = LazySignal(_sig_operand, node)
        if not worst_st:
            worst_st = [_make_stage(0.0, "Const/Param", signal=snip)]
        out = list(worst_st)
        out.append(_make_stage(0.0, "Wire", signal=snip))
        if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
        return (max(0.0, worst_d), out)

    # Parens / casts / conditional-pattern wrappers: recurse into the inner expression.
    if kind == "ParenthesizedExpression":
        inner = node.get("expression") or node.get("expr") or {}
        if isinstance(inner, dict):
            # W30-PREFIX: mark the inner node of a parenthesised RHS root
            # (layer by layer) for the binary-op hook's identity pre-check.
            if node is _W30_RR[0] or node is _W30_PI[0]:
                _W30_PI[0] = inner
            return calculate_tree_delay(inner, ctx, _depth + 1, _ctx_signed=_eff_ctx_signed)
        return (0.0, [_make_stage(0.0, "Empty", signal="()")])
    if kind == "CastExpression":
        inner = node.get("expression") or node.get("expr") or node.get("right") or {}
        if isinstance(inner, dict): return calculate_tree_delay(inner, ctx, _depth + 1)
        return (0.0, [_make_stage(0.0, "Empty", signal="cast")])
    if kind == "SignedCastExpression":
        inner = node.get("inner") or node.get("expression") or node.get("expr") or {}
        if isinstance(inner, dict): return calculate_tree_delay(inner, ctx, _depth + 1)
        return (0.0, [_make_stage(0.0, "Empty", signal="signed_cast")])
    if kind == "InvocationExpression":
        _sys_fn = _extract_sys_name(node.get("left"))
        if _sys_fn in ("$clog2", "$bits", "$countones", "$onehot", "$onehot0"):
            _cv = _eval_const_int_scoped(node)
            if _cv is not None:
                return (0.0, [_make_stage(0.0, "Const", signal=f"{_sys_fn}({_cv})")])
            if _sys_fn == "$bits":
                # $bits(expr) is always a compile-time constant query; never walk runtime arg delay.
                return (0.0, [_make_stage(0.0, "Const", signal="$bits(...)")])
            _sargs = _extract_invocation_args(node)
            if len(_sargs) == 1:
                _arg = _sargs[0]
                _ad, _ast = calculate_tree_delay(_arg, ctx, _depth + 1)
                _aw = max(1, _node_width(_arg, global_signal_map, elaborator_inst_map))
                if _sys_fn == "$countones":
                    _sd = max(1, _log2_ceil(_aw)) * 2.0
                    _sl = "Popcount"
                elif _sys_fn in ("$onehot", "$onehot0"):
                    _sd = max(1, _log2_ceil(_aw)) * 2.0
                    _sl = "OneHotCheck"
                else:
                    _sd = _log2_ceil(max(_aw, 2)) * fo4_state.MUX_DELAY
                    _sl = "Clog2"
                _out = list(_ast)
                _out.append(_make_stage(_sd, _sl, bit_width=_aw, signal=f"{_sys_fn}(...)"))
                return (_ad + _sd, _out)
    if kind == "PowerExpression":
        _pcv = _eval_const_int_scoped(node)
        if _pcv is not None:
            return (0.0, [_make_stage(0.0, "Const", signal=f"pow({_pcv})")])
        _pl = node.get("left") or {}
        _pr = node.get("right") or {}
        _pw = max(1, _node_width(node, global_signal_map, elaborator_inst_map))
        if _eval_const_int_scoped(_pl) == 2:
            _rd, _rst = calculate_tree_delay(_pr, ctx, _depth + 1)
            return _bill_power_op(_pl, 0.0, [], _rd, _rst, _pw, "2**(...)")
        _ld, _lst = calculate_tree_delay(_pl, ctx, _depth + 1)
        _rd, _rst = calculate_tree_delay(_pr, ctx, _depth + 1)
        return _bill_power_op(_pl, _ld, _lst, _rd, _rst, _pw, "(**)")
    if kind == "ConditionalPredicate":
        worst_d, worst_st = -1.0, [_make_stage(0.0, "Empty", signal="[empty pred]")]
        if _M3_ON: _m3w = None; _m3ix = []
        for c in node.get("conditions", []) or []:
            if isinstance(c, dict):
                expr = c.get("expr", c)
                d, st = calculate_tree_delay(expr, ctx, _depth + 1)
                if _M3_ON: _m3ix.append(_m3_kid())
                if d > worst_d:
                    worst_d, worst_st = d, st
                    if _M3_ON: _m3w = _m3_kid()
        if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
        return (max(0.0, worst_d), worst_st)

    # Dynamic bit/part select: data[addr] where addr is a runtime signal -> N:1 MUX.
    # We must distinguish a runtime selector (Port/Variable) from a genvar / parameter
    # (resolved at elaboration time) -- otherwise generate-for loops over arrays would
    # be mis-charged a MUX per iteration. Use the elaborator to query symbol kind.
    _plain_lit_sel = False
    _plain_lit_name = ""
    if kind in ("IdentifierSelectName", "ElementSelectExpression", "ScopedName"):
        # Unwrap nested selectors uniformly via shared module-level helpers so
        # IdentifierSelectName / ScopedName / ArtificialExprSelect never drift.
        sel_exprs = []
        if kind == "IdentifierSelectName":
            _sels = node.get("selectors")
            if (isinstance(_sels, list) and len(_sels) == 1
                    and isinstance(_sels[0], dict) and _sels[0].get("kind") == "ElementSelect"):
                _s0 = _sels[0].get("selector")
                if isinstance(_s0, dict) and _s0.get("kind") == "BitSelect":
                    _e0 = _s0.get("expr")
                    if (isinstance(_e0, dict) and _e0.get("kind") == "IntegerLiteralExpression"
                            and not _e0.get("__uninit_decl")):
                        _l0 = _e0.get("literal")
                        _lt0 = _l0.get("text", "").strip() if isinstance(_l0, dict) and isinstance(_l0.get("text"), str) else ""
                        if _lt0 and _lt0.isascii() and _lt0.isdigit():
                            if not (isinstance(_e0.get("__orig_src"), str) and _e0["__orig_src"]):
                                _id_d = node.get("identifier")
                                if isinstance(_id_d, dict) and isinstance(_id_d.get("text"), str):
                                    _id_t = _id_d["text"].strip()
                                    if _id_t and "[" not in _id_t:
                                        _plain_lit_sel = True
                                        _plain_lit_name = f"{_id_t}[{_lt0}]"
                        else:
                            for s in _sels:
                                sel_exprs.extend(_collect_dyn_sels_from_sel(s))
                    else:
                        for s in _sels:
                            sel_exprs.extend(_collect_dyn_sels_from_sel(s))
                else:
                    for s in _sels:
                        sel_exprs.extend(_collect_dyn_sels_from_sel(s))
            else:
                for s in (_sels or ()):
                    sel_exprs.extend(_collect_dyn_sels_from_sel(s))
        elif kind == "ScopedName":
            # ETA C2 (adjudicated 2026-07-05): member-access-wrapped element
            # select. `q_arr[i2].a.f` parses as ScopedName(ScopedName(
            # IdentifierSelectName(q_arr, [i2]), a), f) -- the element select
            # sits on the HEAD segment of the dotted chain, so the plain
            # ElementSelectExpression path above never sees it. Descend to
            # the head; only a head-side select is the struct-array read
            # idiom (instance selects are compile-time constant by LRM).
            # Mid-chain selects (s.arr[i].f) stay on the name-lookup path.
            # Billing below is the UNCHANGED DynSel formula (no
            # position-count change).
            head = node
            for _ in range(8):
                if not (isinstance(head, dict) and head.get("kind") == "ScopedName"):
                    break
                head = head.get("left", {})
            if isinstance(head, dict) and head.get("kind") == "IdentifierSelectName":
                for s in head.get("selectors", []) or []:
                    sel_exprs.extend(_collect_dyn_sels_from_sel(s))
            elif isinstance(head, dict) and head.get("kind") == "ElementSelectExpression":
                _eh = head
                for _ in range(8):
                    if isinstance(_eh, dict) and _eh.get("kind") == "ElementSelectExpression":
                        sel_exprs.extend(_collect_dyn_sels_from_sel(_eh.get("selector")))
                        _eh = _eh.get("left") or _eh.get("value") or _eh.get("expr")
                    else:
                        break
        else:
            sel_exprs.extend(_collect_dyn_sels_from_sel(node.get("selector", {})))

        dynamic_sels = [s for s in sel_exprs if _is_runtime_selector_expr(s, elaborator_inst_map)] if sel_exprs else ()
        if dynamic_sels:
            if _M2_ON:
                _M2_STACK[-1][2] = 2
            # W22 A1 (log-only instrument): every dynamic-select read
            # re-walks its base + selector cones in full (Q2-c, never
            # memoized before W24-B; the base walk itself now goes through
            # _w4_walk_signal's wmemo, and the whole composite is memoized
            # under full_name below -- the SELECTOR expression walk further
            # down is left unmemoized, ledger 46.1b item 2).
            fo4_state._W22["dynsel_rewalks"] += 1
            full_name = extract_single_name(node)
            _dynsel_hit = (_memo_lookup(memo, full_name, current_path, _depth)
                           if full_name else None)
            if _dynsel_hit is not None:
                if _W30_BOOKL[0]: _w30x_hit(full_name, _depth)
                if _W31_DSM_ON: _w31_dsm_hit(node, _dynsel_hit[1])
                return _dynsel_hit
            base_name = full_name.split('[')[0] if full_name and '[' in full_name else full_name
            if base_name and full_name not in global_signal_map:
                # W6a-C1: a dynamic select over registered storage is a
                # flop-Q read -- classify the base stop accordingly (exact
                # whole-vector _dpin key, or the per-element _DPIN_ARRAY_BASES
                # set the enum machinery already maintains).
                if (base_name + "_dpin") in global_signal_map:
                    _bstop = {"cls": "QPIN", "flop_key": base_name + "_dpin",
                              "raw": base_name}
                elif base_name in fo4_state._DPIN_ARRAY_BASES:
                    _bstop = {"cls": "QPIN", "flop_key": base_name + "[*]_dpin",
                              "raw": base_name}
                else:
                    _bstop = {"cls": "TRUNCATION", "raw": base_name}
                base_d, base_st = 0.0, [_make_stage(0.0, "Startpoint", signal=base_name,
                                                    stop=_bstop)]
                if _M3_ON: _m3w = None; _m3s = None; _m3ix = []
                if _M23_ON and base_name in global_signal_map:
                    _m23_reroute_test(1)
                _ds_scc_step = ctx.scc_step
                _ds_need_enum = False
                if base_name in global_signal_map and base_name not in current_path:
                    current_path.add(base_name)
                    try:
                        base_d, base_st = _w4_walk_signal(base_name, global_signal_map[base_name], ctx, _depth + 1)
                        if _M3_ON: _m3w = _m3_kid(); _m3ix.append(_m3w)
                        if (not base_name.endswith("_dpin")
                                and fo4_state._ARRAY_BASE_INDEX.get(base_name + "[", ())
                                and isinstance(global_signal_map[base_name], dict)
                                and global_signal_map[base_name].get("kind") != "ArtificialMux"):
                            agg = _aggregate_elem_max(base_name, ctx, _depth)
                            if agg is not None and agg[0] > base_d:
                                base_d, base_st = agg
                                if _M3_ON:
                                    _m3w = _M3_STACK[-1][3][0] if (_M3_STACK and _M3_STACK[-1][3]) else _m3_kid()
                        base_st = _with_signal(base_st, base_name)
                    finally:
                        current_path.discard(base_name)
                    if _ds_scc_step is not None and base_name in _ds_scc_step[8]:
                        _ds_need_enum = True
                else:
                    # W28-M1 reroute site S1 (ledger 49.2; 2274 at 8979260): a
                    # REGISTERED base that is ON the stack lands here and walks
                    # base[i] -- a different, typically larger cone. The dict
                    # test reads the signal map, never current_path (a DepSet
                    # test would record into TESTED and change the memo).
                    if _W27_AGREE_ON and base_name in global_signal_map:
                        fo4_state._W27_REROUTE[0] += 1
                        if _M3_ON:
                            _m3_fire()
                    _ds_need_enum = True
                if _ds_need_enum:
                    # Base not registered (Bug 3a effect). Fall back to worst
                    # enumerated entry so the data delay is still accounted for.
                    # Exclude _dpin (those are FF inputs, not data outputs).
                    prefix = base_name + "["
                    indexed = fo4_state._ARRAY_BASE_INDEX.get(prefix, ())
                    if _M2_ON and indexed:
                        _m2_site(2)
                    enum_keys = [k for k in indexed if k not in current_path]
                    if _W31B and enum_keys and prefix in _W31B:
                        enum_keys = _w31b_unmarked(enum_keys, current_path)
                    if enum_keys and _ds_scc_step is not None:
                        _ds_comp, _ds_ready = _ds_scc_step[1], _ds_scc_step[3]
                        enum_keys = [k for k in enum_keys if k not in _ds_comp or _scc_is_ready(k, current_path, _ds_ready, _ds_scc_step[11], _ds_scc_step[12])]
                    if enum_keys:
                        if len(enum_keys) > 32 and not _w31_uncap(len(indexed)):
                            # P-1 (ledger 50.36), dynamic-select kind.
                            _pc = fo4_state._DIAG_PORTCAP32
                            if "dynsel:" + base_name not in _pc:
                                _pc["dynsel:" + base_name] = len(enum_keys)
                        # W31(a): every element, unless the structural guard
                        # keeps today's cap (keyed on the map, len(indexed)).
                        worst_d, worst_st, _m3w_e = _w31_dynsel_walk(
                            base_name, indexed, enum_keys, ctx, _depth,
                            _m3ix if _M3_ON else None, _m3w if _M3_ON else None)
                        if worst_st and (not base_st or worst_d > base_d):
                            base_d, base_st = max(0.0, worst_d), worst_st
                            if _M3_ON: _m3w = _m3w_e
                total_w = get_bit_width_from_elaborator(elaborator_inst_map, base_name)
                elem_w  = get_bit_width_from_elaborator(elaborator_inst_map, base_name + "[0]")
                if total_w >= 1 and elem_w >= 1 and total_w >= elem_w:
                    base_width = total_w // elem_w
                else:
                    base_width = total_w if total_w > 1 else 2
                sel_max_d, sel_max_st = 0.0, []
                for s in dynamic_sels:
                    d, st = calculate_tree_delay(s, ctx, _depth + 1)
                    if _M3_ON: _m3ix.append(_m3_kid())
                    if d > sel_max_d:
                        sel_max_d, sel_max_st = d, st
                        if _M3_ON: _m3s = _m3_kid()
                mux_levels = max(1, _log2_ceil(base_width))
                mux_delay = mux_levels * fo4_state.MUX_DELAY
                # Pick the worst predecessor cone (data or address) as the path
                if sel_max_d > base_d and sel_max_st:
                    chosen = list(sel_max_st)
                    if _M3_ON: _m3_keep(_m3s); _m3_keepB_from(_m3ix, _m3s)
                else:
                    chosen = list(base_st)
                    if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
                chosen.append(_make_stage(mux_delay, f"DynSel {base_width}:1", signal=full_name, bit_width=base_width))
                _dynsel_result = (max(base_d, sel_max_d) + mux_delay, chosen)
                if full_name:
                    _memo_store_x(memo, full_name, _dynsel_result, current_path, _depth)
                    if _W31_DSM_ON: _w31_dsm_store(node, chosen)
                return _dynsel_result

    if kind in ["IdentifierName", "IdentifierSelectName", "MemberAccessExpression", "ElementSelectExpression", "ScopedName"]:
        if _M2_ON:
            _M2_STACK[-1][2] = 1
        if _plain_lit_sel:
            name = _plain_lit_name
            norm_name = _plain_lit_name
        else:
            name = extract_single_name(node)
            # Normalised form: signal_map / register_assignment keys carry
            # UNPREFIXED bracket content (e.g. `pend_cnt_nx[g_id]`), but
            # prefix_identifiers walks the RHS so identifier references see
            # PREFIXED bracket content (`pend_cnt_nx[mod.g_id]`). Without this,
            # the lookup at line `name in global_signal_map` misses, the walker
            # falls into enum-fallback under sibling-blocking, returns a default
            # Startpoint, and that wrong result gets cached in memo under the
            # prefixed key -- corrupting every subsequent reader of the signal.
            norm_name = _normalize_brackets(name) if name and '[' in name else name

        if (kind in ("IdentifierSelectName", "ElementSelectExpression")
                and name and "[" in name
                and name not in global_signal_map and norm_name not in global_signal_map
                and isinstance(global_signal_map.get(name.split("[", 1)[0]), dict)):
            _sl_parsed = _parse_static_slice_bounds(name)
            if _sl_parsed is not None:
                _sl_base, _sl_hi, _sl_lo = _sl_parsed
                if (
                    _sl_base not in ctx.current_path
                    and not fo4_state._ARRAY_BASE_INDEX.get(_sl_base + "[", ())
                ):
                    _ok_vec, _vec_w = _is_lsb0_packed_vector(elaborator_inst_map, _sl_base)
                    if _ok_vec and _sl_hi < _vec_w:
                        _sl_drv = global_signal_map.get(_sl_base)
                        if isinstance(_sl_drv, dict):
                            _sw = _make_strict_width_fn(global_signal_map, elaborator_inst_map)
                            _ss = _make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo)
                            _sl_iv = eval_interval(
                                _sl_drv,
                                width_lookup=_sw,
                                signed_lookup=lambda _n: infer_signedness(_n, signed_lookup=_ss),
                                const_map=_safe_param_map(),
                            )
                            if is_high_slice_provably_zero(_sl_iv, _sl_lo):
                                ctx.current_path.add(_sl_base)
                                try:
                                    _, _dst = calculate_tree_delay(_sl_drv, ctx, _depth + 1)
                                finally:
                                    ctx.current_path.discard(_sl_base)
                                if not _has_incomplete_stop(_dst):
                                    return (0.0, [_make_stage(0.0, "Const/Param", signal="[high-slice-0]")])

        # M1 (W2-C3, ruled), SUBSUMED W24-B (ledger 46.1b): a chain that
        # billed an en-pin mux used to be a hard memo-write VOID (an en-pin
        # firing anywhere inside this evaluation's window skipped every
        # memo write for this name outright, because the en?d:q zero-
        # billing keys off THIS root's current_path -- see the detector
        # below, `(_xn + "_dpin") in ctx.current_path`). That test IS one
        # of the DFS-stack membership tests DepSet records into TESTED, so
        # a firing now simply puts `_xn + "_dpin"` into E for this entry --
        # a hit is valid ONLY when that name is back on the stack, which
        # (current_path is seeded with the root endpoint, cli.py) holds
        # exactly for THIS root's own register. The dependency memo is
        # therefore a strictly more precise replacement for the old void:
        # entries that never touched an en-pin are unaffected, and entries
        # that did are correctly reused under the same root instead of
        # being unconditionally denied everywhere (including under the
        # SAME root, where the old void was overly conservative).
        # fo4_state._DIAG_M1_SKIP / _W22["enpin_memo_skips"] are kept at a
        # permanent 0 (field-signature comparability) since nothing voids
        # a write this way anymore.
        #
        # All writes for this identifier now go through the shared
        # _memo_store helper (module scope): it reads TESTED/taint off the
        # CURRENT _TAINT_STACK frame, which by construction (every push
        # made while computing this key's value has already been merged up
        # from child frames, or discarded from current_path by the call
        # site before storing) holds exactly what this key's own
        # evaluation touched -- see fo4_state.py's _TAINT_STACK docstring.
        if name:
            rhs_dependencies.add(name)
            if '[' in name: rhs_dependencies.add(name.split('[')[0])

            # FEAT-AB --from A: A is the LAUNCH point of the constrained
            # query. Its stage is a zero-delay Startpoint (the report shows
            # arrival 0, as ruled) but the returned arrival is a large
            # POSITIVE constant, so every path THROUGH A dominates every
            # path that misses it and the ordinary max-plus recursion
            # reconstructs the worst A->B path with no other change. cli
            # subtracts the constant back out and fails LOUD if no path
            # carried it (= A is not in B's cone).
            #   Why not the dual (negative sentinel on every other leaf):
            #   the walk has 12 `worst_d = -1.0` accumulator seeds, 14
            #   max(0.0, d) clamps and 6 label-gated const folds that each
            #   rewrite a negative back to 0.0 -- it is unsound here.
            # Placed BEFORE the LoopBreak/memo checks so A cuts even when it
            # is on the current path or already cached.
            _ab_from = fo4_state._FEATAB_FROM[0]
            if _ab_from:
                _orig_name = get_node_name(node, use_orig=True) if '[' in name else name
                if name == _ab_from or norm_name == _ab_from or _orig_name == _ab_from:
                    fo4_state._DIAG_FEATAB["launch_hits"] += 1
                    _sig = _orig_name if _orig_name == _ab_from else name
                    return (fo4_state._FEATAB_K,
                            [_make_stage(0.0, "Startpoint", signal=_sig)])

            if name in current_path or norm_name in current_path:
                _ssa = ctx.seq_self_active
                if _ssa is not None and (_ssa[0] == name or _ssa[0] == norm_name) and _ssa[1] in current_path:
                    _sv_d, _sv_st, _sv_taint, _sv_tested, _sv_m3, _sv_span, _ = _ssa[2]
                    if _depth + _sv_span > fo4_state._DELAY_MAX_DEPTH:
                        fo4_state._DEPTH_LIMIT_HITS[0] += 1
                        if fo4_state._TAINT_STACK:
                            fo4_state._TAINT_STACK[-1][2] = True
                        return (0.0, [_make_stage(0.0, "DEPTH_LIMIT",
                                                  signal=f"recursion_limit_hit (>{fo4_state._DELAY_MAX_DEPTH})")])
                    if _sv_taint:
                        fo4_state._CAPPED_TAINT |= _sv_taint
                    if fo4_state._TAINT_STACK:
                        _tf_sv = fo4_state._TAINT_STACK[-1]
                        if _sv_taint:
                            _tf_sv[0] |= _sv_taint
                        if _sv_tested:
                            if _W27_AGREE_ON:
                                _w27_merge(_tf_sv, _sv_tested)
                            else:
                                _tf_sv[1] |= _sv_tested
                        if _depth + _sv_span > _tf_sv[3]:
                            _tf_sv[3] = _depth + _sv_span
                    if _W30_BOOKL[0] and _depth + _sv_span > _W30_HW[0]:
                        _W30_HW[0] = _depth + _sv_span
                    if _M3_ON and _M3_STACK and _sv_m3 is not None:
                        _M3_STACK[-1][0] |= _sv_m3[0]
                        _M3_STACK[-1][5] |= _sv_m3[1]
                    return (_sv_d, _with_signal(_sv_st, name))
                _sv_k = None
                if ("<agg-self>", name) in current_path:
                    _sv_k = name
                elif norm_name != name and ("<agg-self>", norm_name) in current_path:
                    _sv_k = norm_name
                if _sv_k is not None:
                    _sv = ctx.agg_self_vals.get(_sv_k)
                    if _sv is not None and _sv[0] in current_path and ("<agg-self-re>", _sv_k) not in current_path:
                        _, _sv_d, _sv_st, _sv_taint, _sv_tested, _sv_m3, _sv_span, _sv_ws, _sv_reeval = _sv
                        if not any(w in current_path for w in _sv_ws if w != _sv_k):
                            if _depth + _sv_span > fo4_state._DELAY_MAX_DEPTH:
                                fo4_state._DEPTH_LIMIT_HITS[0] += 1
                                if fo4_state._TAINT_STACK:
                                    fo4_state._TAINT_STACK[-1][2] = True
                                return (0.0, [_make_stage(0.0, "DEPTH_LIMIT",
                                                          signal=f"recursion_limit_hit (>{fo4_state._DELAY_MAX_DEPTH})")])
                            if _sv_taint:
                                fo4_state._CAPPED_TAINT |= _sv_taint
                            if fo4_state._TAINT_STACK:
                                _tf_sv = fo4_state._TAINT_STACK[-1]
                                if _sv_taint:
                                    _tf_sv[0] |= _sv_taint
                                if _sv_tested:
                                    if _W27_AGREE_ON:
                                        _w27_merge(_tf_sv, _sv_tested)
                                    else:
                                        _tf_sv[1] |= _sv_tested
                                if _depth + _sv_span > _tf_sv[3]:
                                    _tf_sv[3] = _depth + _sv_span
                            if _W30_BOOKL[0] and _depth + _sv_span > _W30_HW[0]:
                                _W30_HW[0] = _depth + _sv_span
                            if _M3_ON and _M3_STACK and _sv_m3 is not None:
                                _M3_STACK[-1][0] |= _sv_m3[0]
                                _M3_STACK[-1][5] |= _sv_m3[1]
                            return (_sv_d, _with_signal(_sv_st, name))
                        if (_sv_reeval and ctx.scc_step is None and _sv_k in global_signal_map
                                and ("<agg-self-re-active>",) not in current_path):
                            _re_tok = ("<agg-self-re>", _sv_k)
                            _ra_tok = ("<agg-self-re-active>",)
                            current_path.add(_re_tok)
                            current_path.add(_ra_tok)
                            try:
                                _rd, _rst = _w4_walk_signal(_sv_k, global_signal_map[_sv_k], ctx, _depth + 1)
                            finally:
                                current_path.discard(_ra_tok)
                                current_path.discard(_re_tok)
                            return (_rd, _with_signal(_rst, name))
                if ctx.scc_step is None and name.count('[') >= 2 and ("<agg-self-re-active>",) not in current_path:
                    _fb_key_any = (
                        name if name in global_signal_map
                        else (norm_name if norm_name != name and norm_name in global_signal_map else None)
                    )
                    _fb_key = None
                    if name in global_signal_map and ("<w4-lhs-2d>", name) in current_path:
                        _fb_key = name
                    elif norm_name != name and norm_name in global_signal_map and ("<w4-lhs-2d>", norm_name) in current_path:
                        _fb_key = norm_name
                    if _fb_key is not None and ("<agg-self-any>",) in current_path:
                        _st_tok = ctx.agg_self_state_tok
                        if _st_tok is not None and _st_tok in current_path:
                            _best_sv = None
                            for _sk_v, _sv_e in ctx.agg_self_vals.items():
                                if _sk_v == _fb_key or _sv_e[0] not in current_path:
                                    continue
                                if fo4_state.sym_key_may_alias(_fb_key, _sk_v, ext_part_sel=True):
                                    if not any(w in current_path for w in _sv_e[7] if w != _sk_v):
                                        if _best_sv is None or _sv_e[1] > _best_sv[1]:
                                            _best_sv = _sv_e
                            if _best_sv is not None:
                                _, _sv_d, _sv_st, _sv_taint, _sv_tested, _sv_m3, _sv_span, _, _ = _best_sv
                                if _depth + _sv_span > fo4_state._DELAY_MAX_DEPTH:
                                    fo4_state._DEPTH_LIMIT_HITS[0] += 1
                                    if fo4_state._TAINT_STACK:
                                        fo4_state._TAINT_STACK[-1][2] = True
                                    return (0.0, [_make_stage(0.0, "DEPTH_LIMIT",
                                                              signal=f"recursion_limit_hit (>{fo4_state._DELAY_MAX_DEPTH})")])
                                if _sv_taint:
                                    fo4_state._CAPPED_TAINT |= _sv_taint
                                if fo4_state._TAINT_STACK:
                                    _tf_sv = fo4_state._TAINT_STACK[-1]
                                    if _sv_taint:
                                        _tf_sv[0] |= _sv_taint
                                    if _sv_tested:
                                        if _W27_AGREE_ON:
                                            _w27_merge(_tf_sv, _sv_tested)
                                        else:
                                            _tf_sv[1] |= _sv_tested
                                    if _depth + _sv_span > _tf_sv[3]:
                                        _tf_sv[3] = _depth + _sv_span
                                if _W30_BOOKL[0] and _depth + _sv_span > _W30_HW[0]:
                                    _W30_HW[0] = _depth + _sv_span
                                if _M3_ON and _M3_STACK and _sv_m3 is not None:
                                    _M3_STACK[-1][0] |= _sv_m3[0]
                                    _M3_STACK[-1][5] |= _sv_m3[1]
                                return (_sv_d, _with_signal(_sv_st, name))
                    _fb_allow = False
                    if _fb_key is not None:
                        _fb_allow = True
                    elif _fb_key_any is not None:
                        _ab_pfx = _fb_key_any[:_fb_key_any.find('[') + 1]
                        _ab_base = _ab_pfx[:-1]
                        _ab_keys = fo4_state._ARRAY_BASE_INDEX.get(_ab_pfx, ())
                        if (len(_ab_keys) <= 32
                                and _ab_base not in current_path
                                and not any(_ak != _fb_key_any and _ak in current_path for _ak in _ab_keys)):
                            _fb_allow = True
                    if _fb_allow and ("<slice-self-fb>",) not in current_path:
                        _fb_tok = ("<slice-self-fb>",)
                        _fb_tgt = _fb_key if _fb_key is not None else _fb_key_any
                        current_path.add(_fb_tok)
                        try:
                            _fd, _fst = _walk_partial_agg_enclosing(
                                _fb_tgt, ctx, _depth, 0.0, [], skip_key=_fb_tgt,
                                include_deeper=False, include_ancestors=(_fb_key is not None),
                                same_elem_only=(_fb_key is None),
                            )
                        finally:
                            current_path.discard(_fb_tok)
                        if _fd > 0.0 and _fst:
                            return (_fd, _with_signal(_fst, name))
                fo4_state._DIAG_LOOPBRK_MADE[0] += 1
                return (0.0, [_make_stage(0.0, "LoopBreak", signal=name,
                                          stop={"cls": "LOOPBRK", "raw": name,
                                                "line": "identifier-revisit"})])
            # W24-B (ledger 46.1b): _memo_lookup is the validity-checked
            # replacement for the old unconditional `name in memo` hit (a
            # hit used to be served regardless of whether the writer's
            # stack context still applies -- see the design note on
            # fo4_state._TAINT_STACK). It restores taint (_CAPPED_TAINT +
            # the current frame) and merges E/N into the current frame's
            # TESTED slot internally; a rejected/absent entry counts
            # fo4_state._W22["o1_invalid_hits"] and falls through to a
            # fresh walk below, exactly like a cold miss.
            _hit = _memo_lookup(memo, name, current_path, _depth)
            if _hit is not None:
                if _W30_BOOKL[0]: _w30x_hit(name, _depth)
                if _W31_DSM_REC: _w31_dsm_ident(node, _hit[1])
                if "@hits" in memo: memo["@hits"] += 1
                if (
                    '[' in name
                    and len(_hit[1]) == 1
                    and _hit[1][0].get("operator") == "Startpoint"
                    and (_hit[1][0].get("_stop") or {}).get("cls") != "QPIN"
                ):
                    _disp_name = name if _plain_lit_sel else (get_node_name(node, use_orig=True) or name)
                    _st0 = _hit[1][0]
                    if _disp_name != _st0.get("signal"):
                        _re = {**_st0, "signal": _disp_name}
                        if isinstance(_st0.get("_stop"), dict):
                            _re["_stop"] = {**_st0["_stop"], "raw": _disp_name}
                        return (_hit[0], [_re])
                return _hit
            if norm_name != name:
                _hit = _memo_lookup(memo, norm_name, current_path, _depth)
                if _hit is not None:
                    if _W30_BOOKL[0]: _w30x_hit(norm_name, _depth)
                    if _W31_DSM_REC: _w31_dsm_ident(node, _hit[1])
                    if "@hits" in memo: memo["@hits"] += 1
                    # Re-tag the last stage with the caller's original name
                    # form so the report shows the reader's bracket spelling.
                    if (
                        '[' in name
                        and len(_hit[1]) == 1
                        and _hit[1][0].get("operator") == "Startpoint"
                        and (_hit[1][0].get("_stop") or {}).get("cls") != "QPIN"
                    ):
                        _disp_name = name if _plain_lit_sel else (get_node_name(node, use_orig=True) or name)
                        _st0 = _hit[1][0]
                        _re = {**_st0, "signal": _disp_name}
                        if isinstance(_st0.get("_stop"), dict):
                            _re["_stop"] = {**_st0["_stop"], "raw": _disp_name}
                        return (_hit[0], [_re])
                    return (_hit[0], _with_signal(_hit[1], name))
            if "@misses" in memo: memo["@misses"] += 1

        lookup_name = name if name in global_signal_map else norm_name
        # Lazy-splice hook: a miss on a name underneath a deferred generate-
        # nested site composes that site NOW (same build_hybrid_hierarchy call
        # eager composition would have made), then the lookup is retried. This
        # fires on the FIRST touch of any key under the site -- before any memo
        # write for that key below -- so no stale Startpoint can be cached.
        if (lookup_name not in global_signal_map and fo4_state._LAZY_SITES
                and name and not fo4_state._LAZY_FROZEN[0]):
            _spliced = _lazy_splice_for(name)
            if not _spliced and norm_name != name:
                _spliced = _lazy_splice_for(norm_name)
            if _spliced:
                lookup_name = name if name in global_signal_map else norm_name
        if lookup_name in global_signal_map:
            # Whole-vector read folded to the always_comb init placeholder
            # (Bug-2): the key exists only as `'0` / `'{default:'0}`, but the
            # real writes live under name[*]. Resolving to the init would fold
            # the read to Const. Aggregate the per-element max instead (same
            # helper as the Bug-1 partial-slice fix), overriding the init.
            # Gated hard, both required: (1) entry IS a const init, AND (2)
            # deeper name[*] entries exist with delay > 0 (a scalar const-init
            # signal has no deeper entries -> not aggregated). MUTUALLY
            # EXCLUSIVE with the Bug-1 block: this runs only when the name IS a
            # map key and carries no `[`; Bug-1 runs only when it is NOT a key
            # and carries a `[`. No single signal takes both paths.
            if '[' not in name and _is_const_init_entry(global_signal_map[lookup_name]):
                agg = _aggregate_elem_max(name, ctx, _depth)
                if agg is not None and agg[0] > 0.0:
                    result = (agg[0], _with_signal(agg[1], name))
                    _w31_store(memo, name, result, current_path, _depth)
                    if norm_name != name: _w31_store(memo, norm_name, result, current_path, _depth)
                    return result
            current_path.add(name); current_path.add(norm_name)
            try:
                sub_d, sub_st = _w4_walk_signal(lookup_name, global_signal_map[lookup_name], ctx, _depth + 1)
                # W28-M3: A keeps the walk kid; B weighs it against every kid of
                # this frame (a failed Bug-2 aggregate's kids included).
                _base_kid = _m3_kid() if _M3_ON else None
                if _M3_ON: _m3_keep(_base_kid); _m3_keepB_from(range(_base_kid + 1), _base_kid)
                _lk_smap = _opt_dense_scc_info(ctx)[0]
                if (not name.endswith("_dpin") and '[' not in name
                        and fo4_state._ARRAY_BASE_INDEX.get(name + "[", ())
                        and isinstance(global_signal_map[lookup_name], dict)
                        and global_signal_map[lookup_name].get("kind") != "ArtificialMux"):
                    agg = _aggregate_elem_max(name, ctx, _depth)
                    if agg is not None and agg[0] > sub_d:
                        sub_d, sub_st = agg
                    elif _M3_ON:
                        _m3_keep(_base_kid)
                elif (not lookup_name.endswith("_dpin") and '[' in lookup_name
                        and lookup_name not in _lk_smap
                        and isinstance(global_signal_map[lookup_name], dict)
                        and global_signal_map[lookup_name].get("kind") != "ArtificialMux"):
                    _lk_pfx = lookup_name[:lookup_name.find('[') + 1]
                    _lk_idx = fo4_state._ARRAY_BASE_INDEX.get(_lk_pfx, ())
                    if _lk_idx and _opt_deeper_map(ctx, _lk_pfx, _lk_idx).get(lookup_name + "[", ()):
                        agg = _aggregate_elem_max(lookup_name, ctx, _depth)
                        if agg is not None and agg[0] > sub_d:
                            sub_d, sub_st = agg
                        elif _M3_ON:
                            _m3_keep(_base_kid)
                if lookup_name not in _lk_smap:
                    if '[' in lookup_name and not lookup_name.endswith("_dpin"):
                        def _snap_sv():
                            if (lookup_name.count('[') >= 2
                                    and fo4_state._TAINT_STACK
                                    and not fo4_state._TAINT_STACK[-1][2]):
                                _anc_c = lookup_name
                                while _anc_c.endswith(']'):
                                    _anc_n = _strip_trailing_bracket_group(_anc_c)
                                    if not _anc_n:
                                        break
                                    _anc_c = _anc_n
                                    if _anc_c in global_signal_map and _anc_c in current_path:
                                        return None
                                _anc_b = lookup_name.split('[', 1)[0]
                                if _anc_b and _anc_b != _anc_c and _anc_b in global_signal_map and _anc_b in current_path:
                                    return None
                                _anc_d = _anc_b
                                while '.' in _anc_d:
                                    _anc_d = _anc_d.rsplit('.', 1)[0]
                                    if _anc_d in global_signal_map and _anc_d in current_path:
                                        return None
                                _tf_s = fo4_state._TAINT_STACK[-1]
                                _sv_m3 = (
                                    (frozenset(_M3_STACK[-1][0]), frozenset(_M3_STACK[-1][5]))
                                    if (_M3_ON and _M3_STACK) else None
                                )
                                _sv_span = max(0, _tf_s[3] - _depth)
                                return (
                                    sub_d, sub_st,
                                    frozenset(_tf_s[0]), frozenset(_tf_s[1]), _sv_m3, _sv_span,
                                    _extract_stage_sigs(sub_st, skip_cp=current_path),
                                )
                            return None
                        sub_d, sub_st = _walk_sym_aliases(
                            lookup_name, ctx, _depth, sub_d, sub_st, _base_kid,
                            include_dyn_sym=(lookup_name.count('[') >= 2),
                            self_val=_snap_sv(),
                        )
                        if _is_folded_select_read(lookup_name):
                            sub_d, sub_st = _walk_deeper_partial_children(lookup_name, ctx, _depth, sub_d, sub_st, _base_kid)
                        elif lookup_name.count('[') >= 2:
                            sub_d, sub_st = _walk_partial_agg_enclosing(
                                lookup_name, ctx, _depth, sub_d, sub_st,
                                base_kid=_base_kid, skip_key=lookup_name,
                                include_deeper=False, include_ancestors=False,
                                self_val=_snap_sv(),
                            )
                    if lookup_name in fo4_state._OPTIONAL_WRITE_KEYS and not lookup_name.endswith("_dpin"):
                        sub_d, sub_st = _walk_optional_write_fallback(lookup_name, ctx, _depth, sub_d, sub_st)
            finally:
                current_path.discard(name); current_path.discard(norm_name)
            result = (sub_d, _with_signal(sub_st, name))
            _memo_store_x(memo, name, result, current_path, _depth)
            if norm_name != name: _memo_store_x(memo, norm_name, result, current_path, _depth)
            return result

        # Parameter / Localparam / EnumValue / Genvar -> compile-time constant, 0 delay.
        # Also catch slices/bit-selects of params/genvars (e.g. i[ADDR_W-1:0]) by
        # stripping brackets when the full name fails to resolve.
        if name:
            check_names = [name]
            if '[' in name:
                check_names.append(name.split('[')[0])
            for cn in check_names:
                if _is_parameter_name(cn, elaborator_inst_map):
                    result = (0.0, [_make_stage(0.0, "Const/Param", signal=name)])
                    _memo_store_x(memo, name, result, current_path, _depth)
                    return result

        if name:
            parts = name.split('.')
            for i in range(len(parts)-1, 0, -1):
                prefix = '.'.join(parts[:i])
                if prefix in global_signal_map:
                    # W22 A1 (log-only instrument), FIXED W24-B
                    # (ledger 46.1b item 1): the memo write used to sit at
                    # `if name not in current_path: _memo_put(name, result)`
                    # INSIDE the try, i.e. BEFORE the finally's discard --
                    # `name` is always still on current_path at that point,
                    # so the guard was always false and this route never
                    # memoized (pre-existing, documented finding); every
                    # prefix-resolved field read re-walked the prefix's
                    # whole RHS on every visit. The write now happens AFTER
                    # the finally (current_path back to the caller's own
                    # stack), unconditionally, through _memo_store -- so a
                    # REPEAT read of this exact field spelling hits at the
                    # `name in memo` check above and never reaches this
                    # branch at all (prefix_rewalks stops growing for it).
                    fo4_state._W22["prefix_rewalks"] += 1
                    suffix = '.'.join(parts[i:])
                    target_node = global_signal_map[prefix]
                    base_name = ""
                    if target_node.get("kind") == "PortCrossing":
                        base_name = extract_single_name(target_node.get("expr", {}))
                    elif target_node.get("kind") in ["IdentifierName", "IdentifierSelectName", "MemberAccessExpression", "ElementSelectExpression", "ScopedName"]:
                        base_name = extract_single_name(target_node)

                    # Track BOTH the original name and the resolution prefix in current_path
                    # so fallback resolution can detect cycles too.
                    current_path.add(name); current_path.add(prefix)
                    if norm_name != name:
                        current_path.add(norm_name)
                    try:
                        if base_name:
                            new_name = f"{base_name}.{suffix}"
                            new_node = {"kind": "IdentifierName", "identifier": {"text": new_name}}
                            d, st = calculate_tree_delay(new_node, ctx, _depth + 1)
                        else:
                            d, st = _w4_walk_signal(prefix, target_node, ctx, _depth + 1)
                        _p_kid = _m3_kid() if _M3_ON else None
                        if '[' in norm_name:
                            _is_sub_b = (
                                ('[' in prefix and (norm_name.endswith(']') or '.' in norm_name[len(prefix):]))
                                or (norm_name.endswith(']') and ':' in norm_name)
                            )
                            d, st = _walk_sym_aliases(
                                norm_name, ctx, _depth, d, st, _p_kid,
                                include_dyn_sym=_is_sub_b,
                            )
                            if _is_folded_select_read(norm_name):
                                d, st = _walk_deeper_partial_children(norm_name, ctx, _depth, d, st, _p_kid)
                            elif _is_sub_b:
                                d, st = _walk_partial_agg_enclosing(
                                    norm_name, ctx, _depth, d, st,
                                    base_kid=_p_kid, skip_key=prefix,
                                    include_deeper=False, include_ancestors=False,
                                )
                        if (prefix in fo4_state._OPTIONAL_WRITE_KEYS and not prefix.endswith("_dpin")
                                and prefix not in _opt_dense_scc_info(ctx)[0]):
                            d, st = _walk_optional_write_fallback(prefix, ctx, _depth, d, st, base_kid=_p_kid)
                    finally:
                        current_path.discard(name); current_path.discard(prefix)
                        if norm_name != name:
                            current_path.discard(norm_name)
                    result = (d, _with_signal(st, name))
                    _memo_store_x(memo, name, result, current_path, _depth)
                    return result

        # Partial-slice read of a per-element-written array. Pattern:
        #   for (i) for (j)  sig[i][j] = <chain>;     // per-bit indexed writes
        #   for (i)          x = sig[i];               // packed-slice read
        # The slice read `sig[i]` is not itself a map key (only `sig[i][j]`
        # are), and the full-strip fallback below would resolve it to the array
        # base `sig` -- which is typically the always_comb init (`'0` -> Const),
        # silently dropping the real write chain (the P0 hazard-propagation
        # bug). When deeper per-element entries `sig[i][...]` exist, aggregate
        # their WORST (max) delay instead: a slice is a wiring fan-in, so no mux
        # delay is added, and this overrides the init const. struct/hier paths
        # are preserved -- we only match deeper ARRAY-index entries (`name[`).
        if name and '[' in name and name not in global_signal_map:
            agg = _aggregate_elem_max(name, ctx, _depth)
            if agg is not None:
                current_path.add(name)
                if norm_name != name:
                    current_path.add(norm_name)
                try:
                    ad, ast_ = _walk_sym_aliases(norm_name, ctx, _depth, agg[0], agg[1], base_kid=None)
                    ad, ast_ = _walk_partial_agg_enclosing(
                        norm_name, ctx, _depth, ad, ast_,
                        base_kid=None, include_deeper=False, include_ancestors=True,
                    )
                finally:
                    current_path.discard(name)
                    if norm_name != name:
                        current_path.discard(norm_name)
                result = (ad, _with_signal(ast_, name))
                if name not in current_path: _w31_store(memo, name, result, current_path, _depth)
                return result

        # Genvar / Array Slice Stripping Fallback
        if name and '[' in name:
            base_arr_name = None
            _cand = name
            while _cand.endswith(']'):
                _next = _strip_trailing_bracket_group(_cand)
                if not _next:
                    break
                _cand = _next
                if _cand in global_signal_map:
                    base_arr_name = _cand
                    break
            if base_arr_name is None:
                _fallback = name.split('[', 1)[0]
                if _fallback in global_signal_map:
                    base_arr_name = _fallback
            if base_arr_name is not None:
                if base_arr_name in current_path:
                    fo4_state._DIAG_LOOPBRK_MADE[0] += 1
                    return (0.0, [_make_stage(0.0, "LoopBreak", signal=base_arr_name,
                                              stop={"cls": "LOOPBRK",
                                                    "raw": base_arr_name,
                                                    "line": "array-base-revisit"})])
                target_node = global_signal_map[base_arr_name]
                # W24-B (ledger 46.1b item 1 analogue): the store used to
                # sit INSIDE this try, i.e. while `name` (and base_arr_name)
                # were still on current_path -- since `name` is always in
                # its OWN TESTED set (the identifier-revisit self-check
                # above), that made `name` a spurious member of E, so the
                # entry was (soundly, but needlessly) reusable almost never.
                # Moved after the finally, like the prefix-route fix.
                current_path.add(name)
                if norm_name != name:
                    current_path.add(norm_name)
                try:
                    current_path.add(base_arr_name)
                    try:
                        d, st = _w4_walk_signal(base_arr_name, target_node, ctx, _depth + 1)
                    finally:
                        current_path.discard(base_arr_name)
                    _base_d0 = d
                    _a_kid = _m3_kid() if _M3_ON else None
                    _is_sub_c = ('[' in base_arr_name or ':' in norm_name or norm_name.count('[') >= 2)
                    d, st = _walk_sym_aliases(
                        norm_name, ctx, _depth, d, st, _a_kid,
                        include_dyn_sym=_is_sub_c,
                    )
                    if _is_folded_select_read(norm_name):
                        d, st = _walk_partial_agg_enclosing(
                            norm_name, ctx, _depth, d, st,
                            base_kid=_a_kid, skip_key=base_arr_name,
                            include_deeper=True, include_ancestors=False,
                        )
                    elif _is_sub_c:
                        d, st = _walk_partial_agg_enclosing(
                            norm_name, ctx, _depth, d, st,
                            base_kid=_a_kid, skip_key=base_arr_name,
                            include_deeper=False, include_ancestors=False,
                        )
                    if (base_arr_name in fo4_state._OPTIONAL_WRITE_KEYS and not base_arr_name.endswith("_dpin")
                            and base_arr_name not in _opt_dense_scc_info(ctx)[0]):
                        current_path.add(base_arr_name)
                        try:
                            d, st = _walk_optional_write_fallback(base_arr_name, ctx, _depth, d, st, base_kid=_a_kid)
                        finally:
                            current_path.discard(base_arr_name)
                finally:
                    current_path.discard(name)
                    if norm_name != name:
                        current_path.discard(norm_name)
                result = (d, _with_signal(st, name))
                if _W31_PS_ON and '[' not in base_arr_name and d <= _base_d0:      # W31 item (4): a port slice read
                    result = _w31_ps_slice(name, base_arr_name, node, result, ctx, _depth)
                _memo_store_x(memo, name, result, current_path, _depth)
                return result

        # W31(c) D-SLICEKEY2D: a read of an eligible 2-D base resolved to
        # its covering writes (_w31b_rung / _w31b_resolve).
        if _W31B and name:
            result = _w31b_rung(node, name, norm_name, ctx, _depth)
            if result is not None:
                return result

        # Bug 3b: enumerated-entry fallback. After Bug 3a, base names of
        # generate-for/per-element fanouts are NOT in global_signal_map; only
        # `name[0]`, `name[1]`, ... live there. When a reader references the
        # base (whole-array) or an indexed form we can't resolve directly, fall
        # back to the worst enumerated entry's delay. EXCLUDE `_dpin` entries
        # -- those are FF inputs, not data outputs (mem_q[i]_dpin has the
        # combinational chain that drives the FF, which we shouldn't traverse
        # when reading the FF's Q output).
        if name:
            search_base = name.split('[')[0] if '[' in name else name
            prefix = search_base + "["
            # O(1) precomputed lookup. The list stored in fo4_state._ARRAY_BASE_INDEX
            # already excludes `_dpin` entries; we filter cycle members per call.
            indexed = fo4_state._ARRAY_BASE_INDEX.get(prefix, ())
            if indexed:
                if _M23_ON:
                    _m23_reroute_test(6)
                enum_keys = [k for k in indexed if k not in current_path]
                if _W31B and enum_keys and prefix in _W31B:
                    enum_keys = _w31b_unmarked(enum_keys, current_path)
                if enum_keys and ctx.scc_step is not None:
                    _b3_comp, _b3_ready = ctx.scc_step[1], ctx.scc_step[3]
                    enum_keys = [k for k in enum_keys if k not in _b3_comp or _scc_is_ready(k, current_path, _b3_ready, ctx.scc_step[11], ctx.scc_step[12])]
                # W28-M1 reroute site S6 (ledger 49.2; 2569 at 8979260): the
                # stack emptied the sibling filter, so this read falls through
                # to the later resolution rungs -- different keys.
                if _W27_AGREE_ON and not enum_keys:
                    fo4_state._W27_REROUTE[0] += 1
                    if _M3_ON:
                        _m3_fire()
            else:
                enum_keys = []
            if enum_keys:
                worst_d, worst_st = -1.0, []
                # W15 sizing instrument (LOG-ONLY, off unless LDE_AGG_DIAG):
                # which sibling actually WINS this aggregate, and is it one
                # the read can touch? Zero cost when unarmed.
                _agg_on = fo4_state._AGG_DIAG is not None
                _agg_win, _agg_best_in, _agg_inside = None, -1.0, False
                if _M3_ON: _m3w = None; _m3ix = []
                if _agg_on:
                    _agg_selftest()
                if len(enum_keys) > 32 and not _w31_uncap(len(indexed)):
                    # P-1 (ledger 50.36): the cap below drops elements --
                    # counted per signal for the [PORT-CAP32] summary.
                    _pc = fo4_state._DIAG_PORTCAP32
                    if "port-agg:" + search_base not in _pc:
                        _pc["port-agg:" + search_base] = len(enum_keys)
                # Block other array siblings (and the originally-requested
                # name) while walking each element's RHS. When
                # `pend_cnt_nx[g_id]` (symbolic) and `pend_cnt_nx[0]`
                # (literal) both exist in the signal map, walking one's RHS
                # can re-enter via an identifier reference to the other,
                # producing a duplicate Compound+Mux layer per accumulator
                # level. Treating those cross-references as in-path collapses
                # them to LoopBreak. W31(a) hoist (ledger 50.41, byte-
                # identical): the blocked set -- every element off the
                # caller's stack, plus the read name -- is the same for every
                # element walked, so it is pushed ONCE per visit, not once
                # per element (O(N) instead of O(N^2) pushes; the same names
                # tested, so TESTED and the memo are unchanged). W31(a):
                # every element, unless the structural guard keeps today's
                # cap (keyed on the map, len(indexed)); a select read walks
                # today's 32 plus the elements its range can touch.
                if fo4_state._ARRAY_SYM_INDEX.get(prefix):
                    extra_blocks = [s for s in indexed if s not in current_path]
                    if name not in current_path:
                        extra_blocks.append(name)
                    _block_per_elem = False
                else:
                    extra_blocks = [name] if name not in current_path else []
                    _block_per_elem = True
                (worst_d, worst_st, _m3w, _agg_win, _agg_best_in,
                 _agg_inside) = _w31_portagg_walk(
                    name, search_base, indexed, enum_keys, extra_blocks, ctx,
                    _depth, _m3ix if _M3_ON else None, _agg_on, _agg_win,
                    _agg_best_in, _agg_inside, node,
                    block_per_elem=_block_per_elem)
                if worst_st:
                    if _agg_on and _agg_win is not None:
                        _agg_note("bug3b", name, _agg_win, max(0.0, worst_d),
                                  max(0.0, _agg_best_in),
                                  _agg_relation(name, _agg_win), _agg_inside)
                    result = (max(0.0, worst_d), _with_signal(worst_st, name))
                    if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
                    _w31_store(memo, name, result, current_path, _depth)
                    return result

        # M4-P1b (kappa follow-up): whole-struct read of a struct whose MEMBER
        # is an array. Its children are `X.member[i]` (dotted+indexed), which
        # the `X[` enum-fallback above base-mismatches, so the whole read of X
        # would truncate to Startpoint (ldst_rsp_pkt residue: UNDER-count).
        # Resolve X to worst(child cones) -- a whole packed-struct read is a
        # pure wiring fan-in (no added delay), conservative. Miss-path only:
        # this never mutates the map, so readers that resolve X's children
        # through real logic (e.g. an or-tree) are untouched -- only a genuine
        # whole-X read that had nothing else to resolve reaches here.
        if name and not (name.endswith("_dpin")):
            _smc = (fo4_state._STRUCT_MEMBER_CHILDREN.get(name)
                    or (fo4_state._STRUCT_MEMBER_CHILDREN.get(norm_name)
                        if norm_name != name else None))
            if _smc:
                _worst_d, _worst_st = -1.0, []
                if _M3_ON: _m3w = None; _m3ix = []
                _blocks = [c for c in _smc if c not in current_path]
                # W31(a): every child, unless the structural guard keeps
                # today's cap (keyed on the map, len(_smc)), the blocked set
                # pushed once per visit, not once per child (the hoist); the
                # S11 reroute-site hook and its DepSet test run in the helper.
                _worst_d, _worst_st, _m3w = _w31_smc_walk(
                    name, _smc, _blocks, ctx, _depth, _m3ix if _M3_ON else None)
                if _worst_st:
                    fo4_state._DIAG_STRUCT_MEMBER_HITS[0] += 1
                    result = (max(0.0, _worst_d), _with_signal(_worst_st, name))
                    if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
                    _w31_store(memo, name, result, current_path, _depth)
                    if norm_name != name:
                        _w31_store(memo, norm_name, result, current_path, _depth)
                    return result
                # W28-M1 reroute site S11 (ledger 49.2; 2636 at 8979260): every
                # child skipped at `if _c in current_path` (the stack is back
                # to its pre-loop state here), so this read falls through to
                # the later rungs -- different keys. set.__contains__, never
                # the DepSet test, so TESTED is untouched.
                if _W27_AGREE_ON and all(set.__contains__(current_path, _c)
                                         for _c in _smc[:32]):
                    fo4_state._W27_REROUTE[0] += 1
                    if _M3_ON:
                        _m3_fire()

        # FF Q-output recovery. A signal whose only registered driver lives at
        # `name + "_dpin"` (recorded by always_ff non-blocking assigns) is the
        # Q output of a flip-flop -- a real runtime signal, not a constant.
        # Recognise it here so the const fallback below doesn't silently fold
        # internally-named flops (e.g. `flopped_sdb_fi_q`) to Const/Param just
        # because no segment of their hierarchical path happens to be a port.
        if name:
            # W6a-C1: the walk's OWN two name forms (raw + bracket-normalized,
            # both already used for the map lookup above). The billing ladder's
            # extra rungs (field-strip, _DPIN_ARRAY_BASES sibling) are NOT
            # adopted here -- deferred, ruled numeric item.
            _fk = None
            if (name + "_dpin") in global_signal_map:
                _fk = name + "_dpin"
            elif norm_name != name and (norm_name + "_dpin") in global_signal_map:
                _fk = norm_name + "_dpin"
            elif '[' in name and (name.split('[')[0] + "_dpin") in global_signal_map:
                # bracket-base form: a slice/element read of a whole-registered
                # flop (cmd_cnt_de1[7:1] over cmd_cnt_de1_dpin). Walk-native --
                # the array fallbacks above use the same split('[') base.
                _fk = name.split('[')[0] + "_dpin"
            elif name.split('[')[0] in fo4_state._DPIN_ARRAY_BASES:
                # whole/element read of a PER-ELEMENT registered flop array
                # (mem_q over mem_q[e]_dpin keys). Walk-native: the enum
                # fallback above already special-cases exactly these bases
                # (dpin-excluded index) -- such a read IS a flop-array Q read.
                # The ONLY still-deferred legacy-ladder rung is field-strip.
                _fk = name.split('[')[0] + "[*]_dpin"
            if _fk:
                _diag_record_miss("QPIN", name, name, global_signal_map)  # flop Q read (benign)
                # ITEM-2 (a): the LEGITIMATE sequential boundary -- a real
                # <name>_dpin key exists, so stopping the comb walk here is
                # correct and cli bills the 2.0 FF launch. Kept separate
                # from the truncation class forever.
                _diag_record_outcome("qpin-boundary", name)
                _diag_record_migration("QPIN", "QPIN")  # raw probe: old==new by definition
                result = (0.0, [_make_stage(0.0, "Startpoint", signal=name,
                                            stop={"cls": "QPIN", "flop_key": _fk,
                                                  "raw": name})])
                _memo_store_x(memo, name, result, current_path, _depth)
                return result

        # Genvar / unreachable-localparam fallback. By this point the name is:
        #   - NOT in global_signal_map (no combinational driver wrote to it),
        #   - NOT recognized by _is_parameter_name (no Parameter symbol found),
        #   - NOT an FF Q output (handled above),
        #   - NOT resolvable via any registered prefix.
        # If NONE of the path segments match a port name anywhere in the design
        # AND the leaf is actually present in the global param-leaf set, this is
        # very likely an escaped genvar / localparam / enum value (e.g. genvar
        # inside a GenerateBlockArray scope that _find_in_elab_recursive failed
        # to traverse). The leaf-set guard is critical: without it, internal
        # signals like flopped FF outputs whose path has no port-named segment
        # got mis-folded to Const/Param.
        if name and fo4_state._GLOBAL_PARAM_LEAVES_BUILT[0]:
            _bracket_idx = name.find('[')
            _name_no_idx = name[:_bracket_idx] if _bracket_idx >= 0 else name
            leaf = _name_no_idx.rsplit('.', 1)[-1]
            if leaf in fo4_state._GLOBAL_PARAM_LEAVES:
                _parts = _name_no_idx.split('.')
                if _parts and not any(p in fo4_state._KNOWN_PORTS for p in _parts):
                    result = (0.0, [_make_stage(0.0, "Const/Param", signal=name)])
                    _memo_store_x(memo, name, result, current_path, _depth)
                    return result

        # W12 (ruled): two DECIDABLE truncation families, rescued here --
        # after every existing resolution has failed, so this rung can only
        # ADD cone (direction UP by construction) and can never change a
        # site that already resolved. W13 ITEM-1 adds the NAME-FORM rung in
        # front of them (same placement, same UP-only property).
        _foldst = ""
        if name:
            # ITEM-1 (ruled 2026-08-11): NAME-FORM misses on COMPOSED
            # instances. u_sdb_req_clken_aligner IS elaborated (RTL
            # unconditional; prune_instance_substrings is [] without a
            # --config) -- only the SPELLING failed to match: the design
            # registers `tgt_sel[0][0]`, the reader's text is
            # `tgt_sel[0][1-1:0]`. Fold the all-literal arithmetic, collapse
            # the single-bit part-select, and accept ONLY an exact hit.
            _nfk, _foldst = _miss_rescue_nameform(name, global_signal_map)
            if _M2_ON and _nfk:
                _m2_site(12)
            if _nfk and _nfk not in current_path:
                _note_rescue("nameform_fold", name, _nfk,
                             global_signal_map)
                current_path.add(name)
                try:
                    _fd, _fst = _w4_walk_signal(
                        _nfk, global_signal_map[_nfk], ctx, _depth + 1)
                finally:
                    current_path.discard(name)
                result = (_fd, _with_signal(_fst, name))
                _memo_store_x(memo, name, result, current_path, _depth)
                return result
            if _nfk:
                # The folded key is already ON the walk path. MEASURED (sec
                # 34): this is the branch the real family actually takes --
                # the Bug-3b enum fallback blocks every sibling of the array
                # while it aggregates them, so the folded key is in
                # current_path and the correct verdict is the SAME loop cut
                # the registered spelling already gets at the identifier
                # guard (fixture w13_nameform vs w13_nameform_ctl). 0.0
                # either way: the gain is that the site stops being booked
                # as an unresolved truncation. Counted SEPARATELY from the
                # cone-adding branch so attribution stays exact.
                _note_rescue("nameform_loopbrk", name, _nfk,
                             global_signal_map)
                fo4_state._DIAG_LOOPBRK_MADE[0] += 1
                return (0.0, [_make_stage(
                    0.0, "LoopBreak", signal=name,
                    stop={"cls": "LOOPBRK", "raw": name,
                          "line": "nameform-fold-loop"})])
            if _foldst in ("arrayrow", "nohit", "ambiguous"):
                fo4_state._DIAG_FOLD_RESIDUAL[_foldst] = \
                    fo4_state._DIAG_FOLD_RESIDUAL.get(_foldst, 0) + 1
            # B (precise): a struct flop's Q side has no key of its own,
            # only <base>_nx.<field>. That key EXISTING proves this is a
            # flop-Q boundary, so stop correctly and let cli bill the FF
            # launch -- exactly what the `_dpin` rung does with its suffix.
            _nxk = (_miss_rescue_nx(name, global_signal_map)
                    or (_miss_rescue_nx(norm_name, global_signal_map)
                        if norm_name and norm_name != name else None))
            if _nxk:
                _note_rescue("nx_qpin", name, _nxk, global_signal_map)
                _diag_record_outcome("qpin-boundary", name)
                result = (0.0, [_make_stage(0.0, "Startpoint", signal=name,
                                            stop={"cls": "QPIN",
                                                  "flop_key": _nxk,
                                                  "raw": name})])
                _memo_store_x(memo, name, result, current_path, _depth)
                return result
            # A (conservative): a loop body reads x[n-1] while the array's
            # registration carries the UNDECREMENTED SYMBOLIC x[n]. Strip
            # the arithmetic to the leading identifier and accept ONLY an
            # exact existing key; then WALK it, so the loop-carried cone is
            # billed instead of cut.
            _symk = _miss_rescue_symbolic(norm_name if norm_name else name,
                                          global_signal_map)
            if _symk:
                if _M2_ON:
                    _m2_site(13)
                if _symk in current_path:
                    # The symbolic key IS the signal being walked: this is
                    # a LOOP-CARRIED self-reference (`acc[w] = acc[w-1] +
                    # ...`), which is a loop cut, not an unresolved name.
                    # Same 0.0 billing as the truncation it replaces -- the
                    # gain is that it stops being counted as a suspect
                    # unresolved site and reads as what it is.
                    _note_rescue("symbolic_loopbrk", name, _symk,
                                 global_signal_map)
                    fo4_state._DIAG_LOOPBRK_MADE[0] += 1
                    return (0.0, [_make_stage(
                        0.0, "LoopBreak", signal=name,
                        stop={"cls": "LOOPBRK", "raw": name,
                              "line": "symbolic-index-loop"})])
                _note_rescue("symbolic_index", name, _symk,
                             global_signal_map)
                current_path.add(name)
                try:
                    _sd, _sst = _w4_walk_signal(
                        _symk, global_signal_map[_symk], ctx, _depth + 1)
                finally:
                    current_path.discard(name)
                result = (_sd, _with_signal(_sst, name))
                _memo_store_x(memo, name, result, current_path, _depth)
                return result

        # [DIAG] EPSILON refined lookup-miss classifier (A3; log-only -- the
        # Startpoint truncation below is unchanged). Raw QPIN was handled above;
        # here the refined probes classify bracket/struct-field flop-Q reads as
        # QPIN and input reads as STARTPOINT ahead of NAMEFORM (fixture ground
        # truth: tests/rtl/f1_nameform_q.sv). The delta-baseline class is kept
        # per-miss in the migration table for real-design comparability.
        _disp_name = name if _plain_lit_sel else ((get_node_name(node, use_orig=True) or name) if (name and '[' in name) else name)
        _cls = None
        if name:
            try:
                _old = _classify_miss_old(_disp_name)
                _cls = _classify_miss_new(name, global_signal_map)
                _diag_record_migration(_old, _cls)
                _diag_record_miss(_cls, _disp_name, _disp_name, global_signal_map)
            except Exception as _e:  # diagnostics must never kill the run
                fo4_state._DIAG_EMIT_ERRORS[0] += 1
                if not fo4_state._DIAG_EMIT_ERR_FIRST:
                    fo4_state._DIAG_EMIT_ERR_FIRST.append(
                        f"classify({_disp_name!r}): {_e!r}")

        safe_name = _disp_name if _disp_name else "[unnamed]"
        # W6a-C1 stop_class: STARTPOINT-classified misses are TOP INPUT reads
        # (setup-only, correct today); everything else is a TRUNCATION. The
        # refined ladder verdict rides along as ladder_cls for DIAG exposure
        # (a ladder_cls of QPIN here = the deferred :QPIN-ladder numeric item).
        _sc = "INPUT_PORT" if _cls == "STARTPOINT" else "TRUNCATION"
        # ITEM-2 (a)/(b): record what the walk DID, not what the ladder
        # guessed. TRUNCATION cuts the cone above this leaf, so the
        # endpoint's total is UNDER-reported -- that class gets a named
        # roster (full name / scope / endpoint) and a LOUD line.
        _diag_record_outcome(
            "input-port" if _sc == "INPUT_PORT" else "truncation",
            safe_name, _cls, global_signal_map, _foldst)
        result = (0.0, [_make_stage(0.0, "Startpoint", signal=safe_name,
                                    stop={"cls": _sc, "raw": safe_name,
                                          "ladder_cls": _cls})])
        if name: _memo_store_x(memo, name, result, current_path, _depth)
        return result

    if kind == "ConditionalExpression":
        def _self_q(_arm):
            return _is_self_q_expr(_arm, ctx.current_path)

        _sh = analyze_root_self_hold(node, _self_q)
        if _depth == 0 and _sh is not None and _sh["kind"] == "sync_clear_hold":
            _saved_icg = ctx.in_icg_en
            _saved_memo = ctx.memo
            _saved_wmemo = ctx.wmemo
            ctx.in_icg_en = True
            ctx.memo = {}
            ctx.wmemo = {}
            try:
                clr_d, clr_st = calculate_tree_delay(_sh["clear"], ctx, _depth + 1)
                en_d, en_st = calculate_tree_delay(_sh["enable"], ctx, _depth + 1)
            finally:
                ctx.in_icg_en = _saved_icg
                ctx.memo = _saved_memo
                ctx.wmemo = _saved_wmemo
            d_d, d_st = calculate_tree_delay(_sh["data"], ctx, _depth + 1)
            if _is_const_only(clr_st) and _is_const_only(en_st) and _is_const_only(d_st):
                return (0.0, [_make_stage(0.0, "Const/Param", signal="[const-?:]")])
            clr_d = max(0.0, clr_d)
            en_d = max(0.0, en_d)
            d_d = max(0.0, d_d)
            _en_inv = bool(_sh.get("enable_inverted", False))
            if _en_inv:
                en_d = en_d + 0.5
                en_st = list(en_st) + [_make_stage(0.5, "Unary LogNot", signal="!en")]
            fo4_state._ENPIN_EVENT[0] += 1
            if (clr_d > d_d
                    or (clr_d == d_d and _is_const_only(d_st) and not _is_const_only(clr_st))):
                data_base_d, data_base_st = clr_d, clr_st
            else:
                data_base_d, data_base_st = d_d, d_st
            data_total = data_base_d + fo4_state.MUX_DELAY
            data_out = list(data_base_st)
            data_out.append(_make_stage(fo4_state.MUX_DELAY, "Mux2:1 (sync-clr)",
                                        signal=LazySignal(_sig_ternary, node)))
            if (clr_d > en_d
                    or (clr_d == en_d and _is_const_only(en_st) and not _is_const_only(clr_st))):
                en_base_d, en_base_st = clr_d, clr_st
            else:
                en_base_d, en_base_st = en_d, en_st
            en_total = en_base_d + 1.0
            _clr_lbl = "clr" if _sh.get("clear_on_true", True) else "!clr"
            _en_lbl = "!en" if _en_inv else "en"
            en_out = list(en_base_st)
            en_out.append(_make_stage(1.0, "Or (icg-en)", signal=f"{_clr_lbl} || {_en_lbl}"))
            if data_total >= en_total:
                return (data_total, data_out)
            return (en_total, en_out)

        if _sh is None or (_sh["kind"] == "sync_clear_hold" and _depth > 0):
            _tchain = _flatten_priority_ternary(node, _self_q) if _sh is None else None
            if _tchain is not None:
                _sel_nodes, _data_nodes = _tchain
                _n_arms = len(_data_nodes)
                _c_ssa_m = ctx.signed_ssa_memo.setdefault(ctx.ssa_frame_ids[-1], {}) if ctx.ssa_frame_ids else None
                _c_sgn_lu = _make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo, ssa_memo=_c_ssa_m)
                _tchain_sgn = _eff_ctx_signed and all(
                    infer_signedness(_d, signed_lookup=_c_sgn_lu) is Signedness.SIGNED
                    for _d in _data_nodes
                )
                _sel_chains = [calculate_tree_delay(s, ctx, _depth + 1) for s in _sel_nodes]
                _data_chains = [calculate_tree_delay(d, ctx, _depth + 1, _ctx_signed=_tchain_sgn) for d in _data_nodes]
                if (all(_is_const_only(st) for _, st in _sel_chains)
                        and all(_is_const_only(st) for _, st in _data_chains)):
                    return (0.0, [_make_stage(0.0, "Const/Param", signal="[const-?:]")])

                _strict_width_fn = _make_strict_width_fn(global_signal_map, elaborator_inst_map)

                if (not any(_has_incomplete_stop(_st) for _, _st in _sel_chains + _data_chains)
                        and prove_mutually_exclusive_predicates(
                            _sel_nodes, _ast_equal,
                            const_map=_safe_param_map(),
                            width_fn=_strict_width_fn,
                            signed_fn=lambda _e, _lu=_c_sgn_lu: infer_signedness(_e, signed_lookup=_lu))):
                    _cands = [(max(0.0, d), 1, i, st) for i, (d, st) in enumerate(_data_chains)]
                    _cands.extend((max(0.0, d), 0, i, st) for i, (d, st) in enumerate(_sel_chains))
                    _wd, _is_d, _wi, _wst = max(
                        _cands,
                        key=lambda t: (t[0], 0 if _is_const_only(t[3]) else 1, t[1], -t[2]),
                    )
                    _md = max(1, _log2_ceil(_n_arms)) * fo4_state.MUX_DELAY
                    out = list(_wst)
                    out.append(_make_stage(_md, f"Mux {_n_arms}:1 (decoded)",
                                           signal=LazySignal(_sig_ternary, node)))
                    return (_wd + _md, out)

                _sel_ds = [max(0.0, d) for d, _ in _sel_chains]
                _data_ds = [max(0.0, d) for d, _ in _data_chains]
                _tot_d, _mode, _widx, _wis = priority_mux_envelope(
                    _sel_ds, _data_ds, mux_delay=fo4_state.MUX_DELAY, gate_delay=1.0
                )
                _bd, _bst = _sel_chains[_widx] if _wis else _data_chains[_widx]
                if _is_const_only(_bst):
                    _env_g_pen = 0.0
                    _env_d_pen = {}
                    if _mode == "priority-env":
                        _gl = max(1, (max(2, len(_sel_ds)) - 1).bit_length())
                        _ml = max(1, (_n_arms - 1).bit_length())
                        _env_g_pen = _gl * 1.0 + _ml * fo4_state.MUX_DELAY
                        _ord = sorted(((d, -k, k) for k, d in enumerate(_data_ds)), reverse=True)
                        for _rk, (_dv, _nk, _ok) in enumerate(_ord):
                            _env_d_pen[_ok] = min(_rk + 1, _n_arms - 1) * fo4_state.MUX_DELAY
                    _nc_cands = []
                    for _i, (_cd, _cst) in enumerate(_sel_chains):
                        if not _is_const_only(_cst):
                            _cd0 = max(0.0, _cd)
                            _pen = (
                                ((_i + 1) * fo4_state.MUX_DELAY)
                                if _mode == "priority"
                                else max(_env_g_pen, (_i + 1) * fo4_state.MUX_DELAY)
                            )
                            _hit = 1 if abs((_cd0 + _pen) - _tot_d) <= 1e-9 else 0
                            _nc_cands.append((_hit, 1, _cd0 + _pen, _cd0, -_i, _cst))
                    for _i, (_cd, _cst) in enumerate(_data_chains):
                        if not _is_const_only(_cst):
                            _cd0 = max(0.0, _cd)
                            _pen = (min(_i + 1, _n_arms - 1) * fo4_state.MUX_DELAY) if _mode == "priority" else _env_d_pen.get(_i, 0.0)
                            _hit = 1 if abs((_cd0 + _pen) - _tot_d) <= 1e-9 else 0
                            _nc_cands.append((_hit, 0, _cd0 + _pen, _cd0, -_i, _cst))
                    if _nc_cands:
                        _pick = max(_nc_cands)
                        _bd, _bst = _pick[3], _pick[5]
                _bd = max(0.0, _bd)
                _sd = round(max(0.0, _tot_d - _bd), 6)
                out = list(_bst)
                out.append(_make_stage(_sd, f"Mux {_n_arms}:1 ({_mode})",
                                       signal=LazySignal(_sig_ternary, node)))
                return (_bd + _sd, out)

        _t_ssa_m = ctx.signed_ssa_memo.setdefault(ctx.ssa_frame_ids[-1], {}) if ctx.ssa_frame_ids else None
        _t_sgn_lu = _make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo, ssa_memo=_t_ssa_m)
        _t_sgn = _eff_ctx_signed and (
            infer_signedness(node.get("left"), signed_lookup=_t_sgn_lu) is Signedness.SIGNED
            and infer_signedness(node.get("right"), signed_lookup=_t_sgn_lu) is Signedness.SIGNED
        )
        l_d, l_st = calculate_tree_delay(node.get("left"), ctx, _depth + 1, _ctx_signed=_t_sgn)
        _m3l = _m3_kid() if _M3_ON else None
        r_d, r_st = calculate_tree_delay(node.get("right"), ctx, _depth + 1, _ctx_signed=_t_sgn)
        _m3r = _m3_kid() if _M3_ON else None
        if _M3_ON: _m3w = None; _m3ix = [_m3l, _m3r]

        cond_d, cond_st = -1.0, []
        _direct_icg = (_sh is not None and _sh["kind"] == "direct")
        if _direct_icg:
            _saved_icg = ctx.in_icg_en
            _saved_memo = ctx.memo
            _saved_wmemo = ctx.wmemo
            ctx.in_icg_en = True
            ctx.memo = {}
            ctx.wmemo = {}
        try:
            for k, v in node.items():
                if k in ("left", "right", "kind", "operator", "operatorToken"): continue
                if isinstance(v, dict):
                    d, st = calculate_tree_delay(v, ctx, _depth + 1)
                    if _M3_ON: _m3ix.append(_m3_kid())
                    if d > cond_d:
                        cond_d, cond_st = d, st
                        if _M3_ON: _m3w = _m3_kid()
                elif isinstance(v, list):
                    for item in v:
                        if isinstance(item, dict):
                            d, st = calculate_tree_delay(item, ctx, _depth + 1)
                            if _M3_ON: _m3ix.append(_m3_kid())
                            if d > cond_d:
                                cond_d, cond_st = d, st
                                if _M3_ON: _m3w = _m3_kid()
        finally:
            if _direct_icg:
                ctx.in_icg_en = _saved_icg
                ctx.memo = _saved_memo
                ctx.wmemo = _saved_wmemo

        cond_d = max(0.0, cond_d)
        # All-const ternary -> compile-time constant.
        if _is_const_only(cond_st) and _is_const_only(l_st) and _is_const_only(r_st):
            return (0.0, [_make_stage(0.0, "Const/Param", signal="[const-?:]")])
        op_delay = fo4_state.MUX_DELAY
        _mux_label = "Mux2:1"
        # C1 (step-10): EN-pin canonical. A recirculating ENABLE mux
        # `en ? d : q` / `en ? q : d` whose non-selected arm is the register's
        # OWN Q is a flop enable (synth -> FF enable pin, 0 combinational mux
        # delay), NOT a data mux -- same as an `if(en) q<=d` skeleton. Detect:
        # an arm reads name X and X's `_dpin` is the endpoint being computed.
        # current_path is SEEDED with the root endpoint (cli sets it to
        # {signal_name}) and a Q read never descends into a `_dpin` (the FF
        # boundary stops at a Startpoint), so `X_dpin in current_path` holds
        # IFF X is THIS root's own register -> zero false-positive on genuine
        # data muxes (arm != self) and cross-flop muxes (a DIFFERENT flop's Q,
        # whose _dpin is not in current_path). Billing a genuine data mux 0
        # would UNDER-count (dangerous), so the gate is deliberately strict.
        # W24-B (ledger 46.1b): the `in ctx.current_path` test below is
        # itself one of the DFS-stack membership tests DepSet records into
        # TESTED, so it now doubles as the dependency memo's own M1 guard
        # (see the identifier branch's docstring) -- _ENPIN_EVENT is kept
        # as a diagnostic counter only (fo4_state._DIAG_M1_SKIP no longer
        # gates any memo write on it).
        for _arm in (node.get("left"), node.get("right")):
            _an = _arm
            for _ in range(6):
                if isinstance(_an, dict) and _an.get("kind") == "ParenthesizedExpression":
                    _an = _an.get("expression") or _an.get("expr") or {}
                else:
                    break
            if isinstance(_an, dict) and _an.get("kind") in (
                    "IdentifierName", "IdentifierSelectName",
                    "MemberAccessExpression", "ScopedName"):
                _xn = extract_single_name(_an)
                if _M2_ON and _xn:
                    _m2_site(14)
                if _xn and (_xn + "_dpin") in ctx.current_path:
                    op_delay = 0.0
                    _mux_label = "Mux2:1 (en-pin)"
                    fo4_state._ENPIN_EVENT[0] += 1   # M1: context-dependent billing fired
                    break
        candidates = [(cond_d, cond_st), (l_d, l_st), (r_d, r_st)]
        max_d, max_st = max(candidates, key=lambda x: x[0])
        _raw_t_d = max_d + op_delay
        if (_mux_label == "Mux2:1"
                and not _has_incomplete_stop(cond_st)
                and not _has_incomplete_stop(l_st)
                and not _has_incomplete_stop(r_st)):
            _t_sgn_fn = _make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo)
            _t_sw = _make_strict_width_fn(global_signal_map, elaborator_inst_map)
            _abs_pair = match_unsigned_abs_diff(
                node, _ast_equal,
                signed_fn=lambda _n: infer_signedness(_n, signed_lookup=_t_sgn_fn),
            )
            if _abs_pair is not None:
                _xa, _xb = _abs_pair
                _wa, _wb = _t_sw(_xa), _t_sw(_xb)
                if isinstance(_wa, int) and isinstance(_wb, int) and _wa > 0 and _wb > 0:
                    _aw = max(_wa, _wb)
                    _ad, _ast = calculate_tree_delay(_xa, ctx, _depth + 1)
                    _bd, _bst = calculate_tree_delay(_xb, ctx, _depth + 1)
                    _ad, _bd = max(0.0, _ad), max(0.0, _bd)
                    _base_d, _base_st = (_ad, _ast) if _ad >= _bd else (_bd, _bst)
                    _step_d = max(op_fo4("-", _aw), op_fo4("<", _aw)) + fo4_state.MUX_DELAY
                    if _base_d + _step_d < _raw_t_d:
                        _out = list(_base_st)
                        _out.append(_make_stage(_step_d, "AbsDiff (unsigned)", bit_width=_aw,
                                                signal=LazySignal(_sig_ternary, node)))
                        return (_base_d + _step_d, _out)
            _fac = match_factored_add_mux(node, _ast_equal)
            if _fac is not None:
                _fop, _fsel, _fbase, _fa, _fb = _fac
                _fw = _t_sw(node)
                if _fw is None:
                    _fws = [_t_sw(_x) for _x in (_fbase, _fa, _fb)]
                    _fws = [x for x in _fws if isinstance(x, int) and x > 0]
                    _fw = max(_fws) if _fws else None
                if isinstance(_fw, int) and _fw > 0:
                    _bsd, _bsst = calculate_tree_delay(_fbase, ctx, _depth + 1)
                    _sd, _sst = calculate_tree_delay(_fsel, ctx, _depth + 1)
                    _fad, _fast = calculate_tree_delay(_fa, ctx, _depth + 1)
                    _fbd, _fbst = calculate_tree_delay(_fb, ctx, _depth + 1)
                    _bsd, _sd = max(0.0, _bsd), max(0.0, _sd)
                    _fad, _fbd = max(0.0, _fad), max(0.0, _fbd)
                    _mc_d, _mc_st = max((_sd, _sst), (_fad, _fast), (_fbd, _fbst), key=lambda t: t[0])
                    _mux_tot_d = _mc_d + fo4_state.MUX_DELAY
                    _op_d = op_fo4(_fop, _fw)
                    _fac_tot = max(_bsd, _mux_tot_d) + _op_d
                    if _fac_tot < _raw_t_d:
                        if _bsd >= _mux_tot_d:
                            _out = list(_bsst)
                            _out.append(_make_stage(_op_d, f"AddMuxFactor ({_fop})", bit_width=_fw,
                                                    signal=LazySignal(_sig_ternary, node)))
                        else:
                            _out = list(_mc_st)
                            _out.append(_make_stage(fo4_state.MUX_DELAY, "Mux2:1 (factored)",
                                                    signal=LazySignal(_sig_ternary, node)))
                            _out.append(_make_stage(_op_d, f"AddMuxFactor ({_fop})", bit_width=_fw,
                                                    signal=LazySignal(_sig_ternary, node)))
                        return (_fac_tot, _out)
        if _M3_ON: _m3_mark_ternary(candidates, (_m3w, _m3l, _m3r), _m3ix)
        # Predicate/branch snippet, deferred (C1a): _sig_ternary locates the
        # predicate via the standard 'predicate' field and unwraps a
        # ConditionalPredicate to its first expr, exactly as this site used to.
        sig = LazySignal(_sig_ternary, node)
        out = list(max_st)
        out.append(_make_stage(op_delay, _mux_label, signal=sig))
        return (_raw_t_d, out)

    if kind == "ArtificialPopcount":
        # Synth from walker for accumulator-style for-loop popcount patterns.
        # Delay = Dadda 3:2 CSA + CPA (upper-bounded by layered log2(N)*add(W))
        # where W is the accumulator's bit-width (resolved via elaborator).
        # W23-LOOPFORM round-3: "module:var" site id if a capped popcount
        # unroll fed this node (ast_extract's popcount unroller stamps
        # `__capped` on this exact synthetic dict, same convention as
        # ArtificialMux's __capped, V2a) -- tagged onto the minted Popcount
        # Tree stage below so the printed row carries ` [UNROLL-CAP]` even
        # though there is no ArtificialMux container to stamp.
        _capped_site = node.get("__capped")
        ops = node.get("operands", []) or []
        n = len(ops)
        lhs_ref = node.get("lhs_ref", {})
        lhs_name = extract_single_name(lhs_ref) if isinstance(lhs_ref, dict) else ""
        width = get_bit_width_from_elaborator(elaborator_inst_map, lhs_name) if lhs_name else 1
        if width <= 1:
            # W-2 (ruled): the accumulator's DECLARED width via the R3
            # fallback (funnel site "acc") -- for(i) sum += x[i] performs
            # every add at sum's declared width. The count-capacity floor
            # is kept inside a max() so the wave stays UP-only even where
            # a declaration is NARROWER than the capacity bound.
            cap = max(1, _log2_ceil(n + 1) or 1)
            _fbw = None
            if lhs_name:
                _fbw, _fbk = _r3_width_fallback(lhs_name, "acc")
            if _fbw:
                width = max(_fbw, cap)
                _r3d = fo4_state._DIAG_R3
                _r3d["acc_fixed"] += 1
                if _fbk == "bare-unique":
                    _r3d["bare_fixed"] += 1
                elif _fbk == "member-unique":
                    _r3d["member_fixed"] += 1
                if len(_r3d["samples"]) < 8:
                    _r3d["samples"].append(("popcount-acc", lhs_name, width))
            else:
                # Fallback: at least enough bits to count up to N.
                width = cap
        worst_d, worst_st = -1.0, []
        pop_chains = []
        if _M3_ON: _m3w = None; _m3ix = []
        for op in ops:
            d, st = calculate_tree_delay(op, ctx, _depth + 1)
            pop_chains.append((d, st))
            if _M3_ON: _m3ix.append(_m3_kid())
            if (d > worst_d
                    or (d == worst_d and _is_const_only(worst_st) and not _is_const_only(st))):
                worst_d, worst_st = d, st
                if _M3_ON: _m3w = _m3_kid()
        for _gc in (node.get("guard_conds") or ()):
            if isinstance(_gc, dict):
                _gd, _gst = calculate_tree_delay(_gc, ctx, _depth + 1)
                if _M3_ON: _m3ix.append(_m3_kid())
                if (_gd > worst_d
                        or (_gd == worst_d and _is_const_only(worst_st) and not _is_const_only(_gst))):
                    worst_d, worst_st = _gd, _gst
                    if _M3_ON: _m3w = _m3_kid()
        worst_d = max(0.0, worst_d)
        if not worst_st:
            worst_st = [_make_stage(0.0, "Empty", signal="[empty popcount]")]
        acc_op = node.get("acc_op", "+")
        if acc_op == "+" and n >= 1:
            _pop_sgn = _make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo)
            _all_1b = True
            for _pop_op in ops:
                if infer_signedness(_pop_op, signed_lookup=_pop_sgn) is not Signedness.UNSIGNED:
                    _all_1b = False
                    break
                if _is_proven_1b(_pop_op, elaborator_inst_map):
                    continue
                _pw = _node_width(_pop_op, global_signal_map, elaborator_inst_map)
                if _pw != 1 or fo4_state._LAST_NODE_WIDTH_DEFAULTED[0]:
                    _all_1b = False
                    break
            if _all_1b:
                _cap_w = max(1, n.bit_length())
                if width > _cap_w:
                    width = _cap_w
        per_layer = op_fo4(acc_op, width)
        _used_csa = False
        _csa_lv = 0
        if acc_op in ("+", "-") and n >= 2 and not node.get("no_csa"):
            _arrs = [max(0.0, d) for d, _ in pop_chains]
            _csa_tot, _csa_lv, _used_csa = dadda_csa_cpa_delay(_arrs, width, op_fo4("+", width))
        if _used_csa:
            layer_delay = round(max(0.0, _csa_tot - worst_d), 6)
            if acc_op == "+":
                _pl = f"Popcount CSA({_csa_lv})+CPA {n}-op"
                _ps = f"popcount({lhs_name})"
            else:
                _pl = f"Accum CSA({_csa_lv})+CPA {n}-op (-)"
                _ps = f"accum({lhs_name})"
        else:
            if node.get("serial_acc") and n >= 2:
                layers = n - 1
            else:
                layers = max(1, _log2_ceil(n)) if n >= 2 else 1
            layer_delay = layers * per_layer
            if acc_op == "+":
                _pl = f"Popcount Tree {n}-op"
                _ps = f"popcount({lhs_name})"
            elif acc_op == "-":
                _pl = f"Accum Tree {n}-op (-)"
                _ps = f"accum({lhs_name})"
            else:
                _pl = f"Product Tree {n}-op"
                _ps = f"accum({lhs_name})"
        out = list(worst_st)
        out.append(_make_stage(layer_delay, _pl,
                               bit_width=width, signal=_ps, capped=_capped_site))
        if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
        return (worst_d + layer_delay, out)

    if kind == "ArtificialMux":
        branches = node.get("branches")
        selects = node.get("selects", [])
        if branches is None:
            branches = node.get("operands", [])
            selects = []
        # W23-LOOPFORM: "module:var" site id if a capped unroll loop fed this
        # container's branches (ast_extract.register_assignment stamps
        # `__capped` on the ArtificialMux at the cap-hit site); None
        # otherwise. Consumed at the priority/decoded/case label sites below
        # (stamped onto the STAGE as an underscore key, never into the
        # `operator` label string itself).
        _capped_site = node.get("__capped")

        # W8 LDE_MUX_TRACE (opt-in, env-gated; zero effect when unset):
        # complete per-emission record, uncapped, undeduped. Matches on the
        # registration-stamped key/module or on ANY branch identifier; every
        # exit of this dispatcher reports its verdict through _mt().
        _mt = None
        if fo4_state._MUX_TRACE:
            _pat = fo4_state._MUX_TRACE
            _tkey = node.get("__trace_key") or ""
            _tmod = node.get("__trace_mod") or ""
            _bidents = [mux_trace_idents(_b) for _b in branches]
            if (_pat in _tkey or _pat in _tmod
                    or any(_pat in _i for _bi in _bidents for _i in _bi)):
                import sys as _ts
                _torig = node.get("branch_origins") or []

                def _mt(verdict, levels=None, layer_delay=None):
                    print("[MUX-TRACE][EMIT] module=%r key=%r psig=%s "
                          "branches=%d selects=%d select_kinds=%r "
                          "compound_op=%r is_case=%s case_q=%r verdict=%s "
                          "levels=%s layer_delay=%s"
                          % (_tmod, _tkey, node.get("__trace_psig"),
                             len(branches), len(selects),
                             [(_sl.get("kind") if isinstance(_sl, dict)
                               else "?") for _sl in selects],
                             node.get("compound_op"),
                             bool(node.get("is_case")),
                             node.get("case_qualifier"), verdict,
                             levels, layer_delay), file=_ts.stderr)
                    for _bi2, _b2 in enumerate(branches):
                        print("[MUX-TRACE][EMIT]   br[%d] origin=%s kind=%s "
                              "idents=%s"
                              % (_bi2,
                                 (_torig[_bi2] if _bi2 < len(_torig)
                                  else "?"),
                                 (_b2.get("kind") if isinstance(_b2, dict)
                                  else "?"),
                                 _bidents[_bi2]), file=_ts.stderr)

        # Fix B: identical-branch collapse. If every branch resolves to the
        # same driver, there is no real multiplexing -- it is one source
        # showing up N times due to generate-for unrolling. Return the single
        # branch's delay with no mux overhead.
        # Uniqueness key: (kind, name | const_value | snippet) -- pure name
        # alone is too coarse for literal branches, where every literal has
        # empty name. We add the const value (or operand snippet) so '1'b0
        # and '1'b1 don't collapse together.
        def _branch_key(b):
            if not isinstance(b, dict): return ("", str(b))
            k = b.get("kind", "")
            nm = extract_single_name(b)
            # Structural key (was the first-leaf `nm`): N accumulator branches
            # `prev | (mask & data[i])` all share first leaf `prev` and were
            # wrongly collapsed; their _canonical_ast differs in `data[i]` so
            # they no longer collapse, while genuinely identical generate-unroll
            # branches still serialize identically and still collapse. Literal
            # branches (nm == "") keep their existing const / _keying paths
            # untouched.
            if nm: return (k, _canonical_ast(b, _memo=fo4_state._NODE_CANON_CACHE))
            cv = _eval_const_int(b)
            if cv is not None: return (k, f"#{cv}")
            # _keying=True: skip compound rendering so this uniqueness key (which
            # drives the identical-branch mux collapse) is provably unaffected by
            # the display-only compound-snippet change.
            return (k, _operand_snippet(b, _keying=True))
        _opt_hold_on = bool(node.get("__opt_implicit_hold"))
        if _opt_hold_on:
            _hold_par = node.get("__opt_hold_parent")
            if _hold_par and (_HOLD_PAR_ACTIVE + _hold_par) in current_path:
                _opt_hold_on = False
        _hp_tok = None
        _is_hp = node.get("__opt_is_hold_parent")
        if isinstance(_is_hp, str) and _is_hp:
            _cand_hp = _HOLD_PAR_ACTIVE + _is_hp
            if not set.__contains__(current_path, _cand_hp):
                _hp_tok = _cand_hp

        def _calc_hp(_expr, _d_next, _cs=None):
            if _hp_tok is not None:
                current_path.add(_hp_tok)
                try:
                    return (calculate_tree_delay(_expr, ctx, _d_next) if _cs is None
                            else calculate_tree_delay(_expr, ctx, _d_next, _ctx_signed=_cs))
                finally:
                    current_path.discard(_hp_tok)
            return (calculate_tree_delay(_expr, ctx, _d_next) if _cs is None
                    else calculate_tree_delay(_expr, ctx, _d_next, _ctx_signed=_cs))

        if len(branches) > 1 and not _opt_hold_on:
            _bk0 = _branch_key(branches[0])
            if all(_branch_key(b) == _bk0 for b in branches[1:]):
                if _mt: _mt("identical-branch-collapse")
                _cd, _cst = _calc_hp(branches[0], _depth + 1, _eff_ctx_signed)
                # W23-LOOPFORM verifier fix V2a: a capped loop whose minted
                # arms are STRUCTURALLY identical (e.g. `x = c ? a : x` with
                # no lane index inside the ternary) collapses here with NO
                # mux stage at all -- the `_capped` tag normally carried by
                # the priority/decoded stage (below) never gets a chance to
                # fire, so the in-report scan (cli.py) would silently miss
                # it. Stamp the FIRST stage of the collapsed chain instead;
                # an empty chain (nothing to tag) is fine -- V2b's name-
                # based fallback in cli.py still reaches the site.
                if _capped_site and _cst:
                    _cst = [dict(_cst[0], _capped=_capped_site)] + list(_cst[1:])
                return (_cd, _cst)

        all_chains = []  # [(d, st), ...] across branches+selects
        worst_d, worst_st = -1.0, []
        if _M3_ON: _m3w = None; _m3ix = []
        _tstack_top = fo4_state._TAINT_STACK[-1] if fo4_state._TAINT_STACK else None
        _seq_ne = node.get("__seq_non_else")
        _seq_lhs = fo4_state._W4_LHS[0]
        _do_seq_chain = (
            bool(_seq_ne)
            and ctx.scc_step is None
            and len(branches) <= 16
            and not node.get("is_case")
            and not node.get("compound_op")
            and bool(_seq_lhs)
            and ('[' in _seq_lhs or '.' in _seq_lhs)
            and node is fo4_state._W4_RHS_ROOT[0]
            and _seq_lhs in current_path
        )
        _pre_br_tested = set(_tstack_top[1]) if _tstack_top is not None else None
        _seq_ne_set = set(_seq_ne) if _do_seq_chain else ()
        _seq_lhs_norm = (
            _normalize_brackets(_seq_lhs) if (_do_seq_chain and '[' in _seq_lhs) else _seq_lhs
        )
        _run_sv = None
        for _bi, op in enumerate(list(branches)):
            _seq_prev = None
            _seq_tok = None
            if (_do_seq_chain and _run_sv is not None and _bi in _seq_ne_set
                    and _ast_mentions_signal(op, _seq_lhs, _seq_lhs_norm, ctx.seq_self_ref_memo)):
                ctx.agg_self_seq += 1
                _seq_tok = ("<seq-self-v>", _seq_lhs, ctx.agg_self_seq)
                _seq_prev = ctx.seq_self_active
                if _seq_prev is not None:
                    current_path.discard(_seq_prev[1])
                ctx.seq_self_active = (_seq_lhs_norm, _seq_tok, _run_sv)
                current_path.add(_seq_tok)
            try:
                d, st = _calc_hp(op, _depth + 1, _eff_ctx_signed)
            finally:
                if _seq_tok is not None:
                    current_path.discard(_seq_tok)
                    ctx.seq_self_active = _seq_prev
                    if _seq_prev is not None:
                        current_path.add(_seq_prev[1])
            all_chains.append((d, st))
            if _M3_ON: _m3ix.append(_m3_kid())
            if d > worst_d:
                worst_d, worst_st = d, st
                if _M3_ON: _m3w = _m3_kid()
            if (_do_seq_chain and _tstack_top is not None and not _tstack_top[2]
                    and (_run_sv is None or d > _run_sv[0])):
                if _M3_ON and _M3_STACK:
                    _fr_m3 = _M3_STACK[-1]
                    _k_m3 = _fr_m3[1][_m3ix[-1]] if _m3ix else None
                    _r_m3 = (
                        frozenset(_fr_m3[0] | (_k_m3[0] if _k_m3 is not None else ())),
                        frozenset(_fr_m3[5] | (_k_m3[1] if _k_m3 is not None else ())),
                    )
                else:
                    _r_m3 = None
                _run_sv = (
                    d, st, frozenset(_tstack_top[0]), frozenset(_tstack_top[1]),
                    _r_m3, max(0, _tstack_top[3] - _depth),
                    _extract_stage_sigs(st, skip_cp=current_path),
                )
        _branch_hit_cp = False
        if _pre_br_tested is not None:
            _br_new = _tstack_top[1] - _pre_br_tested
            if _br_new:
                _branch_hit_cp = any(set.__contains__(current_path, _t) for _t in _br_new)
        for op in list(selects):
            d, st = _calc_hp(op, _depth + 1, False)
            all_chains.append((d, st))
            if _M3_ON: _m3ix.append(_m3_kid())
            if d > worst_d:
                worst_d, worst_st = d, st
                if _M3_ON: _m3w = _m3_kid()
        _seen_sel_ids = {id(op) for op in selects}
        for op in (node.get("__loop_jump_conds") or ()):
            if not isinstance(op, dict) or id(op) in _seen_sel_ids:
                continue
            _seen_sel_ids.add(id(op))
            d, st = _calc_hp(op, _depth + 1, False)
            all_chains.append((d, st))
            if _M3_ON: _m3ix.append(_m3_kid())
            if (d > worst_d
                    or (d == worst_d and _is_const_only(worst_st) and not _is_const_only(st))):
                worst_d, worst_st = d, st
                if _M3_ON: _m3w = _m3_kid()
        worst_d = max(0.0, worst_d)
        if not worst_st:
            worst_st = [_make_stage(0.0, "Empty", signal="[empty mux]")]

        # All-constant mux folds to a constant (no mux logic at runtime).
        if all_chains and all(_is_const_only(st) for _, st in all_chains):
            if _mt: _mt("all-const-fold")
            return (0.0, [_make_stage(0.0, "Const/Param", signal="[const-mux]")])

        # P0.2: a 1-branch (or 0-branch) ArtificialMux has no actual mux structure,
        # except when it represents a conditional range-slice write over an existing parent value.
        if len(branches) <= 1:
            if (len(branches) == 1 and selects
                    and _opt_hold_on
                    and not node.get("compound_op")
                    and not node.get("is_case")):
                layer_delay = fo4_state.MUX_DELAY
                label = "Mux 2:1 (priority)"
                out = list(worst_st)
                _sig = LazySignal(_mux_signal, selects, branches, label)
                out.append(_make_stage(layer_delay, label, signal=_sig, capped=_capped_site))
                if _mt: _mt("priority:" + label, 1, layer_delay)
                if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
                return (worst_d + layer_delay, out)
            if _mt: _mt("single-branch")
            if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
            return (worst_d, list(worst_st))

        # OR-reduction: all branches are constants of two values, minority count == 1.
        if len(branches) >= 3:
            consts = [_eval_const_int(b) for b in branches]
            if all(c is not None for c in consts):
                counts = {}
                for c in consts: counts[c] = counts.get(c, 0) + 1
                if len(counts) == 2:
                    ordered = sorted(counts.items(), key=lambda x: x[1])
                    if ordered[0][1] == 1 and ordered[1][1] >= 2 and len(selects) >= 2:
                        n_inputs = len(selects)
                        layers = max(1, _log2_ceil(n_inputs))
                        layer_delay = layers * 1.5
                        out = list(worst_st)
                        out.append(_make_stage(layer_delay, f"OR-reduce {n_inputs}in"))
                        if _mt: _mt("or-reduce", layers, layer_delay)
                        if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
                        return (worst_d + layer_delay, out)

        # The snippet describing what the mux selects on (so the report's
        # signal column isn't blank for intermediate Mux stages) is rendered
        # by the module-level `_mux_signal`; stage sites park it in a
        # LazySignal, the samplers and the census call it directly.

        # Mux structure dispatch:
        #   * `priority case` keyword       -> N-level priority chain.
        #   * `unique` / `unique0` case     -> decoded log2(N) parallel mux.
        #   * plain `case`                  -> decoded (one-hot-encoded by synth).
        #   * for-loop one-hot pattern      -> decoded (selects are sel[0..N-1]
        #                                      AND every non-init branch was
        #                                      registered from inside a for-loop
        #                                      body -- distinguishes synth'd
        #                                      one-hot from a hand-written
        #                                      if/else-if chain whose conditions
        #                                      happen to share the same shape).
        #   * generate-for fanout decoded chain (sels = base[k] literal,
        #                                       all branches loop-origin) -> decoded.
        # Anything else (plain if/else-if chain) stays priority.
        case_q = node.get("case_qualifier")  # 'unique' | 'priority' | None
        origins = node.get("branch_origins", []) or []
        loop_branches = (
            len(branches) >= 2
            and len(origins) == len(branches)
            # Skip the init branch (origin == "stmt"); every remaining
            # branch must come from a loop iteration. A single "stmt"
            # branch past the init (= a hand-written if-else step) flips
            # the whole structure to priority.
            and all(o == "loop" for o in origins[1:])
        )

        # AOI / parallel OR-tree: `for (i) lhs |= mask_i & data_i` (or
        # the AND-tree dual via `&=`). Synth implements as N parallel
        # AND gates feeding a balanced log2(N) OR/AND tree, NOT a
        # priority chain. The compound-assign rewrite tags each branch's
        # synthetic RHS with __compound_op which register_assignment
        # promotes to ArtificialMux.compound_op. Route here BEFORE the
        # decoded/priority dispatch since the AOI structure dominates.
        compound_op = node.get("compound_op")  # '|' / '&' / '^' (or None)
        # Explicit self-ref accumulate `lhs = lhs OP term` (slang doesn't tag it
        # like `|=`/`&=`) -> infer the OP so it takes the SAME AOI path. Gated on
        # loop_branches (>=2 loop-origin); the `|=` path already has compound_op
        # set, so `is None` keeps that path byte-identical.
        if compound_op is None and loop_branches:
            compound_op = _selfref_accumulate_op(branches, own_key=node.get("__key") or "")
        if compound_op in ("|", "&", "^") and len(branches) >= 2:
            # W5-C2 (ruled, sec 7.4): '^' joins the whitelist -- a parity fold
            # (`out ^= in[i]` / `out = out ^ in[i]`) is a balanced XOR tree,
            # ceil(log2 N) levels x 1.6 (the op_fo4 XOR2 per-level cost;
            # NumIn=6: 3 x 1.6 = 4.8 -- was Xor 1.6 + priority 8.5 = 11.8).
            # '^' has no AOI/opposite-polarity analog: terms are walked as
            # leaves and the AOI fallback below stays |/&-only.
            # Each non-init branch is the synthetic `lhs OP term_i` from
            # the compound-assign rewrite (kind=BinaryExpression with
            # operatorToken.text == compound_op). Pyslang real-RTL `&`
            # appears as BinaryAndExpression / BinaryOrExpression, so
            # we normalise via operator text rather than node kind.
            #   * every term contains no opposite-polarity binop
            #     -> pure REDUCTION: N+1-input balanced tree.
            #     delay = ceil(log2(N_terms)) * 1.0 FO4
            #     (constant-identity init is excluded from the count).
            #   * some term contains an opposite-polarity binop
            #     (e.g. `sel & data` inside an `|=` chain)
            #     -> AOI parallel: per-input gate + log2(N) tree.
            def _binop_op_text(n):
                if not isinstance(n, dict): return ""
                k = n.get("kind", "")
                if k == "BinaryAndExpression": return "&"
                if k == "BinaryOrExpression":  return "|"
                if k == "BinaryXorExpression": return "^"
                if k == "BinaryExpression":
                    tok = n.get("operatorToken", {})
                    return tok.get("text", "") if isinstance(tok, dict) else ""
                return ""

            opp_text = ("" if compound_op == "^"
                        else ("|" if compound_op == "&" else "&"))

            def _has_opposite_binop(n):
                if not opp_text: return False   # '^': no opposite polarity
                if not isinstance(n, dict): return False
                if _binop_op_text(n) == opp_text: return True
                for v in n.values():
                    if isinstance(v, dict) and _has_opposite_binop(v): return True
                    if isinstance(v, list):
                        for it in v:
                            if isinstance(it, dict) and _has_opposite_binop(it): return True
                return False

            _own_raw = node.get("__key") or ""
            _own_has_brk = "[" in _own_raw
            _own_red = _own_raw
            while "[" in _own_red:
                _lb = _own_red.find("[")
                _rb = _own_red.find("]", _lb)
                if _rb < 0:
                    break
                _own_red = _own_red[:_lb] + _own_red[_rb + 1:]

            def _is_bare_self_red(n_):
                u_ = _unwrap_parens_shallow(n_)
                if not isinstance(u_, dict) or not _own_red:
                    return False
                uk_ = u_.get("kind")
                if _own_has_brk:
                    if uk_ not in ("IdentifierSelectName", "IdentifierName", "MemberAccessExpression", "ScopedName"):
                        return False
                    nm_ = get_node_name(u_)
                    return bool(nm_ and (nm_ == _own_raw or nm_.endswith("." + _own_raw) or _own_raw.endswith("." + nm_)))
                if uk_ not in ("IdentifierName", "MemberAccessExpression", "ScopedName"):
                    return False
                nm_ = get_node_name(u_)
                return bool(nm_ and (nm_ == _own_red or nm_.endswith("." + _own_red) or _own_red.endswith("." + nm_)))

            def _mentions_own_red(n_):
                if not _own_red or not isinstance(n_, dict):
                    return False
                for _idt in mux_trace_idents(n_):
                    if _idt == "<ident-walk-cap>":
                        return True
                    _ib = _idt
                    while "[" in _ib:
                        _lb = _ib.find("[")
                        _rb = _ib.find("]", _lb)
                        if _rb < 0:
                            break
                        _ib = _ib[:_lb] + _ib[_rb + 1:]
                    if _ib == _own_red or _ib.endswith("." + _own_red) or _own_red.endswith("." + _ib):
                        return True
                return False

            terms = []
            reduction_ok = True
            for b in branches[1:]:
                if not isinstance(b, dict):
                    reduction_ok = False; break
                if _binop_op_text(b) != compound_op:
                    reduction_ok = False; break
                b_terms = []
                cur_b = b
                while isinstance(cur_b, dict) and _binop_op_text(cur_b) == compound_op:
                    b_terms.append(cur_b.get("right", {}))
                    cur_b = _unwrap_parens_shallow(cur_b.get("left"))
                b_terms.reverse()
                _found_self = _is_bare_self_red(cur_b)
                if not _found_self:
                    _self_hits = [
                        _ti for _ti, _tv in enumerate(b_terms)
                        if _is_bare_self_red(_tv)
                    ]
                    if len(_self_hits) == 1:
                        b_terms[_self_hits[0]] = cur_b
                        _found_self = True
                if not _found_self:
                    reduction_ok = False; break
                for term in b_terms:
                    if _has_opposite_binop(term):
                        reduction_ok = False; break
                    if compound_op == "^" and _mentions_own_red(term):
                        reduction_ok = False; break
                if not reduction_ok:
                    break
                terms.extend(b_terms)

            if reduction_ok and terms:
                # Identity-element init (1'b1 for AND, 1'b0 for OR) is the
                # OP identity -- synth drops it from the input count.
                identity = 1 if compound_op == "&" else 0
                init_const = _eval_const_int(branches[0]) if branches else None
                if init_const is None or init_const != identity:
                    _unwrap_init = False
                    _b0 = branches[0]
                    _mux_key = node.get("__key") or ""
                    _b0_left = extract_single_name(_b0.get("left")) if isinstance(_b0, dict) else ""
                    if (isinstance(_b0, dict)
                            and _binop_op_text(_b0) == compound_op
                            and not _has_opposite_binop(_b0.get("right"))
                            and _mux_key
                            and _b0_left
                            and '[' in _b0_left
                            and "[?]" not in _b0_left
                            and (_b0_left == _mux_key or _b0_left.endswith("." + _mux_key))
                            and global_signal_map.get(_b0_left) is node):
                        _mux_base = _b0_left.split('[', 1)[0]
                        _base_drv = global_signal_map.get(_mux_base)
                        if isinstance(_base_drv, dict):
                            _base_val = _eval_const_int(_base_drv)
                            _is_lit_zero = (
                                _base_drv.get("kind") == "UnbasedUnsizedLiteralExpression"
                                and isinstance(_base_drv.get("literal"), dict)
                                and _base_drv["literal"].get("text", "").strip() == "'0"
                            )
                            if _base_val == identity or (identity == 0 and _is_lit_zero):
                                _unwrap_init = True
                    if _unwrap_init:
                        terms = [_b0.get("right")] + terms
                    else:
                        terms = [_b0] + terms

                n_inputs = len(terms)
                if n_inputs <= 1:
                    # Single real term -- no tree, no per-input gate.
                    # The term's own chain stands in.
                    d, st = _calc_hp(terms[0], _depth + 1)
                    if _M3_ON: _m3_keep(_m3_kid()); _m3_keepB_from(_m3ix + [_m3_kid()], _m3_kid())
                    return (max(0.0, d), st or list(worst_st))

                # Recompute worst chain over the LEAVES only -- worst_d
                # above includes the per-branch `lhs OP term` walk which
                # double-counts the tree's own AND/OR layer.
                red_worst_d, red_worst_st = -1.0, []
                _live_terms = []
                _live_exprs = []
                if _M3_ON: _m3w = None
                for t in terms:
                    d, st = _calc_hp(t, _depth + 1)
                    if _M3_ON: _m3ix.append(_m3_kid())
                    if compound_op in ("^", "|") and _is_proven_const_zero(t, st, global_signal_map):
                        continue
                    _live_terms.append((d, st))
                    _live_exprs.append(t)
                    if (d > red_worst_d
                            or (d == red_worst_d and _is_const_only(red_worst_st) and not _is_const_only(st))):
                        red_worst_d, red_worst_st = d, st
                        if _M3_ON: _m3w = _m3_kid()
                _red_guards = node.get("__loop_jump_conds") or ()
                for _gc in _red_guards:
                    if isinstance(_gc, dict):
                        _gd, _gst = _calc_hp(_gc, _depth + 1)
                        if _M3_ON: _m3ix.append(_m3_kid())
                        if (_gd > red_worst_d
                                or (_gd == red_worst_d and _is_const_only(red_worst_st) and not _is_const_only(_gst))):
                            red_worst_d, red_worst_st = _gd, _gst
                            if _M3_ON: _m3w = _m3_kid()
                if compound_op in ("^", "|"):
                    if not _live_terms and not _red_guards:
                        return (0.0, [_make_stage(0.0, "Const/Param", signal=f"[const-{compound_op}-0]")])
                    if len(_live_terms) == 1 and not _red_guards:
                        _ld, _lst = _live_terms[0]
                        return (max(0.0, _ld), list(_lst))
                    if _live_exprs:
                        terms = _live_exprs
                        n_inputs = len(_live_terms)
                red_worst_d = max(0.0, red_worst_d)
                if not red_worst_st:
                    red_worst_st = [_make_stage(0.0, "Empty", signal="[empty reduction]")]

                layers = _log2_ceil(n_inputs)
                layer_delay = layers * (1.6 if compound_op == "^" else 1.0)
                label_op = {"&": "And", "|": "Or", "^": "Xor"}[compound_op]
                label = f"Tree {label_op} {n_inputs}-op"
                _raw_red_d = red_worst_d + layer_delay
                if compound_op == "^" and not _red_guards:
                    _gf2_res = flatten_gf2_xor_terms(
                        terms, const_map=_safe_param_map(), max_nodes=256,
                        _canon_memo=fo4_state._NODE_CANON_CACHE,
                        nocancel_pred=lambda _lf: _leaf_mentions_multi_write(_lf, global_signal_map),
                    )
                    _gf2_hit = _try_gf2_xor(
                        _gf2_res, _raw_red_d, ctx, _depth,
                        LazySignal(_mux_signal, [], terms, label), 1,
                    )
                    if _gf2_hit is not None:
                        return _gf2_hit
                elif compound_op == "|":
                    _oh_hit = _try_onehot_decode_or(
                        terms, _raw_red_d, ctx, _depth,
                        LazySignal(_mux_signal, [], terms, label),
                    )
                    if _oh_hit is not None:
                        return _oh_hit
                if compound_op == "^":
                    # W5-C2 DIAG [XORTREE]: every reclassified parity fold.
                    fo4_state._DIAG_XORTREE["count"] += 1
                    if len(fo4_state._DIAG_XORTREE["samples"]) < 8:
                        fo4_state._DIAG_XORTREE["samples"].append(
                            (_snippet_cap(_mux_signal([], terms, label)),
                             n_inputs, round(layer_delay, 2)))
                out = list(red_worst_st)
                out.append(_make_stage(layer_delay, label, bit_width=1,
                                       signal=LazySignal(_mux_signal, [], terms, label)))
                if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
                return (_raw_red_d, out)

            # AOI parallel: at least one term carries an opposite-polarity
            # inner binop, so each iteration contributes a per-input gate
            # on top of the OR/AND tree. Requires loop-origin branches
            # (a hand-written `if/else-if` chain with the same shape
            # would not synthesise as parallel structure).
            if loop_branches and compound_op in ("|", "&"):
                # `init OP rhs_1 OP rhs_2 OP ... OP rhs_N`. Per-input gate:
                # 1.0 FO4 (AND/OR). Tree depth on N inputs: log2(N) * 1.0.
                n_inputs = len(branches) - 1   # exclude init
                if n_inputs <= 1:
                    # Degenerate: single AND/OR-ed term -- worst chain
                    # already covers it. Emitting a 1:1 stage would
                    # double-count.
                    if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
                    return (worst_d, list(worst_st))
                gate_delay  = 1.0
                tree_layers = _log2_ceil(n_inputs)
                tree_delay  = tree_layers * 1.0
                layer_delay = gate_delay + tree_delay
                out = list(worst_st)
                label_op = "OR" if compound_op == "|" else "AND"
                label = f"AOI Mux {n_inputs}:1 ({label_op}-tree)"
                out.append(_make_stage(layer_delay, label, bit_width=1,
                                       signal=LazySignal(_mux_signal, selects, branches, label)))
                if _mt: _mt("aoi-tree:" + label, None, layer_delay)
                if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
                return (worst_d + layer_delay, out)

        # W8-(f) SYSTEMIC INVARIANT (ruled): an ArtificialMux with NO
        # selectors is not a mux at all -- nothing selects between the
        # branches. Emitting `Mux N:1 (priority)` for one is how the
        # popcount accumulator came to cost 61.20 (docs/WIDTH_PROVENANCE_
        # DIAG.md sec 13). The invariant is enforced as LOUD accounting
        # first: hard-failing today would reject legitimate corpus RTL,
        # because the census shows the selector-free shape covers THREE
        # distinct defects (accumulate / last-write-wins / multi-driver)
        # and only the first has an agreed model. Promotion to a hard
        # failure happens when those land -- same staging the W-1
        # exit-status decision used.
        if not selects and len(branches) >= 2:
            _ns = fo4_state._DIAG_NOSEL_MUX
            if compound_op:
                _nscls = "accumulate"
            elif origins and all(o == "stmt" for o in origins):
                _nscls = "last_write"
            else:
                _nscls = "multi_driver"
            _ns[{"accumulate": "accumulate", "last_write": "last_write",
                 "multi_driver": "multi_driver"}[_nscls]] += 1
            if len(_ns["samples"]) < 5:
                _ns["samples"].append(
                    (_nscls, len(branches), compound_op,
                     _mux_signal(selects, branches, "nosel")[:60]))
            # W8-M(a1): per-class site naming. Deliberately a LOCAL walk --
            # _mux_signal/_operand_snippet sit under the hotspot six-label
            # pin and extra calls would move the pinned counts.
            _ck = _ns["class_keys"][_nscls]
            if len(_ck) < 8:
                _idents, _stk3 = [], [branches[0]]
                while _stk3 and len(_idents) < 2:
                    _n3 = _stk3.pop()
                    if isinstance(_n3, dict):
                        _id3 = _n3.get("identifier")
                        if isinstance(_id3, dict) and _id3.get("text"):
                            _idents.append(_id3["text"][:40])
                        for _v3 in _n3.values():
                            if isinstance(_v3, (dict, list)):
                                _stk3.append(_v3)
                    elif isinstance(_n3, list):
                        _stk3.extend(_x for _x in _n3
                                     if isinstance(_x, (dict, list)))
                _row = (len(branches),
                        tuple((origins or [])[:3]), tuple(_idents))
                # dedup: without this, one revisited site's emissions fill
                # the cap and the OTHER sites stay invisible -- the same
                # crowding defect the per-class split exists to fix.
                if _row not in _ck:
                    _ck.append(_row)
            else:
                _row = None

            # W8-M MERGE RULE (ruled 2026-07-30, trace-settled): a
            # selector-free, non-accumulate, non-self-referential mux is a
            # PER-BIT MERGE, not a mux -- priority among unconditional
            # writes is resolved at COMPILE TIME (statement order /
            # disjoint slots), so the site costs max-of-branches with ZERO
            # mux levels. Keyed on the EMISSION record only (branches /
            # select_kinds / self-reference), never on registration module.
            # Exclusions (stay at the current conservative OVER cost):
            #   compound tag  -- any non-whitelist compound accumulate
            #                    ('+','-','*','<<',... ; the |&^ whitelist
            #                    already returned via the AOI tree above);
            #   LoopBreak     -- a branch chain containing a LoopBreak cut
            #                    means the RHS references its own LHS (the
            #                    explicit `x = x + t` accumulate the
            #                    compound tag misses -- dec's 37-branch
            #                    popcount); ruling B on its model is HELD;
            #   is_case       -- defensive: a case construct with an empty
            #                    select list is not a verified member of
            #                    the merge population.
            # Direction safety: for every verified member class the true
            # cost is one branch's cone (multi-driver: its slot's driver;
            # last-write: the LAST branch; dead arm: the SELECTED arm), and
            # max-of-branches >= each of those -- OVER-safe everywhere.
            _mg = fo4_state._DIAG_MERGE
            _own = node.get("__key") or ""
            while "[" in _own:
                _lb = _own.find("["); _rb = _own.find("]", _lb)
                if _rb < 0: break
                _own = _own[:_lb] + _own[_rb + 1:]
            _excl = None                    # which exclusion fired (if any)
            if _nscls == "accumulate":
                _mg["excluded_compound"] += 1
                _excl = "compound"
            elif node.get("is_case"):
                _mg["excluded_case"] += 1
            else:
                # STRUCTURAL self-reference: any branch identifier whose
                # bracket-stripped base equals the site's own key base.
                # Catches the stmt-origin `x = x | t1; x = x | t2` form
                # that produces NO LoopBreak (the selfref_notloop gate);
                # conservative on same-vector sibling reads (stays OVER).
                _sr_k = (0, id(node), _own)
                _sr_ent = ctx.mux_nosel_memo.get(_sr_k)
                if _sr_ent is not None and _sr_ent[0] is node:
                    _is_selfref = _sr_ent[1]
                else:
                    _is_selfref = False
                    if _own:
                        for _b3 in branches:
                            for _idt in mux_trace_idents(_b3):
                                _ib = _idt
                                while "[" in _ib:
                                    _lb = _ib.find("["); _rb = _ib.find("]", _lb)
                                    if _rb < 0: break
                                    _ib = _ib[:_lb] + _ib[_rb + 1:]
                                # Namespace-tolerant match: the stamp is the
                                # REGISTRATION-time name (often unprefixed)
                                # while walked identifiers are composed/
                                # prefixed. Dot-boundary suffix match, both
                                # directions; a false positive only widens the
                                # exclusion (stays OVER -- safe direction).
                                if (_ib == _own
                                        or _ib.endswith("." + _own)
                                        or _own.endswith("." + _ib)):
                                    _is_selfref = True
                                    break
                            if _is_selfref: break
                    ctx.mux_nosel_memo[_sr_k] = (node, _is_selfref)
                _has_lb = _branch_hit_cp or any(
                    isinstance(_s0, dict) and _s0.get("operator") == "LoopBreak"
                    for _d0, _st0 in all_chains for _s0 in _st0)
                if _is_selfref:
                    _mg["excluded_selfref"] += 1
                    _excl = "selfref"
                    if _row is not None and _row not in _mg["excluded_sites"]                             and len(_mg["excluded_sites"]) < 10:
                        _mg["excluded_sites"].append(_row)
                elif _has_lb:
                    _mg["excluded_loopbrk"] += 1
                    _excl = "loopbrk"
                    if _row is not None and _row not in _mg["excluded_sites"]                             and len(_mg["excluded_sites"]) < 10:
                        _mg["excluded_sites"].append(_row)
                elif not node.get("__loop_jump_conds"):
                    _mg["fired"] += 1
                    if _row is not None and _row not in _mg["fired_sites"]                             and len(_mg["fired_sites"]) < 10:
                        _mg["fired_sites"].append(_row)
                    label = f"Merge {len(branches)}-write"
                    out = list(worst_st)
                    out.append(_make_stage(
                        0.0, label,
                        signal=LazySignal(_mux_signal, selects, branches, label)))
                    if _mt: _mt("merge:" + label, 0, 0.0)
                    if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w, union=True)
                    return (worst_d, out)

            # W8 (f)+B ACCUMULATE REMODEL (ruled release): the merge rule's
            # EXCLUDED population -- compound-tagged and self-referential
            # (structural/LoopBreak) accumulates -- is remodelled as the
            # tree the hardware builds, by ROUTING through the existing
            # ArtificialPopcount handler (ruling B: ONE model, no new
            # constant). Detection above is untouched; the remodel hangs
            # off its outcome. Scope (each branch `X op term` with X = the
            # site's own key, at most one init branch):
            #   op '+','-'  -> adder tree  ceil(log2 N) x op_fo4(op, W)
            #   op '*'      -> product tree ceil(log2 N) x op_fo4('*', W)
            #   op '|&^'    -> NOT here: the compound/loop-origin forms
            #                  already take the AOI tree above; the
            #                  stmt-origin form stays priority (the
            #                  selfref_notloop guard pins that).
            #   shifts      -> held for W-4 (fold, not tree); '/','%'
            #                  unruled. Both stay at the conservative
            #                  priority cost, counted as unmodeled.
            if _excl is not None:
                _rm_k = (1, id(node), _own, _excl, compound_op)
                _rm_ent = ctx.mux_nosel_memo.get(_rm_k)
                if _rm_ent is not None and _rm_ent[0] is node:
                    _, _shape_ok, _acc_op, _terms_t, _inits, _full_lhs, _carried_dep = _rm_ent
                    _terms = list(_terms_t)
                else:
                    _acc_op = compound_op if _excl == "compound" else None
                    _terms, _shape_ok, _inits = [], True, 0
                    _full_lhs = ""
                    _carried_dep = False
                    for _b4 in branches:
                        if isinstance(_b4, dict) and _b4.get("__concat_lhs"):
                            _carried_dep = True
                        if not isinstance(_b4, dict) or (
                                _b4.get("left") is None or _b4.get("right") is None):
                            _inits += 1
                            continue
                        _bop = ((_b4.get("operatorToken") or {}).get("text", "")
                                or _b4.get("operator", "") or "").strip()
                        if _acc_op is None:
                            _acc_op = _bop
                        if _bop != _acc_op:
                            _shape_ok = False
                            break
                        # exactly one side must be the bare self reference
                        _side_term = None
                        for _sd, _ot in (("left", "right"), ("right", "left")):
                            _sn = _b4.get(_sd)
                            _ids = mux_trace_idents(_sn) if isinstance(_sn, dict) else []
                            if len(_ids) == 1:
                                _ib4 = _ids[0]
                                while "[" in _ib4:
                                    _lb = _ib4.find("["); _rb = _ib4.find("]", _lb)
                                    if _rb < 0: break
                                    _ib4 = _ib4[:_lb] + _ib4[_rb + 1:]
                                if _own and (_ib4 == _own
                                             or _ib4.endswith("." + _own)
                                             or _own.endswith("." + _ib4)):
                                    _sn_u = _unwrap_parens_shallow(_sn)
                                    if (not isinstance(_sn_u, dict)
                                            or _sn_u.get("kind") not in ("IdentifierName", "MemberAccessExpression", "ScopedName")):
                                        _carried_dep = True
                                    if not _full_lhs or ("." in _ib4 and len(_ib4) > len(_full_lhs)):
                                        _full_lhs = _ib4
                                    _side_term = _b4.get(_ot)
                                    break
                        if _side_term is None:
                            _inits += 1
                            continue
                        if _own and isinstance(_side_term, dict):
                            for _st_id in mux_trace_idents(_side_term):
                                _stb = _st_id
                                while "[" in _stb:
                                    _lb = _stb.find("["); _rb = _stb.find("]", _lb)
                                    if _rb < 0: break
                                    _stb = _stb[:_lb] + _stb[_rb + 1:]
                                if _stb == _own or _stb.endswith("." + _own) or _own.endswith("." + _stb):
                                    _carried_dep = True
                                    break
                        _terms.append(_side_term)
                    ctx.mux_nosel_memo[_rm_k] = (
                        node, _shape_ok, _acc_op, tuple(_terms), _inits, _full_lhs, _carried_dep
                    )
                if (_shape_ok and _acc_op in ("+", "-", "*")
                        and len(_terms) >= 2 and _inits <= 1):
                    _mg["remodeled"] += 1
                    if _row is not None and _row not in _mg["remodel_sites"]                             and len(_mg["remodel_sites"]) < 10:
                        _mg["remodel_sites"].append(_row)
                    _synth = {"kind": "ArtificialPopcount",
                              "operands": _terms,
                              "acc_op": _acc_op,
                              "lhs_ref": {"kind": "IdentifierName",
                                          "identifier": {"text": _full_lhs or _own}}}
                    if node.get("__no_csa") or _carried_dep:
                        _synth["no_csa"] = True
                    if node.get("__serial_acc"):
                        _synth["serial_acc"] = True
                    if node.get("__loop_jump_conds"):
                        _synth["guard_conds"] = list(node["__loop_jump_conds"])
                    if _mt: _mt("accum-tree:" + _acc_op, None, None)
                    if _M3_ON:
                        return _m3_new_kid_union(_calc_hp(_synth, _depth + 1))
                    return _calc_hp(_synth, _depth + 1)
                _mg["unmodeled"] += 1
        # W8-M(a) [ARMRES] probe (numeric-neutral): an arm condition built
        # only from parameters, genvars and constants is settled at
        # ELABORATION -- it is not a selector, and the losing arms should not
        # exist. Before moving any number, measure how many sites could
        # actually be resolved: a condition is CONFIDENTLY evaluable only if
        # _eval_const_int returns a value AND no name in it came from the M4
        # collision default. Sites that are const-shaped but unevaluable
        # (parameter ARRAY elements are the known case: _GLOBAL_PARAM_VALUES
        # holds scalars only) are counted separately -- they are exactly the
        # population a resolution fix would have to reach.
        if selects:
            _ar = fo4_state._DIAG_ARMRES
            _cls_site = "evaluable"
            for _sel in selects:
                if not isinstance(_sel, dict):
                    _cls_site = "runtime"
                    break
                # NB: deliberately NOT extract_signals -- that helper is one
                # of the six pinned hotspot labels and a probe must not
                # perturb the pin (the hotspot gate caught exactly that).
                _tainted = False
                _stk = [_sel]
                while _stk and not _tainted:
                    _n0 = _stk.pop()
                    if isinstance(_n0, dict):
                        _id = _n0.get("identifier")
                        if isinstance(_id, dict):
                            _t = _id.get("text", "")
                            if _t and (_t in fo4_state._PARAM_COLLISION_DEFAULTED
                                       or _t.rsplit(".", 1)[-1]
                                       in fo4_state._PARAM_COLLISION_DEFAULTED):
                                _tainted = True
                        for _v0 in _n0.values():
                            if isinstance(_v0, (dict, list)): _stk.append(_v0)
                    elif isinstance(_n0, list):
                        _stk.extend(_x for _x in _n0 if isinstance(_x, (dict, list)))
                if _tainted:
                    _cls_site = "collision_tainted"
                    break
                if _eval_const_int(_sel, fo4_state._GLOBAL_PARAM_VALUES) is not None:
                    continue
                # const-SHAPE test without touching a pinned hotspot helper:
                # every identifier leaf must be a known parameter/genvar/enum
                # leaf (the same positive set _is_parameter_name consults).
                _shape_const, _stk2 = True, [_sel]
                while _stk2 and _shape_const:
                    _n1 = _stk2.pop()
                    if isinstance(_n1, dict):
                        _id1 = _n1.get("identifier")
                        if isinstance(_id1, dict):
                            _t1 = (_id1.get("text", "") or "").split("[")[0]
                            _leaf1 = _t1.rsplit(".", 1)[-1]
                            if _leaf1 and _leaf1 not in fo4_state._GLOBAL_PARAM_LEAVES:
                                _shape_const = False
                        for _v1 in _n1.values():
                            if isinstance(_v1, (dict, list)): _stk2.append(_v1)
                    elif isinstance(_n1, list):
                        _stk2.extend(_x for _x in _n1 if isinstance(_x, (dict, list)))
                _cls_site = "const_unevaluable" if _shape_const else "runtime"
                break
            _ar[_cls_site] += 1
            if _cls_site not in ("runtime",) and len(_ar["samples"]) < 6:
                _ar["samples"].append(
                    (_cls_site, len(branches), len(selects),
                     (selects[0].get("kind") if isinstance(selects[0], dict) else "?")))

        _has_loopbreak = any(
            isinstance(_s0, dict) and _s0.get("operator") == "LoopBreak"
            for _d0, _st0 in all_chains for _s0 in _st0
        )
        _mux_own = node.get("__key") or ""
        decoded = (
            (node.get("is_case") and case_q != "priority")
            or (
                loop_branches
                and not node.get("__reassigned_select")
                and not node.get("__serial_acc")
                and not _has_loopbreak
                and _is_decoded_select_chain(selects)
                and not _mux_branches_selfref(branches, _mux_own)
            )
        )
        if (not decoded
                and case_q != "priority"
                and not node.get("__reassigned_select")
                and not node.get("__serial_acc")
                and len(selects) >= 2
                and len(selects) in (len(branches) - 1, len(branches))
                and not _has_loopbreak
                and not _mux_branches_selfref(branches, _mux_own)):
            _mux_strict_w = _make_strict_width_fn(global_signal_map, elaborator_inst_map)
            _mux_sgn_lu = _make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo)
            if prove_mutually_exclusive_predicates(
                    selects, _ast_equal,
                    const_map=_safe_param_map(),
                    width_fn=_mux_strict_w,
                    signed_fn=lambda _e, _lu=_mux_sgn_lu: infer_signedness(_e, signed_lookup=_lu)):
                decoded = True

        # [MUX-DIAG] capture the FIRST 5 muxes where the dispatcher chose
        # `priority` AND the branches came from a for-loop body. These are
        # the candidates for Pattern 2 / Pattern-1-with-missed-detection.
        # Log fields name WHY decoded didn't fire so the operator can
        # tell at a glance if it's missing branch_origins / failing the
        # select-chain shape / etc.
        if not decoded and loop_branches and fo4_state._MUX_DIAG["hits"] < 5:
            sel_kinds = [s.get("kind") if isinstance(s, dict) else "?"
                         for s in selects[:3]]
            sel_shape = []
            for s in selects[:3]:
                if isinstance(s, dict):
                    inner = s.get("selectors") or []
                    if inner and isinstance(inner[0], dict):
                        sel_shape.append({
                            "wrap": inner[0].get("kind"),
                            "inner": (inner[0].get("selector") or {}).get("kind")
                                     if isinstance(inner[0].get("selector"), dict) else None,
                        })
            fo4_state._MUX_DIAG["samples"].append({
                "branches": len(branches),
                "origins": origins[:4],
                "select_kinds": sel_kinds,
                "select_shape": sel_shape,
                "decoded_chain_matched": _is_decoded_select_chain(selects),
                "case_qualifier": case_q,
                "is_case": bool(node.get("is_case")),
            })
            fo4_state._MUX_DIAG["hits"] += 1

        if decoded:
            levels = max(1, _log2_ceil(len(branches)))
            layer_delay = levels * fo4_state.MUX_DELAY
            out = list(worst_st)
            if node.get("is_case"):
                # Surface the qualifier in the label so the report
                # distinguishes `unique case` from a plain case.
                qual = f" ({case_q})" if case_q else ""
                label = f"Case Mux {len(branches)}-way{qual}"
            else:
                label = f"Mux {len(branches)}:1 (decoded)"
            _sig = LazySignal(_mux_signal, selects, branches, label)
            out.append(_make_stage(layer_delay, label, signal=_sig, capped=_capped_site))
            _big_mux_census(node, branches, label, _capped_site, _sig)
            if _mt: _mt("decoded:" + label, levels, layer_delay)
            if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w, union=(not selects and len(branches) >= 2))
            return (worst_d + layer_delay, out)

        levels = len(branches) - 1
        layer_delay = levels * fo4_state.MUX_DELAY
        out = list(worst_st)
        # `priority case` keeps the priority structure but advertises the
        # qualifier; bare if/else chains stay on the plain priority label.
        if node.get("is_case") and case_q == "priority":
            label = f"Case Mux {len(branches)}-way (priority)"
        else:
            label = f"Mux {len(branches)}:1 (priority)"
        _sig = LazySignal(_mux_signal, selects, branches, label)
        out.append(_make_stage(layer_delay, label, signal=_sig, capped=_capped_site))
        _big_mux_census(node, branches, label, _capped_site, _sig)
        if _mt: _mt("priority:" + label, levels, layer_delay)
        if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w, union=(not selects and len(branches) >= 2))
        return (worst_d + layer_delay, out)

    if node.get("left") and node.get("right"):
        op_tok = node.get("operatorToken", {})
        op = get_text_safe(op_tok) if op_tok else (node.get("operator", "") or text)
        # W30-PREFIX (ledger 50.35): the RHS root of a 1-bit literal-index
        # prefix chain element B[k] = B[k-1] OP x[k] is billed as a log-depth
        # tree when that beats the ripple; None = today's code, unchanged.
        # Inline pre-checks, cheapest first, each necessary for a non-None
        # result: `node` is the RHS root itself or the inner node the
        # Parenthesized handler marked for a parenthesised root (_W30_PI;
        # the exact parentheses-off identity is re-checked before the call),
        # and the LHS can match _W30_KEY_RE (`$` also matches before "\n").
        if _W30_RR[0] is node or _W30_PI[0] is node:
            if (op in ("&", "|", "^") and not _W30_OFF
                    and _W30_LHS[0].endswith(("]", "]\n"))
                    and _w30_unparen(_W30_RR[0]) is node):
                _w30 = _w30_prefix(node, op, ctx, _depth)
                if _w30 is not None:
                    return _w30

        _cur_ssa_fid = ctx.ssa_frame_ids[-1] if ctx.ssa_frame_ids else 0
        if op == "^" and not _M3_ON and (id(node), _cur_ssa_fid) not in ctx.gf2_skip_ids:
            _lu = _unwrap_parens_shallow(_unwrap_prop_seq_expr(node.get("left")))
            _ru = _unwrap_parens_shallow(_unwrap_prop_seq_expr(node.get("right")))
            _l_xor = isinstance(_lu, dict) and _node_binop_text(_lu) == "^" and isinstance(_lu.get("left"), dict) and isinstance(_lu.get("right"), dict)
            _r_xor = isinstance(_ru, dict) and _node_binop_text(_ru) == "^" and isinstance(_ru.get("left"), dict) and isinstance(_ru.get("right"), dict)
            if _l_xor or _r_xor:
                _td_gf2 = _flatten_gf2_cached(node, ctx)
                if (_td_gf2 is not None and not _td_gf2.get("had_raw")
                        and (_td_gf2["had_cancellation"] or len(_td_gf2["surviving"]) >= 3)):
                    _td_surv = _td_gf2["surviving"]
                    _td_canc = _td_gf2["cancelled"]
                    _td_hc = _td_gf2["had_cancellation"]
                    _td_abort = False
                    _td_leaf_info = {}
                    _td_all_const = True
                    for _cl in _td_canc:
                        _cd, _cst = calculate_tree_delay(_cl, ctx, _depth + 1)
                        if _has_incomplete_stop(_cst):
                            _td_abort = True
                            break
                        _cc = _is_const_only(_cst)
                        if not _cc:
                            _td_all_const = False
                        _td_leaf_info[id(_cl)] = (
                            max(0.0, _cd),
                            _cc,
                            _is_proven_const_zero(_cl, _cst, global_signal_map) if _cc else _is_lit_zero_node(_cl),
                        )
                    if not _td_abort:
                        _td_arrs = []
                        _td_wd, _td_wst, _td_wst_const = -1.0, [], True
                        for _sl in _td_surv:
                            _sd, _sst = calculate_tree_delay(_sl, ctx, _depth + 1)
                            if _has_loopbreak_or_trunc(_sst):
                                _td_abort = True
                                break
                            _sc = _is_const_only(_sst)
                            if not _sc:
                                _td_all_const = False
                            _sd0 = max(0.0, _sd)
                            _td_leaf_info[id(_sl)] = (
                                _sd0,
                                _sc,
                                _is_proven_const_zero(_sl, _sst, global_signal_map) if _sc else _is_lit_zero_node(_sl),
                            )
                            _td_arrs.append(_sd0)
                            if _sd0 > _td_wd or (_sd0 == _td_wd and _td_wst_const and not _sc):
                                _td_wd, _td_wst, _td_wst_const = _sd0, _sst, _sc
                    if not _td_abort:
                        _td_sig = LazySignal(_sig_binary, node.get("left"), node.get("right"), op)
                        if _td_all_const:
                            return (0.0, [_make_stage(0.0, "Const/Param", signal=_td_sig)])
                        if not _td_surv:
                            return (0.0, [_make_stage(0.0, "Const/Param", signal="[gf2-xor-0]")])
                        if len(_td_surv) == 1:
                            _out = list(_td_wst)
                            _out.append(_make_stage(0.0, "GF2-Xor (cancel)", bit_width=None, signal=_td_sig))
                            return (max(0.0, _td_wd), _out)
                        _xor_step = op_fo4("^", 1)
                        _td_gf2_d = huffman_xor_tree_delay(_td_arrs, xor_delay=_xor_step)
                        _canon_info = {}
                        _internal_xors = []
                        _x_stk = [(0, node)]
                        _x_vals = []
                        while _x_stk:
                            _xst, _xn = _x_stk.pop()
                            if _xst == 0:
                                _xu = _unwrap_parens_shallow(_unwrap_prop_seq_expr(_xn))
                                if (isinstance(_xu, dict) and _node_binop_text(_xu) == "^"
                                        and isinstance(_xu.get("left"), dict) and isinstance(_xu.get("right"), dict)):
                                    _internal_xors.append(id(_xu))
                                    _x_stk.append((1, None))
                                    _x_stk.append((0, _xu.get("right")))
                                    _x_stk.append((0, _xu.get("left")))
                                else:
                                    _xid = id(_xu)
                                    _info = _td_leaf_info.get(_xid)
                                    if _info is None:
                                        _ck = _canonical_ast(_xu, _memo=fo4_state._NODE_CANON_CACHE)
                                        _info = _canon_info.get(_ck)
                                        if _info is None:
                                            _ld_fb, _lst_fb = calculate_tree_delay(_xu, ctx, _depth + 1)
                                            _info = (max(0.0, _ld_fb), _is_const_only(_lst_fb), _is_proven_const_zero(_xu, _lst_fb, global_signal_map))
                                            _canon_info[_ck] = _info
                                    _x_vals.append(_info)
                            else:
                                _rv = _x_vals.pop()
                                _lv = _x_vals.pop()
                                if _lv[1] and _rv[1]:
                                    _x_vals.append((0.0, True, False))
                                elif _lv[2]:
                                    _x_vals.append(_rv)
                                elif _rv[2]:
                                    _x_vals.append(_lv)
                                else:
                                    _x_vals.append((max(_lv[0], _rv[0]) + _xor_step, False, False))
                        _td_raw_d = _x_vals[-1][0] if _x_vals else 0.0
                        if _td_gf2_d <= _td_raw_d and (_td_hc or _td_gf2_d < _td_raw_d):
                            _td_wd0 = max(0.0, _td_wd)
                            _td_step = round(max(0.0, _td_gf2_d - _td_wd0), 6)
                            _out = list(_td_wst)
                            _out.append(_make_stage(_td_step, f"GF2-Xor {len(_td_surv)}-op", bit_width=None, signal=_td_sig))
                            return (_td_wd0 + _td_step, _out)
                        if not _td_hc:
                            ctx.gf2_skip_ids.update((_xid, _cur_ssa_fid) for _xid in _internal_xors)

        if op in ("&&", "||", "&", "|", "+", "-"):
            def flatten_same(n, opt):
                out = []
                seen = set()
                stack = [n]
                while stack:
                    cur = stack.pop()
                    if not isinstance(cur, dict):
                        out.append(cur)
                        continue
                    oid = id(cur)
                    if oid in seen:
                        continue
                    seen.add(oid)
                    c_op = get_text_safe(cur.get("operatorToken", {})) or cur.get("operator", "")
                    if c_op == opt:
                        stack.append(cur.get("right"))
                        stack.append(cur.get("left"))
                    else:
                        out.append(cur)
                return out

            def flatten_add_sub(n):
                _FLAT_ADD_CAP = 2048
                def _is_add_sub(cur):
                    if not isinstance(cur, dict):
                        return False
                    c_op = get_text_safe(cur.get("operatorToken", {})) or cur.get("operator", "")
                    return c_op in ("+", "-") and bool(cur.get("left")) and bool(cur.get("right"))

                out = []
                stack = [n]
                overflow = False
                while stack:
                    cur = stack.pop()
                    if _is_add_sub(cur):
                        if len(out) + len(stack) + 2 > _FLAT_ADD_CAP:
                            overflow = True
                            break
                        stack.append(cur.get("right"))
                        stack.append(cur.get("left"))
                    else:
                        out.append(cur)
                if not overflow:
                    return out
                wave = [n]
                while True:
                    nxt = []
                    expanded = False
                    for cur in wave:
                        if _is_add_sub(cur):
                            nxt.append(cur.get("left"))
                            nxt.append(cur.get("right"))
                            expanded = True
                        else:
                            nxt.append(cur)
                        if len(nxt) > _FLAT_ADD_CAP:
                            return wave
                    if not expanded:
                        return nxt
                    wave = nxt

            _bo_abs_cached = None
            if op in ("&&", "||", "&", "|"):
                _bo_wsig = fo4_state._SSA_WIDTH_SIG[-1] if fo4_state._SSA_WIDTH_SIG else 0
                _bo_key = (id(node), op, fo4_state._W1_GENERATION[0], fo4_state._R3_SCOPE[0], _bo_wsig)
                _bo_hit = ctx.bool_opt_memo.get(_bo_key)
                if _bo_hit is not None and _bo_hit[0] is node:
                    _, _bo_kind, _bo_pay = _bo_hit
                    if _bo_kind == "single":
                        return calculate_tree_delay(
                            _bo_pay, ctx, _depth + 1,
                            _ctx_signed=(_eff_ctx_signed if op in ("|", "&", "^", "~^", "^~") else False),
                        )
                    if _bo_kind == "taut1":
                        return (0.0, [_make_stage(0.0, "Const/Param",
                                signal="[1b ==-tautology -> 1]")])
                    operands = list(_bo_pay[0])
                    _bo_abs_cached = _bo_pay[1]
                else:
                    # Same-operator chain (`a & b & c`, `x | y | z`, or the logical
                    # `&&`/`||` duals). Flatten so a deep nested BinaryAnd/Or tree
                    # collapses to ONE balanced log2(N) layer -- synth builds a
                    # balanced tree, not the serial chain pyslang's left/right
                    # nesting implies. Only same-operator nodes flatten:
                    # `a & (b | c)` keeps the inner `|` as a single operand.
                    operands = flatten_same(node, op)
                    # Idempotent collapse: |, ||, &, && satisfy x OP x == x, so a
                    # repeated operand adds NO logic in synthesis. Dedup
                    # STRUCTURALLY-identical operands (x|x->x, a||b||a->a||b) via
                    # _ast_equal (strict, name-agnostic -- never collapses different
                    # bits/slices/instances). `^`/`+`/`-` never reach here (not
                    # idempotent). If all operands dedup to one, the op vanishes ->
                    # return that operand's chain with no added delay.
                    if len(operands) > 1:
                        deduped = []
                        if len(operands) > 8:
                            _buckets = {}
                            for _o in operands:
                                _ck = _canonical_ast(_o, _memo=fo4_state._NODE_CANON_CACHE)
                                _b = _buckets.get(_ck)
                                if _b is None:
                                    _buckets[_ck] = [_o]
                                    deduped.append(_o)
                                elif not any(_ast_equal(_o, _d) for _d in _b):
                                    _b.append(_o)
                                    deduped.append(_o)
                        else:
                            for _o in operands:
                                if not any(_ast_equal(_o, _d) for _d in deduped):
                                    deduped.append(_o)
                        operands = deduped
                        if len(operands) == 1:
                            if len(ctx.bool_opt_memo) > 32768:
                                ctx.bool_opt_memo.clear()
                            ctx.bool_opt_memo[_bo_key] = (node, "single", operands[0])
                            return calculate_tree_delay(
                                operands[0], ctx, _depth + 1,
                                _ctx_signed=(_eff_ctx_signed if op in ("|", "&", "^", "~^", "^~") else False),
                            )
                    # 1-bit complementary-== tautology: `(sig==0) || (sig==1)` over a
                    # 1-bit `sig` covers BOTH values -> always 1 -> synth folds to
                    # const (0 delay). For OR, any such pair makes the whole OR
                    # const 1. STRICT gate (all required): same-source sig
                    # (_ast_equal), sig width == 1, and the two consts == {0,1}.
                    # IRON RULE: fold to CONST, never to `sig` (a||!a is 1, not a;
                    # collapsing to sig would be under-count AND wrong logic).
                    if op in ("||", "|") and len(operands) >= 2:
                        eqs = [_eq_const_operand(o) for o in operands]
                        found = False
                        for _i in range(len(operands)):
                            if eqs[_i] is None: continue
                            for _j in range(_i + 1, len(operands)):
                                if eqs[_j] is None: continue
                                si, ci = eqs[_i]; sj, cj = eqs[_j]
                                if {ci, cj} == {0, 1} and _ast_equal(si, sj) \
                                   and _node_width(si, global_signal_map, elaborator_inst_map) == 1:
                                    found = True; break
                            if found: break
                        if found:
                            if len(ctx.bool_opt_memo) > 32768:
                                ctx.bool_opt_memo.clear()
                            ctx.bool_opt_memo[_bo_key] = (node, "taut1", None)
                            return (0.0, [_make_stage(0.0, "Const/Param",
                                    signal="[1b ==-tautology -> 1]")])
                    _bo_abs_cached = (
                        frozenset(find_absorbed_indices(op, operands, _ast_equal))
                        if len(operands) >= 2 else frozenset()
                    )
                    if len(ctx.bool_opt_memo) > 32768:
                        ctx.bool_opt_memo.clear()
                    ctx.bool_opt_memo[_bo_key] = (node, "ops", (tuple(operands), _bo_abs_cached))
            else:
                # Compound +/- adder: flatten across BOTH ops so that
                # `(cnt + incr) - decr` becomes one N-input adder, not a
                # serial Add->Sub chain. Synthesis turns this into one
                # compound adder; treating it as a single layer matches that.
                operands = flatten_add_sub(node)
                _raw_operands = list(operands)
                operands = [o for o in operands if _eval_const_int(o, _memo=ctx.const_int_memo) not in (0,)]
                if not operands: operands = [node.get("left"), node.get("right")]

            _nary_sgn = False
            if op in ("+", "-", "&", "|", "^", "~^", "^~"):
                _ssa_m = ctx.signed_ssa_memo.setdefault(ctx.ssa_frame_ids[-1], {}) if ctx.ssa_frame_ids else None
                _eff_sgn_memo = _ssa_m if _ssa_m is not None else ctx.signed_memo
                _n_sgn_lu = _make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo, ssa_memo=_ssa_m)
                _sgn_ops = _raw_operands if op in ("+", "-") else operands
                if ctx.signed_gen != fo4_state._W1_GENERATION[0]:
                    ctx.signed_memo.clear()
                    ctx.signed_path_memo.clear()
                    ctx.signed_ssa_memo.clear()
                    ctx.bool_opt_memo.clear()
                    ctx.signed_gen = fo4_state._W1_GENERATION[0]
                    _ssa_m = ctx.signed_ssa_memo.setdefault(ctx.ssa_frame_ids[-1], {}) if ctx.ssa_frame_ids else None
                    _eff_sgn_memo = _ssa_m if _ssa_m is not None else ctx.signed_memo
                    _n_sgn_lu = _make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo, ssa_memo=_ssa_m)
                _nary_sgn = _eff_ctx_signed and all(
                    infer_signedness(
                        _o,
                        signed_lookup=_n_sgn_lu,
                        _memo=_eff_sgn_memo,
                    ) is Signedness.SIGNED
                    for _o in _sgn_ops
                )
            op_chains = []
            worst_d, worst_st = -1.0, []
            if _M3_ON: _m3w = None; _m3ix = []
            for o in operands:
                d, st = calculate_tree_delay(o, ctx, _depth + 1, _ctx_signed=_nary_sgn)
                op_chains.append((d, st))
                if _M3_ON: _m3ix.append(_m3_kid())
                if d > worst_d:
                    worst_d, worst_st = d, st
                    if _M3_ON: _m3w = _m3_kid()

            # Diagnostic: log per-operand const status so a failing all-const
            # collapse on a real design can be pinned to a specific operand.
            # Tag is `[CFOLD]` (greppable, not confused with `||` etc.).
            # For non-const operands we dump the FULL stage chain so the user
            # can identify exactly which sub-expression broke the fold.
            _dbg = logging.getLogger(__name__)
            if _dbg.isEnabledFor(logging.DEBUG):
                for i, (d, st) in enumerate(op_chains):
                    # C1a: this log quotes the stage text, so it is an EAGER
                    # consumer -- materialise the chains it is about to dump.
                    _materialize_stages(st)
                    is_c = _is_const_only(st)
                    last_op = st[-1].get("operator") if st else "(none)"
                    last_sig = st[-1].get("signal") if st else "(none)"
                    snip = _operand_snippet(operands[i]) if i < len(operands) else "?"
                    _dbg.debug("[CFOLD] op=%r operand[%d]: d=%.2f, const=%s, "
                               "last_stage=(op=%r, sig=%r), snippet=%r",
                               op, i, d, is_c, last_op, last_sig, snip)
                    if not is_c:
                        for j, _stg in enumerate(st):
                            _dbg.debug("[CFOLD]   stage[%d]: op=%r delay=%.2f sig=%r",
                                       j, _stg.get("operator"),
                                       float(_stg.get("delay", 0.0)),
                                       _stg.get("signal", ""))

            if op_chains and all(_is_const_only(st) for _, st in op_chains):
                return (0.0, [_make_stage(0.0, "Const/Param", signal=f"[const-{op}-tree]")])

            if op in ("&&", "||", "&", "|") and len(operands) >= 2:
                _abs_idxs = _bo_abs_cached if _bo_abs_cached is not None else find_absorbed_indices(op, operands, _ast_equal)
                if _abs_idxs:
                    _keep_pairs = [
                        (o, ch) for _idx, (o, ch) in enumerate(zip(operands, op_chains))
                        if _idx not in _abs_idxs or _has_incomplete_stop(ch[1])
                    ]
                    if _keep_pairs and len(_keep_pairs) < len(operands):
                        operands = [o for o, _ in _keep_pairs]
                        op_chains = [ch for _, ch in _keep_pairs]
                        worst_d, worst_st = -1.0, []
                        for _ad, _ast in op_chains:
                            if (_ad > worst_d
                                    or (_ad == worst_d and _is_const_only(worst_st) and not _is_const_only(_ast))):
                                worst_d, worst_st = _ad, _ast
                        if len(operands) == 1:
                            return (max(0.0, worst_d), list(worst_st))

            # Drop const operands from && / || trees so a genvar/parameter
            # operand (e.g. `expr && g_uop`) doesn't show up in the snippet
            # as a runtime input and doesn't inflate the layer count. The
            # synthesised AND/OR collapses around the constant value:
            # `expr && const_truthy -> expr`, `expr && 0 -> 0` -- in both
            # cases the runtime delay contribution comes only from `expr`.
            # Compound +/- stays as-is so adder width / fanin estimates are
            # not affected.
            if op in ("&&", "||"):
                real_pairs = [(o, ch) for o, ch in zip(operands, op_chains) if not _is_const_only(ch[1])]
                if real_pairs and len(real_pairs) < len(operands):
                    if _M3_ON: _m3w = _m3_first_max_real(_m3ix, op_chains)
                    operands = [o for o, _ in real_pairs]
                    op_chains = [ch for _, ch in real_pairs]
                    worst_d, worst_st = -1.0, []
                    for d, st in op_chains:
                        if d > worst_d: worst_d, worst_st = d, st
                    # Single surviving operand collapses to its own chain;
                    # no AND/OR gate remains after const folding.
                    if len(operands) == 1:
                        if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
                        return (max(0.0, worst_d), list(worst_st))
            elif op == "&":
                if any(_is_proven_const_zero(o, ch[1], global_signal_map)
                       for o, ch in zip(operands, op_chains)):
                    return (0.0, [_make_stage(0.0, "Const/Param", signal="[bitwise-&-0]")])
            elif op == "|":
                live_pairs = [
                    (o, ch) for o, ch in zip(operands, op_chains)
                    if not _is_proven_const_zero(o, ch[1], global_signal_map)
                ]
                if not live_pairs:
                    return (0.0, [_make_stage(0.0, "Const/Param", signal="[bitwise-|-0]")])
                if len(live_pairs) < len(operands):
                    operands = [o for o, _ in live_pairs]
                    op_chains = [ch for _, ch in live_pairs]
                    worst_d, worst_st = -1.0, []
                    for d, st in op_chains:
                        if (d > worst_d
                                or (d == worst_d and _is_const_only(worst_st) and not _is_const_only(st))):
                            worst_d, worst_st = d, st
                    if len(operands) == 1:
                        return (max(0.0, worst_d), list(worst_st))

            worst_d = max(0.0, worst_d)
            if op in ("&&", "||"):
                layers = max(1, _log2_ceil(len(operands)))
                # All-1-bit operand optimisation. `a && b` and `a || b` on
                # 1-bit signals collapse to a single AND/OR gate in synth
                # (no reduction-OR-per-operand step needed since each side
                # is already a single bit). Drop from the pessimistic 1.5
                # FO4/layer logical model to the bitwise 1.0 FO4/layer and
                # relabel as `Tree And/Or N-op (1b)` so the report makes
                # the bitwise mapping obvious. Mixed-width / wide operands
                # stay on the logical model since `&&` of an N-bit signal
                # implies an OR-reduction first.
                op_widths = [
                    _node_width(o, global_signal_map, elaborator_inst_map)
                    for o in operands
                ]
                # 2-operand && / || is just one gate -- no tree structure --
                # so drop the "Tree" prefix and "N-op" suffix to match the
                # plain binary AND/OR labels (`And (1b)`, `LogAnd`). The
                # tree label only adds clarity once we're amortising
                # multiple operands across log2(N) layers.
                _is_tree = len(operands) > 2
                if op_widths and all(w == 1 for w in op_widths):
                    bw_op = "&" if op == "&&" else "|"
                    per_layer = op_fo4(bw_op, 1)
                    width = 1
                    label = (
                        f"Tree {_op_label(bw_op)} {len(operands)}-op"
                        if _is_tree else _op_label(bw_op)
                    )
                else:
                    per_layer = 1.5
                    width = None
                    label = (
                        f"Tree {_op_label(op)} {len(operands)}-op"
                        if _is_tree else _op_label(op)
                    )
            elif op in ("&", "|"):
                # Bitwise AND/OR over N flattened operands. Synth balances the
                # operands into a log2(N)-deep tree of 1.0-FO4 gates rather than
                # the (N-1)-deep serial chain pyslang's nested BinaryAnd/Or
                # implies. 2 operands == one plain gate (`And (Nb)` / `Or (Nb)`);
                # 3+ amortise across the tree (`Tree And N-op (Nb)`). Width is
                # the result width (for the label); per-layer delay is 1.0
                # regardless of width.
                layers = max(1, _log2_ceil(len(operands)))
                width = _node_width(node, global_signal_map, elaborator_inst_map)
                per_layer = op_fo4(op, width)  # 1.0 for bitwise &/|
                _is_tree = len(operands) > 2
                label = (
                    f"Tree {_op_label(op)} {len(operands)}-op"
                    if _is_tree else _op_label(op)
                )
            else:
                # 2-op compound adder stays one CPA layer; 3+ ops use Dadda 3:2 CSA+CPA.
                width = _node_width(node, global_signal_map, elaborator_inst_map)
                per_layer = op_fo4("+", width)
                if len(operands) >= 3:
                    _arrs = [max(0.0, d) for d, _ in op_chains]
                    _csa_tot, _csa_lv, _used_csa = dadda_csa_cpa_delay(_arrs, width, per_layer)
                    if _used_csa:
                        layer_delay = round(max(0.0, _csa_tot - worst_d), 6)
                        label = f"CSA({_csa_lv})+CPA {len(operands)}-op"
                    else:
                        layers = 1
                        layer_delay = per_layer
                        label = f"Compound +/- {len(operands)}-op"
                else:
                    layers = 1
                    layer_delay = per_layer
                    label = f"Compound +/- {len(operands)}-op"
                sig = LazySignal(_sig_tree, operands, op)
                out = list(worst_st) if worst_st else [_make_stage(0.0, "Empty", signal="[empty tree]")]
                out.append(_make_stage(layer_delay, label, bit_width=width, signal=sig))
                if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
                return (worst_d + layer_delay, out)
            layer_delay = layers * per_layer
            _raw_fl_d = worst_d + layer_delay
            sig = LazySignal(_sig_tree, operands, op)
            if op in ("||", "|") and len(operands) >= 2:
                if not any(_has_incomplete_stop(_ch[1]) for _ch in op_chains):
                    _qm_sgn = _make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo)
                    _qm_sw = _make_strict_width_fn(global_signal_map, elaborator_inst_map)
                    _qm = simplify_const_eq_disjunction(
                        operands, _ast_equal,
                        const_map=_safe_param_map(),
                        signed_fn=lambda _n: infer_signedness(_n, signed_lookup=_qm_sgn),
                        width_fn=_qm_sw,
                        max_width=6,
                    )
                    if _qm is not None:
                        if _qm[0] == "const":
                            return (0.0, [_make_stage(0.0, "Const/Param", signal=f"[qm-sop -> {_qm[1]}]")])
                        _qx, _n_imp, _max_lit, _has_inv, _qw = _qm[1], _qm[3], _qm[4], _qm[5], _qm[6]
                        _qxd, _qxst = calculate_tree_delay(_qx, ctx, _depth + 1)
                        _sop_d = qm_sop_delay(_n_imp, _max_lit, bool(_has_inv))
                        if max(0.0, _qxd) + _sop_d < _raw_fl_d:
                            _out = list(_qxst)
                            _out.append(_make_stage(_sop_d, f"QM-SOP ({_n_imp}pi/{_qw}b)",
                                                    bit_width=_qw, signal=sig))
                            return (max(0.0, _qxd) + _sop_d, _out)
                _oh_hit = _try_onehot_decode_or(operands, _raw_fl_d, ctx, _depth, sig)
                if _oh_hit is not None:
                    return _oh_hit
            out = list(worst_st) if worst_st else [_make_stage(0.0, "Empty", signal="[empty tree]")]
            out.append(_make_stage(layer_delay, label, bit_width=width, signal=sig))
            if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
            return (_raw_fl_d, out)

        _b_l_sgn = False
        _b_r_sgn = False
        if op in ("+", "-", "*", "/", "%", "&", "|", "^", "~^", "^~"):
            if _eff_ctx_signed:
                if ctx.signed_gen != fo4_state._W1_GENERATION[0]:
                    ctx.signed_memo.clear()
                    ctx.signed_path_memo.clear()
                    ctx.signed_ssa_memo.clear()
                    ctx.signed_gen = fo4_state._W1_GENERATION[0]
                _b_ssa_m = ctx.signed_ssa_memo.setdefault(ctx.ssa_frame_ids[-1], {}) if ctx.ssa_frame_ids else None
                _b_eff_memo = _b_ssa_m if _b_ssa_m is not None else ctx.signed_memo
                _b_sgn_lu = _make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo, ssa_memo=_b_ssa_m)
                _b_l_sgn = (
                    infer_signedness(
                        node.get("left"),
                        signed_lookup=_b_sgn_lu,
                        _memo=_b_eff_memo,
                    ) is Signedness.SIGNED
                    and infer_signedness(
                        node.get("right"),
                        signed_lookup=_b_sgn_lu,
                        _memo=_b_eff_memo,
                    ) is Signedness.SIGNED
                )
            _b_r_sgn = _b_l_sgn
        elif op in ("==", "!=", "===", "!==", "==?", "!=?", "<", "<=", ">", ">="):
            if ctx.signed_gen != fo4_state._W1_GENERATION[0]:
                ctx.signed_memo.clear()
                ctx.signed_path_memo.clear()
                ctx.signed_ssa_memo.clear()
                ctx.signed_gen = fo4_state._W1_GENERATION[0]
            _b_ssa_m = ctx.signed_ssa_memo.setdefault(ctx.ssa_frame_ids[-1], {}) if ctx.ssa_frame_ids else None
            _b_eff_memo = _b_ssa_m if _b_ssa_m is not None else ctx.signed_memo
            _b_sgn_lu = _make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo, ssa_memo=_b_ssa_m)
            _b_l_sgn = (
                infer_signedness(
                    node.get("left"),
                    signed_lookup=_b_sgn_lu,
                    _memo=_b_eff_memo,
                ) is Signedness.SIGNED
                and infer_signedness(
                    node.get("right"),
                    signed_lookup=_b_sgn_lu,
                    _memo=_b_eff_memo,
                ) is Signedness.SIGNED
            )
            _b_r_sgn = _b_l_sgn
        elif op in ("<<", ">>", "<<<", ">>>"):
            _b_l_sgn = _eff_ctx_signed
        l_d, l_st = calculate_tree_delay(node.get("left"), ctx, _depth + 1, _ctx_signed=_b_l_sgn)
        _m3l = _m3_kid() if _M3_ON else None
        r_d, r_st = calculate_tree_delay(node.get("right"), ctx, _depth + 1, _ctx_signed=_b_r_sgn)
        _m3r = _m3_kid() if _M3_ON else None

        sig = LazySignal(_sig_binary, node.get("left"), node.get("right"), op)

        # All-const binary op -> compile-time constant.
        if _is_const_only(l_st) and _is_const_only(r_st):
            return (0.0, [_make_stage(0.0, "Const/Param", signal=sig)])

        if op in ("==", "!="):
            _meq = simplify_masked_eq(
                op, node.get("left"), node.get("right"),
                const_map=_safe_param_map(),
            )
            if _meq is not None:
                _mk, _mv, _mx, _mc = _meq
                if _mk == "const":
                    return (0.0, [_make_stage(0.0, "Const/Param",
                                              signal=f"[masked-eq -> {_mv}]")])
                _xd, _xst = calculate_tree_delay(_mx, ctx, _depth + 1)
                _out = list(_xst)
                if _mk == "bit":
                    _lbl = "MaskedEq (1b-inv)" if _mv > 0.0 else "MaskedEq (1b)"
                    _out.append(_make_stage(_mv, _lbl, bit_width=1, signal=sig))
                    return (max(0.0, _xd) + _mv, _out)
                _meq_d = op_fo4(op, _mc)
                _out.append(_make_stage(_meq_d, f"{_op_label(op)} (masked)",
                                        bit_width=_mc, signal=sig))
                return (max(0.0, _xd) + _meq_d, _out)

        if op in ("<", "<=", ">", ">=", "==", "!="):
            _ac_cmap = _safe_param_map()
            _ac_hit = _match_add_const_cmp(op, node.get("left"), node.get("right"), _ac_cmap)
            if _ac_hit is not None and not _has_incomplete_stop(l_st) and not _has_incomplete_stop(r_st):
                _add_n, _ac_x, _c1_n, _c1, _c2_n, _c2, _eff_op = _ac_hit
                _ac_sgn = _make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo)
                _ac_sw = _make_strict_width_fn(global_signal_map, elaborator_inst_map)
                _s_add = infer_signedness(_add_n, signed_lookup=_ac_sgn)
                _s_x = infer_signedness(_ac_x, signed_lookup=_ac_sgn)
                if _s_add is Signedness.UNSIGNED and _s_x is Signedness.UNSIGNED:
                    _wx = _expr_exact_width(_ac_x, _ac_sw)
                    _wc1 = _expr_exact_width(_c1_n, _ac_sw)
                    _wc2 = _expr_exact_width(_c2_n, _ac_sw)
                    if (isinstance(_wx, int) and _wx > 0
                            and isinstance(_wc1, int) and _wc1 > 0
                            and isinstance(_wc2, int) and _wc2 > 0):
                        _w_cmp = max(_wx, _wc1, _wc2)
                        _iv_x = eval_interval(
                            _ac_x,
                            width_lookup=_ac_sw,
                            signed_lookup=lambda _n: infer_signedness(_n, signed_lookup=_ac_sgn),
                            const_map=_ac_cmap,
                        )
                        _folded = fold_unsigned_add_cmp(_iv_x, _c1, _c2, _w_cmp, _eff_op)
                        if _folded is not None:
                            if _folded[0] == "const":
                                return (0.0, [_make_stage(0.0, "Const/Param",
                                                          signal=f"[add-cmp -> {int(_folded[1])}]")])
                            _xd, _xst = calculate_tree_delay(_ac_x, ctx, _depth + 1)
                            _cmp_d = op_fo4(_eff_op, _w_cmp)
                            _opt_d = max(0.0, _xd) + _cmp_d
                            _raw_d = max(l_d, r_d) + op_fo4(op, _w_cmp)
                            if _opt_d < _raw_d:
                                _out = list(_xst)
                                _out.append(_make_stage(_cmp_d, f"{_op_label(_eff_op)} (add-cmp)",
                                                        bit_width=_w_cmp, signal=sig))
                                return (_opt_d, _out)

        if op == "^":
            if _is_proven_const_zero(node.get("left"), l_st, global_signal_map):
                _out = list(r_st)
                _out.append(_make_stage(0.0, "Xor (const-0)", signal=sig))
                if _M3_ON: _m3_keep(_m3r); _m3_keepB_from([_m3l, _m3r], _m3r)
                return (max(0.0, r_d), _out)
            if _is_proven_const_zero(node.get("right"), r_st, global_signal_map):
                _out = list(l_st)
                _out.append(_make_stage(0.0, "Xor (const-0)", signal=sig))
                if _M3_ON: _m3_keep(_m3l); _m3_keepB_from([_m3l, _m3r], _m3l)
                return (max(0.0, l_d), _out)
            if (id(node), _cur_ssa_fid) not in ctx.gf2_skip_ids:
                _gf2_res = _flatten_gf2_cached(node, ctx)
                _gf2_raw = max(0.0, max(l_d, r_d)) + op_fo4("^", 1)
                _gf2_hit = _try_gf2_xor(_gf2_res, _gf2_raw, ctx, _depth, sig, None)
                if _gf2_hit is not None:
                    return _gf2_hit

        # Constant-by shift = wire reroute (0 delay): propagate left side.
        # Trigger on either a literal right operand OR a right-operand chain
        # that resolved entirely to Const/Param (e.g. shifting by a parameter
        # like NEnt or a genvar -- still compile-time).
        if op in ("<<", ">>", "<<<", ">>>") and (
            _eval_const_int(node.get("right"), _memo=ctx.const_int_memo) is not None or _is_const_only(r_st)
        ):
            out = list(l_st)
            out.append(_make_stage(0.0, f"{_op_label(op)} (const)", signal=sig))
            if _M3_ON: _m3_keep(_m3l); _m3_keepB_from([_m3l, _m3r], _m3l)
            return (l_d, out)

        # P0.4: prefer the non-const operand's width. SV widens unsized `int`
        # parameters to 32b, which inflates delay; the synthesised logic only
        # needs the signal operand's width.
        # W19 item 3: scoped/imported enum members classify as const here
        # too (the bare form already did, via the param-leaf index).
        l_const = _is_const_only(l_st) or _w19_is_enum_const(node.get("left"))
        r_const = _is_const_only(r_st) or _w19_is_enum_const(node.get("right"))
        l_w = _node_width(node.get("left"), global_signal_map, elaborator_inst_map) if not l_const else 0
        # W-4: capture the LEFT probe's defaulted flag BEFORE the right
        # call overwrites it (a defaulted 1 is not a measurement).
        _l_wdef = (fo4_state._LAST_NODE_WIDTH_DEFAULTED[0]
                   if not l_const else False)
        r_w = _node_width(node.get("right"), global_signal_map, elaborator_inst_map) if not r_const else 0
        _r_wdef = (fo4_state._LAST_NODE_WIDTH_DEFAULTED[0]
                   if not r_const else False)
        if l_w > 0 and r_w > 0:
            width = max(l_w, r_w)
        elif l_w > 0:
            width = l_w
        elif r_w > 0:
            width = r_w
        else:
            width = _node_width(node, global_signal_map, elaborator_inst_map)
        # W-4 (T4, ruled): a LIVE shift bills at the DATA operand's
        # width -- the generic max(l,r) let the AMOUNT's width feed the
        # barrel model (`33'd1 << idx` billed at the promoted amount
        # width). UNRESOLVED keeps the pre-W-4 `width` verbatim, counted.
        if op in ("<<", ">>", "<<<", ">>>"):
            _dw, _dk = _w4_shift_data_width(node, l_w, l_const, _l_wdef)
            _w4 = fo4_state._DIAG_W4
            if _dw is not None and _dk == "data_const_literal" \
                    and _dw < width:
                # Review finding 1: a lexically NARROW literal (1'd1 in a
                # 33b context) must never LOWER the billing -- context
                # widening makes the lexical size a lower bound only.
                _dw, _dk = None, "literal-not-above-old"
            if _dw is not None and _dk == "data_lhs_context" \
                    and _dw <= width:
                # W-4b: same UP-only discipline for the context rung --
                # a narrower assignment target does not LOWER a live
                # shift in this wave (that direction is a separate
                # ruling; the reason is named, not silent).
                _dw, _dk = None, "lhs-not-above-old"
            if _dw is not None:
                _w4[_dk] += 1
                if _dw != width and len(_w4["samples"]) < 8:
                    # C1a: EAGER consumer (sample list capped at 8).
                    _w4["samples"].append((op, sig.render()[:60], width, _dw))
                width = _dw
            else:
                _w4["unresolved"] += 1
                _rk = _dk or "no-rung"
                _w4["reasons"][_rk] = _w4["reasons"].get(_rk, 0) + 1
                if len(_w4["samples"]) < 8:
                    # C1a: EAGER consumer (sample list capped at 8).
                    _w4["samples"].append((op, sig.render()[:60], width, None))
        # W8-W1 [WIDTH-UNRESOLVED]: a width-SENSITIVE operator that ended up
        # at 1 while at least one operand name's probe DEFAULTED is a
        # candidate under-charge (docs/WIDTH_PROVENANCE_DIAG.md M1/M2). Pure
        # accounting -- `width` is not modified here.
        if width <= 1 and op in _WIDTH_SENSITIVE_OPS:
            _wu_names = []
            for _side in ("left", "right"):
                _sn = node.get(_side)
                if isinstance(_sn, dict):
                    for _nm in extract_signals(_sn):
                        _wu_names.append(_nm)
                        break
            if (any(_n in fo4_state._WIDTH_DEFAULTED_NAMES for _n in _wu_names)
                    or fo4_state._LAST_NODE_WIDTH_DEFAULTED[0]):
                _wu = fo4_state._DIAG_WIDTH_UNRES
                _wu["sensitive"] += 1
                if len(_wu["samples"]) < 5:
                    _wu["samples"].append((op, [_n[:44] for _n in _wu_names]))
                # W8-W R3 (NUMERIC): declaration-width fallback over the
                # defaulted operand names; first resolvable width bills.
                # W-4 (review finding 4): SHIFTS are excluded -- this
                # loop iterates BOTH operand names including the AMOUNT,
                # and W-4 owns shift width (its UNRESOLVED verdict must
                # not be overridden by an amount-side declaration).
                for _n in (_wu_names
                           if op not in ("<<", ">>", "<<<", ">>>")
                           else ()):
                    _fbw, _fbk = _r3_width_fallback(_n, "op")
                    if _fbw:
                        width = _fbw
                        _r3d = fo4_state._DIAG_R3
                        _r3d["op_fixed"] += 1
                        if _fbk == "bare-unique":
                            _r3d["bare_fixed"] += 1
                        elif _fbk == "member-unique":
                            _r3d["member_fixed"] += 1
                        if len(_r3d["samples"]) < 8:
                            _r3d["samples"].append((op, _n, _fbw))
                        break
                # W-2 (ruled): sized-literal backstop -- fires ONLY after
                # every declaration route failed (the W-3 roster with a
                # sized literal on the other side of the operator).
                # W-4 (review finding 4): shifts excluded here too -- a
                # sized AMOUNT literal (x << 3'd4) must not set the width.
                if width <= 1 and op not in ("<<", ">>", "<<<", ">>>"):
                    _lw = _w2_sized_literal_width(node)
                    if _lw:
                        width = _lw
                        _r3d = fo4_state._DIAG_R3
                        _r3d["lit_fixed"] += 1
                        _kd = _r3d["kinds"]
                        _kd["sized-literal"] = _kd.get("sized-literal",
                                                       0) + 1
                        if len(_r3d["samples"]) < 8:
                            _r3d["samples"].append(
                                (op, "<sized-literal>", _lw))
                # W19 item 3 (ruled): enum-const width floor -- the W-2
                # analogue. Fires only after every declaration route AND
                # the sized-literal backstop failed; direction UP from
                # the width-1 default, exact per SV max-of-operands
                # (an enum member's self-determined width is its enum's
                # base width). Heals scoped enum constants
                # directly and Eq comparisons against them via crossover-max
                # (the Eq gets a healthy side even while the variable
                # side stays defaulted).
                if width <= 1 and op not in ("<<", ">>", "<<<", ">>>"):
                    _ew = max(
                        _w19_enum_const_width(node.get("left")) or 0,
                        _w19_enum_const_width(node.get("right")) or 0)
                    if _ew > 1:
                        width = _ew
                        _r3d = fo4_state._DIAG_R3
                        _kd = _r3d["kinds"]
                        _kd["enum-const"] = _kd.get("enum-const", 0) + 1
                        if len(_r3d["samples"]) < 8:
                            _r3d["samples"].append(
                                (op, "<enum-const>", _ew))
                # W8-W R2 dump (opt-in; reuses _wu_names -- NO extra call
                # into any pinned helper). op_fo4 is not a pinned label.
                if fo4_state._WIDTH_DUMP is not None:
                    _dn = [_n for _n in _wu_names
                           if _n in fo4_state._WIDTH_DEFAULTED_NAMES] or _wu_names
                    for _n in _dn:
                        _nn, _nb, _ns2 = _r2_norm_operand(_n)
                        fo4_state._WDUMP_RECORDS.append({
                            # W18c legibility rule (ruled 2026-08-24): the
                            # class is stamped when THIS OPERAND's probe
                            # defaulted, but billed_width is the op's FINAL
                            # width after the other operand / R3 / W-2
                            # rescues. Reading "defaulted" off a record
                            # whose op billed >1 is the two-ways trap --
                            # split the class so each name means one thing.
                            "class": ("width-sensitive-defaulted"
                                      if int(width) <= 1
                                      else "probe-defaulted-op-resolved"),
                            "op": op,
                            "operand": _nn,
                            "operand_base": _nb,
                            "select": _ns2,
                            "scope": _nb.rsplit(".", 1)[0] if "." in _nb else "",
                            "leaf": _nb.rsplit(".", 1)[-1],
                            "lhs": fo4_state._WDUMP_ENDPOINT[0],
                            "endpoint": fo4_state._WDUMP_ENDPOINT[0],
                            "billed_width": int(width),
                            "billed_cost": round(op_fo4(op, width), 4),
                            "via": ("node-width-default"
                                    if fo4_state._LAST_NODE_WIDTH_DEFAULTED[0]
                                    and _n not in fo4_state._WIDTH_DEFAULTED_NAMES
                                    else "probe-default"),
                        })
        # [WIDTH-DIAG] capture the FIRST 5 binary-op widths > 64b. These
        # are candidates for a struct-level escape -- get_bit_width_from_
        # elaborator returning the whole struct width when only a small
        # field should have been measured. Dump the operand kinds and
        # the extracted signal names so the operator can pinpoint the
        # AST shape that escapes the field drill.
        if width > 64 and fo4_state._WIDTH_DIAG["hits"] < 5:
            def _probe_shape(n):
                if not isinstance(n, dict): return None
                names = extract_signals(n) if 'extract_signals' in globals() else []
                return {
                    "kind": n.get("kind"),
                    "left_kind": (n.get("left") or {}).get("kind") if isinstance(n.get("left"), dict) else None,
                    "right_kind": (n.get("right") or {}).get("kind") if isinstance(n.get("right"), dict) else None,
                    "names": names[:2],
                }
            fo4_state._WIDTH_DIAG["samples"].append({
                "op": op,
                "width": width,
                "l_w": l_w, "r_w": r_w,
                "left":  _probe_shape(node.get("left")),
                "right": _probe_shape(node.get("right")),
                # C1a: EAGER consumer (capped at 5 hits, width > 64 only).
                "sig": sig.render()[:80],
            })
            fo4_state._WIDTH_DIAG["hits"] += 1
        if op == "**":
            return _bill_power_op(node.get("left"), l_d, l_st, r_d, r_st, width, sig)
        if op == "*":
            _l_cv = _safe_const_int(node.get("left"))
            _r_cv = _safe_const_int(node.get("right"))
            if _l_cv == 0 or _r_cv == 0:
                return (0.0, [_make_stage(0.0, "Const/Param", signal="[mul-0]")])
            _c_side = None
            _bd, _bst = 0.0, []
            if _l_cv is not None and _r_cv is None:
                _c_side, _bd, _bst = _l_cv, max(0.0, r_d), r_st
            elif _r_cv is not None and _l_cv is None:
                _c_side, _bd, _bst = _r_cv, max(0.0, l_d), l_st
            if _c_side is not None and _c_side > 0 and (_c_side & (_c_side - 1)) == 0:
                _out = list(_bst)
                _out.append(_make_stage(0.0, "MulPow2 (const)", bit_width=width, signal=sig))
                return (_bd, _out)
            _m_ssa_m = ctx.signed_ssa_memo.setdefault(ctx.ssa_frame_ids[-1], {}) if ctx.ssa_frame_ids else None
            _sgn_fn = _make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo, ssa_memo=_m_ssa_m)
            _is_u1_l = (not l_const and ((l_w == 1 and not _l_wdef) or _is_proven_1b(node.get("left"), elaborator_inst_map))
                        and infer_signedness(node.get("left"), signed_lookup=_sgn_fn) is Signedness.UNSIGNED)
            _is_u1_r = (not r_const and ((r_w == 1 and not _r_wdef) or _is_proven_1b(node.get("right"), elaborator_inst_map))
                        and infer_signedness(node.get("right"), signed_lookup=_sgn_fn) is Signedness.UNSIGNED)
            if width > 1 and (_is_u1_l or _is_u1_r):
                _out = list(l_st if l_d >= r_d else r_st)
                _out.append(_make_stage(1.0, "Mul1bAnd", bit_width=width, signal=sig))
                return (max(l_d, r_d) + 1.0, _out)
            if _c_side is not None and _c_side > 0:
                _k_naf = naf_nonzero_count(_c_side)
                if 2 <= _k_naf <= 6:
                    _naf_tot, _naf_lv, _ = dadda_csa_cpa_delay(
                        [_bd] * _k_naf, width, op_fo4("+", width)
                    )
                    _fin_d = min(_naf_tot, _bd + op_fo4("*", width))
                    _sd = round(max(0.0, _fin_d - _bd), 6)
                    _out = list(_bst)
                    _out.append(_make_stage(_sd, f"MulConst NAF-{_k_naf}", bit_width=width, signal=sig))
                    return (_bd + _sd, _out)
        if op in ("/", "%"):
            _r_cv = _safe_const_int(node.get("right"))
            if _r_cv is not None and _r_cv > 0:
                _d_ssa_m = ctx.signed_ssa_memo.setdefault(ctx.ssa_frame_ids[-1], {}) if ctx.ssa_frame_ids else None
                _sgn_fn = _make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo, ssa_memo=_d_ssa_m)
                if infer_signedness(node, signed_lookup=_sgn_fn) is Signedness.UNSIGNED:
                    if (_r_cv & (_r_cv - 1)) == 0:
                        _bd = max(0.0, l_d)
                        _out = list(l_st)
                        _out.append(_make_stage(0.0, f"{_op_label(op)}Pow2 (const)", bit_width=width, signal=sig))
                        return (_bd, _out)
                    if (_r_cv >= 3
                            and not _has_incomplete_stop(l_st)
                            and not _has_incomplete_stop(r_st)
                            and infer_signedness(node.get("left"), signed_lookup=_sgn_fn) is Signedness.UNSIGNED):
                        _dm_sw = _make_strict_width_fn(global_signal_map, elaborator_inst_map)
                        _dm_iv = eval_interval(
                            node.get("left"),
                            width_lookup=_dm_sw,
                            signed_lookup=lambda _n: infer_signedness(_n, signed_lookup=_sgn_fn),
                            const_map=_safe_param_map(),
                        )
                        if can_simplify_unsigned_div_mod(_dm_iv, _r_cv):
                            _bd = max(0.0, l_d)
                            if op == "/":
                                _opt_d = min(op_fo4(">=", width), op_fo4("/", width))
                                _lbl = "Div (cmp<2C)"
                            else:
                                _opt_d = min(
                                    max(op_fo4(">=", width), op_fo4("-", width)) + fo4_state.MUX_DELAY,
                                    op_fo4("%", width),
                                )
                                _lbl = "Mod (sub<2C)"
                            _out = list(l_st)
                            _out.append(_make_stage(_opt_d, _lbl, bit_width=width, signal=sig))
                            return (_bd + _opt_d, _out)
        if op in ("<<", ">>", "<<<", ">>>"):
            _s_ssa_m = ctx.signed_ssa_memo.setdefault(ctx.ssa_frame_ids[-1], {}) if ctx.ssa_frame_ids else None
            _sgn_fn = _make_signed_lookup(elaborator_inst_map, path_cache=ctx.signed_path_memo, ssa_memo=_s_ssa_m)
            _data_sgn = infer_signedness(node.get("left"), signed_lookup=_sgn_fn)
            _bs_dw = 1 if (not l_const and _is_proven_1b(node.get("left"), elaborator_inst_map)) else width
            _eff_sgn = _data_sgn if (_eff_ctx_signed or (_bs_dw is not None and _bs_dw > 1)) else Signedness.UNSIGNED
            _shift_w = r_w if (not r_const and r_w > 0 and not _r_wdef) else None
            _bs = barrel_shift_delay(
                op, _bs_dw, _shift_w, l_d, r_d, _eff_sgn, mux_delay=fo4_state.MUX_DELAY
            )
            if _bs is not None:
                _bs_tot, _bs_sd, _bs_mode, _bs_pick_r = _bs
                if _bs_pick_r:
                    _bd, _bst = max(0.0, r_d), r_st
                    if _M3_ON: _m3_keep(_m3r); _m3_keepB_from([_m3l, _m3r], _m3r)
                else:
                    _bd, _bst = max(0.0, l_d), l_st
                    if _M3_ON: _m3_keep(_m3l); _m3_keepB_from([_m3l, _m3r], _m3l)
                _sd = round(max(0.0, _bs_tot - _bd), 6)
                _sfx = (
                    " (wire)" if _bs_mode == "wire"
                    else (" (fill)" if _bs_mode == "barrel-fill"
                          else (" (gate)" if _bs_mode == "shift1b-gate" else ""))
                )
                _out = list(_bst)
                _out.append(_make_stage(_sd, f"{_op_label(op)}{_sfx}", bit_width=_bs_dw, signal=sig))
                return (_bd + _sd, _out)
        op_delay = op_fo4(op, width)
        if l_d >= r_d:
            out = list(l_st)
            if _M3_ON: _m3_keep(_m3l); _m3_keepB_from([_m3l, _m3r], _m3l)
        else:
            out = list(r_st)
            if _M3_ON: _m3_keep(_m3r); _m3_keepB_from([_m3l, _m3r], _m3r)
        out.append(_make_stage(op_delay, _op_label(op), bit_width=width, signal=sig))
        return (max(l_d, r_d) + op_delay, out)

    if node.get("operand"):
        op_tok = node.get("operatorToken", {})
        op = get_text_safe(op_tok) if op_tok else (node.get("operator", "") or text)
        operand_expr = node.get("operand", {})
        _uw = operand_expr
        while isinstance(_uw, dict) and _uw.get("kind") == "ParenthesizedExpression":
            _nxt = _uw.get("expression") or _uw.get("expr")
            if not isinstance(_nxt, dict):
                break
            _uw = _nxt
        _is_art_op = (
            isinstance(_uw, dict)
            and _uw.get("kind") in (
                "ArtificialExprSelect", "ArtificialExprMember",
                "InlinedStructReturn", "ArtificialSeqGraph",
                "ArtificialSsaSlot", "ArtificialCoverMax",
            )
        )
        operand_name = "" if _is_art_op else extract_single_name(operand_expr)

        if op in ("|", "&", "^", "~|", "~&", "~^"):
            width = (
                _node_width(_uw, global_signal_map, elaborator_inst_map)
                if _is_art_op
                else get_bit_width_from_elaborator(elaborator_inst_map, operand_name)
            )
            _wu_defaulted = fo4_state._LAST_WIDTH_DEFAULTED[0] if not _is_art_op else fo4_state._LAST_NODE_WIDTH_DEFAULTED[0]
            if width <= 1 and not _is_art_op:
                width = _node_width(operand_expr, global_signal_map, elaborator_inst_map)
                # W18 Family-D collateral (measured on w8r3_probe_prn): when
                # the slice bounds are SYMBOLIC, _node_width falls back to
                # the whole-base conservative upper bound, which used to
                # PREEMPT the R3 funnel's exact per-scope select arithmetic
                # -- red_o billed base 10 (6.0) where [WPrnId-1:5] = 5b
                # (4.5) is the R3b-validated truth. The exact leg died with
                # the D fix because substituted operands stopped carrying
                # the FunctionPort formal name the leg was keyed on. Give
                # the funnel its chance first; the conservative bound
                # stands only where the funnel also dies (never-guess
                # skips stay skips). NAMED LATENT RISK (review leg 1,
                # 2026-08-22, unproven-unreachable through this gate):
                # _r3_apply's trailing-RANGE rule returns the range's
                # ELEMENT COUNT, ignoring inner packed dims; reaching it
                # here needs the direct probe to default on a base whose
                # element width > 1, which the reviewer could not
                # construct. Guard candidate queued (docs sec 42.9).
                if (width > 1 and isinstance(operand_expr, dict)
                        and _part_select_width(operand_expr) == 0
                        and _has_part_select(operand_expr)):
                    _fbw, _fbk = _r3_width_fallback(operand_name, "red")
                    if _fbw:
                        width = _fbw
                        _r3d = fo4_state._DIAG_R3
                        _r3d["red_fixed"] += 1
                        if len(_r3d["samples"]) < 8:
                            _r3d["samples"].append(
                                ("reduction-slice", operand_name, _fbw))
            # W8-W R3 (NUMERIC): the declaration-width fallback fires only
            # where both existing lookups defaulted -- exactly the
            # SUSPECT/UNVERIFIED wire population W-1/W-1b marked. Direction
            # UP by construction (a wire 0.0 becomes a real reduction).
            if width <= 1:
                _fbw, _fbk = _r3_width_fallback(operand_name, "red")
                if _fbw:
                    width = _fbw
                    _r3d = fo4_state._DIAG_R3
                    _r3d["red_fixed"] += 1
                    if _fbk == "bare-unique":
                        _r3d["bare_fixed"] += 1
                    elif _fbk == "member-unique":
                        _r3d["member_fixed"] += 1
                    if len(_r3d["samples"]) < 8:
                        _r3d["samples"].append(
                            ("reduction", operand_name, _fbw))
            # 1-bit operand: `|x[0]`, `&x[0]`, `^x[0]` all degenerate to
            # `x[0]` itself (or its negation for the ~variants). Synth
            # tools peephole this to a wire / inverter, so the reduction
            # gate vanishes. Don't apply the `max(1, ...)`-style floor
            # that used to charge one full 1.5 FO4 level on 1-bit input.
            if width <= 1:
                # (W2-C2 m4/m5 note: the ruled 1-bit floor was NOT applied to
                # reductions -- |x[0] IS a wire, adjudicated at ETA and pinned
                # by the eta_y_* / f1nf_* gates. The DIAG counter sizes the
                # exposure on the real run instead.)
                fo4_state._DIAG_M4M5["reduction_1b_wire"] += 1
                # W8-W1 [WIDTH-UNRESOLVED] (W0, ruled blocking question):
                # reduction cost IS width-dependent, so a DEFAULTED probe
                # here charges 0.0 where log2(w)*1.5 is correct. Classify
                # every wire event by WHY it is 1-bit so a defaulted one
                # cannot hide among the legitimately-1-bit ones. Accounting
                # only -- the ETA-adjudicated wire value is unchanged.
                _psw = _part_select_width(_uw) if isinstance(_uw, dict) else 0
                _obare = bool(operand_name) and ("." not in operand_name.split("[")[0])
                # W8-R1 (ruled): classify by the EVIDENCE that the operand
                # is 1 bit, not by name shape. Before R1 an indexed name was
                # certified "indexed-element" merely for having a bracket,
                # while its width had actually come from _node_width's
                # unflagged default -- a classifier resting on the machinery
                # under suspicion. Only a resolved part-select range or a
                # measured type width now counts as evidence.
                _nw_defaulted = fo4_state._LAST_NODE_WIDTH_DEFAULTED[0]
                if _psw == 1:
                    _rcls = "measured-partsel-1b"
                elif _obare:
                    _rcls = "SUSPECT-bare-name"
                elif _wu_defaulted:
                    _rcls = "SUSPECT-probe-defaulted"
                elif _nw_defaulted:
                    _rcls = "UNVERIFIED-nodewidth-default"
                elif "[" in (operand_name or ""):
                    _rcls = "measured-indexed-element"
                else:
                    _rcls = "measured-declared-1b"
                _wu = fo4_state._DIAG_WIDTH_UNRES
                _wu["red_classes"][_rcls] = _wu["red_classes"].get(_rcls, 0) + 1
                # W8-W R2 dump (opt-in): every defaulted-class reduction
                # event, uncapped, using the ALREADY-computed operand_name.
                if (fo4_state._WIDTH_DUMP is not None
                        and _rcls.startswith(("SUSPECT", "UNVERIFIED"))):
                    _rn = operand_name or ""
                    _rnn, _rnb, _rns = _r2_norm_operand(_rn)
                    fo4_state._WDUMP_RECORDS.append({
                        "class": _rcls,
                        "op": op,
                        "operand": _rnn,
                        "operand_base": _rnb,
                        "select": _rns,
                        "scope": _rnb.rsplit(".", 1)[0] if "." in _rnb else "",
                        "leaf": _rnb.rsplit(".", 1)[-1],
                        "lhs": fo4_state._WDUMP_ENDPOINT[0],
                        "endpoint": fo4_state._WDUMP_ENDPOINT[0],
                        "billed_width": 1,
                        "billed_cost": 0.0,
                        "via": "reduction-wire",
                    })
                if (_rcls.startswith(("SUSPECT", "UNVERIFIED"))
                        and len(_wu["red_samples"]) < 8):
                    _wu["red_samples"].append((_rcls, op, (operand_name or "")[:90]))
                op_delay = 0.0
                label = "Wire"
                width = 1
            else:
                layers = _log2_ceil(width)
                op_delay = layers * 1.5
                label = f"Reduction {_op_label(op)}"
        elif op == "!":
            # M2 (W2-C2, ruled): !wide is ~(|wide) -- bill the OR-reduction
            # tree (the final inversion folds into the last NOR row). Only
            # w>1 triggers; 1-bit ! keeps its old costing.
            if _is_art_op:
                width = _node_width(_uw, global_signal_map, elaborator_inst_map)
            else:
                width = get_bit_width_from_elaborator(elaborator_inst_map, operand_name)
                if width <= 1:
                    width = _node_width(operand_expr, global_signal_map, elaborator_inst_map)
            if width > 1:
                fo4_state._DIAG_M2[0] += 1
                layers = _log2_ceil(width)
                op_delay = layers * 1.5
                label = f"Reduction {_op_label(op)}"
            else:
                op_delay = op_fo4(op, 1)
                width = None
                label = f"Unary {_op_label(op)}"
        else:
            op_delay = op_fo4(op, 1)
            width = None
            label = f"Unary {_op_label(op)}"

        d, st = calculate_tree_delay(
            operand_expr, ctx, _depth + 1,
            _ctx_signed=(_eff_ctx_signed if op in ("~", "+", "-") else False),
        )
        sig = LazySignal(_sig_unary, op, operand_expr)
        if _is_const_only(st):
            return (0.0, [_make_stage(0.0, "Const/Param", signal=sig)])
        out = list(st)
        out.append(_make_stage(op_delay, label, bit_width=width, signal=sig))
        return (d + op_delay, out)

    _gk = node.get("kind", "")
    if isinstance(_gk, str) and _gk.endswith("Expression"):
        # m8 (log-once per kind): an *Expression kind reached the GENERIC
        # children-walk -- its OWN logic (e.g. `inside`, streaming concat) is
        # billed 0.0 while only its operands are walked (under-count risk).
        if _gk not in fo4_state._GENERIC_EXPR_KINDS_SEEN:
            fo4_state._GENERIC_EXPR_KINDS_SEEN.add(_gk)
            logging.getLogger(__name__).warning(
                "[GENERIC-WALK] unhandled expression kind %r bills 0.0 for its "
                "own logic (operands still walked)", _gk)

    worst_d, worst_st = -1.0, []
    # Keys that hold delimiter / punctuation tokens. Walking them
    # produces a Passthrough fallback whose `signal` shows the bare
    # `{`, `(`, `,`, `;`, etc. -- which then wins the worst_st slot
    # against real-operand Startpoints (also delay=0), polluting the
    # path display with garbage. Skip them; they carry no semantic
    # information for the delay model.
    _SKIP_TOKEN_KEYS = (
        "left", "right", "operand", "kind", "operator", "operatorToken",
        "openBrace", "closeBrace", "openParen", "closeParen",
        "openBracket", "closeBracket", "semicolon", "comma", "colon",
        "endcase", "endmodule", "endfunction", "keyword", "caseKeyword",
        "endCaseKeyword", "uniqueOrPriority", "attributes", "trivia",
    )
    if _M3_ON: _m3w = None; _m3ix = []
    for key, val in node.items():
        if key in _SKIP_TOKEN_KEYS: continue
        if isinstance(val, dict):
            d, st = calculate_tree_delay(val, ctx, _depth + 1)
            if _M3_ON: _m3ix.append(_m3_kid())
            if d > worst_d:
                worst_d, worst_st = d, st
                if _M3_ON: _m3w = _m3_kid()
        elif isinstance(val, list):
            for item in val:
                if isinstance(item, dict) and item.get("kind") not in ("Comma", "Token"):
                    d, st = calculate_tree_delay(item, ctx, _depth + 1)
                    if _M3_ON: _m3ix.append(_m3_kid())
                    if d > worst_d:
                        worst_d, worst_st = d, st
                        if _M3_ON: _m3w = _m3_kid()
    if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)

    if not worst_st:
        # Defensive: a Passthrough whose signal text looks like a real
        # hierarchical name (`mod.sig` or similar) almost certainly means
        # the walker bottomed out on an unrecognised but identifier-like
        # node. Render as a Startpoint so the path remains semantically
        # interpretable; the bare-token text path is gone now that the
        # token-skip list above catches the common offenders.
        signal_text = text or "[unwalked]"
        op_label = "Startpoint" if signal_text and not any(
            c in signal_text for c in "{}(),:;") else "Passthrough"
        worst_st = [_make_stage(0.0, op_label, signal=signal_text)]
    return (max(0.0, worst_d), worst_st)

# ---------------------------------------------------------------------------
# Lazy-splice composition (P2 walk-only-selected, lazy variant).
#
# Generate-nested instance sites are NOT composed at hierarchy-build time.
# Composing them eagerly registers every such site's module internals into
# global_signal_map -- on a real design that multiplies utility-module
# internals across tens of thousands of sites (observed 7071 -> 84316 signals)
# and turns child-internal signals into report endpoints. Instead:
#   - build_hybrid_hierarchy registers the site's PortCrossings as usual but
#     DEFERS the recursive composition, parking the exact recursion args in
#     fo4_state._LAZY_SITES keyed by the child instance path;
#   - when calculate_tree_delay first touches a signal underneath a deferred
#     site (identifier lookup miss), _lazy_splice_for composes that one site
#     by invoking the SAME build_hybrid_hierarchy call that eager composition
#     would have made -- so spliced values are identical to eager values --
#     then the lookup is retried;
#   - sites whose every elaborated occurrence is an UninstantiatedDef
#     (globally-unselected generate branch, per fo4_state._SITE_OCC) are parked as None:
#     never composed, the port stays a leaf/startpoint exactly as in the
#     pre-descent baseline. This also stops the unselected-branch cone from
#     leaking into real wires through the output PortCrossing + mux merge.
# Because the delay loop's `roots` snapshot is taken before tracing, spliced
# child-internal keys never become report endpoints.
fo4_state._LAZY_SITES = {}   # child instance path -> build_hybrid_hierarchy args, or None (blocked)
fo4_state._SITE_OCC = {}     # (parent def name, child inst name) -> [n_concrete, n_uninstantiated]
# Defs reachable WITHOUT generate descent (the pre-descent baseline rule).
# Lazy deferral applies ONLY to types outside this set -- i.e. exactly the
# defs that generate descent newly admits. Sites of plain-reachable types
# keep the baseline's eager composition (including its endpoint set: e.g. a
# flop _dpin inside a generate-nested instance of a plain-reachable module
# was a report root at baseline and must stay one). This makes lazy-splice
# strictly additive over the baseline universe.
fo4_state._PLAIN_REACHABLE = set()



def _decl_node_width(n):
    """Return declared packed bit-width stamped on AST dict `n`, or 0 when absent/unresolved."""
    if not isinstance(n, dict):
        return 0
    dw = n.get("__decl_width")
    if isinstance(dw, int) and not isinstance(dw, bool) and dw > 0:
        return dw
    dt = n.get("__decl_type")
    if isinstance(dt, tuple) and len(dt) == 3:
        mod, tname, mult = dt
        tw = _r3_type_width(tname, mod)
        if isinstance(tw, int) and tw > 0 and isinstance(mult, int) and mult > 0:
            return tw * mult
    return 0


def _decl_field_width(n, m_tag):
    """Resolve bit-width of dotted field `m_tag` from `__decl_type` via _R3_TYPES, else 0."""
    if not m_tag or not isinstance(n, dict):
        return 0
    dt = n.get("__decl_type")
    if not (isinstance(dt, tuple) and len(dt) == 3):
        return 0
    mod, tname, _ = dt
    cur_t = _r3_lookup_type(tname, mod)
    if cur_t is None:
        return 0
    segs = [s for s in m_tag.split(".") if s]
    for idx, seg in enumerate(segs):
        if cur_t is None or cur_t.get("k") not in ("struct", "union"):
            return 0
        me = (cur_t.get("members") or {}).get(seg)
        if me is None:
            return 0
        if idx == len(segs) - 1:
            mw = _r3_entry_width(me, mod)
            return mw if isinstance(mw, int) and mw > 0 else 0
        _, upd, next_tn = me
        if upd > 0 or not next_tn:
            return 0
        cur_t = _r3_lookup_type(next_tn, mod)
    return 0


def _decl_field_select_width(n, m_tag, n_sels):
    """Resolve bit-width of indexed member `m_tag[...]` after peeling `n_sels` dims, else 0."""
    if not m_tag or n_sels <= 0 or not isinstance(n, dict):
        return 0
    dt = n.get("__decl_type")
    if not (isinstance(dt, tuple) and len(dt) == 3):
        return 0
    mod, tname, _ = dt
    cur_t = _r3_lookup_type(tname, mod)
    if cur_t is None:
        return 0
    segs = [s for s in m_tag.split(".") if s]
    for idx, seg in enumerate(segs):
        if cur_t is None or cur_t.get("k") not in ("struct", "union"):
            return 0
        me = (cur_t.get("members") or {}).get(seg)
        if me is None:
            return 0
        dims, upd, next_tn = me
        if idx == len(segs) - 1:
            if dims is None or upd > 0:
                return 0
            all_dims = list(dims)
            cur_tn = next_tn
            _d = 0
            while cur_tn and _d < 8:
                nt = _r3_lookup_type(cur_tn, mod)
                if nt is None or nt.get("k") != "alias":
                    break
                if nt.get("dims") is None or nt.get("upd"):
                    return 0
                all_dims.extend(nt.get("dims") or ())
                cur_tn = nt.get("base")
                _d += 1
            if n_sels <= len(all_dims):
                rem_w = 1
                if cur_tn:
                    tw = _r3_type_width(cur_tn, mod)
                    if not (isinstance(tw, int) and tw > 0):
                        return 0
                    rem_w = tw
                for dm in all_dims[n_sels:]:
                    rem_w *= dm
                return rem_w if rem_w > 0 else 0
            return 1
        if upd > 0 or not next_tn:
            return 0
        cur_t = _r3_lookup_type(next_tn, mod)
    return 0


def _member_width_from_expr(expr, m_tag, elaborator_inst_map, bare_fallback=True):
    """Resolve bit width of dotted member `m_tag` on `expr` via elaborated symbol types.

    Returns exact bitWidth >= 1 (including 1 for 1-bit fields) on elaborated hit,
    or 0 when unknown (never falling back to the parent struct's full width)."""
    if not m_tag or not isinstance(expr, dict):
        return 0
    _LEAF_KINDS = frozenset((
        "IdentifierName", "IdentifierSelectName", "MemberAccessExpression",
        "ElementSelectExpression", "ElementSelect", "ScopedName",
    ))
    _SKIP_KEYS = frozenset((
        "kind", "operator", "operatorToken", "attributes", "type",
        "selector", "selectors", "selects", "predicate", "conditions", "condition",
        "name", "key", "port", "port_name",
    ))
    first_nm = ""
    stack = [expr]
    seen = set()
    while stack:
        cur = stack.pop()
        if not isinstance(cur, dict):
            continue
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        if cur.get("kind", "") in _LEAF_KINDS:
            nm = get_node_name(cur)
            if nm:
                first_nm = nm
                break
            continue
        children = []
        for kk, vv in cur.items():
            if kk in _SKIP_KEYS:
                continue
            if isinstance(vv, dict):
                children.append(vv)
            elif isinstance(vv, list):
                for it in vv:
                    if isinstance(it, dict):
                        children.append(it)
        for ch in reversed(children):
            stack.append(ch)
    if first_nm and elaborator_inst_map:
        cleaned, nesting, _saw_rng = strip_top_level_brackets(first_nm)
        if _saw_rng:
            nesting = -1
        parts = cleaned.split(".")
        if nesting >= 0 and len(parts) >= 2:
            for split_at in range(len(parts) - 1, 0, -1):
                inst_path = ".".join(parts[:split_at])
                mem_path = parts[split_at:]
                body = elaborator_inst_map.get(inst_path)
                if body is None:
                    body = fo4_state._PSIG_WIDTH_BODIES.get(inst_path)
                if body is None:
                    continue
                try:
                    sym = body.find(mem_path[0])
                    if sym is None:
                        continue
                    t = getattr(sym, "type", None)
                    if t is None:
                        continue
                    rem = nesting
                    for seg in mem_path[1:]:
                        ct = getattr(t, "canonicalType", t)
                        while getattr(ct, "isPackedArray", False) or getattr(ct, "isUnpackedArray", False):
                            if rem <= 0:
                                break
                            elem = getattr(ct, "arrayElementType", None) or getattr(ct, "elementType", None)
                            if elem is None:
                                break
                            t = elem
                            ct = getattr(t, "canonicalType", t)
                            rem -= 1
                        fld = ct.find(seg) if hasattr(ct, "find") else None
                        if fld is None:
                            t = None
                            break
                        t = getattr(fld, "type", None)
                        if t is None:
                            break
                    if t is not None:
                        ct = getattr(t, "canonicalType", t)
                        while rem > 0 and (getattr(ct, "isPackedArray", False) or getattr(ct, "isUnpackedArray", False)):
                            elem = getattr(ct, "arrayElementType", None) or getattr(ct, "elementType", None)
                            if elem is None:
                                break
                            t = elem
                            ct = getattr(t, "canonicalType", t)
                            rem -= 1
                        for seg in m_tag.split("."):
                            if not seg:
                                continue
                            ct = getattr(t, "canonicalType", t)
                            fld = ct.find(seg) if hasattr(ct, "find") else None
                            if fld is None:
                                t = None
                                break
                            t = getattr(fld, "type", None)
                            if t is None:
                                break
                        if t is not None:
                            bw = getattr(t, "bitWidth", 0)
                            if isinstance(bw, int) and bw >= 1:
                                return bw
                except Exception:
                    continue
    if bare_fallback and get_bit_width_from_elaborator is not None:
        w = get_bit_width_from_elaborator(elaborator_inst_map, m_tag.rsplit(".", 1)[-1])
        if isinstance(w, int) and w > 1:
            return w
    return 0


# Expression kinds whose RESULT is intrinsically 1-bit, regardless of
# operand width. Without this short-circuit, an operand like `(x == y)`
# inside an `&& / ||` tree reported its OPERAND width (8 for an 8-bit
# comparison), which silently disabled the all-1-bit bitwise fast
# path and billed the entire tree at the logical 1.5 FO4/layer rate.
_NW_ONE_BIT_RESULT_KINDS = frozenset((
    "EqualityExpression", "InequalityExpression",
    "CaseEqualityExpression", "CaseInequalityExpression",
    "WildcardEqualityExpression", "WildcardInequalityExpression",
    "LessThanExpression", "GreaterThanExpression",
    "LessThanEqualExpression", "GreaterThanEqualExpression",
    "LogicalAndExpression", "LogicalOrExpression",
    "LogicalImplicationExpression", "LogicalEquivalenceExpression",
    "UnaryLogicalNotExpression",
    "UnaryBitwiseAndExpression", "UnaryBitwiseOrExpression",
    "UnaryBitwiseXorExpression", "UnaryBitwiseNandExpression",
    "UnaryBitwiseNorExpression", "UnaryBitwiseXnorExpression",
))
_NW_ONE_BIT_BINARY_OPS = frozenset(("==", "!=", "===", "!==",
                                    "<", ">", "<=", ">=", "&&", "||",
                                    "->", "<->"))
_NW_ONE_BIT_UNARY_OPS = frozenset(("!", "|", "&", "^", "~|", "~&", "~^", "^~"))
_NW_SHIFT_KINDS = frozenset((
    "LogicalShiftLeftExpression", "LogicalShiftRightExpression",
    "ArithmeticShiftLeftExpression", "ArithmeticShiftRightExpression",
))
_NW_SHIFT_OPS = frozenset(("<<", ">>", "<<<", ">>>"))
_NW_SKIP_META_KEYS = frozenset((
    "kind", "operator", "operatorToken", "type", "attributes",
    "trivia", "openBrace", "closeBrace", "openParen", "closeParen",
    "openBracket", "closeBracket", "comma", "question", "colon",
    "semicolon", "dot",
))
_NW_SIG_LEAF_KINDS = frozenset((
    "IdentifierName", "IdentifierSelectName", "MemberAccessExpression",
    "ElementSelectExpression", "ElementSelect", "ScopedName",
))
_NW_SIG_SKIP_KEYS = frozenset((
    "kind", "operator", "operatorToken", "attributes", "type",
    "selector", "name", "key", "port", "port_name",
))


def _node_width(node, global_signal_map, elaborator_inst_map):
    """Best-effort width of an expression node by probing operand signal names.

    Cached by id(node): the result is a pure function of the AST subtree shape
    and the (per-run-constant) elaborator state, so memoising by id is safe
    for the lifetime of a delay-calc pass."""
    _is_ssa_slot = isinstance(node, dict) and node.get("kind") == "ArtificialSsaSlot"
    _wsig = fo4_state._SSA_WIDTH_SIG[-1] if fo4_state._SSA_WIDTH_SIG else 0
    nid = id(node)
    if _wsig != 0 and not _is_ssa_slot:
        _cm = fo4_state._NODE_MUX_CACHE.get(nid)
        if _cm is not None and _cm[0] is node and not _cm[1]:
            _wsig = 0
    _wkey = nid if _wsig == 0 else (nid, _wsig)
    if not _is_ssa_slot:
        cached = fo4_state._NODE_WIDTH_CACHE.get(_wkey)
        if cached is not None: return cached
    # W22 A1 (log-only instrument): a real (first-visit) width probe.
    fo4_state._W22["width_probes"] += 1
    if isinstance(node, dict) and node.get("kind", "") in _NW_ONE_BIT_RESULT_KINDS:
        fo4_state._LAST_NODE_WIDTH_DEFAULTED[0] = False
        if _wsig == 0 or len(fo4_state._NODE_WIDTH_CACHE) < 65536:
            fo4_state._NODE_WIDTH_CACHE[_wkey] = 1
        return 1
    _nw_nk = None
    elab_id = id(elaborator_inst_map)
    if (not _is_ssa_slot and not fo4_state._SSA_WIDTH_STACK
            and fo4_state._WIDTH_DUMP is None and isinstance(node, dict)
            and not any(k.startswith("__") for k in node)):
        _nk = node.get("kind", "")
        if _nk == "IdentifierName":
            _id_d = node.get("identifier")
            _nm = _id_d.get("text", "") if isinstance(_id_d, dict) else ""
            if _nm:
                _nw_nk = ("I", _nm, elab_id, fo4_state._W1_GENERATION[0], fo4_state._R3_SCOPE[0], _wsig)
        elif _nk == "IdentifierSelectName":
            _sels = node.get("selectors")
            if (isinstance(_sels, list) and len(_sels) == 1
                    and isinstance(_sels[0], dict) and _sels[0].get("kind") == "ElementSelect"):
                _sel = _sels[0].get("selector")
                if isinstance(_sel, dict) and _sel.get("kind") == "BitSelect":
                    _expr = _sel.get("expr")
                    if isinstance(_expr, dict) and _expr.get("kind") == "IntegerLiteralExpression":
                        _id_d = node.get("identifier")
                        _lit_d = _expr.get("literal")
                        _bnm = _id_d.get("text", "") if isinstance(_id_d, dict) else ""
                        _itxt = _lit_d.get("text", "") if isinstance(_lit_d, dict) else ""
                        if _bnm and _itxt:
                            _nw_nk = ("B", _bnm, _itxt, elab_id, fo4_state._W1_GENERATION[0], fo4_state._R3_SCOPE[0], _wsig)
        if _nw_nk is not None:
            _nwc = fo4_state._NODE_NAME_WIDTH_CACHE.get(_nw_nk)
            if _nwc is not None:
                _res_w, _was_def = _nwc
                fo4_state._LAST_NODE_WIDTH_DEFAULTED[0] = _was_def
                if _wsig == 0 or len(fo4_state._NODE_WIDTH_CACHE) < 65536:
                    fo4_state._NODE_WIDTH_CACHE[_wkey] = _res_w
                return _res_w

    _ONE_BIT_RESULT_KINDS = _NW_ONE_BIT_RESULT_KINDS
    _ONE_BIT_BINARY_OPS = _NW_ONE_BIT_BINARY_OPS
    _ONE_BIT_UNARY_OPS = _NW_ONE_BIT_UNARY_OPS
    _SHIFT_KINDS = _NW_SHIFT_KINDS
    _SHIFT_OPS = _NW_SHIFT_OPS
    _SKIP_META_KEYS = _NW_SKIP_META_KEYS
    _SIG_LEAF_KINDS = _NW_SIG_LEAF_KINDS
    _SIG_SKIP_KEYS = _NW_SIG_SKIP_KEYS
    mux_memo = fo4_state._NODE_MUX_CACHE
    ws_memo = fo4_state._NODE_WIDE_SIG_CACHE
    p_memo = fo4_state._NODE_PROBE_CACHE

    def _contains_mux_expr(root):
        if not isinstance(root, (dict, list)):
            return False
        rid = id(root)
        cached_m = mux_memo.get(rid)
        if cached_m is not None and cached_m[0] is root:
            return cached_m[1]
        frames = [(0, root)]
        in_progress = set()
        val_stack = []
        cycle_flags = []
        while frames:
            st, cur = frames.pop()
            if st == 0:
                cid = id(cur)
                cm = mux_memo.get(cid)
                if cm is not None and cm[0] is cur:
                    val_stack.append(cm[1])
                    continue
                if cid in in_progress:
                    val_stack.append(False)
                    if cycle_flags:
                        cycle_flags[-1] = True
                    continue
                in_progress.add(cid)
                cycle_flags.append(False)
                if isinstance(cur, dict):
                    if cur.get("kind", "") in (
                        "ConditionalExpression", "ArtificialMux",
                        "ArtificialCoverMax", "InlinedStructReturn",
                        "ArtificialSeqGraph", "ArtificialSsaSlot",
                        "ArtificialExprMember",
                    ):
                        in_progress.discard(cid)
                        cycle_flags.pop()
                        mux_memo[cid] = (cur, True)
                        val_stack.append(True)
                        continue
                    children = [
                        vv for kk, vv in cur.items()
                        if kk not in _SKIP_META_KEYS and isinstance(vv, (dict, list))
                    ]
                else:
                    children = [it for it in cur if isinstance(it, (dict, list))]
                frames.append((1, (cid, cur, len(children))))
                for ch in reversed(children):
                    frames.append((0, ch))
            else:
                cid, cur, n_ch = cur
                in_progress.discard(cid)
                hit_cycle = cycle_flags.pop()
                if hit_cycle and cycle_flags:
                    cycle_flags[-1] = True
                if n_ch:
                    vals = val_stack[len(val_stack) - n_ch:]
                    del val_stack[len(val_stack) - n_ch:]
                    found = any(vals)
                else:
                    found = False
                if not hit_cycle or found:
                    mux_memo[cid] = (cur, found)
                val_stack.append(found)
        return bool(val_stack and val_stack[-1])

    def _first_wide_sig(root):
        if not isinstance(root, dict):
            return 0
        gen0 = fo4_state._W1_GENERATION[0]
        rk = (id(root), elab_id, gen0)
        cached_r = ws_memo.get(rk)
        if cached_r is not None and cached_r[0] is root and cached_r[1] is elaborator_inst_map:
            return cached_r[2]
        in_progress = set()
        frames = [(0, root)]
        val_stack = []
        cycle_flags = []
        while frames:
            st, cur = frames.pop()
            if st == 0:
                if not isinstance(cur, dict):
                    val_stack.append(0)
                    continue
                cid = id(cur)
                gen_entry = fo4_state._W1_GENERATION[0]
                ck = (cid, elab_id, gen_entry)
                cm = ws_memo.get(ck)
                if cm is not None and cm[0] is cur and cm[1] is elaborator_inst_map:
                    val_stack.append(cm[2])
                    continue
                if cid in in_progress:
                    val_stack.append(0)
                    if cycle_flags:
                        cycle_flags[-1] = True
                    continue
                if cur.get("kind", "") in _SIG_LEAF_KINDS:
                    nm = get_node_name(cur)
                    w = get_bit_width_from_elaborator(elaborator_inst_map, nm) if nm else 0
                    if w <= 1 and nm:
                        w = _gen_mangled_r3_width(nm, elaborator_inst_map)
                    res = w if w > 1 else 0
                    if fo4_state._W1_GENERATION[0] == gen_entry:
                        ws_memo[(cid, elab_id, gen_entry)] = (cur, elaborator_inst_map, res)
                    val_stack.append(res)
                    continue
                children = []
                for kk, vv in cur.items():
                    if kk in _SIG_SKIP_KEYS:
                        continue
                    if isinstance(vv, dict):
                        children.append(vv)
                    elif isinstance(vv, list):
                        for it in vv:
                            if isinstance(it, dict):
                                children.append(it)
                if not children:
                    if fo4_state._W1_GENERATION[0] == gen_entry:
                        ws_memo[ck] = (cur, elaborator_inst_map, 0)
                    val_stack.append(0)
                    continue
                in_progress.add(cid)
                cycle_flags.append(False)
                frames.append((1, (cid, cur, children, 1, gen_entry)))
                frames.append((0, children[0]))
            else:
                cid, cur, children, nxt, gen_entry = cur
                v = val_stack.pop()
                if v > 1:
                    in_progress.discard(cid)
                    cycle_flags.pop()
                    if fo4_state._W1_GENERATION[0] == gen_entry:
                        ws_memo[(cid, elab_id, gen_entry)] = (cur, elaborator_inst_map, v)
                    val_stack.append(v)
                    continue
                if nxt < len(children):
                    frames.append((1, (cid, cur, children, nxt + 1, gen_entry)))
                    frames.append((0, children[nxt]))
                else:
                    in_progress.discard(cid)
                    hit_cycle = cycle_flags.pop()
                    if hit_cycle and cycle_flags:
                        cycle_flags[-1] = True
                    if not hit_cycle and fo4_state._W1_GENERATION[0] == gen_entry:
                        ws_memo[(cid, elab_id, gen_entry)] = (cur, elaborator_inst_map, 0)
                    val_stack.append(0)
        return val_stack[-1] if val_stack else 0

    p_active = set()
    p_cycles = []

    def probe(n):
        if not isinstance(n, dict):
            return 0
        if n.get("kind") == "ArtificialSsaSlot":
            _sid = (n.get("slot_tag") or {}).get("text", "")
            for _wenv in reversed(fo4_state._SSA_WIDTH_STACK):
                if _sid in _wenv:
                    return max(_decl_node_width(n), _wenv[_sid])
            return _decl_node_width(n)
        pnid = id(n)
        gen_entry = fo4_state._W1_GENERATION[0]
        _p_wsig = fo4_state._SSA_WIDTH_SIG[-1] if fo4_state._SSA_WIDTH_SIG else 0
        if _p_wsig != 0 and not _contains_mux_expr(n):
            _p_wsig = 0
        pk = (pnid, elab_id, gen_entry) if _p_wsig == 0 else (pnid, elab_id, gen_entry, _p_wsig)
        cached_p = p_memo.get(pk)
        if cached_p is not None and cached_p[0] is n and cached_p[1] is elaborator_inst_map:
            return cached_p[2]
        if pnid in p_active:
            if p_cycles:
                p_cycles[-1] = True
            return 0
        p_active.add(pnid)
        p_cycles.append(False)
        try:
            res = _probe_body(n)
        finally:
            p_active.discard(pnid)
            hit_c = p_cycles.pop()
        if hit_c and p_cycles:
            p_cycles[-1] = True
        if (not hit_c and fo4_state._W1_GENERATION[0] == gen_entry
                and (_p_wsig == 0 or len(p_memo) < 65536)):
            p_memo[pk] = (n, elaborator_inst_map, res)
        return res

    def _probe_body(n):
        kind = n.get("kind", "")
        # Unwrap parens / casts before kind-matching so `(x == y)` or
        # `1'(x == y)` still register as 1-bit-result expressions.
        if kind == "ParenthesizedExpression":
            inner = n.get("expression") or n.get("expr") or {}
            return probe(inner) if isinstance(inner, dict) else 0
        if kind == "CastExpression":
            inner = n.get("expression") or n.get("expr") or n.get("right") or {}
            return probe(inner) if isinstance(inner, dict) else 0
        if kind == "SignedCastExpression":
            inner = n.get("inner") or n.get("expression") or n.get("expr") or {}
            return probe(inner) if isinstance(inner, dict) else 0
        if kind == "InvocationExpression":
            _sfn = _extract_sys_name(n.get("left"))
            if _sfn in ("$onehot", "$onehot0"):
                return 1
            if _sfn in ("$clog2", "$bits", "$countones"):
                return 32
        if kind == "ArtificialSeqGraph":
            _wmap = {}
            _parent_wsig = fo4_state._SSA_WIDTH_SIG[-1] if fo4_state._SSA_WIDTH_SIG else 0
            _fnarg_w = []
            fo4_state._SSA_WIDTH_STACK.append(_wmap)
            fo4_state._SSA_WIDTH_SIG.append(_parent_wsig)
            try:
                for _bnd in (n.get("bindings") or ()):
                    if not isinstance(_bnd, dict):
                        continue
                    _sid = (_bnd.get("slot_tag") or {}).get("text", "")
                    if _sid:
                        _bw = max(_decl_node_width(_bnd), probe(_bnd.get("expr")))
                        _wmap[_sid] = _bw
                        if _sid.startswith("__fnarg_"):
                            _fnarg_w.append((_sid, _bw))
                            _ssa_width_sig_update(_parent_wsig, tuple(_fnarg_w))
                return max(_decl_node_width(n), probe(n.get("result")))
            finally:
                fo4_state._SSA_WIDTH_SIG.pop()
                fo4_state._SSA_WIDTH_STACK.pop()
        if kind == "ArtificialSsaSlot":
            _sid = (n.get("slot_tag") or {}).get("text", "")
            for _wenv in reversed(fo4_state._SSA_WIDTH_STACK):
                if _sid in _wenv:
                    return max(_decl_node_width(n), _wenv[_sid])
            return _decl_node_width(n)
        if kind == "ConditionalExpression":
            return max(_decl_node_width(n), probe(n.get("left")), probe(n.get("right")))
        if kind == "ArtificialMux":
            best = _decl_node_width(n)
            for b in n.get("branches") or ():
                bw = probe(b)
                if bw > best:
                    best = bw
            return best
        if kind == "ArtificialCoverMax":
            return max(_decl_node_width(n), max((probe(b) for b in (n.get("arms") or ())), default=0))
        if kind == "InlinedStructReturn":
            dw = _decl_node_width(n)
            if dw > 0:
                return dw
            best = 0
            if isinstance(n.get("base_expr"), dict):
                best = max(best, probe(n.get("base_expr")))
            for fv in (n.get("fields") or {}).values():
                fw = probe(fv)
                if fw > best:
                    best = fw
            return best
        if kind == "ArtificialDynWriteSel":
            return probe(n.get("expr"))
        if kind == "ArtificialExprSelect":
            arr_dims = n.get("__array_dims") or 0
            sels = n.get("selectors") or ()
            if not sels:
                return probe(n.get("expr"))
            if arr_dims > 0 and len(sels) > arr_dims:
                tail = {"kind": "ArtificialExprSelect", "selectors": sels[arr_dims:]}
                ps_w = _part_select_width(tail)
                if ps_w > 0:
                    return ps_w
                if _has_part_select(tail):
                    return probe(n.get("expr"))
                return 1
            if arr_dims > 0 or (isinstance(n.get("__mux_width"), int) and n["__mux_width"] > 1):
                return probe(n.get("expr"))
            ps_w = _part_select_width(n)
            if ps_w > 0:
                return ps_w
            if _has_part_select(n):
                return probe(n.get("expr"))
            return 1
        if kind == "ArtificialExprMember":
            ps_w = _part_select_width(n)
            if ps_w > 0:
                return ps_w
            m_tag = (n.get("member_tag") or {}).get("text", "")
            if n.get("selectors"):
                if _has_part_select(n):
                    mw = (
                        (_member_width_from_expr(n.get("expr"), m_tag, elaborator_inst_map, bare_fallback=False) if m_tag else 0)
                        or _decl_field_width(n, m_tag)
                        or (_member_width_from_expr(n.get("expr"), m_tag, elaborator_inst_map, bare_fallback=True) if m_tag else 0)
                    )
                    return mw if mw > 0 else probe(n.get("expr"))
                if m_tag:
                    _sw = _decl_field_select_width(n, m_tag, len(n["selectors"]))
                    if _sw > 0:
                        return _sw
                return 1
            if m_tag:
                mw = (
                    _member_width_from_expr(n.get("expr"), m_tag, elaborator_inst_map, bare_fallback=False)
                    or _decl_field_width(n, m_tag)
                    or _member_width_from_expr(n.get("expr"), m_tag, elaborator_inst_map, bare_fallback=True)
                )
                return mw if mw > 0 else probe(n.get("expr"))
            return probe(n.get("expr"))
        # 1-bit-result short-circuit: comparisons, logical ops, and unary
        # reductions all produce a single-bit result no matter how wide
        # their operands are. Use AST kind first, then fall back to the
        # operator token so kinds slang renames in future versions still
        # match.
        if kind in _ONE_BIT_RESULT_KINDS:
            return 1
        op_tok = n.get("operatorToken", {})
        op_text = (op_tok.get("text", "") if isinstance(op_tok, dict) else "").strip()
        if op_text:
            if n.get("left") is not None and n.get("right") is not None:
                if op_text in _ONE_BIT_BINARY_OPS:
                    return 1
            elif n.get("operand") is not None:
                if op_text in _ONE_BIT_UNARY_OPS:
                    return 1
        # ConcatenationExpression: sum widths of inner expressions
        if kind == "ConcatenationExpression":
            total = 0
            for k, v in n.items():
                if k in ("kind", "operator", "operatorToken", "type", "attributes",
                         "openBrace", "closeBrace", "comma"): continue
                items = v if isinstance(v, list) else [v] if isinstance(v, dict) else []
                for it in items:
                    if isinstance(it, dict):
                        total += probe(it)
            return total
        # Sized integer literal: extract bit-width from "3'b0", "4'd4"
        if kind == "IntegerLiteralExpression":
            lit = n.get("literal", {})
            text = (lit.get("text", "") if isinstance(lit, dict) else "").strip()
            if "'" in text:
                try: return int(text.split("'")[0])
                except Exception: return 0
            return 0
        if kind == "IntegerVectorExpression":
            sz = n.get("size", {})
            sz_text = (sz.get("text", "") if isinstance(sz, dict) else "").strip()
            try: return int(sz_text)
            except Exception: return 0
        # ScopedName(LEFT, RIGHT) and MemberAccessExpression are
        # semantically `LEFT.RIGHT` -- the WIDTH is the RIGHT member's
        # field width, NOT LEFT's struct/array width. Probe the full
        # hierarchical name first; if the elaborator can't drill (e.g.
        # the array's enclosing instance isn't in elaborator_inst_map),
        # try the RIGHT identifier on its own (works when RIGHT is a
        # uniquely-named signal). DON'T fall through to the generic
        # n.items() walker -- that probes LEFT (the struct/array) on
        # its own and gets the parent's full width (102b / 232b
        # depending on the struct), which is the exact mis-report the
        # WIDTH-DIAG flagged on real design.
        if kind in ("ScopedName", "MemberAccessExpression"):
            full_name = ""
            for nm in extract_signals(n):
                full_name = nm
                break
            if full_name:
                w = get_bit_width_from_elaborator(elaborator_inst_map, full_name)
                if w > 1: return w
            right = n.get("right") or n.get("name") or n.get("member")
            if isinstance(right, dict):
                right_name = extract_single_name(right)
                if right_name:
                    w = get_bit_width_from_elaborator(elaborator_inst_map, right_name)
                    if w > 1: return w
            # Drill failed entirely. Return 0 -> _node_width caller
            # treats as 1, a safer pessimistic value than the LEFT's
            # struct-level width. Bit-level under-charge is preferable
            # to charging an N-bit struct compare delay on a 7-bit
            # field.
            return 0

        # IdentifierSelectName / ElementSelectExpression: probe the base via
        # extract_signals (which already handles array-element width unwrap).
        # Do NOT recurse into selector children -- those are index expressions,
        # not the data path, and walking them mis-reports the operand width
        # (e.g. i[ADDR_W-1:0] would inherit ADDR_W's int-32 type).
        if kind in ("IdentifierSelectName", "ElementSelectExpression"):
            # Part-select range: arr[hi:lo] -> width = abs(hi-lo)+1. Must run
            # before the elaborator drill, which would strip the [hi:lo] group
            # as if it were a single-element select.
            ps_w = _part_select_width(n)
            if ps_w > 0: return ps_w
            # Bounds couldn't resolve (e.g. genvar-driven `arr[N:N-g_rdy]`):
            # fall back to the parent base signal's width as a conservative
            # upper bound, so reduction operators are sized to the slice's
            # maximum possible width rather than 1b.
            if _has_part_select(n):
                for nm in extract_signals(n):
                    base = nm.split('[')[0] if '[' in nm else nm
                    w = get_bit_width_from_elaborator(elaborator_inst_map, base)
                    if w <= 1 and base:
                        w = _gen_mangled_r3_width(base, elaborator_inst_map)
                    if w > 1: return w
            for nm in extract_signals(n):
                w = get_bit_width_from_elaborator(elaborator_inst_map, nm)
                if w <= 1 and nm:
                    w = _gen_mangled_r3_width(nm, elaborator_inst_map)
                if w > 1: return w
            return 0
        if kind == "IdentifierName":
            best = _decl_node_width(n)
            for nm in extract_signals(n):
                w = get_bit_width_from_elaborator(elaborator_inst_map, nm)
                if w <= 1 and nm:
                    w = _gen_mangled_r3_width(nm, elaborator_inst_map)
                if w > best: best = w
            return best if best > 1 else 0
        if _contains_mux_expr(n):
            if (kind in _SHIFT_KINDS
                    or (op_text in _SHIFT_OPS and n.get("left") is not None and n.get("right") is not None)):
                return max(_decl_node_width(n), probe(n.get("left")))
            best = _decl_node_width(n)
            for k, v in n.items():
                if k in _SKIP_META_KEYS: continue
                if isinstance(v, dict):
                    bw = probe(v)
                    if bw > best: best = bw
                elif isinstance(v, list):
                    for it in v:
                        if isinstance(it, dict):
                            bw = probe(it)
                            if bw > best: best = bw
            return best
        _dw = _decl_node_width(n)
        _fw = _first_wide_sig(n)
        if _dw > 1 or _fw > 1:
            return max(_dw, _fw)
        for k, v in n.items():
            if k in _SKIP_META_KEYS: continue
            if isinstance(v, dict):
                w = probe(v)
                if w > 1: return w
            elif isinstance(v, list):
                for it in v:
                    if isinstance(it, dict):
                        w = probe(it)
                        if w > 1: return w
        return 0
    w = probe(node)
    result = w if w > 0 else 1
    # W8-R1: this tail is the SECOND default-to-1 in the width chain and was
    # invisible to W-1's accounting (which only saw the elaborator probe).
    # A reduction/operator whose width lands here has NO evidence of being
    # 1 bit -- it is unresolved. Flag it so the classifier can say
    # "unverified" instead of certifying it as declared-1b.
    fo4_state._LAST_NODE_WIDTH_DEFAULTED[0] = (w <= 0)
    if w <= 0:
        fo4_state._DIAG_WIDTH_UNRES["nodewidth_default"] += 1
    if not _is_ssa_slot and (_wsig == 0 or len(fo4_state._NODE_WIDTH_CACHE) < 65536):
        fo4_state._NODE_WIDTH_CACHE[_wkey] = result
    if _nw_nk is not None and len(fo4_state._NODE_NAME_WIDTH_CACHE) < 65536:
        fo4_state._NODE_NAME_WIDTH_CACHE[_nw_nk] = (result, w <= 0)
    return result

fo4_state._OP_LABELS = {
    "+": "Add", "-": "Sub", "*": "Mul", "/": "Div", "%": "Mod",
    "&": "And", "|": "Or", "^": "Xor", "~^": "Xnor", "^~": "Xnor", "~": "Not",
    "&&": "LogAnd", "||": "LogOr", "!": "LogNot",
    "<": "Lt", ">": "Gt", "<=": "Le", ">=": "Ge", "==": "Eq", "!=": "Ne",
    "<<": "Shl", ">>": "Shr", "<<<": "Sla", ">>>": "Sra",
    "?": "Mux2:1",
}


def _is_inst_boundary(inst_path):
    """True iff `inst_path` resolves to an elaborated module instance body."""
    elab = fo4_state._R3_ELABMAP[0]
    if elab is not None and inst_path in elab:
        return True
    if inst_path in fo4_state._PSIG_WIDTH_BODIES:
        return True
    return (inst_path in fo4_state._INST_PARAMS
            or inst_path in fo4_state._INST_PARAMS_MOD)


def _inst_overlay_pm_for_node(node):
    """W23-C (ledger 45.0 part C): module-default parameter table layered
    UNDER the ELABORATED parameters of `node`'s OWN instance (derived from
    its absolute operand name -- the instance path is everything before
    the last dot). None when node carries no instance-path prefix, the
    hierarchy _inst_params service was never injected, fo4_state._R3_ELABMAP
    was never set (e.g. a unit test driving _part_select_width directly,
    outside a real cli run), or the instance has no elaborated parameters
    at all -- callers keep today's _GLOBAL_PARAM_VALUES-only behavior
    UNCHANGED on None. Never mutates fo4_state._GLOBAL_PARAM_VALUES."""
    if _inst_params_svc is None or fo4_state._R3_ELABMAP[0] is None:
        return None
    names = extract_signals(node)
    if not names:
        return None
    base = names[0].split("[", 1)[0]
    if "." not in base:
        return None
    inst_path = base.rsplit(".", 1)[0]
    elab = fo4_state._R3_ELABMAP[0]
    ov = _inst_params_svc(inst_path, elab)
    while not ov and not _is_inst_boundary(inst_path) and "." in inst_path:
        inst_path = inst_path.rsplit(".", 1)[0]
        ov = _inst_params_svc(inst_path, elab)
    mod_pm = None
    body = (elab.get(inst_path) if elab is not None else None) or fo4_state._PSIG_WIDTH_BODIES.get(inst_path)
    if body is not None:
        _defn = getattr(body, "definition", None)
        _mod_nm = str(getattr(_defn, "name", "") or "") if _defn is not None else ""
        if _mod_nm:
            mod_pm = fo4_state._R3_PARAMS.get(_mod_nm)
    if not ov and not mod_pm:
        return None
    pm = dict(_uncollided_global_params() or {})
    if mod_pm:
        pm.update(mod_pm)
    if ov:
        pm.update(ov)
    return pm


def _inst_overlay_pms_for_node(node, ref_ids=None):
    """Return (inst_path, [(ov_i, pm_i), ...]) across all live slot bodies for `node`."""
    if (_inst_params_svc is None and _inst_all_params_svc is None) or fo4_state._R3_ELABMAP[0] is None:
        return (None, ())
    names = extract_signals(node)
    if not names:
        return (None, ())
    base = names[0].split("[", 1)[0]
    if "." not in base:
        return (None, ())
    inst_path = base.rsplit(".", 1)[0]
    elab = fo4_state._R3_ELABMAP[0]
    ovs = ()
    if _inst_all_params_svc is not None:
        ovs = _inst_all_params_svc(inst_path, elab) or ()
        while not ovs and not _is_inst_boundary(inst_path) and "." in inst_path:
            inst_path = inst_path.rsplit(".", 1)[0]
            ovs = _inst_all_params_svc(inst_path, elab) or ()
    else:
        ov0 = _inst_params_svc(inst_path, elab)
        while not ov0 and not _is_inst_boundary(inst_path) and "." in inst_path:
            inst_path = inst_path.rsplit(".", 1)[0]
            ov0 = _inst_params_svc(inst_path, elab)
        ovs = (ov0,) if ov0 else ()
    if ref_ids is not None and len(ovs) > 1:
        _rk = tuple(sorted(set(ref_ids)))
        if _rk:
            _seen_ov = set()
            _dedup_ovs = []
            for _ovi in ovs:
                _ok = tuple(_ovi.get(k) for k in _rk)
                if _ok not in _seen_ov:
                    _seen_ov.add(_ok)
                    _dedup_ovs.append(_ovi)
            ovs = tuple(_dedup_ovs)
        else:
            ovs = ovs[:1]
    mod_pm = None
    body = (elab.get(inst_path) if elab is not None else None) or fo4_state._PSIG_WIDTH_BODIES.get(inst_path)
    if body is not None:
        _defn = getattr(body, "definition", None)
        _mod_nm = str(getattr(_defn, "name", "") or "") if _defn is not None else ""
        if _mod_nm:
            mod_pm = fo4_state._R3_PARAMS.get(_mod_nm)
    if not ovs and not mod_pm:
        return (None, ())
    base_pm = dict(_uncollided_global_params() or {})
    if mod_pm:
        base_pm.update(mod_pm)
    if not ovs:
        return (inst_path, ((None, base_pm),))
    out = []
    for _ovi in ovs:
        _pmi = dict(base_pm)
        _pmi.update(_ovi)
        out.append((_ovi, _pmi))
    return (inst_path, tuple(out))


def _dump_inst_overlay_slice(node, width):
    """W23-C: [WIDTH-DUMP] record for a slice _part_select_width resolved
    via the instance-scoped parameter overlay -- opt-in (LDE_WIDTH_DUMP),
    same 'slice-from-instance-params' provenance class hierarchy.py's
    get_bit_width_from_elaborator exit stamps, so a joiner sees ONE class
    name regardless of which of the two plug points actually fired."""
    if fo4_state._WIDTH_DUMP is None:
        return
    names = extract_signals(node)
    nm = names[0] if names else ""
    base = nm.split("[", 1)[0] if nm else ""
    scope = base.rsplit(".", 1)[0] if "." in base else ""
    fo4_state._WDUMP_RECORDS.append({
        "class": "slice-from-instance-params",
        "op": "",
        "operand": nm,
        "operand_base": base,
        "select": nm[len(base):] if "[" in nm else "",
        "scope": scope,
        "leaf": base.rsplit(".", 1)[-1] if base else "",
        "lhs": fo4_state._WDUMP_ENDPOINT[0],
        "endpoint": fo4_state._WDUMP_ENDPOINT[0],
        "billed_width": int(width),
        "billed_cost": 0.0,
        "via": "inst-param-overlay",
    })


def _inst_path_and_overlay_for_node(node):
    """W24-C (hygiene C.i): census-only sibling of _inst_overlay_pm_for_node
    -- same instance-path derivation, but returns (inst_path, RAW overlay
    dict) instead of the merged param table, so the census-marking calls
    below can tell which names came from the overlay itself (never the
    module-default table _inst_overlay_pm_for_node also layers in).
    Duplicated rather than threaded through that helper's return value so
    the existing width-resolution path stays byte-for-byte unchanged.
    (None, None) on any of the same no-overlay conditions it checks."""
    if _inst_params_svc is None or fo4_state._R3_ELABMAP[0] is None:
        return None, None
    names = extract_signals(node)
    if not names:
        return None, None
    base = names[0].split("[", 1)[0]
    if "." not in base:
        return None, None
    inst_path = base.rsplit(".", 1)[0]
    ov = _inst_params_svc(inst_path, fo4_state._R3_ELABMAP[0])
    while not ov and not _is_inst_boundary(inst_path) and "." in inst_path:
        inst_path = inst_path.rsplit(".", 1)[0]
        ov = _inst_params_svc(inst_path, fo4_state._R3_ELABMAP[0])
    return (inst_path, ov) if ov else (None, None)


def _ids_in_node(node):
    """W24-C (hygiene C.i): every bare identifier TEXT referenced inside a
    const-fold expression node, module-prefix stripped exactly like
    _eval_const_int's own IdentifierName branch -- used only to attribute a
    successful instance-overlay lookup to the specific names it resolved
    (never consulted for billing)."""
    out = []
    def _walk(n):
        if isinstance(n, dict):
            if n.get("kind") == "IdentifierName":
                ident = n.get("identifier", {})
                nm = ident.get("text", "") if isinstance(ident, dict) else ""
                if nm:
                    out.append(nm.rsplit(".", 1)[-1] if "." in nm else nm)
                return
            for v in n.values(): _walk(v)
        elif isinstance(n, list):
            for it in n: _walk(it)
    _walk(node)
    return out


def _expr_ident_leaves(node):
    """Collect a superset of bare identifier leaf names referenced inside a const-fold AST node."""
    out = []
    def _walk(n):
        if isinstance(n, dict):
            k = n.get("kind", "")
            if k in ("IdentifierName", "IdentifierSelectName"):
                ident = n.get("identifier", {})
                nm = ident.get("text", "") if isinstance(ident, dict) else ""
                if nm:
                    out.append(nm.rsplit(".", 1)[-1] if "." in nm else nm)
                if k == "IdentifierName":
                    return
            name_tok = n.get("name")
            if isinstance(name_tok, dict):
                nm = name_tok.get("text", "")
                if nm:
                    out.append(nm.rsplit(".", 1)[-1] if "." in nm else nm)
            for kk, v in n.items():
                if kk != "trivia" and isinstance(v, (dict, list)):
                    _walk(v)
        elif isinstance(n, list):
            for it in n:
                if isinstance(it, (dict, list)):
                    _walk(it)
    _walk(node)
    return out


def _census_mod_for_node(node):
    """W25-C (ledger 47.2 part C): census-only sibling of
    _inst_path_and_overlay_for_node -- returns the DEFINING module name
    for `node`'s instance path via fo4_state._INST_PARAMS_MOD, regardless
    of whether the instance has a non-empty overlay (a reference is
    attributed to the module even when there is nothing to look up
    against, unlike _inst_path_and_overlay_for_node which is a billing
    helper and returns (None, None) on an empty overlay). None on any
    failure -- never a guess."""
    names = extract_signals(node)
    if not names:
        return None
    base = names[0].split("[", 1)[0]
    if "." not in base:
        return None
    inst_path = base.rsplit(".", 1)[0]
    mod = fo4_state._INST_PARAMS_MOD.get(inst_path)
    while mod is None and not _is_inst_boundary(inst_path) and "." in inst_path:
        inst_path = inst_path.rsplit(".", 1)[0]
        mod = fo4_state._INST_PARAMS_MOD.get(inst_path)
    return mod


def _part_select_width(node):
    """If `node`'s outermost selector is a part-select (`arr[hi:lo]`,
    `arr[base+:w]`, `arr[base-:w]`) AND the range bounds are statically
    resolvable, return the part-select's bit-width. Returns 0 when the
    node isn't a part-select or the bounds can't be evaluated.

    Required because get_bit_width_from_elaborator strips every `[...]`
    group as a single-element select, which on `arr[hi:lo]` collapses to
    the element width (1b for a packed vector) and then reduction OR /
    width-driven delay calc under-charges the resulting stage."""
    if not isinstance(node, dict): return 0
    sels = []
    k = node.get("kind", "")
    if k in ("IdentifierSelectName", "ArtificialExprSelect", "ArtificialExprMember"):
        sels = node.get("selectors", []) or []
    elif k in ("ElementSelectExpression", "ElementSelect"):
        s = node.get("select") or node.get("selector")
        if isinstance(s, dict): sels = [s]
    if not sels: return 0
    last = sels[-1]
    if not isinstance(last, dict): return 0
    inner = last.get("selector", last) if last.get("kind") == "ElementSelect" else last
    if not isinstance(inner, dict): return 0
    ik = inner.get("kind", "")
    if ik in ("SimpleRangeSelect", "RangeSelect"):
        _safe_pm = _safe_param_map()
        l = _eval_const_int(inner.get("left"), _safe_pm)
        r = _eval_const_int(inner.get("right"), _safe_pm)
        if l is not None and r is not None:
            # Tier 1: literals and uncollided non-overridable literal localparams
            # resolve without touching extract_signals() (KEEP-56).
            return abs(l - r) + 1
        # Tier 2: retry across all live slot overlays for the operand's instance.
        _ref_ids = _expr_ident_leaves(inner.get("left")) + _expr_ident_leaves(inner.get("right"))
        _ip, _ov_pms = _inst_overlay_pms_for_node(node, ref_ids=_ref_ids)
        _w25_ok = False
        _w = None
        _best_ov = None
        if _ov_pms:
            for _ovi, _pmi in _ov_pms:
                _l = _eval_const_int(inner.get("left"), _pmi)
                _r = _eval_const_int(inner.get("right"), _pmi)
                if _l is not None and _r is not None:
                    _cw = abs(_l - _r) + 1
                    if not _w25_ok or _cw > _w:
                        _w25_ok = True
                        _w = _cw
                        _best_ov = _ovi
            if _w25_ok:
                # W24-C (hygiene C.i): census-mark by name, only the
                # identifiers THIS successful eval actually consumed FROM
                # the winning overlay.
                fo4_state._census_mark_overlay(
                    _best_ov, _ip,
                    _ids_in_node(inner.get("left")) + _ids_in_node(inner.get("right")))
                _dump_inst_overlay_slice(node, _w)
        # Tier 3: for 0-param modules using an uncollided bare package param.
        if not _w25_ok:
            _ugp = _uncollided_global_params()
            if _ugp is not _safe_pm:
                l = _eval_const_int(inner.get("left"), _ugp)
                r = _eval_const_int(inner.get("right"), _ugp)
                if l is not None and r is not None:
                    _w25_ok = True
                    _w = abs(l - r) + 1
        # W25-C: one recording per site VISIT, reflecting the SITE's
        # overall outcome (default table OR overlay retry) -- a fold
        # that succeeds via the overlay retry is a referenced-and-folded
        # site, never a defect.
        _w25_mod = _census_mod_for_node(node)
        if _w25_mod:
            fo4_state._census_record_ref_node(
                fo4_state._PARAM_REF_WIDTH, "part-select", _w25_mod,
                inner.get("left"), not _w25_ok)
            fo4_state._census_record_ref_node(
                fo4_state._PARAM_REF_WIDTH, "part-select", _w25_mod,
                inner.get("right"), not _w25_ok)
        elif not _w25_ok:
            fo4_state._census_bump_unattributable(
                "part-select", _ids_in_node(inner.get("left"))
                + _ids_in_node(inner.get("right")))
        if _w25_ok:
            return _w
    elif ik in ("AscendingRangeSelect", "DescendingRangeSelect"):
        # base +: width  /  base -: width  -> width is the `right` operand.
        _safe_pm = _safe_param_map()
        w = _eval_const_int(inner.get("right"), _safe_pm)
        if w is not None and w > 0:
            return w
        _ip, _ov_pms = _inst_overlay_pms_for_node(
            node, ref_ids=_expr_ident_leaves(inner.get("right")))
        _w25_ok = False
        _best_ov = None
        if _ov_pms:
            for _ovi, _pmi in _ov_pms:
                _cw = _eval_const_int(inner.get("right"), _pmi)
                if _cw is not None and _cw > 0:
                    if not _w25_ok or _cw > w:
                        _w25_ok = True
                        w = _cw
                        _best_ov = _ovi
            if _w25_ok:
                fo4_state._census_mark_overlay(_best_ov, _ip, _ids_in_node(inner.get("right")))
                _dump_inst_overlay_slice(node, w)
        if not _w25_ok:
            _ugp = _uncollided_global_params()
            if _ugp is not _safe_pm:
                w = _eval_const_int(inner.get("right"), _ugp)
                if w is not None and w > 0:
                    _w25_ok = True
        _w25_mod = _census_mod_for_node(node)
        if _w25_mod:
            fo4_state._census_record_ref_node(
                fo4_state._PARAM_REF_WIDTH, "part-select", _w25_mod,
                inner.get("right"), not _w25_ok)
        elif not _w25_ok:
            fo4_state._census_bump_unattributable(
                "part-select", _ids_in_node(inner.get("right")))
        if _w25_ok:
            return w
    return 0


fo4_state._NODE_WIDTH_CACHE = {}  # id(node) -> width; cleared per run.

# Bounded diagnostics for the two real-design correctness gaps the
# user asked to investigate WITHOUT speculative fixes:
#   fo4_state._MUX_DIAG   -> first 5 ArtificialMux dispatch decisions whose route
#                  ends up "priority" but came from a for-loop body
#                  (Pattern 2 candidates).
#   fo4_state._WIDTH_DIAG -> first 5 binary-op-operand width probes that returned
#                  > 64b (struct-level escape candidates).
# Both are flushed once per main() at the end of the calc phase. Caps
# are hard-coded so a real design with 500+ candidates can't blow the
# log size.
fo4_state._MUX_DIAG   = {"hits": 0, "samples": []}
fo4_state._WIDTH_DIAG = {"hits": 0, "samples": []}


def _has_part_select(node):
    """Return True if `node`'s outermost selector is a range/part-select.
    Used to decide whether to fall back to the parent signal's width when
    the bounds aren't statically evaluable (e.g. genvar-driven slice)."""
    if not isinstance(node, dict): return False
    sels = []
    k = node.get("kind", "")
    if k in ("IdentifierSelectName", "ArtificialExprSelect", "ArtificialExprMember"):
        sels = node.get("selectors", []) or []
    elif k in ("ElementSelectExpression", "ElementSelect"):
        s = node.get("select") or node.get("selector")
        if isinstance(s, dict): sels = [s]
    if not sels: return False
    last = sels[-1]
    if not isinstance(last, dict): return False
    inner = last.get("selector", last) if last.get("kind") == "ElementSelect" else last
    if not isinstance(inner, dict): return False
    return inner.get("kind", "") in (
        "SimpleRangeSelect", "RangeSelect",
        "AscendingRangeSelect", "DescendingRangeSelect",
    )



def _node_is_const_subtree(node, elaborator_inst_map, _depth=0):
    """Syntactic compile-time-const check. Returns True iff this AST subtree
    evaluates to a compile-time constant: literals, parameters, genvars,
    enum values, and binary/unary ops over the same. Used as a defensive
    fast path for universal const-binop folding -- avoids the cost of full
    delay recursion when we can statically prove constness.

    Bounded recursion (12) keeps pathological trees safe."""
    if _depth > 12 or not isinstance(node, dict): return False

    kind = node.get("kind", "")
    if kind == "ArtificialSsaSlot":
        return False

    # id()-keyed memoisation. Pure syntactic check -- no current_path / signal_map
    # dependency, so the answer for a given subtree is invariant across callers.
    nid = id(node)
    cached = fo4_state._NODE_CONST_CACHE.get(nid)
    if cached is not None: return cached

    if kind == "ArtificialSeqGraph":
        fo4_state._NODE_CONST_CACHE[nid] = False
        return False

    if kind in ("IntegerLiteralExpression", "IntegerVectorExpression",
                "UnbasedUnsizedLiteralExpression", "RealLiteralExpression",
                "TimeLiteralExpression", "StringLiteralExpression"):
        rv = not bool(node.get("__uninit_decl"))
        fo4_state._NODE_CONST_CACHE[nid] = rv
        return rv

    if kind == "ArtificialCoverMax":
        rv = (
            all(
                _node_is_const_subtree(a, elaborator_inst_map, _depth + 1)
                for a in (node.get("arms") or ())
            )
            and all(
                _node_is_const_subtree(lc, elaborator_inst_map, _depth + 1)
                for lc in (node.get("loop_conds") or ())
            )
        )
        fo4_state._NODE_CONST_CACHE[nid] = rv
        return rv
    if kind in ("ArtificialExprSelect", "ArtificialExprMember"):
        rv = _node_is_const_subtree(node.get("expr"), elaborator_inst_map, _depth + 1)
        if rv:
            for s in (node.get("selectors") or ()):
                for se in _collect_dyn_sels_from_sel(s):
                    if not _node_is_const_subtree(se, elaborator_inst_map, _depth + 1):
                        rv = False
                        break
                if not rv:
                    break
        fo4_state._NODE_CONST_CACHE[nid] = rv
        return rv
    if kind == "ParenthesizedExpression" or kind == "CastExpression":
        inner = node.get("expression") or node.get("expr") or node.get("right") or {}
        rv = _node_is_const_subtree(inner, elaborator_inst_map, _depth + 1)
        fo4_state._NODE_CONST_CACHE[nid] = rv
        return rv
    if kind == "SignedCastExpression":
        inner = node.get("inner") or node.get("expression") or node.get("expr") or {}
        rv = _node_is_const_subtree(inner, elaborator_inst_map, _depth + 1)
        fo4_state._NODE_CONST_CACHE[nid] = rv
        return rv
    if kind == "InvocationExpression":
        _sfn = _extract_sys_name(node.get("left"))
        if _sfn in ("$clog2", "$bits", "$countones", "$onehot", "$onehot0"):
            if _eval_const_int_scoped(node) is not None:
                fo4_state._NODE_CONST_CACHE[nid] = True
                return True

    if kind in ("IdentifierName", "ScopedName", "MemberAccessExpression"):
        nm = extract_single_name(node) or ""
        if not nm:
            fo4_state._NODE_CONST_CACHE[nid] = False
            return False
        if not fo4_state._CONST_NAME_RE.match(nm):
            fo4_state._NODE_CONST_CACHE[nid] = False
            return False
        rv = _is_parameter_name(nm, elaborator_inst_map)
        fo4_state._NODE_CONST_CACHE[nid] = rv
        return rv

    left = node.get("left"); right = node.get("right"); operand = node.get("operand")
    if isinstance(left, dict) and isinstance(right, dict):
        op_tok = node.get("operatorToken", {})
        op_text = get_text_safe(op_tok) if op_tok else (node.get("operator", "") or "")
        if op_text in fo4_state._BINOP_TEXTS:
            rv = (_node_is_const_subtree(left, elaborator_inst_map, _depth + 1)
                  and _node_is_const_subtree(right, elaborator_inst_map, _depth + 1))
            fo4_state._NODE_CONST_CACHE[nid] = rv
            return rv
        fo4_state._NODE_CONST_CACHE[nid] = False
        return False

    if isinstance(operand, dict):
        op_tok = node.get("operatorToken", {})
        op_text = get_text_safe(op_tok) if op_tok else (node.get("operator", "") or "")
        unary_ops = ("+", "-", "~", "!", "|", "&", "^", "~|", "~&", "~^")
        if op_text in unary_ops:
            rv = _node_is_const_subtree(operand, elaborator_inst_map, _depth + 1)
            fo4_state._NODE_CONST_CACHE[nid] = rv
            return rv
        fo4_state._NODE_CONST_CACHE[nid] = False
        return False

    fo4_state._NODE_CONST_CACHE[nid] = False
    return False


def _operand_snippet(node, _qualified=False, _keying=False, _cdepth=0):
    """Short, readable string for an operand. Strips the module prefix while
    keeping enough leaf context that bare leaves like `g_num` aren't mistaken
    for genvars when they're actually struct fields, generate-block scope
    members, or simply have a confusing name. When `_qualified` is True, keeps
    one extra leading segment so callers can disambiguate sibling operands
    whose stripped forms collide (e.g. `req_a.op_type` vs `req_b.op_type`).
    COMPOUND operands (ternary/binary) render structurally so two different
    expressions that share a first leaf don't both collapse to that leaf; pass
    `_keying=True` to suppress this (for the few callers that use the result as
    a decision key, so their behaviour is provably unchanged by the display)."""
    if not isinstance(node, dict): return "..."
    _sk = (id(node), _qualified, _keying, _cdepth)
    _sc = fo4_state._NODE_SNIPPET_CACHE.get(_sk)
    if _sc is not None and _sc[0] is node:
        return _sc[1]
    _res = _operand_snippet_body(node, _qualified=_qualified, _keying=_keying, _cdepth=_cdepth)
    fo4_state._NODE_SNIPPET_CACHE[_sk] = (node, _res)
    return _res


def _operand_snippet_body(node, _qualified=False, _keying=False, _cdepth=0):
    k = node.get("kind", "")
    if k == "ParenthesizedExpression":
        return _operand_snippet(node.get("expression") or {}, _qualified=_qualified, _keying=_keying, _cdepth=_cdepth)
    if k == "CastExpression":
        return _operand_snippet(node.get("expression") or node.get("expr") or node.get("right") or {}, _qualified=_qualified, _keying=_keying, _cdepth=_cdepth)
    if k == "SignedCastExpression":
        return _operand_snippet(node.get("inner") or node.get("expression") or node.get("expr") or {}, _qualified=_qualified, _keying=_keying, _cdepth=_cdepth)
    if k in ("ConcatenationExpression", "MultipleConcatenation", "MultipleConcatenationExpression"):
        # Render `{a, b, c}` with each operand leaf-stripped via the
        # standard snippet, so the path display reads `{a, b, c}` instead
        # of the bare `{` token text that the generic walker used to emit.
        operand_lists = []
        if "expressions" in node:
            operand_lists.append(node.get("expressions") or [])
        inner = node.get("concatenation")
        if isinstance(inner, dict) and "expressions" in inner:
            operand_lists.append(inner.get("expressions") or [])
        snips = []
        for lst in operand_lists:
            for it in lst:
                if isinstance(it, dict) and it.get("kind") not in ("Comma", "Token"):
                    snips.append(_operand_snippet(it, _qualified=_qualified, _keying=_keying, _cdepth=_cdepth))
                    if len(snips) > 4:
                        break
            if len(snips) > 4:
                break
        if not snips: return "{}"
        # Cap at 4 entries so a 32-bit concat doesn't blow the column.
        if len(snips) > 4:
            snips = snips[:4] + ["..."]
        return "{" + ",".join(snips) + "}"
    # Compound (ternary / binary): render structurally so distinct expressions
    # that share a first leaf don't both collapse to that bare leaf. Suppressed
    # under _keying so decision-key callers (_branch_key) are unaffected.
    if not _keying:
        comp = _compound_snippet(node, k, _qualified, _cdepth)
        if comp is not None:
            return comp
    name = extract_single_name(node)
    if name:
        # Dots inside `[...]` belong to prefixed index expressions (the genvar
        # in `arr[t.g]`), not to the base hierarchical path -- depth-track so
        # we only consider true top-level separators.
        depth = 0
        top_dots = []
        for i, ch in enumerate(name):
            if ch == '[': depth += 1
            elif ch == ']':
                if depth > 0: depth -= 1
            elif ch == '.' and depth == 0:
                top_dots.append(i)
        if not top_dots:
            return name
        # Don't strip at a dot whose immediate predecessor is `]` -- that dot
        # separates an indexed expression from a field name
        # (`g_blk[i].reg_val[WCnt-1:0]`). Stripping it drops the array index
        # and yields a leaf that hides which instance produced the value.
        idx = len(top_dots) - 1
        while idx >= 0 and name[top_dots[idx] - 1] == ']':
            idx -= 1
        if idx < 0:
            return name
        # Keep two trailing segments by default (leaf + parent). Without the
        # parent, common leaves like `g_num`, `op_type`, `valid` look like
        # genvars or context-free locals when they're actually scoped fields
        # (`num.g_num`, `req_a.op_type`). Single-segment names (idx == 0)
        # fall back to leaf-only since there's no parent to keep.
        # `_qualified` bumps this to three for explicit disambiguation.
        keep = 2 if not _qualified else 3
        target = idx - (keep - 1)
        if target < 0:
            return name if idx > 0 else name[top_dots[idx] + 1:]
        return name[top_dots[target] + 1:]
    if k == "IntegerLiteralExpression":
        lit = node.get("literal", {})
        return (lit.get("text", "") if isinstance(lit, dict) else "").strip() or "..."
    if k == "IntegerVectorExpression":
        sz = node.get("size", {}); base = node.get("base", {}); val = node.get("value", {})
        sz_t = sz.get("text", "") if isinstance(sz, dict) else ""
        base_t = base.get("text", "") if isinstance(base, dict) else ""
        val_t = val.get("text", "") if isinstance(val, dict) else ""
        s = f"{sz_t}{base_t}{val_t}".strip()
        return s or "..."
    if k == "UnbasedUnsizedLiteralExpression":
        lit = node.get("literal", {})
        return (lit.get("text", "") if isinstance(lit, dict) else "").strip() or "..."
    return "..."


def _compound_snippet(node, k, _qualified, _cdepth):
    """Structural one-liner for a COMPOUND operand (ternary / binary op) so that
    distinct expressions sharing a first leaf -- e.g. `qual_a` and `qual_b`,
    whose first leaf is both `pkt.op_type` -- render differently instead
    of collapsing to the bare leaf `op_type`. DISPLAY ONLY: never consulted by
    any delay/structural decision (callers that key off snippets pass _keying).
    Returns None for non-compound nodes so the caller falls back to the original
    leaf/literal rendering unchanged."""
    if k == "ConditionalExpression":
        if _cdepth >= fo4_state._SNIPPET_MAX_CDEPTH:
            return "(... ? ... : ...)"
        pred = node.get("predicate")
        if isinstance(pred, dict) and pred.get("kind") == "ConditionalPredicate":
            conds = pred.get("conditions", []) or []
            pred = conds[0].get("expr", pred) if (conds and isinstance(conds[0], dict)) else pred
        ps = _operand_snippet(pred, _qualified=_qualified, _cdepth=_cdepth + 1)
        ls = _operand_snippet(node.get("left"), _qualified=_qualified, _cdepth=_cdepth + 1)
        rs = _operand_snippet(node.get("right"), _qualified=_qualified, _cdepth=_cdepth + 1)
        return _snippet_cap(f"({ps} ? {ls} : {rs})")
    if k not in fo4_state._LEAF_NAME_KINDS:
        ot = node.get("operatorToken")
        op = get_text_safe(ot) if isinstance(ot, dict) else ""
        l, r = node.get("left"), node.get("right")
        if op in fo4_state._BINOP_TEXTS and isinstance(l, dict) and isinstance(r, dict):
            if _cdepth >= fo4_state._SNIPPET_MAX_CDEPTH:
                return f"(... {op} ...)"
            ls = _operand_snippet(l, _qualified=_qualified, _cdepth=_cdepth + 1)
            rs = _operand_snippet(r, _qualified=_qualified, _cdepth=_cdepth + 1)
            return _snippet_cap(f"({ls} {op} {rs})")
    return None



def _snippet_cap(s):
    """Length-cap a compound render so a 4-way OR doesn't blow the trace column."""
    if len(s) <= fo4_state._SNIPPET_MAX_LEN:
        return s
    return s[:fo4_state._SNIPPET_MAX_LEN - 4] + "...)"


# ---------------------------------------------------------------------------
# C1a (ledger 49.7): the stage `signal` RENDERERS. Each is a pure function of
# the frozen AST node dict(s) it is handed -- no ctx, no elaborator state --
# so it produces the same text whenever it runs. calculate_tree_delay parks
# `LazySignal(renderer, *args)` in the stage instead of calling these, and
# utils._materialize_stages runs them at the temp_delays write for the
# winning chain only. The eager consumers (the _branch_key collapse KEY,
# _big_mux_census, the _DIAG_XORTREE / _DIAG_NOSEL_MUX / _WIDTH_DIAG / [W-4]
# samplers and the [CFOLD] DEBUG log) call these directly or force .render(),
# so their text is unchanged. `_operand_snippet` is looked up as a module
# global at call time, so the --hotspot wrapper cli.py installs over it still
# applies.
# ---------------------------------------------------------------------------

def _sig_operand(node):
    """Bare operand snippet (Const/Param literals, concat Wire stages)."""
    return _operand_snippet(node)


def _sig_ternary(node):
    """`(pred ? left : right)` for a ConditionalExpression mux stage."""
    pred_node = node.get("predicate")
    if isinstance(pred_node, dict):
        pred_inner = pred_node
        # ConditionalPredicate wraps a list of ConditionalPattern; pick the first expr.
        if pred_node.get("kind") == "ConditionalPredicate":
            conds = pred_node.get("conditions", []) or []
            if conds and isinstance(conds[0], dict):
                pred_inner = conds[0].get("expr", pred_node)
        pred_snip = _operand_snippet(pred_inner)
    else:
        pred_snip = "..."
    l_snip = _operand_snippet(node.get("left"))
    r_snip = _operand_snippet(node.get("right"))
    return f"({pred_snip} ? {l_snip} : {r_snip})"


def _mux_signal(sels, brs, label):
    """Describe what a mux selects on, so the report's signal column isn't
    blank for intermediate Mux stages. Prefer the select expression(s); fall
    back to a branch summary."""
    if sels:
        snips = [_operand_snippet(s) for s in sels[:3] if isinstance(s, dict)]
        snips = [s for s in snips if s and s != "..."]
        if snips:
            suffix = " ..." if len(sels) > 3 else ""
            return f"[{label}: {', '.join(snips)}{suffix}]"
    if brs:
        snips = [_operand_snippet(b) for b in brs[:2] if isinstance(b, dict)]
        snips = [s for s in snips if s and s != "..."]
        if snips:
            suffix = " ..." if len(brs) > 2 else ""
            return f"[{label}: {', '.join(snips)}{suffix}]"
    return f"[{label}]"


def _sig_tree(operands, op):
    """`(a op b op c)` for a flattened same-operator tree / compound adder."""
    sig_op = " " + op + " "
    snips = [_operand_snippet(o) for o in operands]
    # If stripping module prefixes collapsed two distinct operands to
    # the same leaf (`ut_a.x || ut_b.x` -> both "x"), re-render with
    # one extra qualifier segment so the report stays readable.
    if len(set(snips)) < len(snips):
        snips = [_operand_snippet(o, _qualified=True) for o in operands]
    return "(" + sig_op.join(snips) + ")"


def _sig_binary(left, right, op):
    """`(l op r)` for a plain two-operand binary stage."""
    l_snip = _operand_snippet(left)
    r_snip = _operand_snippet(right)
    if l_snip == r_snip and l_snip not in ("...",):
        l_snip = _operand_snippet(left, _qualified=True)
        r_snip = _operand_snippet(right, _qualified=True)
    return f"({l_snip} {op} {r_snip})"


def _sig_unary(op, operand_expr):
    """`(~x)` / `(|x)` for a unary or reduction stage."""
    return f"({op}{_operand_snippet(operand_expr)})"



def _op_label(op):
    """Human-readable operator label for report stages: maps the raw operator
    token via fo4_state._OP_LABELS ('<<' -> 'Shl', '<<<' -> 'Sla', ...); an
    unmapped token renders as itself ('?' when empty)."""
    return fo4_state._OP_LABELS.get(op, op or "?")

# Leaf kinds that carry a name extract_single_name resolves directly. Compound
# rendering must NOT touch these -- their display stays byte-identical.
fo4_state._LEAF_NAME_KINDS = frozenset((
    "IdentifierName", "IdentifierSelectName", "MemberAccessExpression",
    "ElementSelectExpression", "ElementSelect", "ScopedName",
))
fo4_state._SNIPPET_MAX_CDEPTH = 2     # binary/ternary nesting beyond this -> "(...)"
fo4_state._SNIPPET_MAX_LEN = 64       # hard cap on a compound render; longer -> truncated



def _with_signal(stages, signal):
    """Return a new stages list with the last stage's signal field set."""
    if not stages: return stages
    out = list(stages)
    last = {**out[-1], "signal": signal}
    prev_sig = out[-1].get("signal")
    if isinstance(prev_sig, str) and prev_sig and prev_sig != signal:
        ws = last.get("_wsigs")
        if ws is None:
            last["_wsigs"] = [prev_sig]
        elif prev_sig not in ws:
            last["_wsigs"] = list(ws) + [prev_sig]
    out[-1] = last
    return out


def _tag_walk_sig(stages, sig):
    """Non-mutating append of walked signal name to the last stage's _wsigs list."""
    if not stages or not sig:
        return stages
    last = stages[-1]
    ws = last.get("_wsigs")
    if ws is not None and sig in ws:
        return stages
    out = list(stages)
    out[-1] = {**last, "_wsigs": [sig] if ws is None else (list(ws) + [sig])}
    return out


def _extract_stage_sigs(stages, skip_cp=None):
    """Collect traversed signal names from stage signals and _wsigs, skipping non-walk stops."""
    out = set()
    for st in stages:
        op = st.get("operator")
        if op not in ("LoopBreak", "DEPTH_LIMIT", "Const/Param", "Empty"):
            s = st.get("signal")
            if isinstance(s, str) and s and (skip_cp is None or not set.__contains__(skip_cp, s)):
                out.add(s)
        ws = st.get("_wsigs")
        if ws:
            for w in ws:
                if skip_cp is None or not set.__contains__(skip_cp, w):
                    out.add(w)
    return frozenset(out)


def _extract_scc_ext_wires(stages, track_ext):
    """Collect tracked external SCC feedback-hub wires traversed by a ready member's winning path."""
    if not track_ext:
        return frozenset()
    out = set()
    for st in stages:
        op = st.get("operator")
        if op not in ("LoopBreak", "DEPTH_LIMIT", "Const/Param", "Empty"):
            s = st.get("signal")
            if isinstance(s, str) and s in track_ext:
                out.add(s)
        ws = st.get("_wsigs")
        if ws:
            for w in ws:
                if w in track_ext:
                    out.add(w)
    return frozenset(out)


def _push_agg_self(ctx, key, self_val, allow_reeval=False):
    """Push a scoped agg-self entry and rotate agg_self_state_tok on current_path."""
    ctx.agg_self_seq += 1
    sv_flag = ("<agg-self>", key)
    sv_tok = ("<agg-self-v>", key, ctx.agg_self_seq)
    prev_sv = ctx.agg_self_vals.get(key)
    prev_st = ctx.agg_self_state_tok
    new_st = ("<agg-self-st>", ctx.agg_self_seq)
    ctx.agg_self_vals[key] = (sv_tok,) + self_val + (bool(allow_reeval),)
    ctx.agg_self_state_tok = new_st
    cp = ctx.current_path
    cp.add(sv_flag)
    if prev_sv is not None:
        cp.discard(prev_sv[0])
    cp.add(sv_tok)
    cp.add(("<agg-self-any>",))
    if prev_st is not None:
        cp.discard(prev_st)
    cp.add(new_st)
    return (key, sv_flag, sv_tok, prev_sv, prev_st, new_st)


def _pop_agg_self(ctx, frame):
    """Restore the prior agg-self entry and agg_self_state_tok in strict LIFO order."""
    key, sv_flag, sv_tok, prev_sv, prev_st, new_st = frame
    cp = ctx.current_path
    cp.discard(sv_tok)
    cp.discard(new_st)
    if prev_sv is None:
        cp.discard(sv_flag)
        ctx.agg_self_vals.pop(key, None)
    else:
        ctx.agg_self_vals[key] = prev_sv
        cp.add(prev_sv[0])
    ctx.agg_self_state_tok = prev_st
    if prev_st is not None:
        cp.add(prev_st)
    if not ctx.agg_self_vals:
        cp.discard(("<agg-self-any>",))


def _suspend_seq_self(ctx):
    """Temporarily hide any active direct sequential self-read token across nested signal walks."""
    prev = ctx.seq_self_active
    if prev is None:
        return None
    ctx.current_path.discard(prev[1])
    ctx.seq_self_active = None
    return prev


def _resume_seq_self(ctx, prev):
    """Restore a previously suspended direct sequential self-read token in strict LIFO order."""
    if prev is None:
        return
    ctx.seq_self_active = prev
    ctx.current_path.add(prev[1])


def _swap_w4_lhs_tok(ctx, name, node=None):
    """Track active 2-D/slice LHS only when its RHS AST directly mentions itself."""
    prev = ctx.w4_lhs_tok
    if prev is not None:
        ctx.current_path.discard(prev)
    tok = None
    if (name and node is not None and ctx.scc_step is None
            and (name.count('[') >= 2 or ':' in name)):
        norm_nm = _normalize_brackets(name) if '[' in name else name
        if _ast_mentions_signal(node, name, norm_nm, ctx.seq_self_ref_memo):
            tok = ("<w4-lhs-2d>", name)
    ctx.w4_lhs_tok = tok
    if tok is not None:
        ctx.current_path.add(tok)
    return (prev, tok)


def _restore_w4_lhs_tok(ctx, frame):
    """Restore the previous gated <w4-lhs-2d> token in strict LIFO order."""
    prev, tok = frame
    if tok is not None:
        ctx.current_path.discard(tok)
    ctx.w4_lhs_tok = prev
    if prev is not None:
        ctx.current_path.add(prev)


def _ast_mentions_signal(node, target, norm_target, cache):
    """Return True iff AST `node` contains a direct reference matching `target` or `norm_target`."""
    if not target or not isinstance(node, (dict, list)):
        return False
    ck = (id(node), target)
    hit = cache.get(ck)
    if hit is not None and hit[0] is node:
        return hit[1]
    found = False
    stack = [node]
    seen = set()
    while stack:
        cur = stack.pop()
        if not isinstance(cur, (dict, list)):
            continue
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        if isinstance(cur, dict):
            if cur.get("kind", "") in _OPT_REF_KS:
                nm = get_node_name(cur)
                if nm:
                    if nm == target or nm == norm_target:
                        found = True
                        break
                    if '[' in nm:
                        nn = _normalize_brackets(nm)
                        if nn == target or nn == norm_target:
                            found = True
                            break
            for kk, vv in cur.items():
                if kk not in _OPT_SKIP_KS and isinstance(vv, (dict, list)):
                    stack.append(vv)
        else:
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
    if len(cache) >= 32768:
        cache.clear()
    cache[ck] = (node, found)
    return found

fo4_state._DELAY_MAX_DEPTH = 500
fo4_state._CONST_OPS = ("Const/Param", "Empty")

# Cooperative timeout state. Set by main(); read inside calculate_tree_delay
# via a counter-throttled check (every fo4_state._ABORT_CHECK_PERIOD recursive entries).
# Using lists so module-level mutation is cheap and doesn't need `global`.

def _hotspot_wrap(label, fn):
    """Return a wrapped version of fn that logs [HOTSPOT] for any call whose
    wall-clock cost exceeds fo4_state._HOTSPOT_THRESHOLD[0]. Threshold=0 -> pass through."""
    _log = logging.getLogger(__name__)
    def _wrapped(*args, **kwargs):
        thr = fo4_state._HOTSPOT_THRESHOLD[0]
        if thr <= 0.0:
            return fn(*args, **kwargs)
        t0 = time.perf_counter()
        try:
            return fn(*args, **kwargs)
        finally:
            elapsed = time.perf_counter() - t0
            if elapsed >= thr:
                ctx = ""
                if args:
                    a0 = args[0]
                    if isinstance(a0, dict):
                        ctx = f" kind={a0.get('kind', '?')!r}"
                    elif isinstance(a0, str):
                        ctx = f" arg0={a0[:80]!r}"
                if not ctx and len(args) >= 2 and isinstance(args[1], str):
                    ctx = f" path={args[1][:80]!r}"
                _log.warning(f"[HOTSPOT] {label}: {elapsed:.3f}s{ctx}")
    return _wrapped


def _is_const_only(stages):
    """A chain represents a compile-time constant if every stage is a const/empty leaf."""
    if not stages:
        return True
    _cops = fo4_state._CONST_OPS
    for st in stages:
        if st.get("operator", "") not in _cops:
            return False
    return True

fo4_state._BINOP_TEXTS = (
    "+", "-", "*", "/", "%",
    "<<", ">>", "<<<", ">>>",
    "&", "|", "^", "~^", "^~",
    "&&", "||",
    "==", "!=", "===", "!==", "==?", "!=?",
    "<", "<=", ">", ">=",
    "**",
)

fo4_state._CONST_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_$]*(?:\.[A-Za-z_][A-Za-z0-9_$]*)*$")

# Cache for _node_is_const_subtree. Keyed by id(node) -- AST dicts are persistent
# in-memory references for the lifetime of the calc pass, so id() is stable.
# Without this cache the universal const-binop short-circuit at the top of
# calculate_tree_delay caused O(N^2) AST traversal: every recursive entry
# re-walked the same subtree to recompute the same answer.
fo4_state._NODE_CONST_CACHE = {}


def _node_binop_text(n):
    """Binary operator spelling of a node, normalising slang's typed binop
    kinds (BinaryOrExpression/BinaryAndExpression) and the generic
    BinaryExpression(operatorToken). '' if not a binary op. Mirrors the local
    _binop_op_text used in the AOI dispatch."""
    if not isinstance(n, dict): return ""
    k = n.get("kind", "")
    if k == "BinaryOrExpression":  return "|"
    if k == "BinaryAndExpression": return "&"
    if k == "BinaryXorExpression": return "^"
    if k == "BinaryExpression":
        tok = n.get("operatorToken", {})
        return tok.get("text", "") if isinstance(tok, dict) else ""
    return ""


def _selfref_accumulate_op(branches, own_key=""):
    """OP in ('|','&','^') when the branches are an explicit self-referential
    accumulate `lhs = lhs OP term` per loop iteration (the idiom slang does NOT
    tag with __compound_op, unlike `|=`/`&=`); else None. Lets such a mux take
    the SAME AOI/parallel-OR-tree path the `|=` masked-AOI already uses (the
    fixed Bug-X shape), instead of falling through to priority.

    Caller must FIRST confirm `loop_branches` (>=2 branches, every non-init
    branch loop-origin). GATE here (all required, else None):
      * every non-init branch is `X OP term` with OP in ('|','&','^');
      * OP is uniform across all non-init branches;
      * all those `X` (leftmost spine root) share ONE _canonical_ast == the self-ref
        LHS (so it is a genuine accumulate, not `a|b`,`c|d` from distinct srcs)
        and are bare references matching `own_key` when given.
    The init branch (branches[0]) is not inspected (handled by the AOI path)."""
    op_seen = None
    left_sig = None
    own_has_brk = "[" in (own_key or "")
    own_bare = own_key or ""
    while "[" in own_bare:
        _lb = own_bare.find("[")
        _rb = own_bare.find("]", _lb)
        if _rb < 0:
            break
        own_bare = own_bare[:_lb] + own_bare[_rb + 1:]
    for b in branches[1:]:
        if not isinstance(b, dict):
            return None
        op = _node_binop_text(b)
        if op not in ("|", "&", "^"):
            return None
        if op_seen is None:
            op_seen = op
        elif op != op_seen:
            return None
        root_l = b.get("left")
        while isinstance(root_l, dict):
            u_l = _unwrap_parens_shallow(root_l)
            if isinstance(u_l, dict) and _node_binop_text(u_l) == op:
                root_l = u_l.get("left")
            else:
                root_l = u_l
                break
        if not isinstance(root_l, dict):
            return None
        rk = root_l.get("kind", "")
        if own_key:
            if own_has_brk:
                if rk not in ("IdentifierSelectName", "IdentifierName", "MemberAccessExpression", "ScopedName"):
                    return None
                rnm = get_node_name(root_l)
                if not (rnm and (rnm == own_key or rnm.endswith("." + own_key) or own_key.endswith("." + rnm))):
                    return None
            else:
                if rk not in ("IdentifierName", "MemberAccessExpression", "ScopedName"):
                    return None
                rnm = get_node_name(root_l)
                if not (rnm and (rnm == own_bare or rnm.endswith("." + own_bare) or own_bare.endswith("." + rnm))):
                    return None
        elif rk not in ("IdentifierName", "IdentifierSelectName", "MemberAccessExpression", "ScopedName"):
            return None
        sig = _canonical_ast(root_l)
        if left_sig is None:
            left_sig = sig
        elif sig != left_sig:
            return None
    return op_seen


def _is_decoded_select_chain(selects):
    """True if every operand in `selects` describes a parallel/decoded
    one-hot selector fanout. Two shapes count:

    (a) `BASE[<const>]` on the same BASE with distinct constant indices
        (>= 2). e.g. `wr_ptr[0]`, `wr_ptr[1]`, ... from a generate-for
        loop or `for (i) if (sel[i]) ...` after behavioural unroll.

    (b) Address-decoder: `signal == const0`, `signal == const1`, ...
        (>= 2) -- all on the same LHS signal, RHS are distinct compile-
        time constants. Real-design hit: `for (i) if (addr == BASE+i)
        rd = mem[i]` (spr_decode / register-file decoders). Synthesis
        always implements this as a one-hot parallel comparator + mux,
        NOT a priority chain.
    """
    if len(selects) < 2: return False
    # ---- shape (a): BASE[...][<const>] one-hot fanout ----------------
    # Generalised to multi-dimensional selects. The TRAILING index is the
    # one-hot decoder (a distinct compile-time const per branch -- e.g. i_ent
    # unrolled to 0..N-1). Any LEADING indices must be LOOP-INVARIANT: identical
    # across every branch (e.g. the outer i_rd of `rd_ptr[i_rd][i_ent]`, the
    # same for all N branches that write the one LHS `head_entry[i_rd]`).
    # That is a one-hot decoder over the trailing dimension, NOT a priority chain.
    #
    # Stays PRIORITY (not decoded) when ANY holds: trailing index isn't a
    # distinct const; a LEADING index VARIES across branches (a genuine 2D
    # selection, not a single-dim one-hot fanout); or mixed base. (This branch
    # is only reached for loop-origin branches -- a hand-written 2D priority
    # if/else chain is `stmt`-origin -> loop_branches=False -> never here.)
    def _sel_key(sel):
        # Stable identity (const value or signal name) of one selector's index,
        # used to verify the LEADING indices are loop-invariant.
        if not isinstance(sel, dict): return None
        inner = sel.get("selector", sel) if sel.get("kind") == "ElementSelect" else sel
        for _ in range(4):
            if not isinstance(inner, dict): break
            if inner.get("kind") in ("BitSelect", "ElementSelect"):
                nxt = inner.get("expr") or inner.get("selector")
                if nxt is None: break
                inner = nxt; continue
            break
        cv = _eval_const_int(inner)
        if cv is not None: return ("c", cv)
        nm = extract_single_name(inner)
        return ("n", nm) if nm else None

    base_seen = None
    lead_seen = None          # signature of the loop-invariant leading indices
    indices = set()           # trailing one-hot const indices (must be distinct)
    shape_a_ok = True
    for s in selects:
        if not isinstance(s, dict) or s.get("kind") != "IdentifierSelectName":
            shape_a_ok = False; break
        sels = s.get("selectors", []) or []
        if len(sels) < 1:
            shape_a_ok = False; break
        # trailing selector -> the one-hot decoder index (distinct const)
        sel = sels[-1]
        if not isinstance(sel, dict) or sel.get("kind") not in ("BitSelect", "ElementSelect"):
            shape_a_ok = False; break
        e = sel.get("selector") if sel.get("kind") == "ElementSelect" else sel
        for _ in range(4):
            if not isinstance(e, dict): break
            ek = e.get("kind", "")
            if ek in ("BitSelect", "ElementSelect"):
                inner = e.get("expr") or e.get("selector")
                if inner is None: break
                e = inner
                continue
            break
        idx = _eval_const_int(e)
        if idx is None: shape_a_ok = False; break
        # leading selectors (all but the trailing one) must be loop-invariant
        # -- identical across every branch. Empty for the 1D case (unchanged).
        lead_sig = tuple(_sel_key(x) for x in sels[:-1])
        if any(k is None for k in lead_sig):
            shape_a_ok = False; break
        if lead_seen is None: lead_seen = lead_sig
        elif lead_sig != lead_seen: shape_a_ok = False; break
        ident = s.get("identifier", {})
        base = ident.get("text", "") if isinstance(ident, dict) else ""
        if not base: shape_a_ok = False; break
        if base_seen is None: base_seen = base
        elif base != base_seen: shape_a_ok = False; break
        if idx in indices: shape_a_ok = False; break
        indices.add(idx)
    if shape_a_ok:
        return True

    # ---- shape (b): address-decoder `addr == const_i` ----------------
    # Allowed AST kinds for the comparison node. slang uses
    # EqualityExpression (==) most often; we also accept Case(*) flavours
    # so `case (1'b1)` lowering through this code path stays consistent.
    _EQ_KINDS = ("EqualityExpression", "CaseEqualityExpression",
                 "WildcardEqualityExpression")
    addr_seen = None
    rhs_consts: set = set()
    for s in selects:
        if not isinstance(s, dict): return False
        if s.get("kind") not in _EQ_KINDS: return False
        left = s.get("left"); right = s.get("right")
        if not isinstance(left, dict) or not isinstance(right, dict):
            return False
        # Identify which side is the runtime signal (the "address") and
        # which is the const. Try LHS=signal first; swap on failure
        # (synth-style writes sometimes flip operand order). Allowing
        # the const side to be unresolvable is intentional -- patterns
        # like `addr == j[ADDR_W-1:0]` keep `j[ADDR_W-1:0]` as an
        # IdentifierSelectName after unroll (because the outer
        # IdentifierName text stays "j" even when j is substituted to a
        # literal). The loop unroll still guarantees each iteration
        # produces a structurally distinct RHS sub-tree, so a same-LHS
        # chain of comparisons remains a one-hot decoder by construction.
        sig_name = None
        const_val = None
        for cand_sig, cand_const in ((left, right), (right, left)):
            nm = extract_single_name(cand_sig)
            if not nm: continue
            sig_name = nm
            const_val = _eval_const_int_scoped(cand_const)
            break
        if sig_name is None:
            return False
        if addr_seen is None:
            addr_seen = sig_name
        elif sig_name != addr_seen:
            return False
        if const_val is not None:
            if const_val in rhs_consts:
                return False
            rhs_consts.add(const_val)
    # If we resolved every RHS, the distinct-set check above already
    # passed. If some RHSes were unresolvable, accept only when the
    # caller has already proven the chain came from a loop body (the
    # dispatcher gates shape (b) on `loop_branches`). Same-LHS plus
    # loop-origin is enough to call this a decoder; the unresolved
    # RHSes are necessarily distinct because each loop iteration
    # produces its own subtree via deep-copy substitution.
    return True


def _is_const_init_entry(node):
    """True if `node` is an all-zero init placeholder (`'0` / `'{default:'0}` /
    sized 0) -- the always_comb top-of-block reset that a whole-vector read
    folds to. Used (with the deeper-entries gate) to decide whether to override
    the init with the per-element max-delay aggregation. A scalar const-init
    signal has no deeper entries, so the aggregation gate rejects it anyway."""
    if not isinstance(node, dict):
        return False
    k = node.get("kind", "")
    if k == "UnbasedUnsizedLiteralExpression":      # '0
        return True
    if "AssignmentPattern" in k:                    # '{default:'0}, '{0,0,...}
        return True
    if k in ("IntegerLiteralExpression", "IntegerVectorExpression"):
        return _eval_const_int(node) == 0
    return False



def _aggregate_elem_max(base, ctx, _depth):
    """Worst (max) delay over the per-element entries `base[...]` of an array.
    Shared by the partial-slice read (`sig[i]`, Bug-1) and the whole-vector
    read (`sig`, Bug-2) overrides. A slice / whole-vector fan-in is wiring, so
    NO mux delay is added. Returns (delay, stages) or None when no deeper
    per-element entries exist (-> caller keeps its normal resolution)."""
    current_path = ctx.current_path
    deeper_prefix = base + "["
    if '[' not in base:
        deeper_cands = fo4_state._ARRAY_BASE_INDEX.get(deeper_prefix, ())
    else:
        pfx0 = base[:base.find('[') + 1]
        cand0 = fo4_state._ARRAY_BASE_INDEX.get(pfx0, ())
        deeper_cands = _opt_deeper_map(ctx, pfx0, cand0).get(deeper_prefix, ()) if cand0 else ()
    _has_deeper = bool(deeper_cands)
    if _M23_ON and _has_deeper:
        _m23_reroute_test(15)
    _agg_scc_step = ctx.scc_step
    if _agg_scc_step is not None and _has_deeper:
        _a_comp, _a_ready = _agg_scc_step[1], _agg_scc_step[3]
        deeper = [
            k for k in deeper_cands
            if (k not in _a_comp or _scc_is_ready(k, current_path, _a_ready, _agg_scc_step[11], _agg_scc_step[12])) and k not in current_path
        ]
    else:
        deeper = [k for k in deeper_cands if k not in current_path]
    if not deeper:
        # W28-M1 reroute site S15 (ledger 49.2; 5368 at 8979260): deeper
        # entries exist but the stack emptied the filter, so the caller
        # falls back to its normal resolution -- different keys. No DepSet
        # test here (startswith only), so TESTED is untouched.
        if _W27_AGREE_ON and _has_deeper:
            fo4_state._W27_REROUTE[0] += 1
            if _M3_ON:
                _m3_fire()
        return None
    worst_d, worst_st = -1.0, []
    # W15 sizing instrument, SECOND SITE. Counted separately from bug3b and
    # never summed with it: sizing only the other resolver could close
    # residual (a) on a false negative while the bulk sat here.
    _agg_on = fo4_state._AGG_DIAG is not None
    _agg_win, _agg_best_in, _agg_inside = None, -1.0, False
    if _agg_on:
        _agg_selftest()
    if _M3_ON: _m3w = None; _m3ix = []
    # W31(a): every element, unless the structural guard keeps today's cap
    # (keyed on the map: the elements under `base[` before stack filtering).
    (worst_d, worst_st, _m3w, _agg_win, _agg_best_in,
     _agg_inside) = _w31_agg_walk(base, deeper_prefix, deeper_cands, deeper, ctx, _depth,
                                  _m3ix if _M3_ON else None, _agg_on, _agg_win,
                                  _agg_best_in, _agg_inside)
    if not worst_st:
        return None
    if _agg_on and _agg_win is not None:
        _agg_note("aggmax", base, _agg_win, max(0.0, worst_d),
                  max(0.0, _agg_best_in), _agg_relation(base, _agg_win),
                  _agg_inside)
    if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
    return (max(0.0, worst_d), worst_st)


def _is_multi_write_entry(v):
    """True iff signal-map entry `v` represents a multi-write procedural variable."""
    return isinstance(v, dict) and (
        (v.get("kind") == "ArtificialMux" and len(v.get("branches") or ()) > 1)
        or bool(v.get("__multi_write"))
    )


def _leaf_mentions_multi_write(leaf, global_signal_map):
    """Bounded cycle-safe check for whether XOR leaf references a multi-write variable."""
    if not isinstance(leaf, (dict, list)) or not global_signal_map:
        return False
    _REF_KS = (
        "IdentifierName", "IdentifierSelectName", "ScopedName",
        "MemberAccessExpression", "ElementSelectExpression",
    )
    _SKIP_KS = ("trivia", "operatorToken", "type", "attributes")
    stack = [leaf]
    seen = set()
    visited_cnt = 0
    while stack:
        cur = stack.pop()
        if not isinstance(cur, (dict, list)):
            continue
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        visited_cnt += 1
        if visited_cnt > 256:
            return False
        if isinstance(cur, dict):
            if cur.get("kind") in _REF_KS:
                nm = get_node_name(cur)
                if nm:
                    if _is_multi_write_entry(global_signal_map.get(nm)):
                        return True
                    base = nm.split('[', 1)[0]
                    if base != nm and _is_multi_write_entry(global_signal_map.get(base)):
                        return True
                    if '[' not in nm:
                        for ak in fo4_state._ARRAY_BASE_INDEX.get(nm + "[", ())[:64]:
                            if _is_multi_write_entry(global_signal_map.get(ak)):
                                return True
                    if nm in fo4_state._DOT_CHILD_BASES:
                        smc = fo4_state._STRUCT_MEMBER_CHILDREN.get(nm, ())
                        if any(_is_multi_write_entry(global_signal_map.get(sk)) for sk in smc):
                            return True
                        p_dot = nm + "."
                        if any(k.startswith(p_dot) and _is_multi_write_entry(global_signal_map[k]) for k in global_signal_map):
                            return True
            for kk, vv in cur.items():
                if kk not in _SKIP_KS and isinstance(vv, (dict, list)):
                    stack.append(vv)
        else:
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
    return False


def _mux_branches_selfref(branches, mux_own):
    """True iff any branch references `mux_own`, preserving struct qualifiers."""
    if not mux_own or not branches:
        return False

    def _split_seg_brackets(s):
        segs = []
        base_chars = []
        groups = []
        depth = 0
        bstart = -1
        for idx, ch in enumerate(s):
            if ch == "[":
                if depth == 0:
                    bstart = idx
                depth += 1
            elif ch == "]" and depth > 0:
                depth -= 1
                if depth == 0 and bstart >= 0:
                    groups.append(s[bstart:idx + 1])
                    bstart = -1
            elif depth == 0 and ch == ".":
                segs.append(("".join(base_chars), groups))
                base_chars = []
                groups = []
            elif depth == 0:
                base_chars.append(ch)
        if depth > 0 and bstart >= 0:
            groups.append(s[bstart:])
        if base_chars or groups:
            segs.append(("".join(base_chars), groups))
        return segs

    def _segs_may_overlap(own_segs, cand_segs):
        k = min(len(own_segs), len(cand_segs))
        for (_, ogroups), (_, cgroups) in zip(own_segs[-k:], cand_segs[-k:]):
            if not ogroups or not cgroups:
                continue
            for og, cg in zip(ogroups, cgroups):
                if _all_literal_int_brackets(og) and _all_literal_int_brackets(cg) and og != cg:
                    return False
        return True

    _own_segs = _split_seg_brackets(mux_own)
    _own_base = ".".join(sb for sb, _ in _own_segs) if _own_segs else strip_top_level_brackets(mux_own)[0]
    _own_has_idx = any(grps for _, grps in _own_segs)

    def _name_matches(nm):
        cand_segs = _split_seg_brackets(nm)
        cand_base = ".".join(sb for sb, _ in cand_segs) if cand_segs else strip_top_level_brackets(nm)[0]
        if not cand_base:
            return False
        _same_root = (
            "." in cand_base
            and "." in _own_base
            and cand_base.split(".", 1)[0] == _own_base.split(".", 1)[0]
        )
        if _same_root:
            if cand_base == _own_base:
                return True if not _own_has_idx else _segs_may_overlap(_own_segs, cand_segs)
            return (
                _own_base.startswith(cand_base + ".")
                or cand_base.startswith(_own_base + ".")
            )
        if cand_base == _own_base or cand_base.endswith("." + _own_base):
            return True if not _own_has_idx else _segs_may_overlap(_own_segs, cand_segs)
        # Whole-struct write vs field read (and vice versa).
        if _own_base.startswith(cand_base + ".") or cand_base.startswith(_own_base + "."):
            return True
        if "." in _own_base:
            if "." in cand_base:
                pfx = _own_base.rsplit(".", 1)[0]
                while "." in pfx:
                    if cand_base.endswith("." + pfx):
                        return True
                    pfx = pfx.rsplit(".", 1)[0]
        else:
            if f".{_own_base}." in cand_base:
                return True
        if "." not in cand_base and _own_base.count(".") <= 1 and _own_base.endswith("." + cand_base):
            return True if not _own_has_idx else _segs_may_overlap(_own_segs, cand_segs)
        return False

    _REF_KS = (
        "IdentifierName", "IdentifierSelectName", "ScopedName",
        "MemberAccessExpression", "ElementSelectExpression",
    )
    _SKIP_KS = ("trivia", "operatorToken", "type", "attributes")
    stack = list(branches)
    seen = set()

    def _push_ref_subexprs(root_node):
        rstack = [(root_node, True)]
        rseen = set()
        while rstack:
            bc, allow_non_ref = rstack.pop()
            if not isinstance(bc, dict):
                continue
            rkey = (id(bc), allow_non_ref)
            if rkey in rseen:
                continue
            rseen.add(rkey)
            bk = bc.get("kind", "")
            if bk == "IdentifierName":
                continue
            if bk == "IdentifierSelectName":
                sels = bc.get("selectors")
                if isinstance(sels, (dict, list)):
                    stack.append(sels)
            elif bk == "ElementSelectExpression":
                for sk in ("select", "selector"):
                    sv = bc.get(sk)
                    if isinstance(sv, (dict, list)):
                        stack.append(sv)
                rstack.append((bc.get("left") or bc.get("value") or bc.get("expr"), allow_non_ref))
            elif bk == "ScopedName":
                rstack.append((bc.get("left"), allow_non_ref))
                rstack.append((bc.get("right"), False))
            elif bk == "MemberAccessExpression":
                rstack.append((
                    bc.get("value") or bc.get("expression") or bc.get("expr") or bc.get("left"),
                    allow_non_ref,
                ))
            elif allow_non_ref:
                stack.append(bc)

    while stack:
        cur = stack.pop()
        if not isinstance(cur, (dict, list)):
            continue
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        if isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
            continue
        ck = cur.get("kind", "")
        if ck in _REF_KS:
            nm = get_node_name(cur)
            if nm and _name_matches(nm):
                return True
            _push_ref_subexprs(cur)
            continue
        for kk, vv in cur.items():
            if kk not in _SKIP_KS and isinstance(vv, (dict, list)):
                stack.append(vv)
    return False


def _is_folded_select_read(read_key):
    """True iff read_key (or an indexed dot-prefix of it) was folded from a non-literal selector."""
    freads = fo4_state._FOLDED_SELECT_READS
    if not freads or not read_key or '[' not in read_key:
        return False
    if read_key in freads:
        return True
    cur = read_key
    while '.' in cur:
        cur = cur.rsplit('.', 1)[0]
        if '[' not in cur:
            break
        if cur in freads:
            return True
    return False


def _get_sym_alias_keys(read_key, global_signal_map, include_dyn_sym=False):
    """Return (candidate_keys, pool_len) for symbolic aliases of `read_key`."""
    if not read_key or '[' not in read_key or read_key.endswith("_dpin"):
        return ((), 0)
    if not fo4_state._ARRAY_BASE_INDEX:
        return ((), 0)
    pfx = read_key[:read_key.find('[') + 1]
    read_is_param_sym = (
        read_key in fo4_state._PARAM_SYM_KEYS
        or read_key in fo4_state._PARAM_SYM_READS
    )
    if read_is_param_sym:
        pool = fo4_state._ARRAY_BASE_INDEX.get(pfx, ())
    elif include_dyn_sym or _is_folded_select_read(read_key):
        pool = fo4_state._ARRAY_SYM_INDEX.get(pfx, ())
    else:
        pool = fo4_state._ARRAY_PARAM_SYM_INDEX.get(pfx, ())
    if not pool:
        return ((), 0)
    return ([k for k in pool if fo4_state.sym_key_may_alias(read_key, k, ext_part_sel=True)], len(pool))


_OPT_FB_SCC = "\x01opt_fb_scc:"
_OPT_REF_KS = (
    "IdentifierName", "IdentifierSelectName", "ScopedName",
    "MemberAccessExpression", "ElementSelectExpression",
)
_OPT_SKIP_KS = ("trivia", "operatorToken", "type", "attributes")


def _opt_bucket_info(ctx, pfx, indexed):
    """Return cached (pbucket, has_nested_brk, dot_map) for an _ARRAY_BASE_INDEX bucket."""
    if not indexed:
        return ((), False, {})
    bk = (pfx, id(indexed), len(indexed))
    memo = ctx.opt_bucket_memo
    info = memo.get(bk)
    if info is None:
        info = fo4_state.build_opt_bucket_info(pfx, indexed)
        memo[bk] = info
    return info


def _opt_deeper_map(ctx, pfx, indexed):
    """Return cached dict mapping nested bracket prefixes under `pfx` to matching keys."""
    if not indexed:
        return {}
    bk = (pfx, id(indexed), len(indexed))
    memo = ctx.opt_deeper_memo
    dmap = memo.get(bk)
    if dmap is None:
        dmap = fo4_state.build_deeper_brk_map(pfx, indexed)
        memo[bk] = dmap
    return dmap


def _opt_overlapping_siblings_cached(ctx, key, indexed):
    """Return cached overlapping sibling keys for `key` within `indexed`."""
    if not key or '[' not in key or not indexed:
        return ()
    ck = (key, id(indexed), len(indexed))
    memo = ctx.opt_sib_memo
    res = memo.get(ck)
    if res is None:
        pbucket, _, _ = _opt_bucket_info(ctx, key[:key.find('[') + 1], indexed)
        res = fo4_state.opt_overlapping_siblings_bucket(key, pbucket)
        memo[ck] = res
    return res


def _has_nonlit_opt_bracket(k):
    """True iff `k` has a top-level bracket group that is unclosed or non-literal (not int, hi:lo, +:, or -:)."""
    if not k or '[' not in k or not fo4_state.has_symbolic_bracket(k):
        return False
    pos = k.find('[')
    n = len(k)
    while pos < n:
        br = k.find('[', pos)
        if br < 0:
            break
        depth = 0
        end = -1
        for i in range(br, n):
            ch = k[i]
            if ch == '[':
                depth += 1
            elif ch == ']':
                depth -= 1
                if depth == 0:
                    end = i
                    break
        if end < 0:
            return True
        if fo4_state._lit_bracket_range_ext(k[br + 1:end]) is None:
            return True
        pos = end + 1
    return False


def _collect_opt_refs(node, ctx, gmap, opt_set, opt_by_pfx=None, sym_alias_cache=None):
    """Collect deterministic referenced signal/optional-slice keys inside `node`."""
    if not isinstance(node, (dict, list)):
        return ()
    out = set()
    stack = [node]
    seen = set()
    while stack:
        cur = stack.pop()
        if not isinstance(cur, (dict, list)):
            continue
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        if isinstance(cur, dict):
            ck = cur.get("kind")
            if ck in _OPT_REF_KS:
                nm = get_node_name(cur)
                if nm:
                    nn = _normalize_brackets(nm) if '[' in nm else nm
                    _resolved_in_gmap = False
                    if nm in gmap:
                        _resolved_in_gmap = True
                        out.add(nm)
                        if '[' not in nm and (
                            not (isinstance(gmap[nm], dict) and gmap[nm].get("kind") == "ArtificialMux")
                            or nm in fo4_state._OPTIONAL_WRITE_KEYS
                        ):
                            pool = (
                                opt_by_pfx.get(nm + "[", ())
                                if opt_by_pfx is not None
                                else fo4_state._ARRAY_BASE_INDEX.get(nm + "[", ())[:64]
                            )
                            for s in pool:
                                if s in opt_set:
                                    out.add(s)
                    elif nn in gmap:
                        _resolved_in_gmap = True
                        out.add(nn)
                    elif '[' in nm:
                        b = nm.split('[', 1)[0]
                        if b in gmap:
                            out.add(b)
                        if '[' in nn:
                            pfx = nn[:nn.find('[') + 1]
                            idx = fo4_state._ARRAY_BASE_INDEX.get(pfx, ())
                            if idx:
                                for s in _opt_overlapping_siblings_cached(ctx, nn, idx):
                                    if s in gmap and not s.endswith("_dpin"):
                                        out.add(s)
                            _sym_idx = fo4_state._ARRAY_SYM_INDEX.get(pfx, ())
                            if _sym_idx:
                                for _sk in _sym_idx:
                                    if (_sk in gmap and not _sk.endswith("_dpin")
                                            and fo4_state.sym_key_may_alias(nn, _sk, ext_part_sel=True)):
                                        out.add(_sk)
                    else:
                        pool = (
                            opt_by_pfx.get(nm + "[", ())
                            if opt_by_pfx is not None
                            else fo4_state._ARRAY_BASE_INDEX.get(nm + "[", ())[:64]
                        )
                        for s in pool:
                            if s in opt_set:
                                out.add(s)
                    if _has_nonlit_opt_bracket(nn):
                        pfx = nn[:nn.find('[') + 1]
                        idx = fo4_state._ARRAY_BASE_INDEX.get(pfx, ())
                        if idx:
                            b_nn = nn.split('[', 1)[0]
                            if nm not in gmap and nn not in gmap and b_nn not in gmap:
                                pool = opt_by_pfx.get(pfx, ()) if opt_by_pfx is not None else idx[:64]
                                for s in pool:
                                    if s in opt_set:
                                        out.add(s)
                            else:
                                ck_alias = (nn, pfx, id(opt_set)) if sym_alias_cache is not None else None
                                matched = sym_alias_cache.get(ck_alias) if ck_alias is not None else None
                                if matched is None:
                                    pool = opt_by_pfx.get(pfx, ()) if opt_by_pfx is not None else idx[:64]
                                    matched = tuple(
                                        s for s in pool
                                        if s in opt_set and fo4_state.sym_key_may_alias(nn, s, ext_part_sel=True)
                                    )
                                    if ck_alias is not None:
                                        sym_alias_cache[ck_alias] = matched
                                for s in matched:
                                    out.add(s)
                    if (_resolved_in_gmap
                            and ck in ("ElementSelectExpression", "IdentifierSelectName", "MemberAccessExpression", "ScopedName")):
                        chain_stk = [cur]
                        while chain_stk:
                            chain = chain_stk.pop()
                            if not isinstance(chain, dict):
                                continue
                            chk = chain.get("kind", "")
                            if chk == "DynSel":
                                for sk in ("index", "selectors", "selector"):
                                    sv = chain.get(sk)
                                    if isinstance(sv, (dict, list)):
                                        stack.append(sv)
                            elif chk == "ElementSelectExpression":
                                sv = chain.get("selector")
                                if isinstance(sv, (dict, list)):
                                    stack.append(sv)
                                chain_stk.append(chain.get("left") or chain.get("value") or chain.get("expr"))
                            elif chk == "IdentifierSelectName":
                                sv = chain.get("selectors")
                                if isinstance(sv, (dict, list)):
                                    stack.append(sv)
                            elif chk == "MemberAccessExpression":
                                chain_stk.append(
                                    chain.get("value") or chain.get("expression")
                                    or chain.get("expr") or chain.get("left")
                                )
                            elif chk == "ScopedName":
                                chain_stk.append(chain.get("left"))
                                chain_stk.append(chain.get("right"))
                        continue
            for kk, vv in cur.items():
                if kk not in _OPT_SKIP_KS and isinstance(vv, (dict, list)):
                    stack.append(vv)
        else:
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)
    return tuple(sorted(out))


def _opt_dense_scc_info(ctx):
    """Return (smap, agg_smap, comp_by_tag, safe_anc_cache, wire_ctx) for directed BFS_1hop SCCs."""
    cached = ctx.opt_scc_map
    if cached is not None:
        return cached
    empty = ({}, {}, {}, {}, None)
    gmap = ctx.signal_map
    by_pfx = {}
    if fo4_state._OPTIONAL_WRITE_KEYS:
        for k in fo4_state._OPTIONAL_WRITE_KEYS:
            if '[' in k and not k.endswith("_dpin") and k in gmap:
                by_pfx.setdefault(k[:k.find('[') + 1], []).append(k)
    cand_sibs = {}
    def _sym_elem_alias(a, b):
        if fo4_state.sym_key_may_alias(a, b, ext_part_sel=True):
            return True
        ba = a.rfind(']')
        bb = b.rfind(']')
        if ba > 0 and bb > 0:
            ae, be = a[:ba + 1], b[:bb + 1]
            if (ae == a or be == b) and fo4_state.sym_key_may_alias(ae, be, ext_part_sel=True):
                return True
        return False

    for pfx in sorted(by_pfx):
        idx = fo4_state._ARRAY_BASE_INDEX.get(pfx, ())
        if not idx:
            continue
        pbucket, _, dot_map = _opt_bucket_info(ctx, pfx, idx)
        if not pbucket:
            continue
        keys_in_pfx = by_pfx[pfx]
        _large_struct_arr = (sum(1 for _dk in dot_map if _dk in gmap) >= 32)
        sym_pool = (
            [
                sk for sk in fo4_state._ARRAY_SYM_INDEX.get(pfx, ())
                if sk in gmap and not sk.endswith("_dpin") and _has_nonlit_opt_bracket(sk)
            ]
            if _large_struct_arr else []
        )
        has_dot_rel = bool(dot_map) or any(
            '.' in u[u.find('['):] or fo4_state._STRUCT_MEMBER_CHILDREN.get(u)
            for u in keys_in_pfx
        )
        if not pbucket[-1] and not sym_pool and not has_dot_rel and len(keys_in_pfx) < 16 and all(
            ':' not in u and u.count('[') == 1 and '.' not in u[u.find('['):]
            for u in keys_in_pfx
        ):
            continue
        for u in sorted(keys_in_pfx):
            sibs = [s for s in _opt_overlapping_siblings_cached(ctx, u, idx) if s in gmap]
            seen_s = set(sibs)
            seen_s.add(u)
            for ck in fo4_state._STRUCT_MEMBER_CHILDREN.get(u, ()):
                if ck not in seen_s and ck in gmap and not ck.endswith("_dpin") and '[' in ck:
                    seen_s.add(ck)
                    sibs.append(ck)
            for ck in dot_map.get(u, ()):
                if ck not in seen_s and ck in gmap and not ck.endswith("_dpin") and '[' in ck:
                    seen_s.add(ck)
                    sibs.append(ck)
            bpos = u.find('[')
            if '.' in u[bpos:]:
                dp = u.rsplit('.', 1)[0]
                if dp not in seen_s and dp in gmap and not dp.endswith("_dpin") and '[' in dp:
                    seen_s.add(dp)
                    sibs.append(dp)
            if sym_pool:
                if _has_nonlit_opt_bracket(u):
                    for lk in keys_in_pfx:
                        if lk not in seen_s and _sym_elem_alias(u, lk):
                            seen_s.add(lk)
                            sibs.append(lk)
                else:
                    for sk in sym_pool:
                        if sk not in seen_s and _sym_elem_alias(u, sk):
                            seen_s.add(sk)
                            sibs.append(sk)
            if sibs or len(keys_in_pfx) >= 16:
                cand_sibs[u] = sibs
    _q_expand = list(cand_sibs)
    _qi = 0
    while _qi < len(_q_expand):
        u = _q_expand[_qi]
        _qi += 1
        pfx_u = u[:u.find('[') + 1]
        idx_u = fo4_state._ARRAY_BASE_INDEX.get(pfx_u, ())
        _, _, dot_u = _opt_bucket_info(ctx, pfx_u, idx_u) if idx_u else ((), False, {})
        for s in cand_sibs[u]:
            if s not in cand_sibs and not s.endswith("_dpin") and '[' in s and s in gmap:
                s_sibs = [s2 for s2 in _opt_overlapping_siblings_cached(ctx, s, idx_u) if s2 in gmap] if idx_u else []
                s_seen = set(s_sibs); s_seen.add(s)
                for ck in fo4_state._STRUCT_MEMBER_CHILDREN.get(s, ()):
                    if ck not in s_seen and ck in gmap and not ck.endswith("_dpin") and '[' in ck:
                        s_seen.add(ck); s_sibs.append(ck)
                for ck in dot_u.get(s, ()):
                    if ck not in s_seen and ck in gmap and not ck.endswith("_dpin") and '[' in ck:
                        s_seen.add(ck); s_sibs.append(ck)
                if '.' in s[s.find('['):]:
                    dp = s.rsplit('.', 1)[0]
                    if dp not in s_seen and dp in gmap and not dp.endswith("_dpin") and '[' in dp:
                        s_seen.add(dp); s_sibs.append(dp)
                cand_sibs[s] = s_sibs
                if (':' in u and ':' in s and u.count('[') == 1 and s.count('[') == 1
                        and not _has_nonlit_opt_bracket(s)):
                    _q_expand.append(s)
    for pfx in sorted(fo4_state._ARRAY_BASE_INDEX):
        idx = fo4_state._ARRAY_BASE_INDEX[pfx]
        if len(idx) < 4:
            continue
        dyn_keys = []
        ov_keys = []
        uncond_slice_keys = []
        for k in idx:
            if k in cand_sibs or k.endswith("_dpin") or k not in gmap:
                continue
            node_k = gmap[k]
            if (isinstance(node_k, dict) and node_k.get("kind") == "ArtificialMux"
                    and any(isinstance(b, dict) and b.get("kind") == "ArtificialDynWriteSel"
                            for b in (node_k.get("branches") or ()))):
                dyn_keys.append(k)
            elif ':' in k and isinstance(node_k, dict) and node_k.get("kind") == "ArtificialMux":
                sibs = [
                    s for s in _opt_overlapping_siblings_cached(ctx, k, idx)
                    if s in gmap and ':' in s
                ]
                if sibs:
                    ov_keys.append((k, sibs))
            elif ':' in k and k.count('[') == 1 and isinstance(node_k, dict):
                uncond_slice_keys.append(k)
        if len(dyn_keys) >= 4:
            for k in dyn_keys:
                cand_sibs[k] = ()
        if len(ov_keys) >= 4:
            for k, sibs in ov_keys:
                cand_sibs[k] = sibs
            for _, sibs in ov_keys:
                for s in sibs:
                    if (s not in cand_sibs and not s.endswith("_dpin")
                            and '[' in s and ':' in s and s in gmap
                            and isinstance(gmap[s], dict)
                            and gmap[s].get("kind") == "ArtificialMux"):
                        cand_sibs[s] = [
                            s2 for s2 in _opt_overlapping_siblings_cached(ctx, s, idx)
                            if s2 in gmap and ':' in s2
                        ]
        if len(uncond_slice_keys) >= 32:
            for k in uncond_slice_keys:
                if k not in cand_sibs:
                    cand_sibs[k] = ()
        if len(idx) <= 32:
            _opt_wkeys = fo4_state._OPTIONAL_WRITE_KEYS
            _sym_cl = [
                sk for sk in fo4_state._ARRAY_SYM_INDEX.get(pfx, ())
                if sk in gmap and sk in _opt_wkeys
                and not sk.endswith("_dpin") and _has_nonlit_opt_bracket(sk)
            ]
            if len(_sym_cl) >= 2:
                _act_k = [
                    k for k in idx
                    if k in gmap and k in _opt_wkeys and not k.endswith("_dpin")
                ]
                if len(_act_k) >= 7:
                    _nonlit_rd_cnt = 0
                    for _ak in _act_k:
                        _an = gmap[_ak]
                        if isinstance(_an, dict) and any(
                            _has_nonlit_opt_bracket(r) for r in extract_signals(_an) if r.startswith(pfx)
                        ):
                            _nonlit_rd_cnt += 1
                            if _nonlit_rd_cnt >= 2:
                                break
                    if _nonlit_rd_cnt >= 2:
                        for _ak in _act_k:
                            _cur_s = list(cand_sibs.get(_ak, ()))
                            _cur_seen = set(_cur_s)
                            _cur_seen.add(_ak)
                            if _has_nonlit_opt_bracket(_ak):
                                for _ok in _act_k:
                                    if _ok not in _cur_seen and _sym_elem_alias(_ak, _ok):
                                        _cur_seen.add(_ok)
                                        _cur_s.append(_ok)
                            else:
                                for _sk in _sym_cl:
                                    if _sk not in _cur_seen and _sym_elem_alias(_ak, _sk):
                                        _cur_seen.add(_sk)
                                        _cur_s.append(_sk)
                            cand_sibs[_ak] = _cur_s
    for u in list(cand_sibs):
        cand = u
        while cand.endswith(']'):
            nxt = _strip_trailing_bracket_group(cand)
            if not nxt:
                break
            cand = nxt
            if (cand in gmap and cand not in cand_sibs and not cand.endswith("_dpin")
                    and '[' in cand and isinstance(gmap[cand], dict)
                    and gmap[cand].get("kind") == "ArtificialMux"):
                cand_sibs[cand] = ()
    if len(cand_sibs) <= 3:
        ctx.opt_scc_map = empty
        return empty
    def _build_wire_sccs(csibs):
        _ckeys = sorted(csibs)
        _cset = set(_ckeys)
        _cidx = {k: i for i, k in enumerate(_ckeys)}
        _obp = {}
        for k in _ckeys:
            _obp.setdefault(k[:k.find('[') + 1], []).append(k)
        _sac = {}
        _dc = {}

        def _gd(k):
            r = _dc.get(k)
            if r is None:
                r = _collect_opt_refs(
                    gmap.get(k), ctx, gmap, _cset,
                    opt_by_pfx=_obp, sym_alias_cache=_sac,
                )
                _dc[k] = r
            return r

        _cdm = {}
        _cwr = {}
        _wdm = {}
        _wadj = {}
        _wseen = set()
        _wnodes = []
        for u in _ckeys:
            refs = _gd(u)
            dm = 0
            wrefs = []
            for r in refs:
                ri = _cidx.get(r)
                if ri is not None:
                    dm |= (1 << ri)
                elif r in gmap:
                    wrefs.append(r)
                    if r not in _wseen:
                        _wseen.add(r)
                        _wnodes.append(r)
            _cdm[u] = dm
            _cwr[u] = wrefs
            for s in csibs[u]:
                if s not in _cidx and s in gmap and s not in _wseen:
                    _wseen.add(s)
                    _wnodes.append(s)
        _wi_q = 0
        while _wi_q < len(_wnodes):
            w = _wnodes[_wi_q]
            _wi_q += 1
            refs = _gd(w)
            dm = 0
            nxt_ws = []
            for r in refs:
                ri = _cidx.get(r)
                if ri is not None:
                    dm |= (1 << ri)
                elif r in gmap:
                    nxt_ws.append(r)
                    if r not in _wseen:
                        _wseen.add(r)
                        _wnodes.append(r)
            _wdm[w] = dm
            _wadj[w] = nxt_ws

        _wreach = {}
        _w_idx_cnt = 0
        _w_indices = {}
        _w_low = {}
        _w_stack = []
        _w_on = set()
        for wroot in _wnodes:
            if wroot in _w_indices:
                continue
            w_cs = [(wroot, iter(_wadj[wroot]))]
            _w_indices[wroot] = _w_low[wroot] = _w_idx_cnt
            _w_idx_cnt += 1
            _w_stack.append(wroot)
            _w_on.add(wroot)
            while w_cs:
                wv, wit = w_cs[-1]
                try:
                    ww = next(wit)
                    if ww not in _w_indices:
                        _w_indices[ww] = _w_low[ww] = _w_idx_cnt
                        _w_idx_cnt += 1
                        _w_stack.append(ww)
                        _w_on.add(ww)
                        w_cs.append((ww, iter(_wadj[ww])))
                    elif ww in _w_on:
                        if _w_indices[ww] < _w_low[wv]:
                            _w_low[wv] = _w_indices[ww]
                except StopIteration:
                    w_cs.pop()
                    if w_cs:
                        wpar = w_cs[-1][0]
                        if _w_low[wv] < _w_low[wpar]:
                            _w_low[wpar] = _w_low[wv]
                    if _w_low[wv] == _w_indices[wv]:
                        wcomp = []
                        while True:
                            ww = _w_stack.pop()
                            _w_on.discard(ww)
                            wcomp.append(ww)
                            if ww == wv:
                                break
                        wcomp_set = set(wcomp)
                        cmask = 0
                        for ww in wcomp:
                            cmask |= _wdm[ww]
                            for nxt in _wadj[ww]:
                                if nxt not in wcomp_set:
                                    cmask |= _wreach[nxt]
                        for ww in wcomp:
                            _wreach[ww] = cmask

        _rmbc = {}
        for u in _ckeys:
            rm = _cdm[u]
            for w in _cwr[u]:
                rm |= _wreach[w]
            rm &= ~(1 << _cidx[u])
            _rmbc[u] = rm

        _smask = {}
        _sadj = {}
        for u in _ckeys:
            sm = _rmbc[u]
            _u_nonlit = _has_nonlit_opt_bracket(u)
            for s in csibs[u]:
                if s in _cidx:
                    sm |= _rmbc[s]
                    if _u_nonlit or _has_nonlit_opt_bracket(s) or s.startswith(u + ".") or u.startswith(s + "."):
                        sm |= (1 << _cidx[s])
                else:
                    sm |= _wreach.get(s, 0)
            sm &= ~(1 << _cidx[u])
            _smask[u] = sm
            adj = []
            m = sm
            while m:
                lsb = m & -m
                adj.append(_ckeys[lsb.bit_length() - 1])
                m ^= lsb
            _sadj[u] = adj

        _idx_cnt = 0
        _inds = {}
        _low = {}
        _stk = []
        _on = set()
        _sccs = []
        for root in _ckeys:
            if root in _inds:
                continue
            call_stack = [(root, iter(_sadj[root]))]
            _inds[root] = _low[root] = _idx_cnt
            _idx_cnt += 1
            _stk.append(root)
            _on.add(root)
            while call_stack:
                v, it = call_stack[-1]
                try:
                    w = next(it)
                    if w not in _inds:
                        _inds[w] = _low[w] = _idx_cnt
                        _idx_cnt += 1
                        _stk.append(w)
                        _on.add(w)
                        call_stack.append((w, iter(_sadj[w])))
                    elif w in _on:
                        if _inds[w] < _low[v]:
                            _low[v] = _inds[w]
                except StopIteration:
                    call_stack.pop()
                    if call_stack:
                        parent = call_stack[-1][0]
                        if _low[v] < _low[parent]:
                            _low[parent] = _low[v]
                    if _low[v] == _inds[v]:
                        comp = set()
                        while True:
                            w = _stk.pop()
                            _on.discard(w)
                            comp.add(w)
                            if w == v:
                                break
                        _sccs.append(comp)
        return (_ckeys, _cidx, _obp, _cwr, _wdm, _wadj, _wreach, _smask, _sccs)

    (cand_keys, cand_idx, opt_by_pfx, cand_wire_refs, wire_direct_mask,
     wire_adj, wire_reach, step_mask, sccs) = _build_wire_sccs(cand_sibs)

    # Single-pass promotion of indexed bridge-wire arrays (>= 4 distinct elements) into cand_sibs.
    _promo_by_pfx = {}
    for comp in sccs:
        if len(comp) <= 6:
            continue
        comp_mask = 0
        for u in comp:
            comp_mask |= (1 << cand_idx[u])
        if len(comp) < 32 and not any((step_mask[u] & comp_mask).bit_count() >= 2 for u in comp):
            continue
        _p_seen = set()
        _p_q = []
        for u in comp:
            for _w in cand_wire_refs[u]:
                if _w not in _p_seen and (wire_reach[_w] & comp_mask):
                    _p_seen.add(_w)
                    _p_q.append(_w)
        _pi = 0
        while _pi < len(_p_q):
            _w = _p_q[_pi]
            _pi += 1
            for _nw in wire_adj[_w]:
                if _nw not in _p_seen and (wire_reach[_nw] & comp_mask):
                    _p_seen.add(_nw)
                    _p_q.append(_nw)
        _comp_ancs = set()
        for u in comp:
            _cu = u
            while _cu.endswith(']'):
                _nu = _strip_trailing_bracket_group(_cu)
                if not _nu:
                    break
                _cu = _nu
                _comp_ancs.add(_cu)
            _b0 = u.split('[', 1)[0]
            if _b0:
                _comp_ancs.add(_b0)
            _cd = _b0
            while '.' in _cd:
                _cd = _cd.rsplit('.', 1)[0]
                _comp_ancs.add(_cd)
        for _w in _p_seen:
            if ('[' in _w and not _w.endswith("_dpin") and _w in gmap
                    and _w not in cand_sibs and _w not in _comp_ancs):
                _wpfx = _w[:_w.find('[') + 1]
                _promo_by_pfx.setdefault(_wpfx, set()).add(_w)
    _opt_wkeys_p = fo4_state._OPTIONAL_WRITE_KEYS
    _promo_groups = []
    for _wpfx, _ws in sorted(_promo_by_pfx.items()):
        if len(_ws) >= 4:
            _promo_groups.append((_wpfx, _ws))
        else:
            _dyn_ws = {_w for _w in _ws if _w in _opt_wkeys_p and _has_nonlit_opt_bracket(_w)}
            if _dyn_ws:
                _promo_groups.append((_wpfx, _dyn_ws))
    if _promo_groups:
        for _wpfx, _ws in _promo_groups:
            _idx_w = fo4_state._ARRAY_BASE_INDEX.get(_wpfx, ())
            _, _, _dot_w = _opt_bucket_info(ctx, _wpfx, _idx_w) if _idx_w else ((), False, {})
            _sym_w = (
                [
                    sk for sk in fo4_state._ARRAY_SYM_INDEX.get(_wpfx, ())
                    if sk in gmap and not sk.endswith("_dpin") and _has_nonlit_opt_bracket(sk)
                ]
                if len(_ws) >= 8 else []
            )
            for _w in sorted(_ws):
                _wsibs = [s for s in _opt_overlapping_siblings_cached(ctx, _w, _idx_w) if s in gmap] if _idx_w else []
                _wseen_s = set(_wsibs)
                _wseen_s.add(_w)
                for _ck in fo4_state._STRUCT_MEMBER_CHILDREN.get(_w, ()):
                    if _ck not in _wseen_s and _ck in gmap and not _ck.endswith("_dpin") and '[' in _ck:
                        _wseen_s.add(_ck)
                        _wsibs.append(_ck)
                for _ck in _dot_w.get(_w, ()):
                    if _ck not in _wseen_s and _ck in gmap and not _ck.endswith("_dpin") and '[' in _ck:
                        _wseen_s.add(_ck)
                        _wsibs.append(_ck)
                if '.' in _w[_w.find('['):]:
                    _dp = _w.rsplit('.', 1)[0]
                    if _dp not in _wseen_s and _dp in gmap and not _dp.endswith("_dpin") and '[' in _dp:
                        _wseen_s.add(_dp)
                        _wsibs.append(_dp)
                if _sym_w:
                    if _has_nonlit_opt_bracket(_w):
                        for _lk in _ws:
                            if _lk not in _wseen_s and _sym_elem_alias(_w, _lk):
                                _wseen_s.add(_lk)
                                _wsibs.append(_lk)
                    else:
                        for _sk in _sym_w:
                            if _sk not in _wseen_s and _sym_elem_alias(_w, _sk):
                                _wseen_s.add(_sk)
                                _wsibs.append(_sk)
                cand_sibs[_w] = _wsibs
        (cand_keys, cand_idx, opt_by_pfx, cand_wire_refs, wire_direct_mask,
         wire_adj, wire_reach, step_mask, sccs) = _build_wire_sccs(cand_sibs)

    smap = {}
    agg_smap = {}
    comp_by_tag = {}
    safe_cache = {}
    accepted = []
    _pfx_to_acc = {}
    sid = 0
    for comp in sccs:
        if len(comp) <= 6:
            continue
        comp_mask = 0
        for u in comp:
            comp_mask |= (1 << cand_idx[u])
        if len(comp) < 32 and not any((step_mask[u] & comp_mask).bit_count() >= 2 for u in comp):
            continue
        _bw_direct = set()
        _bw_in = {}
        _bw_src_all = 0
        for u in comp:
            _ub = 1 << cand_idx[u]
            for _w in cand_wire_refs[u]:
                if wire_reach[_w] & comp_mask:
                    _bw_direct.add(_w)
                    _bw_in[_w] = _bw_in.get(_w, 0) | _ub
                    _bw_src_all |= _ub
        _bw_seen = set(_bw_direct)
        _bw_q = list(_bw_direct)
        _bwi = 0
        while _bwi < len(_bw_q):
            _w = _bw_q[_bwi]
            _bwi += 1
            for _nw in wire_adj[_w]:
                if _nw not in _bw_seen and (wire_reach[_nw] & comp_mask):
                    _bw_seen.add(_nw)
                    _bw_q.append(_nw)
        if _bw_src_all.bit_count() >= 4:
            _pq = deque(_bw_direct)
            _in_pq = set(_bw_direct)
            while _pq:
                _w = _pq.popleft()
                _in_pq.discard(_w)
                _im = _bw_in.get(_w, 0)
                for _nw in wire_adj[_w]:
                    if _nw in _bw_seen:
                        _old = _bw_in.get(_nw, 0)
                        _nv = _old | _im
                        if _nv != _old:
                            _bw_in[_nw] = _nv
                            if _nw not in _in_pq:
                                _in_pq.add(_nw)
                                _pq.append(_nw)
            _hub_wires = frozenset(_w for _w, _im in _bw_in.items() if _im.bit_count() >= 4)
        else:
            _hub_wires = frozenset()
        tag = f"{_OPT_FB_SCC}{sid}"
        sid += 1
        safe_cache[("_hub_wires", tag)] = _hub_wires
        _acc_idx = len(accepted)
        accepted.append([tag, set(comp), comp_mask, comp])
        _seen_pfxs = set()
        for u in comp:
            smap[u] = tag
            if '[' in u:
                _cpfx = u[:u.find('[') + 1]
                if _cpfx not in _seen_pfxs:
                    _seen_pfxs.add(_cpfx)
                    _pfx_to_acc.setdefault(_cpfx, []).append(_acc_idx)
    for _cpfx, _acc_idxs in _pfx_to_acc.items():
        for _sk in fo4_state._ARRAY_SYM_INDEX.get(_cpfx, ()):
            if (_sk in smap or _sk not in gmap
                    or _sk.endswith("_dpin") or not _has_nonlit_opt_bracket(_sk)):
                continue
            _matches = [
                _ai for _ai in _acc_idxs
                if any(_sym_elem_alias(_sk, u) for u in accepted[_ai][3] if u.startswith(_cpfx))
            ]
            if len(_matches) == 1:
                _entry = accepted[_matches[0]]
                _entry[1].add(_sk)
                smap[_sk] = _entry[0]
                if _sk in cand_idx:
                    _entry[2] |= (1 << cand_idx[_sk])
    for tag, _comp_ext, comp_mask, _ in accepted:
        comp_by_tag[tag] = (frozenset(_comp_ext), comp_mask)
        for u in _comp_ext:
            cand = u
            while cand.endswith(']'):
                nxt = _strip_trailing_bracket_group(cand)
                if not nxt:
                    break
                cand = nxt
                if cand not in smap and '[' in cand:
                    agg_smap.setdefault(cand, tag)
    wire_ctx = (wire_reach, cand_keys, opt_by_pfx, {})
    res = (smap, agg_smap, comp_by_tag, safe_cache, wire_ctx)
    ctx.opt_scc_map = res
    return res


def _safe_anc_default_node(ctx, anc, tag, comp_by_tag, safe_cache, wire_ctx=None):
    """Return ('full'|'synth', node) for ancestor branches that do not reach SCC `tag`, or None."""
    ck = (anc, tag)
    if ck in safe_cache:
        return safe_cache[ck]
    gmap = ctx.signal_map
    node = gmap.get(anc)
    comp_entry = comp_by_tag.get(tag)
    if not isinstance(node, dict) or not comp_entry:
        safe_cache[ck] = None
        return None
    comp, comp_mask = comp_entry
    if wire_ctx is not None:
        wire_reach, cand_keys, opt_by_pfx, sym_alias_cache = wire_ctx
    else:
        wire_reach, cand_keys, opt_by_pfx, sym_alias_cache = None, (), None, None

    def _reaches_comp(ast_n):
        q = list(_collect_opt_refs(
            ast_n, ctx, gmap, comp,
            opt_by_pfx=opt_by_pfx, sym_alias_cache=sym_alias_cache,
        ))
        seen = {anc}
        steps = 0
        while q and steps < 4096:
            w = q.pop()
            if w in seen:
                continue
            seen.add(w)
            steps += 1
            if w in comp:
                return True
            if wire_reach and w in wire_reach:
                wm = wire_reach[w]
                if wm & comp_mask:
                    return True
                while wm:
                    lsb = wm & -wm
                    nxt = cand_keys[lsb.bit_length() - 1]
                    if nxt not in seen:
                        q.append(nxt)
                    wm ^= lsb
                continue
            wn = gmap.get(w)
            if wn is not None:
                for nxt in _collect_opt_refs(
                    wn, ctx, gmap, comp,
                    opt_by_pfx=opt_by_pfx, sym_alias_cache=sym_alias_cache,
                ):
                    if nxt not in seen:
                        q.append(nxt)
        return False

    if node.get("kind") == "ArtificialMux":
        bkey = "branches" if node.get("branches") is not None else "operands"
        brs = node.get(bkey) or []
        safe_idx = [i for i, b in enumerate(brs) if not _reaches_comp(b)]
        safe_brs = [brs[i] for i in safe_idx]
        if not safe_brs:
            safe_cache[ck] = None
            return None
        sels = node.get("selects") or []
        safe_sels = [s for s in sels if not _reaches_comp(s)]
        ljc = node.get("__loop_jump_conds") or []
        safe_ljc = [c for c in ljc if not _reaches_comp(c)]
        if len(safe_brs) == len(brs) and len(safe_sels) == len(sels) and len(safe_ljc) == len(ljc):
            safe_cache[ck] = ("full", node)
        elif len(safe_brs) == 1 and not safe_sels and not safe_ljc:
            safe_cache[ck] = ("synth", safe_brs[0])
        else:
            synth = dict(node)
            synth[bkey] = safe_brs
            orig_bo = node.get("branch_origins")
            if isinstance(orig_bo, (list, tuple)) and len(orig_bo) == len(brs):
                synth["branch_origins"] = [orig_bo[i] for i in safe_idx]
            elif "branch_origins" in synth:
                del synth["branch_origins"]
            if "__loop_jump_conds" in synth or safe_ljc:
                synth["__loop_jump_conds"] = safe_ljc
            orig_sne = node.get("__seq_non_else")
            if orig_sne:
                idx_map = {oi: ni for ni, oi in enumerate(safe_idx)}
                mapped_sne = [idx_map[oi] for oi in orig_sne if oi in idx_map]
                if mapped_sne:
                    synth["__seq_non_else"] = mapped_sne
                else:
                    synth.pop("__seq_non_else", None)
            if len(safe_brs) >= 2 and sels and not safe_sels:
                # Preserve mux stage delay without polluting _DIAG_NOSEL_MUX.
                synth["selects"] = [{"kind": "IntegerLiteralExpression", "literal": {"text": "1'b0"}}]
            elif "selects" in synth or safe_sels:
                synth["selects"] = safe_sels
            safe_cache[ck] = ("synth", synth)
    else:
        if _reaches_comp(node):
            safe_cache[ck] = None
        else:
            safe_cache[ck] = ("full", node)
    return safe_cache[ck]


def _scc_ext_ancestors(tag, comp, gmap, safe_cache):
    """Return sorted tuple of non-SCC ancestor keys in gmap that enclose any member of `comp`."""
    ck = ("_ext_ancs", tag)
    cached = safe_cache.get(ck)
    if cached is not None:
        return cached
    ancs = set()
    for u in comp:
        if '.' in u:
            parts = u.split('.')
            for i in range(len(parts) - 1, 0, -1):
                pfx = '.'.join(parts[:i])
                if pfx in gmap and pfx not in comp:
                    ancs.add(pfx)
        if '[' in u:
            cand = u
            while cand.endswith(']'):
                nxt = _strip_trailing_bracket_group(cand)
                if not nxt:
                    break
                cand = nxt
                if cand in gmap and cand not in comp:
                    ancs.add(cand)
            base0 = u.split('[', 1)[0]
            if base0 and base0 in gmap and base0 not in comp:
                ancs.add(base0)
    res = tuple(sorted(ancs))
    safe_cache[ck] = res
    return res


def _eval_safe_anc_cached(anc, safe, ctx, depth, s_tag, s_ext_ancs, s_ext_cache, s_outer_blocked, wrap_anc=False):
    """Evaluate a safe non-SCC ancestor node with per-solve caching when context-safe."""
    use_cache = (
        not (_M3_ON or _W27_AGREE_ON)
        and s_ext_cache is not None
        and ("<scc-in-ext>", s_tag) not in ctx.current_path
        and not any(
            k in s_ext_ancs and k != anc and k not in s_outer_blocked
            for k in set.__iter__(ctx.current_path)
        )
    )
    if use_cache:
        ek = (anc, safe[0])
        ec = s_ext_cache.get(ek)
        if ec is not None:
            cd, cst, cspan = ec
            if fo4_state._TAINT_STACK and depth + cspan > fo4_state._TAINT_STACK[-1][3]:
                fo4_state._TAINT_STACK[-1][3] = depth + cspan
            return (cd, cst)
        tf0 = fo4_state._TAINT_STACK[-1] if fo4_state._TAINT_STACK else None
        prev_trunc = tf0[2] if tf0 is not None else False
        prev_maxd = tf0[3] if tf0 is not None else depth
        if tf0 is not None:
            tf0[2] = False
            tf0[3] = depth
        if wrap_anc:
            ctx.current_path.add(anc)
        try:
            cd, cst = calculate_tree_delay(safe[1], ctx, depth, _ctx_signed=True)
        finally:
            if wrap_anc:
                ctx.current_path.discard(anc)
        if tf0 is not None:
            sub_trunc = tf0[2]
            sub_maxd = tf0[3]
            cspan = max(0, sub_maxd - depth)
            tf0[2] = prev_trunc or sub_trunc
            tf0[3] = max(prev_maxd, sub_maxd)
        else:
            sub_trunc = False
            cspan = 0
        if not sub_trunc:
            s_ext_cache[ek] = (cd, cst, cspan)
        return (cd, cst)
    if wrap_anc:
        ctx.current_path.add(anc)
    try:
        return calculate_tree_delay(safe[1], ctx, depth, _ctx_signed=True)
    finally:
        if wrap_anc:
            ctx.current_path.discard(anc)


def _scc_is_ready(k, current_path, s_ready, s_ready_ext=None, s_track_toks=()):
    """Test whether SCC member `k` is ready while recording the dependency on `current_path`."""
    if s_track_toks:
        active_hubs = [w for w in s_track_toks if w in current_path]
        if active_hubs:
            for w in active_hubs:
                if ("<scc-r-no>", k, w) not in current_path:
                    return False
            return k in s_ready
        return ("<scc-ready>", k) in current_path and k in s_ready
    if not (("<scc-ready>", k) in current_path and k in s_ready):
        return False
    if s_ready_ext is not None:
        exts = s_ready_ext.get(k)
        if exts:
            for w in exts:
                if w in current_path:
                    return False
    return True


def _eval_future_scc_prewrite(name, ctx, depth, s_tag, s_comp, s_ready, s_cbt, s_sc, s_wctx, s_ext_ancs, s_ext_cache=None, s_outer_blocked=frozenset(), s_ready_ext=None, s_track_toks=()):
    """Evaluate pre-write value for a future dense-SCC member using ready siblings and safe ancestors."""
    gmap = ctx.signal_map
    current_path = ctx.current_path
    best_d, best_st = -1.0, []

    def _merge(fd, fst):
        nonlocal best_d, best_st
        if fd > best_d or (fd == best_d and _is_const_only(best_st) and not _is_const_only(fst)):
            best_d, best_st = fd, fst

    anc_cands = []
    seen = set()
    if '[' in name:
        pfx = name[:name.find('[') + 1]
        indexed = fo4_state._ARRAY_BASE_INDEX.get(pfx, ())
        if indexed:
            for sib in _opt_overlapping_siblings_cached(ctx, name, indexed):
                if _scc_is_ready(sib, current_path, s_ready, s_ready_ext, s_track_toks):
                    rv = s_ready[sib]
                    _merge(rv[0], rv[1])
                elif sib in s_ext_ancs and sib not in seen:
                    seen.add(sib)
                    anc_cands.append(sib)
    if '.' in name:
        parts = name.split('.')
        for i in range(len(parts) - 1, 0, -1):
            p = '.'.join(parts[:i])
            if p not in seen:
                seen.add(p)
                anc_cands.append(p)
    if '[' in name:
        cand = name
        while cand.endswith(']'):
            nxt = _strip_trailing_bracket_group(cand)
            if not nxt:
                break
            cand = nxt
            if cand not in seen:
                seen.add(cand)
                anc_cands.append(cand)
        base0 = name.split('[', 1)[0]
        if base0 and base0 not in seen:
            seen.add(base0)
            anc_cands.append(base0)
    for anc in anc_cands:
        if anc not in gmap or anc in s_comp or anc in current_path:
            continue
        safe = _safe_anc_default_node(ctx, anc, s_tag, s_cbt, s_sc, wire_ctx=s_wctx)
        if safe is None:
            continue
        fd, fst = _eval_safe_anc_cached(
            anc, safe, ctx, depth + 1, s_tag, s_ext_ancs, s_ext_cache, s_outer_blocked, wrap_anc=True,
        )
        _merge(fd, fst)
    if isinstance(gmap.get(name), dict) and gmap[name].get("kind") == "ArtificialMux" and name not in current_path:
        safe = _safe_anc_default_node(ctx, name, s_tag, s_cbt, s_sc, wire_ctx=s_wctx)
        if safe is not None:
            fd, fst = _eval_safe_anc_cached(
                name, safe, ctx, depth + 1, s_tag, s_ext_ancs, s_ext_cache, s_outer_blocked, wrap_anc=True,
            )
            _merge(fd, fst)
    if not best_st:
        fo4_state._DIAG_LOOPBRK_MADE[0] += 1
        return (0.0, [_make_stage(0.0, "LoopBreak", signal=name,
                                  stop={"cls": "LOOPBRK", "raw": name,
                                        "line": "dense-scc-future"})])
    return (max(0.0, best_d), best_st)


_NAT_SPLIT_RE = re.compile(r"(\d+)")


def _natural_sig_sort_key(s):
    """Canonical natural sort key so dense-SCC order is independent of gmap insertion order."""
    return tuple((0, int(p)) if p.isdigit() else (1, p) for p in _NAT_SPLIT_RE.split(s))


def _interleaved_scc_order(comp_ordered):
    """Round-robin interleave multi-array or multi-row keys while keeping canonical natural order."""
    groups = {}
    for u in comp_ordered:
        base = u.split('[', 1)[0] if '[' in u else u
        groups.setdefault(base, []).append(u)
    if len(groups) < 2:
        groups = {}
        for u in comp_ordered:
            par = _strip_trailing_bracket_group(u) if u.endswith(']') else u
            groups.setdefault(par or u, []).append(u)
    if len(groups) < 2:
        return comp_ordered
    streams = [groups[k] for k in sorted(groups, key=_natural_sig_sort_key)]
    out = []
    max_len = max(len(st) for st in streams)
    for i in range(max_len):
        for st in streams:
            if i < len(st):
                out.append(st[i])
    return tuple(out)


def _scc_direct_dep_graph(ctx, comp, comp_ordered, ext_ancs_set, gmap,
                          scc_tag=None, comp_by_tag=None, safe_cache=None, wire_ctx=None,
                          outer_blocked=frozenset(), tested_out=None, ext_cands_out=None):
    """Build non-DynSel direct/overlapping-sibling dependency graph (preds, succs, has_dynsel) over `comp`."""
    comp_idx = {u: i for i, u in enumerate(comp_ordered)}
    comp_by_pfx = {}
    for u in comp_ordered:
        if '[' in u:
            comp_by_pfx.setdefault(u[:u.find('[') + 1], []).append(u)
    has_dynsel = any(_has_nonlit_opt_bracket(u) for u in comp_ordered)

    def _wire_is_blocked(name):
        if tested_out is not None:
            tested_out.add(name)
        if _M3_ON and _M3_STACK:
            _M3_STACK[-1][0].add(name)
            _M3_STACK[-1][5].add(name)
        return name in outer_blocked

    def _ext_anc_walks_full(name, check_blocked=True):
        if scc_tag is None or name not in gmap:
            return False
        if check_blocked and _wire_is_blocked(name):
            return False
        safe = _safe_anc_default_node(
            ctx, name, scc_tag, comp_by_tag, safe_cache, wire_ctx=wire_ctx
        )
        return safe is None or safe[0] != "full"

    def _collect_direct_refs(node, allow_ext_anc=True):
        nonlocal has_dynsel
        if not isinstance(node, (dict, list)):
            return ((), (), ())
        comp_refs = set()
        wire_refs = set()
        ext_refs = set()
        stack = [node]
        seen = set()
        while stack:
            cur = stack.pop()
            if not isinstance(cur, (dict, list)):
                continue
            cid = id(cur)
            if cid in seen:
                continue
            seen.add(cid)
            if isinstance(cur, dict):
                ck = cur.get("kind", "")
                if ck == "DynSel":
                    has_dynsel = True
                    for sk in ("index", "selectors", "selector"):
                        sv = cur.get(sk)
                        if isinstance(sv, (dict, list)):
                            stack.append(sv)
                    continue
                if ck in _OPT_REF_KS:
                    nm = get_node_name(cur)
                    if nm:
                        nn = _normalize_brackets(nm) if '[' in nm else nm
                        if nm in comp:
                            comp_refs.add(nm)
                            if _has_nonlit_opt_bracket(nn):
                                has_dynsel = True
                        elif nn in comp:
                            comp_refs.add(nn)
                            if _has_nonlit_opt_bracket(nn):
                                has_dynsel = True
                        elif _has_nonlit_opt_bracket(nn):
                            pfx = nn[:nn.find('[') + 1]
                            pool = comp_by_pfx.get(pfx, ())
                            if pool:
                                matched = [s for s in pool if fo4_state.sym_key_may_alias(nn, s, ext_part_sel=True)]
                                if matched:
                                    has_dynsel = True
                                    if ((len(pool) <= 16 and any(_has_nonlit_opt_bracket(p) for p in pool))
                                            or 0 < len(matched) * 2 < len(pool)):
                                        comp_refs.update(matched)
                                    else:
                                        for _ms in matched:
                                            if _has_nonlit_opt_bracket(_ms):
                                                comp_refs.add(_ms)
                        else:
                            _direct_hit = nm if nm in gmap else (nn if nn in gmap else None)
                            if _direct_hit is not None:
                                if _direct_hit not in ext_ancs_set:
                                    if not _wire_is_blocked(_direct_hit):
                                        wire_refs.add(_direct_hit)
                                elif allow_ext_anc and _ext_anc_walks_full(_direct_hit):
                                    ext_refs.add(_direct_hit)
                            _is_sub_b = False
                            _dot_hit = None
                            if '.' in nn:
                                _parts_nn = nn.split('.')
                                for _pi in range(len(_parts_nn) - 1, 0, -1):
                                    _pref_nn = '.'.join(_parts_nn[:_pi])
                                    if _pref_nn in gmap:
                                        _dot_hit = _pref_nn
                                        if ('[' in _pref_nn
                                                and (nn.endswith(']') or '.' in nn[len(_pref_nn):])):
                                            _is_sub_b = True
                                        break
                            if '[' in nn:
                                pfx = nn[:nn.find('[') + 1]
                                idx = fo4_state._ARRAY_BASE_INDEX.get(pfx, ())
                                deeper_hits = ()
                                if idx:
                                    deeper_hits = _opt_deeper_map(ctx, pfx, idx).get(nn + "[", ())
                                    for s in deeper_hits:
                                        if s in comp:
                                            comp_refs.add(s)
                                _base_arr = None
                                _cand_b = nn
                                while _cand_b.endswith(']'):
                                    _nxt_b = _strip_trailing_bracket_group(_cand_b)
                                    if not _nxt_b:
                                        break
                                    _cand_b = _nxt_b
                                    if _cand_b in gmap:
                                        _base_arr = _cand_b
                                        break
                                if _base_arr is None:
                                    _fb_b = nn.split('[', 1)[0]
                                    if _fb_b in gmap:
                                        _base_arr = _fb_b
                            else:
                                idx = ()
                                deeper_hits = ()
                                _base_arr = None
                                if not nn.endswith("_dpin"):
                                    _arr_base_hits = fo4_state._ARRAY_BASE_INDEX.get(nn + "[", ())
                                    if _arr_base_hits and (
                                        _direct_hit is None
                                        or _is_const_init_entry(gmap[_direct_hit])
                                        or (isinstance(gmap[_direct_hit], dict)
                                            and gmap[_direct_hit].get("kind") != "ArtificialMux")
                                    ):
                                        for s in _arr_base_hits:
                                            if s in comp:
                                                comp_refs.add(s)
                            if _direct_hit is None:
                                _fb_tgt = _dot_hit if _dot_hit is not None else _base_arr
                                if _fb_tgt is not None:
                                    if _fb_tgt in comp:
                                        comp_refs.add(_fb_tgt)
                                    elif _fb_tgt not in ext_ancs_set:
                                        if _dot_hit is not None or not _wire_is_blocked(_fb_tgt):
                                            wire_refs.add(_fb_tgt)
                                    elif allow_ext_anc and _ext_anc_walks_full(_fb_tgt, check_blocked=(_dot_hit is None)):
                                        ext_refs.add(_fb_tgt)
                            if idx and (deeper_hits
                                    or _is_sub_b
                                    or _is_folded_select_read(nn)
                                    or (_direct_hit is None and (
                                        _base_arr is None
                                        or '[' in _base_arr
                                        or _base_arr in fo4_state._OPTIONAL_WRITE_KEYS
                                    ))
                                    or (_direct_hit is not None and (
                                        nn.count('[') >= 2
                                        or nm in fo4_state._OPTIONAL_WRITE_KEYS
                                        or nn in fo4_state._OPTIONAL_WRITE_KEYS
                                    ))):
                                for s in _opt_overlapping_siblings_cached(ctx, nn, idx):
                                    if s in comp:
                                        comp_refs.add(s)
                        if ck in ("ElementSelectExpression", "IdentifierSelectName", "MemberAccessExpression", "ScopedName"):
                            chain_stk = [cur]
                            chain_seen = set()
                            while chain_stk:
                                chain = chain_stk.pop()
                                if not isinstance(chain, dict):
                                    continue
                                _chid = id(chain)
                                if _chid in chain_seen:
                                    continue
                                chain_seen.add(_chid)
                                chk = chain.get("kind", "")
                                if chk == "DynSel":
                                    has_dynsel = True
                                    for sk in ("index", "selectors", "selector"):
                                        sv = chain.get(sk)
                                        if isinstance(sv, (dict, list)):
                                            stack.append(sv)
                                elif chk == "ElementSelectExpression":
                                    sv = chain.get("selector")
                                    if isinstance(sv, (dict, list)):
                                        stack.append(sv)
                                    chain_stk.append(chain.get("left") or chain.get("value") or chain.get("expr"))
                                elif chk == "IdentifierSelectName":
                                    sv = chain.get("selectors")
                                    if isinstance(sv, (dict, list)):
                                        stack.append(sv)
                                elif chk == "MemberAccessExpression":
                                    chain_stk.append(
                                        chain.get("value") or chain.get("expression")
                                        or chain.get("expr") or chain.get("left")
                                    )
                                elif chk == "ScopedName":
                                    chain_stk.append(chain.get("left"))
                                    chain_stk.append(chain.get("right"))
                            continue
                for kk, vv in cur.items():
                    if kk not in _OPT_SKIP_KS and isinstance(vv, (dict, list)):
                        stack.append(vv)
            else:
                for it in cur:
                    if isinstance(it, (dict, list)):
                        stack.append(it)
        return (comp_refs, wire_refs, ext_refs)

    comp_direct_mask = {}
    comp_wire_refs = {}
    wire_direct_mask = {}
    wire_adj = {}
    wire_seen = set()
    wire_nodes = []
    ext_queue = []
    ext_seen = set()
    for v in comp_ordered:
        crefs, wrefs, erefs = _collect_direct_refs(gmap.get(v), allow_ext_anc=True)
        dm = 0
        for r in crefs:
            dm |= (1 << comp_idx[r])
        comp_direct_mask[v] = dm
        comp_wire_refs[v] = list(wrefs) + list(erefs)
        for w in wrefs:
            if w not in wire_seen:
                wire_seen.add(w)
                wire_nodes.append(w)
        for ea in erefs:
            if ea not in ext_seen:
                ext_seen.add(ea)
                ext_queue.append(ea)

    wi = 0
    while wi < len(wire_nodes):
        w = wire_nodes[wi]
        wi += 1
        crefs, wrefs, erefs = _collect_direct_refs(gmap.get(w), allow_ext_anc=True)
        dm = 0
        for r in crefs:
            dm |= (1 << comp_idx[r])
        wire_direct_mask[w] = dm
        nxt_ws = []
        for nw in wrefs:
            nxt_ws.append(nw)
            if nw not in wire_seen:
                wire_seen.add(nw)
                wire_nodes.append(nw)
        for ea in erefs:
            nxt_ws.append(ea)
            if ea not in ext_seen:
                ext_seen.add(ea)
                ext_queue.append(ea)
        wire_adj[w] = nxt_ws

    # Phase 2: scan ext_anc nodes (and any newly reached wires) with allow_ext_anc=False
    # matching runtime in_ext_tok re-entry prevention.
    for ea in ext_queue:
        if ea not in wire_seen:
            wire_seen.add(ea)
            wire_nodes.append(ea)
    while wi < len(wire_nodes):
        w = wire_nodes[wi]
        wi += 1
        crefs, wrefs, _ = _collect_direct_refs(gmap.get(w), allow_ext_anc=False)
        dm = 0
        for r in crefs:
            dm |= (1 << comp_idx[r])
        wire_direct_mask[w] = dm
        nxt_ws = []
        for nw in wrefs:
            nxt_ws.append(nw)
            if nw not in wire_seen:
                wire_seen.add(nw)
                wire_nodes.append(nw)
        wire_adj[w] = nxt_ws

    # Condense the induced wire subgraph via iterative Tarjan SCC (no hop cap).
    wire_reach = {}
    wire_has_ext = {}
    w_cnt = 0
    w_indices = {}
    w_low = {}
    w_stack = []
    w_on = set()
    for wroot in wire_nodes:
        if wroot in w_indices:
            continue
        w_cs = [(wroot, iter(wire_adj[wroot]))]
        w_indices[wroot] = w_low[wroot] = w_cnt
        w_cnt += 1
        w_stack.append(wroot)
        w_on.add(wroot)
        while w_cs:
            wv, wit = w_cs[-1]
            try:
                ww = next(wit)
                if ww not in w_indices:
                    w_indices[ww] = w_low[ww] = w_cnt
                    w_cnt += 1
                    w_stack.append(ww)
                    w_on.add(ww)
                    w_cs.append((ww, iter(wire_adj[ww])))
                elif ww in w_on:
                    if w_indices[ww] < w_low[wv]:
                        w_low[wv] = w_indices[ww]
            except StopIteration:
                w_cs.pop()
                if w_cs:
                    wpar = w_cs[-1][0]
                    if w_low[wv] < w_low[wpar]:
                        w_low[wpar] = w_low[wv]
                if w_low[wv] == w_indices[wv]:
                    wcomp = []
                    while True:
                        ww = w_stack.pop()
                        w_on.discard(ww)
                        wcomp.append(ww)
                        if ww == wv:
                            break
                    wcomp_set = set(wcomp)
                    cmask = 0
                    cext = False
                    for ww in wcomp:
                        cmask |= wire_direct_mask[ww]
                        if ww in ext_seen:
                            cext = True
                        for nxt in wire_adj[ww]:
                            if nxt not in wcomp_set:
                                cmask |= wire_reach[nxt]
                                if wire_has_ext[nxt]:
                                    cext = True
                    if cmask == 0:
                        cext = True
                    for ww in wcomp:
                        wire_reach[ww] = cmask
                        wire_has_ext[ww] = cext

    dir_preds = {}
    dir_succs = {u: [] for u in comp_ordered}
    for v in comp_ordered:
        rm = comp_direct_mask[v]
        for w in comp_wire_refs[v]:
            rm |= wire_reach[w]
            if ext_cands_out is not None and wire_has_ext[w]:
                ext_cands_out.add(v)
        if ext_cands_out is not None:
            nv = gmap.get(v)
            if isinstance(nv, dict) and nv.get("kind") == "ArtificialMux" and len(nv.get("branches") or ()) >= 2:
                ext_cands_out.add(v)
        rm &= ~(1 << comp_idx[v])
        preds = set()
        m = rm
        while m:
            lsb = m & -m
            u = comp_ordered[lsb.bit_length() - 1]
            preds.add(u)
            dir_succs[u].append(v)
            m ^= lsb
        dir_preds[v] = preds
    for u in comp_ordered:
        if '[' not in u:
            continue
        _pfx_u = u[:u.find('[') + 1]
        _idx_u = fo4_state._ARRAY_BASE_INDEX.get(_pfx_u, ())
        if not _idx_u:
            continue
        for _dk in _opt_deeper_map(ctx, _pfx_u, _idx_u).get(u + "[", ()):
            if _dk in comp_idx and _dk != u:
                dir_preds[u].add(_dk)
                if u not in dir_succs[_dk]:
                    dir_succs[_dk].append(u)
                dir_preds[_dk].add(u)
                if _dk not in dir_succs[u]:
                    dir_succs[u].append(_dk)
    return (dir_preds, dir_succs, has_dynsel)


def _scc_kahn_order(comp_ordered, dir_preds, dir_succs, tie_rank, seed_first=None):
    """Deterministic Kahn topological ordering with cycle-breaking min-in-degree heuristic."""
    in_deg = {u: len(dir_preds[u]) for u in comp_ordered}
    unplaced = set(comp_ordered)
    order = []
    q = deque()
    had_cycle = False
    if seed_first is not None and seed_first in unplaced:
        unplaced.discard(seed_first)
        order.append(seed_first)
        for v in dir_succs[seed_first]:
            if v in unplaced:
                in_deg[v] -= 1
    zeros = [u for u in comp_ordered if u in unplaced and in_deg[u] == 0]
    zeros.sort(key=lambda u: tie_rank[u])
    q.extend(zeros)
    while unplaced:
        if not q:
            had_cycle = True
            pick = min(unplaced, key=lambda u: (in_deg[u], -len(dir_succs[u]), tie_rank[u]))
            q.append(pick)
        u = q.popleft()
        if u not in unplaced:
            continue
        unplaced.discard(u)
        order.append(u)
        new_zeros = []
        for v in dir_succs[u]:
            if v in unplaced:
                in_deg[v] -= 1
                if in_deg[v] == 0:
                    new_zeros.append(v)
        if new_zeros:
            new_zeros.sort(key=lambda x: tie_rank[x])
            q.extend(new_zeros)
    return (tuple(order), had_cycle)


def _in_comp_or_field_alias(k, comp, gmap, ctx=None):
    """True iff `k` is internal to `comp` (member, pass token, or pure non-gmap struct-field/slice resolving into `comp`)."""
    if k in comp:
        return True
    if isinstance(k, tuple) and k:
        if k[0] in ("<scc-ready>", "<scc-cur>", "<scc-r-no>", "<scc-hub-local>"):
            return True
        if k[0] == "<w4-lhs-2d>" and len(k) > 1 and k[1] in comp:
            return True
    if isinstance(k, str) and k.startswith(_W31B_ANC) and k[len(_W31B_ANC):] in comp:
        return True
    if isinstance(k, str) and ('.' in k or '[' in k) and k not in gmap:
        if k in fo4_state._OPTIONAL_WRITE_KEYS:
            return False
        _pref_cands = []
        if k.endswith(']') and '[' in k:
            _c = k
            while _c.endswith(']'):
                _n = _strip_trailing_bracket_group(_c)
                if not _n:
                    break
                _c = _n
                if _c in gmap:
                    _pref_cands.append((_c, True))
                    break
        if not _pref_cands and '.' in k:
            parts = k.split('.')
            for i in range(len(parts) - 1, 0, -1):
                _p = '.'.join(parts[:i])
                if _p in gmap:
                    _pref_cands.append((_p, False))
                    break
        for pref, _is_br_slice in _pref_cands:
            if pref not in comp:
                return False
            if _is_br_slice:
                if '[' not in pref:
                    return False
            elif '[' in k[len(pref) + 1:]:
                return False
            tn = gmap[pref]
            if isinstance(tn, dict):
                tk = tn.get("kind", "")
                if tk == "PortCrossing" and extract_single_name(tn.get("expr", {})):
                    return False
                if tk in ("IdentifierName", "IdentifierSelectName", "MemberAccessExpression",
                          "ElementSelectExpression", "ScopedName") and extract_single_name(tn):
                    return False
            if fo4_state._STRUCT_MEMBER_CHILDREN.get(k):
                return False
            nk = _normalize_brackets(k) if '[' in k else k
            if nk != k and (
                nk in gmap
                or nk in fo4_state._OPTIONAL_WRITE_KEYS
                or fo4_state._STRUCT_MEMBER_CHILDREN.get(nk)
            ):
                return False
            if '[' in nk:
                sym_cands, _ = _get_sym_alias_keys(nk, gmap, include_dyn_sym=True)
                if sym_cands and any(sk not in comp for sk in sym_cands):
                    return False
                _kpfx = nk[:nk.find('[') + 1]
                _kidx = fo4_state._ARRAY_BASE_INDEX.get(_kpfx, ())
                if _kidx:
                    if ctx is None:
                        return False
                    _kdeep = _opt_deeper_map(ctx, _kpfx, _kidx).get(nk + "[", ())
                    if _kdeep and (_is_br_slice or any(ck not in comp for ck in _kdeep)):
                        return False
                    _, _, _kdot = _opt_bucket_info(ctx, _kpfx, _kidx)
                    _kdk = _kdot.get(nk)
                    if _kdk and any(ck not in comp for ck in _kdk):
                        return False
                    for _sib in _opt_overlapping_siblings_cached(ctx, nk, _kidx):
                        if _sib != pref and _sib in gmap and _sib not in comp:
                            return False
                elif _is_br_slice:
                    for _sk in fo4_state._ARRAY_SYM_INDEX.get(_kpfx, ()):
                        if _sk not in comp and fo4_state.sym_key_may_alias(nk, _sk, ext_part_sel=True):
                            return False
            return True
    return False


def _solve_dense_scc(ctx, tag, outer_blocked, start_depth=1):
    """Solve dense SCC `tag` via canonical direct-dep condensation, cyclic 2-BFS+DFS passes, and C4 group-max."""
    smap, _, comp_by_tag, safe_cache, wire_ctx = _opt_dense_scc_info(ctx)
    comp, _ = comp_by_tag[tag]
    gmap = ctx.signal_map
    ext_ancs = _scc_ext_ancestors(tag, comp, gmap, safe_cache)
    ext_ancs_set = frozenset(ext_ancs)
    comp_ordered = tuple(sorted(comp, key=_natural_sig_sort_key))
    rev_ordered = tuple(reversed(comp_ordered))
    interleaved_ordered = _interleaved_scc_order(comp_ordered)
    interleaved_rev = tuple(reversed(interleaved_ordered))
    rank_fwd = {u: i for i, u in enumerate(comp_ordered)}
    active_tok = ("<scc-active>", tag)
    in_ext_tok = ("<scc-in-ext>", tag)
    ext_val_cache = {}

    saved_taint = fo4_state._TAINT_STACK[:]
    fo4_state._TAINT_STACK.clear()
    col_frame = [set(), set(), False, 0]
    fo4_state._TAINT_STACK.append(col_frame)
    saved_lhs = fo4_state._W4_LHS[0]
    saved_root = fo4_state._W4_RHS_ROOT[0]
    saved_wide = _W31_WIDE[0]
    _dt = fo4_state._DYN_TRACKER[0]
    if _dt is not None:
        _dt.push_frame()
    if _M3_ON:
        _m3_push()
    if _M2_ON:
        _M2_STACK.append([0, 0, 0])
    scc_taint = frozenset()
    scc_tested = frozenset()
    scc_dyn = None
    scc_m3 = None
    scc_trunc = False
    scc_span = 0
    e_scc = frozenset()
    n_scc = frozenset()
    excl = comp | {in_ext_tok, active_tok, ("<scc-hub-local>", tag, 1), ("<scc-hub-local>", tag, 2)}
    try:
        track_ext = safe_cache.get(("_hub_wires", tag), frozenset()) - ext_ancs_set
        track_ext_toks = tuple(sorted(track_ext)) if 0 < len(track_ext) <= 16 else ()

        def _eval_pass(order, initial_ready=None, shared_memos=None):
            ready = dict(initial_ready) if initial_ready is not None else {}
            ready_ext = {u: _extract_scc_ext_wires(v[1], track_ext) for u, v in ready.items()}
            ready_toks = {("<scc-ready>", u) for u in ready}
            if track_ext_toks:
                for _ru in ready:
                    _re = ready_ext[_ru]
                    for _hw in track_ext_toks:
                        if _hw not in _re:
                            ready_toks.add(("<scc-r-no>", _ru, _hw))
            _share_pass = (
                shared_memos is None
                and len(order) > 1
                and fo4_state._O1_MEMO_ON[0]
                and not (
                    _M3_ON or _W27_AGREE_ON or _M23_ON or _M2_ON
                    or _W30_IN[0] or _PERF2B_CHECK or fo4_state._DYN_TRACKER[0] is not None
                )
            )
            _pass_memo = {} if _share_pass else None
            _pass_wmemo = {} if _share_pass else None
            _pass_dag = {} if _share_pass else None
            _pass_ssa_seq = 0
            _pass_w1_gen = fo4_state._W1_GENERATION[0]
            for cur_v in order:
                if shared_memos is not None:
                    _sub_memo, _sub_wmemo = shared_memos
                elif _share_pass:
                    _sub_memo = _pass_memo
                    _sub_wmemo = _pass_wmemo
                else:
                    _sub_memo = {}
                    _sub_wmemo = {}
                _cp_cls = M3DepSet if _M3_ON else DepSet
                _base_cp = outer_blocked | ready_toks | {cur_v, ("<scc-cur>", cur_v), active_tok}
                sub_ctx = RunCtx(
                    gmap, _sub_memo, _cp_cls(_base_cp),
                    ctx.rhs_deps, ctx.inst_map, wmemo=_sub_wmemo, in_icg_en=ctx.in_icg_en,
                )
                if _pass_dag is not None:
                    if len(_pass_dag) > 65536 or fo4_state._W1_GENERATION[0] != _pass_w1_gen:
                        _pass_dag.clear()
                        if fo4_state._W1_GENERATION[0] != _pass_w1_gen:
                            ctx.bool_opt_memo.clear()
                        _pass_w1_gen = fo4_state._W1_GENERATION[0]
                    sub_ctx.dag_memo = _pass_dag
                    sub_ctx.ssa_frame_seq = _pass_ssa_seq
                sub_ctx.opt_sib_memo = ctx.opt_sib_memo
                sub_ctx.opt_bucket_memo = ctx.opt_bucket_memo
                sub_ctx.opt_deeper_memo = ctx.opt_deeper_memo
                sub_ctx.opt_scc_map = ctx.opt_scc_map
                sub_ctx.opt_scc_vals = ctx.opt_scc_vals
                sub_ctx.mux_nosel_memo = ctx.mux_nosel_memo
                sub_ctx.signed_path_memo = ctx.signed_path_memo
                sub_ctx.signed_memo = ctx.signed_memo
                sub_ctx.signed_gen = ctx.signed_gen
                sub_ctx.canon_memo = ctx.canon_memo
                sub_ctx.const_int_memo = ctx.const_int_memo
                sub_ctx.sg_target_memo = ctx.sg_target_memo
                sub_ctx.ast_has_sg_memo = ctx.ast_has_sg_memo
                sub_ctx.gf2_flatten_memo = ctx.gf2_flatten_memo
                sub_ctx.bool_opt_memo = ctx.bool_opt_memo
                sub_ctx.seq_self_ref_memo = ctx.seq_self_ref_memo
                sub_ctx.scc_step = (
                    tag, comp, cur_v, ready, comp_by_tag, safe_cache,
                    wire_ctx, smap, ext_ancs_set, ext_val_cache, outer_blocked, ready_ext,
                    track_ext_toks,
                )
                fo4_state._W4_LHS[0] = cur_v
                fo4_state._W4_RHS_ROOT[0] = gmap[cur_v]
                try:
                    d, st = calculate_tree_delay(gmap[cur_v], sub_ctx, start_depth, _ctx_signed=True)
                    if not cur_v.endswith("_dpin"):
                        if '[' in cur_v:
                            d, st = _walk_sym_aliases(
                                cur_v, sub_ctx, start_depth, d, st, include_dyn_sym=(cur_v.count('[') >= 2),
                            )
                            if _is_folded_select_read(cur_v):
                                d, st = _walk_deeper_partial_children(cur_v, sub_ctx, start_depth, d, st)
                            elif cur_v.count('[') >= 2 or ':' in cur_v:
                                d, st = _walk_partial_agg_enclosing(
                                    cur_v, sub_ctx, start_depth, d, st,
                                    skip_key=cur_v, include_deeper=False, include_ancestors=False,
                                )
                        if cur_v in fo4_state._OPTIONAL_WRITE_KEYS:
                            d, st = _walk_optional_write_fallback(cur_v, sub_ctx, start_depth, d, st)
                    _cur_re = _extract_scc_ext_wires(st, track_ext)
                    ready_ext[cur_v] = _cur_re
                    ready[cur_v] = (d, _with_signal(st, cur_v))
                    ready_toks.add(("<scc-ready>", cur_v))
                    if track_ext_toks:
                        for _hw in track_ext_toks:
                            if _hw not in _cur_re:
                                ready_toks.add(("<scc-r-no>", cur_v, _hw))
                finally:
                    if _pass_dag is not None:
                        _pass_ssa_seq = sub_ctx.ssa_frame_seq
                    if _M23_ON and shared_memos is None:
                        _sub_memo.clear()
                        _sub_wmemo.clear()
                        ctx.opt_scc_vals.setdefault("_m23_pin", []).extend((_sub_memo, _sub_wmemo))
            return ready

        def _merge_pass(dst, pass_vals):
            for v, (dn, stn) in pass_vals.items():
                if v not in dst:
                    dst[v] = (dn, stn)
                    continue
                dc, stc = dst[v]
                if dn > dc or (dn == dc and _is_const_only(stc) and not _is_const_only(stn)):
                    dst[v] = (dn, stn)

        def _promote_c4_group(dst, group):
            best_d, best_st = -1.0, []
            for u in group:
                du, stu = dst[u]
                if du > best_d or (du == best_d and _is_const_only(best_st) and not _is_const_only(stu)):
                    best_d, best_st = du, stu
            if best_d < 0.0:
                return
            for u in group:
                du, stu = dst[u]
                if best_d > du or (best_d == du and _is_const_only(stu) and not _is_const_only(best_st)):
                    dst[u] = (best_d, _with_signal(best_st, u))

        _ext_entry_cands = set()
        dir_preds, dir_succs, _has_dynsel = _scc_direct_dep_graph(
            ctx, comp, comp_ordered, ext_ancs_set, gmap,
            scc_tag=tag, comp_by_tag=comp_by_tag, safe_cache=safe_cache, wire_ctx=wire_ctx,
            outer_blocked=outer_blocked, tested_out=col_frame[1], ext_cands_out=_ext_entry_cands,
        )
        combined = {}
        ran_orders = set()
        has_dir_edges = any(dir_preds.values())
        if not has_dir_edges:
            _merge_pass(combined, _eval_pass(interleaved_ordered))
            _merge_pass(combined, _eval_pass(interleaved_rev))
            _promote_c4_group(combined, comp_ordered)
        else:
            # Iterative Tarjan following dir_preds emits sub-SCCs in topological dataflow order.
            d_cnt = 0
            d_idx = {}
            d_low = {}
            d_stk = []
            d_on = set()
            dir_sccs = []
            for root in comp_ordered:
                if root in d_idx:
                    continue
                d_cs = [(root, iter(sorted(dir_preds[root], key=lambda u: rank_fwd[u])))]
                d_idx[root] = d_low[root] = d_cnt
                d_cnt += 1
                d_stk.append(root)
                d_on.add(root)
                while d_cs:
                    dv, dit = d_cs[-1]
                    try:
                        dw = next(dit)
                        if dw not in d_idx:
                            d_idx[dw] = d_low[dw] = d_cnt
                            d_cnt += 1
                            d_stk.append(dw)
                            d_on.add(dw)
                            d_cs.append((dw, iter(sorted(dir_preds[dw], key=lambda u: rank_fwd[u]))))
                        elif dw in d_on:
                            if d_idx[dw] < d_low[dv]:
                                d_low[dv] = d_idx[dw]
                    except StopIteration:
                        d_cs.pop()
                        if d_cs:
                            dpar = d_cs[-1][0]
                            if d_low[dv] < d_low[dpar]:
                                d_low[dpar] = d_low[dv]
                        if d_low[dv] == d_idx[dv]:
                            sc = []
                            while True:
                                dw = d_stk.pop()
                                d_on.discard(dw)
                                sc.append(dw)
                                if dw == dv:
                                    break
                            sc.sort(key=lambda u: rank_fwd[u])
                            dir_sccs.append(tuple(sc))

            cyclic_sub_sccs = [sc for sc in dir_sccs if len(sc) >= 2]
            if not cyclic_sub_sccs:
                _merge_pass(combined, _eval_pass(interleaved_ordered))
                _merge_pass(combined, _eval_pass(interleaved_rev))
                ran_orders.add(interleaved_ordered)
                ran_orders.add(interleaved_rev)
                topo_fwd, _ = _scc_kahn_order(comp_ordered, dir_preds, dir_succs, rank_fwd)
                if topo_fwd not in ran_orders:
                    ran_orders.add(topo_fwd)
                    _merge_pass(combined, _eval_pass(topo_fwd))
            else:
                def _cyclic_sc_orders(sc, entry_weights=None):
                    sc_set = set(sc)
                    d_succ = {
                        u: sorted((v for v in dir_succs[u] if v in sc_set and v != u), key=lambda x: rank_fwd[x])
                        for u in sc
                    }
                    d_pred = {
                        u: sorted((p for p in dir_preds[u] if p in sc_set and p != u), key=lambda x: rank_fwd[x])
                        for u in sc
                    }
                    u_adj = {u: set(d_succ[u]) | set(d_pred[u]) for u in sc}
                    u_adj_sorted = {
                        u: sorted(nbs, key=lambda x: (len(u_adj[x]), rank_fwd[x]))
                        for u, nbs in u_adj.items()
                    }

                    def _bfs_far(src):
                        bq = deque([(src, 0)])
                        bseen = {src}
                        far = src
                        best_dist = -1
                        while bq:
                            cur_u, dist_u = bq.popleft()
                            if dist_u > best_dist or (dist_u == best_dist and rank_fwd[cur_u] < rank_fwd[far]):
                                best_dist = dist_u
                                far = cur_u
                            for nb in u_adj_sorted[cur_u]:
                                if nb not in bseen:
                                    bseen.add(nb)
                                    bq.append((nb, dist_u + 1))
                        return far

                    start0 = min(sc, key=lambda u: (len(d_pred[u]), len(u_adj[u]), rank_fwd[u]))
                    end_a = _bfs_far(start0)
                    end_b = _bfs_far(end_a)

                    def _undir_dfs(seed):
                        visited_order = []
                        dfs_seen = set()
                        dfs_stk = [seed]
                        while dfs_stk:
                            cur_u = dfs_stk.pop()
                            if cur_u in dfs_seen:
                                continue
                            dfs_seen.add(cur_u)
                            visited_order.append(cur_u)
                            for nb in reversed(u_adj_sorted[cur_u]):
                                if nb not in dfs_seen:
                                    dfs_stk.append(nb)
                        for u in sc:
                            if u not in dfs_seen:
                                visited_order.append(u)
                        return tuple(visited_order)

                    def _dir_walk(seed, adj, rev_adj, rev_tie=False):
                        out = []
                        seen = set()
                        unvis_out = {u: len(adj[u]) for u in sc}
                        placed_in = {u: 0 for u in sc}
                        unvis_list = list(sc)
                        cur = seed
                        while len(out) < len(sc):
                            if cur is None or cur in seen:
                                unvis_list = [u for u in unvis_list if u not in seen]
                                cur = min(
                                    unvis_list,
                                    key=lambda u: (-placed_in[u], len(rev_adj[u]), -rank_fwd[u] if rev_tie else rank_fwd[u]),
                                )
                            seen.add(cur)
                            out.append(cur)
                            for p in rev_adj[cur]:
                                unvis_out[p] -= 1
                            for v in adj[cur]:
                                placed_in[v] += 1
                            nxt = None
                            nxt_k = None
                            for v in adj[cur]:
                                if v in seen:
                                    continue
                                uo = unvis_out[v]
                                rk = -rank_fwd[v] if rev_tie else rank_fwd[v]
                                k = (1 if uo == 0 else 0, uo, len(adj[v]), rk)
                                if nxt is None or k < nxt_k:
                                    nxt = v
                                    nxt_k = k
                            cur = nxt
                        return tuple(out)

                    hot_entries = []
                    if entry_weights:
                        hot_entries = [
                            u for u, w in sorted(entry_weights.items(), key=lambda kv: (-kv[1], rank_fwd[kv[0]]))
                            if w >= 0.0
                        ][:2]
                    max_in = max(sc, key=lambda u: (len(d_pred[u]), -len(d_succ[u]), -rank_fwd[u]))
                    hub_seed = [max_in] if len(d_pred[max_in]) > 1 else []
                    junc_seeds = []
                    if len(sc) <= 128 and sum(len(d_succ[u]) for u in sc) <= 4 * len(sc):
                        juncs = sorted(
                            (u for u in sc if len(d_succ[u]) >= 2 or len(d_pred[u]) >= 2),
                            key=lambda u: (-(len(d_succ[u]) + len(d_pred[u])), rank_fwd[u]),
                        )[:8]
                        for ju in juncs:
                            junc_seeds.extend(d_succ[ju][:4])
                            junc_seeds.extend(d_pred[ju][:4])
                        raw_seeds = (
                            [end_a, end_b, start0]
                            + list(u_adj_sorted[end_a][:3])
                            + list(u_adj_sorted[end_b][:3])
                            + [min(sc, key=lambda u: (len(d_succ[u]), len(u_adj[u]), rank_fwd[u]))]
                            + hub_seed
                            + junc_seeds
                            + hot_entries
                        )
                    else:
                        raw_seeds = [end_a, end_b] + hub_seed + hot_entries
                    seeds = []
                    for s in raw_seeds:
                        if s not in seeds:
                            seeds.append(s)

                    cands = []
                    seen_ord = set()

                    def _add_ord(ord_t):
                        if ord_t not in seen_ord:
                            seen_ord.add(ord_t)
                            cands.append(ord_t)

                    u_a = _undir_dfs(end_a)
                    _add_ord(u_a)
                    _add_ord(tuple(reversed(u_a)))
                    nat_sc = tuple(sc)
                    _add_ord(nat_sc)
                    _add_ord(tuple(reversed(nat_sc)))
                    _do_rev_tie = bool(junc_seeds) and len(sc) <= 64
                    for s in seeds:
                        _add_ord(_dir_walk(s, d_succ, d_pred))
                        _add_ord(tuple(reversed(_dir_walk(s, d_pred, d_succ))))
                        if _do_rev_tie:
                            _add_ord(_dir_walk(s, d_succ, d_pred, rev_tie=True))
                            _add_ord(tuple(reversed(_dir_walk(s, d_pred, d_succ, rev_tie=True))))

                    def _score_ord(ord_t):
                        dp = {}
                        edges_ok = 0
                        for u in ord_t:
                            best_p = 0
                            for p in d_pred[u]:
                                pv = dp.get(p)
                                if pv is not None:
                                    edges_ok += 1
                                    if pv > best_p:
                                        best_p = pv
                            dp[u] = best_p + 1
                        return (max(dp.values(), default=0), sum(dp.values()), edges_ok)

                    scored = sorted(
                        ((_score_ord(o), i, o) for i, o in enumerate(cands)),
                        key=lambda x: (x[0], -x[1]),
                        reverse=True,
                    )
                    best1 = scored[0][2]
                    if (len(sc) >= 4
                            and best1[-1] in d_pred[best1[0]]
                            and all(len(d_pred[u]) == 1 and len(d_succ[u]) == 1 for u in sc)):
                        _half = len(sc) // 2
                        best2 = best1[_half:] + best1[:_half]
                    else:
                        best2 = None
                        for _, _, o in scored[1:]:
                            if o[0] != best1[0] and o[-1] != best1[-1]:
                                best2 = o
                                break
                        if best2 is None:
                            best2 = tuple(reversed(best1))
                    extras = []
                    for e_hot in hot_entries:
                        if (e_hot != best1[0] and e_hot != best2[0]
                                and all(e_hot != ex[0] for ex in extras)):
                            e_cands = [o for _, _, o in scored if o[0] == e_hot]
                            extras.append(e_cands[0] if e_cands else _dir_walk(e_hot, d_succ, d_pred))
                    if (len(d_pred[max_in]) >= 3
                            and len(d_succ[max_in]) == 1
                            and max_in in _ext_entry_cands
                            and max_in != best1[0]
                            and max_in != best2[0]
                            and all(max_in != ex[0] for ex in extras)):
                        h_cands = [o for _, _, o in scored if o[0] == max_in]
                        extras.append(h_cands[0] if h_cands else _dir_walk(max_in, d_succ, d_pred))
                    return (best1, best2, extras)

                def _probe_ext_weights(sc, seed_in):
                    w_map = {
                        u: max((seed_in[p][0] for p in dir_preds[u] if p in seed_in), default=-1.0)
                        for u in sc
                    }
                    if _has_dynsel and len(sc) > 16:
                        return w_map
                    probe_us = list(sc) if len(sc) <= 64 else [u for u in sc if u in _ext_entry_cands]
                    if len(probe_us) > 64:
                        probe_us = sorted(probe_us, key=lambda u: (-len(dir_preds[u]), rank_fwd[u]))[:64]
                    _pmemos = (
                        ({}, {})
                        if (fo4_state._O1_MEMO_ON[0]
                            and not (_M3_ON or _W27_AGREE_ON or _M23_ON or _M2_ON
                                     or _W30_IN[0] or _PERF2B_CHECK or fo4_state._DYN_TRACKER[0] is not None))
                        else None
                    )
                    for u in probe_us:
                        res_u = _eval_pass((u,), initial_ready=seed_in, shared_memos=_pmemos)
                        du = res_u[u][0]
                        if du > w_map[u]:
                            w_map[u] = du
                    return w_map

                def _is_dense_clique_sc(sc):
                    n_sc = len(sc)
                    if n_sc < 32:
                        return False
                    sc_set = set(sc)
                    in_degs = [sum(1 for p in dir_preds[u] if p in sc_set and p != u) for u in sc]
                    edges_in = sum(in_degs)
                    if edges_in >= n_sc * min(16, n_sc // 2):
                        return True
                    return sum(1 for d in in_degs if d >= 16) >= 8

                def _dense_clique_orders(sc):
                    sc_set = set(sc)
                    in_deg = {u: sum(1 for p in dir_preds[u] if p in sc_set and p != u) for u in sc}
                    out_deg = {u: sum(1 for v in dir_succs[u] if v in sc_set and v != u) for u in sc}
                    max_in = max(in_deg.values(), default=0)
                    hi_thr = max(8, max_in // 2)
                    hi_nodes = [u for u in sc if in_deg[u] >= hi_thr]
                    lo_nodes = [u for u in sc if in_deg[u] < hi_thr]
                    if hi_nodes and lo_nodes:
                        def _grp_key(u):
                            b0 = u.find('[')
                            b1 = u.find(']', b0) if b0 >= 0 else -1
                            if b0 >= 0 and b1 > b0 and u[b0 + 1:b1].isdigit():
                                return (0, int(u[b0 + 1:b1]))
                            return (1, rank_fwd[u])
                        lo_by_g = {}
                        for u in lo_nodes:
                            lo_by_g.setdefault(_grp_key(u), []).append(u)
                        gkeys = sorted(lo_by_g)
                        hi_fwd = sorted(hi_nodes, key=lambda u: (-in_deg[u], -out_deg[u], rank_fwd[u]))
                        hi_rev = sorted(hi_nodes, key=lambda u: (-in_deg[u], -out_deg[u], -rank_fwd[u]))
                        g0 = sorted(lo_by_g[gkeys[0]], key=lambda u: (in_deg[u], -out_deg[u], rank_fwd[u]))
                        rest_f = [u for gk in gkeys[1:] for u in lo_by_g[gk]]
                        rest_f.sort(key=lambda u: (in_deg[u], -out_deg[u], rank_fwd[u]))
                        p_fwd = tuple(g0 + hi_fwd[1:] + rest_f + hi_fwd[:1])
                        gl = sorted(lo_by_g[gkeys[-1]], key=lambda u: (in_deg[u], -out_deg[u], -rank_fwd[u]))
                        rest_r = [u for gk in gkeys[:-1] for u in lo_by_g[gk]]
                        rest_r.sort(key=lambda u: (in_deg[u], -out_deg[u], -rank_fwd[u]))
                        p_rev = tuple(gl + hi_rev[1:] + rest_r + hi_rev[:1])
                        return [p_fwd] if p_rev == p_fwd else [p_fwd, p_rev]
                    rev_sc = tuple(reversed(sc))
                    return [sc] if rev_sc == sc else [sc, rev_sc]

                if len(dir_sccs) == 1:
                    sc = dir_sccs[0]
                    if _is_dense_clique_sc(sc):
                        for sc_ord in _dense_clique_orders(sc):
                            if sc_ord not in ran_orders:
                                ran_orders.add(sc_ord)
                                _merge_pass(combined, _eval_pass(sc_ord))
                    else:
                        _merge_pass(combined, _eval_pass(interleaved_ordered))
                        _merge_pass(combined, _eval_pass(interleaved_rev))
                        ran_orders.add(interleaved_ordered)
                        ran_orders.add(interleaved_rev)
                        entry_w = _probe_ext_weights(sc, {})
                        ca, cb, extras = _cyclic_sc_orders(sc, entry_weights=entry_w)
                        sc_orders = [ca] if cb == ca else [ca, cb]
                        for ex in extras:
                            if ex not in sc_orders:
                                sc_orders.append(ex)
                        for sc_ord in sc_orders:
                            if sc_ord not in ran_orders:
                                ran_orders.add(sc_ord)
                                _merge_pass(combined, _eval_pass(sc_ord))
                    _promote_c4_group(combined, sc)
                else:
                    _skip_pre_passes = (
                        any(_is_dense_clique_sc(sc) for sc in cyclic_sub_sccs)
                    )
                    if not _skip_pre_passes:
                        _merge_pass(combined, _eval_pass(interleaved_ordered))
                        _merge_pass(combined, _eval_pass(interleaved_rev))
                        ran_orders.add(interleaved_ordered)
                        ran_orders.add(interleaved_rev)
                    topo_vals = {}
                    sing_batch = []
                    for sc in dir_sccs:
                        if len(sc) == 1:
                            sing_batch.append(sc[0])
                            continue
                        if sing_batch:
                            _merge_pass(topo_vals, _eval_pass(tuple(sing_batch), initial_ready=topo_vals))
                            sing_batch = []
                        if _is_dense_clique_sc(sc):
                            seed_in = dict(topo_vals)
                            for sc_ord in _dense_clique_orders(sc):
                                _merge_pass(topo_vals, _eval_pass(sc_ord, initial_ready=seed_in))
                            _promote_c4_group(topo_vals, sc)
                        else:
                            seed_in = dict(topo_vals)
                            entry_w = _probe_ext_weights(sc, seed_in)
                            ca, cb, extras = _cyclic_sc_orders(sc, entry_weights=entry_w)
                            sc_orders = [ca] if cb == ca else [ca, cb]
                            for ex in extras:
                                if ex not in sc_orders:
                                    sc_orders.append(ex)
                            for sc_ord in sc_orders:
                                _merge_pass(topo_vals, _eval_pass(sc_ord, initial_ready=seed_in))
                            _promote_c4_group(topo_vals, sc)
                    if sing_batch:
                        _merge_pass(topo_vals, _eval_pass(tuple(sing_batch), initial_ready=topo_vals))
                    _merge_pass(combined, topo_vals)
                    for sc in cyclic_sub_sccs:
                        _promote_c4_group(combined, sc)
        scc_taint = frozenset(col_frame[0])
        scc_tested = frozenset(
            k for k in (col_frame[1] - excl) if not _in_comp_or_field_alias(k, comp, gmap, ctx)
        )
        scc_trunc = bool(col_frame[2])
        scc_span = max(0, col_frame[3] - start_depth)
        e_scc = scc_tested & outer_blocked
        n_scc = scc_tested - outer_blocked
    finally:
        if _M2_ON:
            _M2_STACK.pop()
        if _M3_ON:
            m3_fr = _m3_final(_M3_STACK.pop())
            scc_m3 = (
                frozenset(k for k in (m3_fr[0] - excl) if not _in_comp_or_field_alias(k, comp, gmap, ctx)),
                frozenset(k for k in (m3_fr[5] - excl) if not _in_comp_or_field_alias(k, comp, gmap, ctx)),
            )
        dfr = _dt.pop_frame() if _dt is not None else None
        if dfr is not None:
            scc_dyn = (frozenset(dfr[0]), frozenset(dfr[1]))
        fo4_state._TAINT_STACK[:] = saved_taint
        fo4_state._W4_LHS[0] = saved_lhs
        fo4_state._W4_RHS_ROOT[0] = saved_root
        _W31_WIDE[0] = saved_wide
    res = (combined, scc_taint, scc_tested, scc_dyn, scc_m3, scc_trunc, scc_span)
    if not scc_trunc:
        entries = ctx.opt_scc_vals.setdefault(tag, [])
        if len(entries) >= 64:
            entries.pop(0)
        entries.append((e_scc, n_scc, res))
    return res


def _w4_scc_dispatch(name, node, ctx, depth):
    """Intercept dense-SCC member and ancestor lookups inside _w4_walk_signal."""
    if depth > fo4_state._DELAY_MAX_DEPTH:
        return None
    gmap = ctx.signal_map
    scc_step = ctx.scc_step

    def _run_scc(tgt_tag, tgt_comp):
        active_tok = ("<scc-active>", tgt_tag)
        if active_tok in ctx.current_path:
            fo4_state._DIAG_LOOPBRK_MADE[0] += 1
            if _M3_ON and _M3_STACK:
                _M3_STACK[-1][0].add(active_tok)
                _M3_STACK[-1][5].add(active_tok)
            return (0.0, [_make_stage(0.0, "LoopBreak", signal=name,
                                      stop={"cls": "LOOPBRK", "raw": name,
                                            "line": "dense-scc-cross"})])
        outer_blocked = frozenset(
            k for k in set.__iter__(ctx.current_path) if not _in_comp_or_field_alias(k, tgt_comp, gmap, ctx)
        )
        res = None
        entries = ctx.opt_scc_vals.get(tgt_tag)
        if entries:
            for e_scc, n_scc, cand_res in entries:
                if e_scc <= outer_blocked and n_scc.isdisjoint(outer_blocked):
                    if depth + cand_res[6] > fo4_state._DELAY_MAX_DEPTH:
                        fo4_state._W22["o1_depth_span_rejects"] += 1
                        continue
                    res = cand_res
                    break
        if res is None:
            res = _solve_dense_scc(ctx, tgt_tag, outer_blocked, start_depth=max(1, depth))
        combined, scc_taint, scc_tested, scc_dyn, scc_m3, scc_trunc, scc_span = res
        if scc_taint:
            fo4_state._CAPPED_TAINT |= scc_taint
            if fo4_state._TAINT_STACK:
                fo4_state._TAINT_STACK[-1][0] |= scc_taint
        if fo4_state._TAINT_STACK:
            _tf = fo4_state._TAINT_STACK[-1]
            if scc_tested:
                if _W27_AGREE_ON:
                    _w27_merge(_tf, scc_tested)
                else:
                    _tf[1] |= scc_tested
            if scc_trunc:
                _tf[2] = True
            _eff_d = depth + scc_span
            if _eff_d > _tf[3]:
                _tf[3] = _eff_d
        _dt = fo4_state._DYN_TRACKER[0]
        if _dt is not None and scc_dyn is not None:
            _dt._hits |= scc_dyn[0]
            _dt._misses |= scc_dyn[1]
            if _dt._stack:
                _dt._stack[-1][0] |= scc_dyn[0]
                _dt._stack[-1][1] |= scc_dyn[1]
        if _M3_ON and _M3_STACK and scc_m3 is not None:
            _M3_STACK[-1][0] |= scc_m3[0]
            _M3_STACK[-1][5] |= scc_m3[1]
        return combined.get(name)

    if scc_step is None:
        smap, _, comp_by_tag, _, _ = _opt_dense_scc_info(ctx)
        if not smap:
            return None
        tag = smap.get(name)
        if tag is None or node is not gmap.get(name):
            return None
        return _run_scc(tag, comp_by_tag[tag][0])
    s_tag, s_comp, s_cur_v, s_ready, s_cbt, s_sc, s_wctx, s_smap, s_ext_ancs, s_ext_cache, s_outer_blocked, s_ready_ext, s_track_toks = scc_step
    if name in s_comp:
        if _scc_is_ready(name, ctx.current_path, s_ready, s_ready_ext, s_track_toks):
            return s_ready[name]
        if ("<scc-cur>", name) in ctx.current_path and name == s_cur_v:
            fo4_state._DIAG_LOOPBRK_MADE[0] += 1
            return (0.0, [_make_stage(0.0, "LoopBreak", signal=name,
                                      stop={"cls": "LOOPBRK", "raw": name,
                                            "line": "dense-scc-self"})])
        pre_d, pre_st = _eval_future_scc_prewrite(
            name, ctx, depth, s_tag, s_comp, s_ready, s_cbt, s_sc, s_wctx, s_ext_ancs,
            s_ext_cache=s_ext_cache, s_outer_blocked=s_outer_blocked, s_ready_ext=s_ready_ext,
            s_track_toks=s_track_toks,
        )
        _hl1_tok = ("<scc-hub-local>", s_tag, 1)
        _hl2_tok = ("<scc-hub-local>", s_tag, 2)
        _hl_next = (
            _hl1_tok if _hl1_tok not in ctx.current_path
            else (_hl2_tok if _hl2_tok not in ctx.current_path else None)
        )
        if (_hl_next is not None and node is gmap.get(name)
                and s_track_toks and any(w in ctx.current_path for w in s_track_toks)
                and isinstance(node, dict) and node.get("kind") == "ArtificialMux"
                and node.get("selects")):
            _hl_hk = ("_hl_info", s_tag, name)
            _hl_info = s_sc.get(_hl_hk)
            if _hl_info is None:
                _tset = set(s_track_toks)
                _const_kinds = ("IntegerVectorExpression", "IntegerLiteral", "UnbasedUnsizedLiteralExpression")
                _brs = node.get("branches") or ()
                _all_const_br = all(isinstance(b, dict) and b.get("kind") in _const_kinds for b in _brs)
                _sel_hubs = any(
                    bool(_tset.intersection(extract_signals(s)))
                    for s in (node.get("selects") or ())
                )
                _br_has_hub = any(bool(_tset.intersection(extract_signals(b))) for b in _brs) if not _all_const_br else False
                _ok_br = _all_const_br or (_sel_hubs and not _br_has_hub)
                _node_hubs = tuple(sorted(_tset.intersection(extract_signals(node))))
                _hl_info = (_ok_br, _node_hubs)
                s_sc[_hl_hk] = _hl_info
            _ok_br, _node_hubs = _hl_info
            if _ok_br and all(w in ctx.current_path for w in _node_hubs):
                _hl_had_name = set.__contains__(ctx.current_path, name)
                ctx.current_path.add(_hl_next)
                if not _hl_had_name:
                    ctx.current_path.add(name)
                try:
                    loc_d, loc_st = calculate_tree_delay(node, ctx, depth, _ctx_signed=True)
                finally:
                    if not _hl_had_name:
                        ctx.current_path.discard(name)
                    ctx.current_path.discard(_hl_next)
                if loc_d > pre_d or (loc_d == pre_d and _is_const_only(pre_st) and not _is_const_only(loc_st)):
                    return (loc_d, loc_st)
        return (pre_d, pre_st)
    if name in s_ext_ancs:
        in_ext_tok = ("<scc-in-ext>", s_tag)
        safe = _safe_anc_default_node(ctx, name, s_tag, s_cbt, s_sc, wire_ctx=s_wctx)
        if safe is not None and (safe[0] == "full" or in_ext_tok in ctx.current_path):
            return _eval_safe_anc_cached(
                name, safe, ctx, depth, s_tag, s_ext_ancs, s_ext_cache, s_outer_blocked, wrap_anc=False,
            )
        if in_ext_tok not in ctx.current_path and node is gmap.get(name):
            ctx.current_path.add(in_ext_tok)
            try:
                return calculate_tree_delay(node, ctx, depth, _ctx_signed=True)
            finally:
                ctx.current_path.discard(in_ext_tok)
        if safe is None:
            fo4_state._DIAG_LOOPBRK_MADE[0] += 1
            return (0.0, [_make_stage(0.0, "LoopBreak", signal=name,
                                      stop={"cls": "LOOPBRK", "raw": name,
                                            "line": "dense-scc-anc"})])
        return _eval_safe_anc_cached(
            name, safe, ctx, depth, s_tag, s_ext_ancs, s_ext_cache, s_outer_blocked, wrap_anc=False,
        )
    if s_smap:
        tag2 = s_smap.get(name)
        if tag2 is not None and tag2 != s_tag and node is gmap.get(name):
            return _run_scc(tag2, s_cbt[tag2][0])
    return None


def _walk_optional_write_fallback_m3(lookup_name, ctx, _depth, cur_d, cur_st, win_kid, all_kids=None):
    """Also walk ancestor defaults and deeper children for optional covering-loop writes."""
    if not lookup_name or lookup_name not in fo4_state._OPTIONAL_WRITE_KEYS or lookup_name.endswith("_dpin"):
        return (cur_d, cur_st, win_kid)
    global_signal_map = ctx.signal_map
    current_path = ctx.current_path
    if '[' in lookup_name and lookup_name.endswith(']') and lookup_name.count('[') == 1:
        _bpos = lookup_name.find('[')
        _base0 = lookup_name[:_bpos]
        _pfx0 = lookup_name[:_bpos + 1]
        if _base0 and '.' in _base0:
            _ps0 = _base0.split('.')
            _has_dot_p = any('.'.join(_ps0[:_i0]) in global_signal_map for _i0 in range(len(_ps0) - 1, 0, -1))
        else:
            _has_dot_p = False
        if (not _has_dot_p
                and not fo4_state._STRUCT_MEMBER_CHILDREN.get(lookup_name)
                and (_base0 not in global_signal_map or _base0 in current_path)):
            _indexed0 = fo4_state._ARRAY_BASE_INDEX.get(_pfx0, ())
            _pb0, _has_nested0, _dot_map0 = _opt_bucket_info(ctx, _pfx0, _indexed0)
            _inner0 = lookup_name[_bpos + 1:-1]
            if (not _has_nested0
                    and not _dot_map0.get(lookup_name)
                    and (not _pb0
                         or (not _pb0[11] and _inner0 and _inner0.isascii() and _inner0.isdigit())
                         or not _opt_overlapping_siblings_cached(ctx, lookup_name, _indexed0))):
                return (cur_d, cur_st, win_kid)
    smap, agg_smap, comp_by_tag, safe_cache, wire_ctx = _opt_dense_scc_info(ctx)
    _scc_step = ctx.scc_step
    best_d, best_st = cur_d, cur_st
    visited = {lookup_name}
    full_visited = {lookup_name}
    synth_visited = set()
    seen_dot_alias = set()
    worklist = [(lookup_name, False, False)]
    wi = 0

    def _merge(fd, fst, kid=None):
        nonlocal best_d, best_st, win_kid
        if fd > best_d or (fd == best_d and _is_const_only(best_st) and not _is_const_only(fst)):
            best_d, best_st = fd, fst
            if _M3_ON and kid is not None:
                win_kid = kid

    def _walk_anc_guarded(anc, anc_node, _scc_mk, from_sib):
        _force_safe_scc = _scc_step is not None and anc in _scc_step[8]
        if not _force_safe_scc and (_scc_mk is None or _scc_mk not in current_path):
            visited.add(anc)
            if not from_sib:
                full_visited.add(anc)
            _k0 = len(_M3_STACK[-1][1]) if (_M3_ON and _M3_STACK) else 0
            if _scc_mk is not None:
                current_path.add(_scc_mk)
            current_path.add(anc)
            try:
                fd, fst = _w4_walk_signal(anc, anc_node, ctx, _depth + 1)
                sub_win = _m3_kid() if (_M3_ON and _M3_STACK and len(_M3_STACK[-1][1]) > _k0) else None
                if all_kids is not None and _M3_ON and _M3_STACK:
                    all_kids.extend(range(_k0, len(_M3_STACK[-1][1])))
            finally:
                current_path.discard(anc)
                if _scc_mk is not None:
                    current_path.discard(_scc_mk)
            _merge(fd, fst, sub_win)
            if anc in fo4_state._OPTIONAL_WRITE_KEYS:
                worklist.append((anc, from_sib, False))
        else:
            # Inside a dense SCC, preserve non-SCC ancestor defaults without poisoning wmemo.
            _eff_mk = _scc_step[0] if _force_safe_scc else _scc_mk
            _eff_cbt = _scc_step[4] if _force_safe_scc else comp_by_tag
            _eff_sc = _scc_step[5] if _force_safe_scc else safe_cache
            _eff_wctx = _scc_step[6] if _force_safe_scc else wire_ctx
            safe = _safe_anc_default_node(ctx, anc, _eff_mk, _eff_cbt, _eff_sc, wire_ctx=_eff_wctx)
            if safe is not None:
                kind_s, snode = safe
                if kind_s == "synth":
                    svk = (anc, _eff_mk)
                    if svk in synth_visited:
                        return
                    synth_visited.add(svk)
                else:
                    visited.add(anc)
                    if not from_sib:
                        full_visited.add(anc)
                _k0 = len(_M3_STACK[-1][1]) if (_M3_ON and _M3_STACK) else 0
                if _force_safe_scc and not (_M3_ON or _W27_AGREE_ON):
                    fd, fst = _eval_safe_anc_cached(
                        anc, safe, ctx, _depth + 1, _scc_step[0], _scc_step[8],
                        _scc_step[9], _scc_step[10], wrap_anc=True,
                    )
                    sub_win = None
                else:
                    current_path.add(anc)
                    try:
                        if kind_s == "full":
                            fd, fst = _w4_walk_signal(anc, snode, ctx, _depth + 1)
                        else:
                            fd, fst = calculate_tree_delay(snode, ctx, _depth + 1)
                        sub_win = _m3_kid() if (_M3_ON and _M3_STACK and len(_M3_STACK[-1][1]) > _k0) else None
                        if all_kids is not None and _M3_ON and _M3_STACK:
                            all_kids.extend(range(_k0, len(_M3_STACK[-1][1])))
                    finally:
                        current_path.discard(anc)
                _merge(fd, fst, sub_win)
                if not _force_safe_scc and kind_s == "full" and anc in fo4_state._OPTIONAL_WRITE_KEYS:
                    worklist.append((anc, from_sib, False))

    while wi < len(worklist):
        cur_k, from_sib, rewalk_full = worklist[wi]
        wi += 1
        local_ancs = set()
        _scc_mk = smap.get(cur_k)

        # 1. Dot-prefix fallback (also populates local_ancs and propagates full_visited on rewalk_full).
        if '.' in cur_k:
            parts = cur_k.split('.')
            for i in range(len(parts) - 1, 0, -1):
                prefix = '.'.join(parts[:i])
                if prefix not in global_signal_map:
                    continue
                local_ancs.add(prefix)
                target_node = global_signal_map[prefix]
                base_name = ""
                if isinstance(target_node, dict):
                    if target_node.get("kind") == "PortCrossing":
                        base_name = extract_single_name(target_node.get("expr", {}))
                    elif target_node.get("kind") in _OPT_REF_KS:
                        base_name = extract_single_name(target_node)
                if base_name:
                    if not rewalk_full:
                        suffix = '.'.join(parts[i:])
                        dk = (prefix, f"{base_name}.{suffix}")
                        if dk not in seen_dot_alias and prefix not in current_path:
                            seen_dot_alias.add(dk)
                            _k0 = len(_M3_STACK[-1][1]) if (_M3_ON and _M3_STACK) else 0
                            current_path.add(prefix)
                            try:
                                new_node = {"kind": "IdentifierName", "identifier": {"text": f"{base_name}.{suffix}"}}
                                fd, fst = calculate_tree_delay(new_node, ctx, _depth + 1)
                                sub_win = _m3_kid() if (_M3_ON and _M3_STACK and len(_M3_STACK[-1][1]) > _k0) else None
                                if all_kids is not None and _M3_ON and _M3_STACK:
                                    all_kids.extend(range(_k0, len(_M3_STACK[-1][1])))
                            finally:
                                current_path.discard(prefix)
                            _merge(fd, fst, sub_win)
                elif prefix not in current_path:
                    if prefix in visited:
                        if not from_sib and prefix not in full_visited and prefix in fo4_state._OPTIONAL_WRITE_KEYS:
                            full_visited.add(prefix)
                            worklist.append((prefix, False, True))
                    elif not rewalk_full:
                        _walk_anc_guarded(prefix, target_node, _scc_mk, from_sib)
                break

        # 2a. Bracket-strip and base-array fallback (mirrors Site C).
        if '[' in cur_k:
            anc_cands = []
            cand = cur_k
            while cand.endswith(']'):
                nxt = _strip_trailing_bracket_group(cand)
                if not nxt:
                    break
                cand = nxt
                anc_cands.append(cand)
            base0 = cur_k.split('[', 1)[0]
            if base0:
                anc_cands.append(base0)
            for anc in anc_cands:
                if anc in local_ancs or anc not in global_signal_map or anc in current_path:
                    continue
                if anc in visited:
                    if not from_sib and anc not in full_visited and anc in fo4_state._OPTIONAL_WRITE_KEYS:
                        full_visited.add(anc)
                        worklist.append((anc, False, True))
                    continue
                if not rewalk_full:
                    _walk_anc_guarded(anc, global_signal_map[anc], _scc_mk, from_sib)

        # 2b. Overlapping siblings (under scc_step, skip future members and read ready ones in O(1)).
        if '[' in cur_k and not from_sib:
            _pfx = cur_k[:cur_k.find('[') + 1]
            _indexed = fo4_state._ARRAY_BASE_INDEX.get(_pfx, ())
            sibs = _opt_overlapping_siblings_cached(ctx, cur_k, _indexed)
            if sibs:
                for sib in sibs:
                    if sib in visited or sib in local_ancs or sib not in global_signal_map or sib in current_path:
                        continue
                    if _scc_step is not None:
                        if sib in _scc_step[1] and not _scc_is_ready(sib, current_path, _scc_step[3], _scc_step[11], _scc_step[12]):
                            continue
                        if sib in _scc_step[8]:
                            _walk_anc_guarded(sib, global_signal_map[sib], _scc_mk, True)
                            continue
                    visited.add(sib)
                    _k0 = len(_M3_STACK[-1][1]) if (_M3_ON and _M3_STACK) else 0
                    current_path.add(sib)
                    try:
                        fd, fst = _w4_walk_signal(sib, global_signal_map[sib], ctx, _depth + 1)
                        sub_win = _m3_kid() if (_M3_ON and _M3_STACK and len(_M3_STACK[-1][1]) > _k0) else None
                        if all_kids is not None and _M3_ON and _M3_STACK:
                            all_kids.extend(range(_k0, len(_M3_STACK[-1][1])))
                    finally:
                        current_path.discard(sib)
                    _merge(fd, fst, sub_win)
                    if (sib in fo4_state._OPTIONAL_WRITE_KEYS
                            and not (_scc_step is not None and _scc_is_ready(sib, current_path, _scc_step[3], _scc_step[11], _scc_step[12]))):
                        worklist.append((sib, True, False))

        # 3a. Deeper array-element children (O(1) deeper_map lookup).
        if not rewalk_full:
            _has_brk = '[' in cur_k
            _pfx3 = (cur_k[:cur_k.find('[') + 1] if _has_brk else cur_k + "[")
            _indexed3 = fo4_state._ARRAY_BASE_INDEX.get(_pfx3, ())
            if _indexed3:
                _need_agg = (
                    not _has_brk
                    or bool(_opt_deeper_map(ctx, _pfx3, _indexed3).get(cur_k + "[", ()))
                )
                if _need_agg:
                    _k_before = len(_M3_STACK[-1][1]) if (_M3_ON and _M3_STACK) else 0
                    _added_cur = not set.__contains__(current_path, cur_k)
                    if _added_cur:
                        current_path.add(cur_k)
                    try:
                        agg = _aggregate_elem_max(cur_k, ctx, _depth)
                    finally:
                        if _added_cur:
                            current_path.discard(cur_k)
                    if agg is not None:
                        _agg_win = None
                        if _M3_ON and _M3_STACK:
                            if all_kids is not None:
                                all_kids.extend(range(_k_before, len(_M3_STACK[-1][1])))
                            _agg_win = _M3_STACK[-1][3][0] if _M3_STACK[-1][3] else None
                        _merge(agg[0], agg[1], _agg_win)

        # 3b. Struct-member children (also propagates transitive full_visited on rewalk_full).
        _st_kids = list(fo4_state._STRUCT_MEMBER_CHILDREN.get(cur_k, ()))
        if '[' in cur_k:
            _pfx4 = cur_k[:cur_k.find('[') + 1]
            _indexed4 = fo4_state._ARRAY_BASE_INDEX.get(_pfx4, ())
            if _indexed4:
                _, _, _dot_map = _opt_bucket_info(ctx, _pfx4, _indexed4)
                _extra = _dot_map.get(cur_k)
                if _extra:
                    _st_seen = set(_st_kids)
                    for _k in _extra:
                        if _k not in _st_seen:
                            _st_seen.add(_k)
                            _st_kids.append(_k)
        for ck in _st_kids:
            if ck in local_ancs or ck in current_path or ck not in global_signal_map:
                continue
            if _scc_step is not None and ck in _scc_step[1] and not _scc_is_ready(ck, current_path, _scc_step[3], _scc_step[11], _scc_step[12]):
                continue
            if ck in visited:
                if not from_sib and ck not in full_visited and ck in fo4_state._OPTIONAL_WRITE_KEYS:
                    full_visited.add(ck)
                    worklist.append((ck, False, True))
                continue
            if not rewalk_full:
                visited.add(ck)
                if not from_sib:
                    full_visited.add(ck)
                _k0 = len(_M3_STACK[-1][1]) if (_M3_ON and _M3_STACK) else 0
                current_path.add(ck)
                try:
                    fd, fst = _w4_walk_signal(ck, global_signal_map[ck], ctx, _depth + 1)
                    ck_win = _m3_kid() if (_M3_ON and _M3_STACK and len(_M3_STACK[-1][1]) > _k0) else None
                    if all_kids is not None and _M3_ON and _M3_STACK:
                        all_kids.extend(range(_k0, len(_M3_STACK[-1][1])))
                finally:
                    current_path.discard(ck)
                _merge(fd, fst, ck_win)
                if ck in fo4_state._OPTIONAL_WRITE_KEYS:
                    worklist.append((ck, from_sib, False))

    return (best_d, best_st, win_kid)


def _walk_optional_write_fallback(lookup_name, ctx, _depth, cur_d, cur_st, base_kid=None):
    """Also walk ancestor defaults and deeper children for optional covering-loop writes."""
    if not lookup_name or lookup_name not in fo4_state._OPTIONAL_WRITE_KEYS or lookup_name.endswith("_dpin"):
        return (cur_d, cur_st)
    if _M3_ON and _M3_STACK:
        win_kid = (
            _M3_STACK[-1][3][0] if _M3_STACK[-1][3]
            else (base_kid if base_kid is not None else (_m3_kid() if _M3_STACK[-1][1] else None))
        )
        all_kids = list(range(len(_M3_STACK[-1][1])))
    else:
        win_kid = None
        all_kids = None
    best_d, best_st, win_kid = _walk_optional_write_fallback_m3(
        lookup_name, ctx, _depth, cur_d, cur_st, win_kid, all_kids=all_kids
    )
    if _M3_ON and _M3_STACK:
        _m3_keep(win_kid)
        _m3_keepB_from(all_kids, win_kid)
    return (best_d, best_st)


def _walk_deeper_partial_children(lookup_name, ctx, _depth, cur_d, cur_st, base_kid=None):
    """Walk deeper partial/member writes and overlapping siblings for a folded whole-element read."""
    if not lookup_name or '[' not in lookup_name or lookup_name.endswith("_dpin"):
        return (cur_d, cur_st)
    global_signal_map = ctx.signal_map
    current_path = ctx.current_path
    _scc_step = ctx.scc_step
    _pfx = lookup_name[:lookup_name.find('[') + 1]
    _indexed = fo4_state._ARRAY_BASE_INDEX.get(_pfx, ())
    _p_brk = lookup_name + "["
    cands = []
    seen = set()
    if _indexed:
        for k in _opt_deeper_map(ctx, _pfx, _indexed).get(_p_brk, ()):
            if k not in seen:
                seen.add(k)
                cands.append(k)
        _, _, _dot_map = _opt_bucket_info(ctx, _pfx, _indexed)
        for k in _dot_map.get(lookup_name, ()):
            if k not in seen:
                seen.add(k)
                cands.append(k)
        for sib in _opt_overlapping_siblings_cached(ctx, lookup_name, _indexed):
            if sib not in seen:
                seen.add(sib)
                cands.append(sib)
    for ck in fo4_state._STRUCT_MEMBER_CHILDREN.get(lookup_name, ()):
        if ck not in seen:
            seen.add(ck)
            cands.append(ck)
    if _scc_step is not None:
        _sc_comp, _sc_ready = _scc_step[1], _scc_step[3]
        active = [
            ck for ck in cands
            if ck != lookup_name and ck in global_signal_map and ck not in current_path
            and (ck not in _sc_comp or _scc_is_ready(ck, current_path, _sc_ready, _scc_step[11], _scc_step[12]))
        ]
    else:
        active = [ck for ck in cands if ck != lookup_name and ck in global_signal_map and ck not in current_path]
    if not active:
        return (cur_d, cur_st)
    if _M3_ON and _M3_STACK:
        win_kid = (
            _M3_STACK[-1][3][0] if _M3_STACK[-1][3]
            else (base_kid if base_kid is not None else (_m3_kid() if _M3_STACK[-1][1] else None))
        )
        all_kids = list(range(len(_M3_STACK[-1][1])))
    else:
        win_kid = None
        all_kids = None
    best_d, best_st = cur_d, cur_st
    for ck in active:
        _k0 = len(_M3_STACK[-1][1]) if (_M3_ON and _M3_STACK) else 0
        current_path.add(ck)
        try:
            fd, fst = _w4_walk_signal(ck, global_signal_map[ck], ctx, _depth + 1)
            sub_win = _m3_kid() if (_M3_ON and _M3_STACK and len(_M3_STACK[-1][1]) > _k0) else None
            if all_kids is not None and _M3_ON and _M3_STACK:
                all_kids.extend(range(_k0, len(_M3_STACK[-1][1])))
            if (ck in fo4_state._OPTIONAL_WRITE_KEYS
                    and not (_scc_step is not None and _scc_is_ready(ck, current_path, _scc_step[3], _scc_step[11], _scc_step[12]))):
                fd, fst, sub_win = _walk_optional_write_fallback_m3(
                    ck, ctx, _depth, fd, fst, sub_win, all_kids=all_kids
                )
        finally:
            current_path.discard(ck)
        if fd > best_d or (fd == best_d and _is_const_only(best_st) and not _is_const_only(fst)):
            best_d, best_st = fd, fst
            if _M3_ON and sub_win is not None:
                win_kid = sub_win
    if _M3_ON and _M3_STACK:
        _m3_keep(win_kid)
        _m3_keepB_from(all_kids, win_kid)
    return (best_d, best_st)


def _walk_partial_agg_enclosing(read_key, ctx, _depth, cur_d, cur_st,
                                base_kid=None, skip_key=None,
                                include_deeper=False, include_ancestors=True,
                                self_val=None, same_elem_only=False):
    """Walk enclosing ancestors and overlapping siblings for partial-agg / folded slice reads."""
    if not read_key or '[' not in read_key or read_key.endswith("_dpin"):
        return (cur_d, cur_st)
    global_signal_map = ctx.signal_map
    current_path = ctx.current_path
    _scc_step = ctx.scc_step
    cands = []
    seen = set()
    if include_ancestors:
        cand = read_key
        while cand.endswith(']'):
            nxt = _strip_trailing_bracket_group(cand)
            if not nxt:
                break
            cand = nxt
            if cand not in seen:
                seen.add(cand)
                cands.append(cand)
        base0 = read_key.split('[', 1)[0]
        if base0 and base0 not in seen:
            seen.add(base0)
            cands.append(base0)
    _pfx = read_key[:read_key.find('[') + 1]
    _indexed = fo4_state._ARRAY_BASE_INDEX.get(_pfx, ())
    _r_brk = read_key + "["
    if _indexed:
        if include_deeper:
            for k in _opt_deeper_map(ctx, _pfx, _indexed).get(_r_brk, ()):
                if k not in seen:
                    seen.add(k)
                    cands.append(k)
            _, _, _dot_map = _opt_bucket_info(ctx, _pfx, _indexed)
            for k in _dot_map.get(read_key, ()):
                if k not in seen:
                    seen.add(k)
                    cands.append(k)
        for sib in _opt_overlapping_siblings_cached(ctx, read_key, _indexed):
            if not include_deeper and sib.startswith(_r_brk):
                continue
            if sib not in seen:
                seen.add(sib)
                cands.append(sib)
    for ck in fo4_state._STRUCT_MEMBER_CHILDREN.get(read_key, ()):
        if ck not in seen:
            seen.add(ck)
            cands.append(ck)
    if _scc_step is not None:
        _sc_comp, _sc_ready, _sc_ext_ancs = _scc_step[1], _scc_step[3], _scc_step[8]
        active = [
            ck for ck in cands
            if ck != read_key and ck != skip_key and ck in global_signal_map and ck not in current_path
            and (ck not in _sc_comp or _scc_is_ready(ck, current_path, _sc_ready, _scc_step[11], _scc_step[12]))
        ]
    else:
        _sc_ext_ancs = ()
        if same_elem_only:
            _se_pfx = read_key[:read_key.rfind('[') + 1]
            active = [
                ck for ck in cands
                if ck != read_key and ck != skip_key and ck in global_signal_map and ck not in current_path
                and not _has_nonlit_opt_bracket(ck) and ck[:ck.rfind('[') + 1] == _se_pfx
            ]
        else:
            active = [
                ck for ck in cands
                if ck != read_key and ck != skip_key and ck in global_signal_map and ck not in current_path
            ]
    if not active:
        return (cur_d, cur_st)
    if _M3_ON and _M3_STACK:
        win_kid = (
            _M3_STACK[-1][3][0] if _M3_STACK[-1][3]
            else (base_kid if base_kid is not None else (_m3_kid() if _M3_STACK[-1][1] else None))
        )
        all_kids = list(range(len(_M3_STACK[-1][1])))
    else:
        win_kid = None
        all_kids = None
    best_d, best_st = cur_d, cur_st
    for ck in active:
        if _scc_step is not None and ck in _sc_ext_ancs:
            safe = _safe_anc_default_node(
                ctx, ck, _scc_step[0], _scc_step[4], _scc_step[5], wire_ctx=_scc_step[6],
            )
            if safe is None:
                continue
            kind_s, snode = safe
            _k0 = len(_M3_STACK[-1][1]) if (_M3_ON and _M3_STACK) else 0
            current_path.add(ck)
            try:
                if kind_s == "full":
                    fd, fst = _w4_walk_signal(ck, snode, ctx, _depth + 1)
                else:
                    fd, fst = calculate_tree_delay(snode, ctx, _depth + 1, _ctx_signed=True)
                sub_win = _m3_kid() if (_M3_ON and _M3_STACK and len(_M3_STACK[-1][1]) > _k0) else None
                if all_kids is not None and _M3_ON and _M3_STACK:
                    all_kids.extend(range(_k0, len(_M3_STACK[-1][1])))
            finally:
                current_path.discard(ck)
        else:
            _k0 = len(_M3_STACK[-1][1]) if (_M3_ON and _M3_STACK) else 0
            _use_sv = (
                self_val is not None
                and _scc_step is None
                and not read_key.startswith(ck + "[")
                and not read_key.startswith(ck + ".")
            )
            _sv_fr = _push_agg_self(ctx, read_key, self_val, allow_reeval=True) if _use_sv else None
            current_path.add(ck)
            try:
                try:
                    fd, fst = _w4_walk_signal(ck, global_signal_map[ck], ctx, _depth + 1)
                    sub_win = _m3_kid() if (_M3_ON and _M3_STACK and len(_M3_STACK[-1][1]) > _k0) else None
                    if all_kids is not None and _M3_ON and _M3_STACK:
                        all_kids.extend(range(_k0, len(_M3_STACK[-1][1])))
                finally:
                    if _sv_fr is not None:
                        _pop_agg_self(ctx, _sv_fr)
                if (ck in fo4_state._OPTIONAL_WRITE_KEYS
                        and not (_scc_step is not None and _scc_is_ready(ck, current_path, _scc_step[3], _scc_step[11], _scc_step[12]))):
                    fd, fst, sub_win = _walk_optional_write_fallback_m3(
                        ck, ctx, _depth, fd, fst, sub_win, all_kids=all_kids
                    )
            finally:
                current_path.discard(ck)
        if fd > best_d or (fd == best_d and _is_const_only(best_st) and not _is_const_only(fst)):
            best_d, best_st = fd, fst
            if _M3_ON and sub_win is not None:
                win_kid = sub_win
    if _M3_ON and _M3_STACK:
        _m3_keep(win_kid)
        _m3_keepB_from(all_kids, win_kid)
    return (best_d, best_st)


def _walk_sym_aliases(read_key, ctx, _depth, cur_d, cur_st, base_kid=None, include_dyn_sym=False, self_val=None):
    """Merge worst delay across stripped-param symbolic/literal sibling writes aliasing `read_key`."""
    cands, pool_len = _get_sym_alias_keys(read_key, ctx.signal_map, include_dyn_sym=include_dyn_sym)
    if not cands:
        return (cur_d, cur_st)
    current_path = ctx.current_path
    _scc_step = ctx.scc_step
    if _scc_step is not None:
        _sc_comp, _sc_ready = _scc_step[1], _scc_step[3]
        active = [sk for sk in cands if sk not in current_path and (sk not in _sc_comp or _scc_is_ready(sk, current_path, _sc_ready, _scc_step[11], _scc_step[12]))]
    else:
        active = [sk for sk in cands if sk not in current_path]
    if not active:
        if _W27_AGREE_ON:
            fo4_state._W27_REROUTE[0] += 1
            if _M3_ON:
                _m3_fire()
        return (cur_d, cur_st)
    if len(active) > 32 and not _w31_uncap(pool_len):
        _sbase = read_key[:read_key.find('[')]
        _pc = fo4_state._DIAG_PORTCAP32
        if "sym-alias:" + _sbase not in _pc:
            _pc["sym-alias:" + _sbase] = len(active)
        _w31_still_capped("sym-alias", _sbase, len(active))
        active = active[:32]
    best_d, best_st = cur_d, cur_st
    if _M3_ON:
        if base_kid is None:
            win_kid = _M3_STACK[-1][3][0] if (_M3_STACK and _M3_STACK[-1][3]) else None
            all_kids = list(range(len(_M3_STACK[-1][1]))) if _M3_STACK else []
        else:
            win_kid = base_kid
            all_kids = [base_kid]
    else:
        win_kid = None
        all_kids = []
    for sk in active:
        _use_sv = (
            self_val is not None
            and _scc_step is None
            and sk not in self_val[3]
            and not read_key.startswith(sk + "[")
            and not read_key.startswith(sk + ".")
        )
        _sv_fr = _push_agg_self(ctx, read_key, self_val, allow_reeval=False) if _use_sv else None
        current_path.add(sk)
        try:
            sd, sst = _w4_walk_signal(sk, ctx.signal_map[sk], ctx, _depth + 1)
        finally:
            current_path.discard(sk)
            if _sv_fr is not None:
                _pop_agg_self(ctx, _sv_fr)
        if _M3_ON:
            sk_kid = _m3_kid()
            all_kids.append(sk_kid)
        if sd > best_d or (sd == best_d and _is_const_only(best_st) and not _is_const_only(sst)):
            best_d, best_st = sd, sst
            if _M3_ON:
                win_kid = sk_kid
    if _M3_ON:
        _m3_keep(win_kid)
        _m3_keepB_from(all_kids, win_kid)
    return (best_d, best_st)



_AEQ_TRIVIA = frozenset(("trivia",))   # PERF-3 item AEQ (_ast_equal below)


_AEQ_IN_PROG = object()


def _ast_equal(a, b, _memo=None):
    """Structural AST equality for idempotent-operand dedup (x|x -> x).
    Recursively compares kind / identifier text / selectors, skipping `trivia`
    (whitespace/formatting) at every level. Deliberately STRICT and
    name-agnostic: it never normalises names, so different bits, slices, or
    instances (`v[1]` vs `v[2]`, `a.x` vs `b.x`) are NOT equal -- guarding
    against an under-count collapse. (Do NOT use extract_single_name here: it
    renders both `v[1]` and `v[2]` as `v[?]`.)"""
    # PERF-3 item AEQ: exact-type fast paths, same verdict and same recursion
    # (one all(genexpr) frame per dict level over a's keys minus "trivia", in
    # a's order, first mismatch stops). Two exact str leaves are compared by
    # the `a == b` the tests below would reach (a str is never a dict/list).
    # Two exact dicts have equal trivia-less key sets iff their key views are
    # equal or equal once "trivia" is removed -- the ka/kb lists and sets are
    # not built. Subclasses and every other type take the original tests.
    # Gate: scripts/perf_3_tests.py.
    if a is b and not isinstance(a, float):
        return True
    _ta = type(a)
    if _ta is str:
        if type(b) is str:
            return a == b
    if isinstance(a, dict) and isinstance(b, dict):
        if _memo is None:
            _memo = {}
        _pair = (id(a), id(b))
        _cached = _memo.get(_pair)
        if _cached is not None:
            return True if _cached is _AEQ_IN_PROG else _cached
        _memo[_pair] = _AEQ_IN_PROG
        if _ta is dict and type(b) is dict:
            if (a.keys() != b.keys()
                    and a.keys() - _AEQ_TRIVIA != b.keys() - _AEQ_TRIVIA):
                _memo[_pair] = False
                return False
            _res = all(_ast_equal(a[k], b[k], _memo) for k in a if k != "trivia")
            _memo[_pair] = _res
            return _res
        ka = [k for k in a if k != "trivia"]
        kb = [k for k in b if k != "trivia"]
        if len(ka) != len(kb) or set(ka) != set(kb):
            _memo[_pair] = False
            return False
        _res = all(_ast_equal(a[k], b[k], _memo) for k in ka)
        _memo[_pair] = _res
        return _res
    if isinstance(a, list) and isinstance(b, list):
        if len(a) != len(b):
            return False
        if _memo is None:
            _memo = {}
        _pair = (id(a), id(b))
        _cached = _memo.get(_pair)
        if _cached is not None:
            return True if _cached is _AEQ_IN_PROG else _cached
        _memo[_pair] = _AEQ_IN_PROG
        _res = all(_ast_equal(x, y, _memo) for x, y in zip(a, b))
        _memo[_pair] = _res
        return _res
    if isinstance(a, (dict, list)) or isinstance(b, (dict, list)):
        return False
    return a == b



def _eq_const_operand(node):
    """If `node` is `sig == CONST` (or `CONST == sig`), return (sig_node, const_int);
    else None. Used to recognise the 1-bit complementary-`==` tautology
    `(sig==0) || (sig==1)` -> const 1. CONST resolves via _eval_const_int
    (covers literals, params, genvars, and enum members)."""
    # Unwrap parens/casts: `is_svd = (sig == const)` and enum casts wrap the
    # comparison, so the OR operand is a ParenthesizedExpression, not the `==`.
    for _ in range(6):
        if isinstance(node, dict) and node.get("kind") in ("ParenthesizedExpression", "CastExpression", "SignedCastExpression"):
            node = node.get("inner") or node.get("expression") or node.get("expr") or node.get("right") or {}
        else:
            break
    if not isinstance(node, dict):
        return None
    k = node.get("kind", "")
    op_tok = node.get("operatorToken", {})
    op_txt = get_text_safe(op_tok) if isinstance(op_tok, dict) else ""
    is_eq = op_txt == "==" or ("EqualityExpression" == k)
    if not is_eq:
        return None
    l, r = node.get("left"), node.get("right")
    if not isinstance(l, dict) or not isinstance(r, dict):
        return None
    lc = _eval_const_int_scoped(l)
    rc = _eval_const_int_scoped(r)
    if rc is not None and lc is None:
        return (l, rc)            # sig == const
    if lc is not None and rc is None:
        return (r, lc)            # const == sig
    return None


# ---------------------------------------------------------------------------
# W30-PREFIX (ledger docs/WIDTH_PROVENANCE_DIAG.md 50.35). A 1-bit literal-
# index prefix chain B[k] = B[k-1] OP x[k] (OP in & | ^) is walked as written
# -- one 2-operand gate per element, through each element's own assign -- so
# a W-element chain bills W-1 gates where synthesis builds a log-depth
# network. At the RHS root of an element (the hook in the binary-op block of
# _calculate_tree_delay_impl) the chain below it is recognised and billed in
# ONE bottom-up pass over its elements j, from the seed up to this root:
#   best[j] = min(tree[j], step[j])
#   tree[j] = max leaf arrival over the seed..x[j] + ceil(log2 N[j]) x
#             per-level (1.0 for & |, 1.6 for ^: the existing Tree rule and
#             the scalar accumulator's), only for N[j] >= 3 and a 1-bit
#             element; a constant identity seed (0 for | ^, 1 for &, the
#             accumulator's rule) is dropped from N and from the max;
#   step[j] = today's 2-operand gate for element j applied to best[j-1] and
#             x[j], built EXACTLY as today's walk builds it (the & | flatten
#             path / the ^ generic path: operand order, worst-operand rule,
#             width, label, signal, the all-const fold, the retag of the
#             element read and every `__capped` stamp of its nodes).
# The tree wins only when strictly cheaper (R2); best[j] is never above the
# ripple (today's value), and a chain where no element picks the tree is
# billed with today's stages byte for byte. This is the per-root
# composition (each root takes its own min over the root below it) without
# re-entering today's route: after the walking starts the hook always
# returns a result; only pass 1 / the first element may return None, and
# then before anything is walked.
# Pass 1 is structural only -- no current_path test, no hotspot-wrapped
# helper before the cheap identifier-text / literal-index check -- and
# cached per map key. Pass 2 reproduces the identifier route's bookkeeping
# for every chain element it passes: the FEAT-AB --from launch, `in
# current_path` through the DepSet, push/pop in today's order, today's
# recursion depth EXACTLY (2 levels per element plus 1 per parenthesis
# layer on its RHS; a cut where today's identifier or RHS would hit the
# depth guard is left to today's route, as is an element today's universal
# const-subtree fold would bill), the `__capped` taint of every bypassed
# node, and a TESTED/taint frame per element. It walks the seed, then each
# element's leaf bottom-up, so every leaf sees today's stack and depth.
# Each element passed as an intermediate stores its aggregate (leaf count,
# worst leaf, best[j], capped site) in fo4_state._W30_AGG_MEMOS with the
# E/N/span/taint validity rule of ctx.memo (_w30_agg_get/_w30_agg_put, a
# private copy of _memo_lookup/_memo_store's knob-off rule that feeds no
# W22/W27/M2/M3 counter), so a chain read by every bit costs O(W); it is on
# in every mode (knob-off, armed, LDE_O1_MEMO=0). LDE_W30_AGG_OFF=1 (debug,
# read once) disables it -- every root then does its own full descent, the
# ground truth the gate holds the memo to. Like ctx.memo's, the rule does not
# carry a hit's depth span into the enclosing frame (D-DEPTHMEMO, ledger
# 50.36), so near the depth guard a hit -- an aggregate's, or a ctx.memo hit
# on an entry whose span W30's different store stream left lower -- can
# serve logic a fresh walk would truncate, on any later terminal. Ledger
# 50.36 condition 1 is kept by construction, never by guessing the
# mechanism: pass 2 sets the run-level flag fo4_state._W30_ACTIVE, every
# memo hit raises the terminal's high-water mark to the hit depth plus the
# served value's extent bound (aggregates keep their own; ctx.memo / wmemo
# keys keep theirs in _W30_XSPAN_CACHE, through _memo_store_x / _w30x_hit),
# and cli.py names every terminal walked once W30 is active whose walk
# touched the guard (a DEPTH_LIMIT truncation, or a hit whose bound crosses
# it), whether or not its own cone has a chain: census healed=, the ERROR
# [W30-HEALED] line, the report-header flag. A superset, billed never
# hidden. One known interaction of that class: the ascent walks every
# element's leaf bottom-up, while today's walk visits a leaf-first link's
# (x[k] OP B[k-1]) leaves top-down, so the ctx.memo store order differs and
# can move values on endpoints truncated on BOTH sides (all named; walking
# those leaves in today's order is a possible later refinement, which moves
# such values toward LDE_W30_OFF=1's). LDE_W30_OFF=1 (read once) restores
# today's billing byte for byte. Census: [DIAG] [W30-PREFIX] (cli).
# Gate: scripts/w30_prefix_tests.py.
# ---------------------------------------------------------------------------
_W30_OFF = _env_flag01("LDE_W30_OFF", "W30-PREFIX", "W30 on")
_W30_AGG_OFF = _env_flag01("LDE_W30_AGG_OFF", "W30-PREFIX", "aggregate memo on")
_W30_KEY_RE = re.compile(r'^(.*)\[(\d+)\]$')
# op -> (label, per-level LD = op_fo4(op, 1), identity element)
_W30_OPS = {"|": ("Or", 1.0, 0), "&": ("And", 1.0, 1), "^": ("Xor", 1.6, 0)}
_W30_MISS = object()
# The hook's inline pre-check reads fo4_state's two W-4b slots through
# these bindings (both lists are only ever mutated in place); _W30_PI holds
# the inner node the Parenthesized handler last reached from the RHS root
# (possibly stale -- the hook re-checks the exact identity before calling).
_W30_RR = fo4_state._W4_RHS_ROOT
_W30_LHS = fo4_state._W4_LHS
_W30_PI = [None]


def _w30_bail(reason):
    fo4_state._DIAG_W30["bails"][reason] += 1
    return None


def _w30_unparen(n):
    """Pure parentheses off (the W-4b RHS-root identity precedent)."""
    for _ in range(8):
        if (isinstance(n, dict) and n.get("kind") == "ParenthesizedExpression"
                and isinstance(n.get("expression"), dict)):
            n = n["expression"]
        else:
            break
    return n


def _w30_unparen_n(n):
    """_w30_unparen, plus the layers stripped (each one is a recursion
    level today's Parenthesized handler spends) and the `__capped` sites of
    the nodes walked through, innermost first (the order today's wrappers
    stamp the result)."""
    p, tags = 0, []
    for _ in range(9):
        if isinstance(n, dict):
            if n.get("__capped"):
                tags.append(n["__capped"])
            if (p < 8 and n.get("kind") == "ParenthesizedExpression"
                    and isinstance(n.get("expression"), dict)):
                n = n["expression"]
                p += 1
                continue
        break
    tags.reverse()
    return n, p, tuple(tags)


def _w30_opof(n):
    """The binary operator token of `n` ('' if `n` is not binary)."""
    if not isinstance(n, dict) or not n.get("left") or not n.get("right"):
        return ""
    return get_text_safe(n.get("operatorToken", {})) or n.get("operator", "")


def _w30_is_self(o, base, kp):
    """`o` is literally base[kp]: one bit-select by a decimal literal (plain
    dict reads -- no hotspot-wrapped helper)."""
    if not isinstance(o, dict) or o.get("kind") != "IdentifierSelectName":
        return False
    idt = o.get("identifier")
    if not isinstance(idt, dict) or idt.get("text") != base:
        return False
    sels = o.get("selectors")
    if not isinstance(sels, list) or len(sels) != 1:
        return False
    s0 = sels[0]
    if not isinstance(s0, dict) or s0.get("kind") != "ElementSelect":
        return False
    bs = s0.get("selector")
    if not isinstance(bs, dict) or bs.get("kind") != "BitSelect":
        return False
    ex = bs.get("expr")
    if not isinstance(ex, dict) or ex.get("kind") != "IntegerLiteralExpression":
        return False
    lit = ex.get("literal")
    return isinstance(lit, dict) and lit.get("text") == kp


def _w30_mentions(n, leaf):
    """Any identifier in `n` whose last dotted component is `leaf` (a local
    walk, like utils.mux_trace_idents: no pinned helper)."""
    stack = [n]
    seen = set()
    while stack:
        x = stack.pop()
        if isinstance(x, dict):
            xid = id(x)
            if xid in seen:
                continue
            seen.add(xid)
            idt = x.get("identifier")
            if isinstance(idt, dict):
                t = idt.get("text", "")
                if isinstance(t, str) and t.rsplit(".", 1)[-1] == leaf:
                    return True
            stack.extend(v for v in x.values() if isinstance(v, (dict, list)))
        elif isinstance(x, list):
            xid = id(x)
            if xid in seen:
                continue
            seen.add(xid)
            stack.extend(v for v in x if isinstance(v, (dict, list)))
    return False


def _w30_link(node, op, base, k):
    """Pass 1, one element: `node` (parentheses off) as base[k-1] OP x with
    exactly the two operands today's walk bills (the & | flatten sees no
    third; ^ is never flattened) and a leaf x that does not read the base.
    Returns [self_node, leaf_node, next_key, leaf_canon, names, parens,
    rhs_tags, self_tag, inner_node] for a link (parens / rhs_tags filled by
    _w30_link_at), 'shape' for a root that reads base[k-1] in any other
    shape, None when no operand is base[k-1] (not a candidate)."""
    if _w30_opof(node) != op:
        return None
    l, r = node.get("left"), node.get("right")
    kp = str(k - 1)
    ls, rs = _w30_is_self(l, base, kp), _w30_is_self(r, base, kp)
    if ls == rs:
        return "shape" if ls else None
    sn, lf = (l, r) if ls else (r, l)
    if op != "^" and isinstance(lf, dict) and (
            get_text_safe(lf.get("operatorToken", {}))
            or lf.get("operator", "")) == op:
        return "shape"
    if _w30_mentions(lf, base.rsplit(".", 1)[-1]):
        return "shape"
    return [sn, lf, "%s[%s]" % (base, kp), _canonical_ast(lf), None, 0, (),
            sn.get("__capped"), node]


def _w30_link_at(key, op, gmap):
    """Cached pass-1 link of map key `key` under `op` (None off the map)."""
    if key not in gmap:
        return None
    ck = (key, op)
    lk = fo4_state._W30_LINK_CACHE.get(ck, _W30_MISS)
    if lk is _W30_MISS:
        lk = None
        m = _W30_KEY_RE.match(key)
        if m:
            inner, parens, tags = _w30_unparen_n(gmap[key])
            lk = _w30_link(inner, op, m.group(1), int(m.group(2)))
            if isinstance(lk, list):
                lk[5], lk[6] = parens, tags
        fo4_state._W30_LINK_CACHE[ck] = lk
    return lk


def _w30_summary(key, op, gmap):
    """Pass-1 chain summary of link key `key`: (links down to the natural
    seed, every leaf pairwise distinct (canonical AST), the natural seed is
    the op's constant identity, {leaf canon: lowest index}). Built bottom-up
    once per key; a chain whose bottom key is not (yet) on the map while
    lazy sites can still splice is summarised but not cached."""
    cache = fo4_state._W30_CHAIN_CACHE
    path = []
    cur = key
    below = None
    provisional = False
    while True:
        below = cache.get((cur, op))
        if below is not None:
            break
        lk = _w30_link_at(cur, op, gmap)
        if not isinstance(lk, list):
            if (cur not in gmap and fo4_state._LAZY_SITES
                    and not fo4_state._LAZY_FROZEN[0]):
                provisional = True
            break
        path.append((cur, lk))
        cur = lk[2]
    if below is None:
        ident = (cur in gmap and _eval_const_int(_w30_unparen(gmap[cur]))
                 == _W30_OPS[op][2])
        below = (0, True, ident, {})
    nl, dupfree, ident, canons = below
    top = int(_W30_KEY_RE.match(key).group(2))
    out = below
    for i in range(len(path) - 1, -1, -1):
        ck, lk = path[i]
        idx = top - i
        nl += 1
        first = canons.get(lk[3])
        if first is None:
            canons[lk[3]] = idx
        elif first < idx:
            dupfree = False
        out = (nl, dupfree, ident, canons)
        if not provisional:
            cache[(ck, op)] = out
    return out


def _w30_names(lk):
    """(name, norm) of the element read by link `lk`, exactly as the
    identifier route spells them (cached in the link)."""
    nm = lk[4]
    if nm is None:
        name = extract_single_name(lk[0])
        norm = _normalize_brackets(name) if name and '[' in name else name
        nm = lk[4] = (name, norm)
    return nm


def _w30_pop(frame):
    """Pop a pass-2 element frame and merge it into the caller's, as the
    calculate_tree_delay wrapper does (a copy, never an alias)."""
    stack = fo4_state._TAINT_STACK
    if not stack or stack[-1] is not frame:
        return
    stack.pop()
    if stack:
        p = stack[-1]
        p[0] |= frame[0]
        p[1] |= frame[1]
        p[2] = p[2] or frame[2]
        p[3] = max(p[3], frame[3])


def _w30_agg_get(key, cp, depth):
    """(aggregate, E, N) stored for chain element `key`, or None: _memo_lookup's
    knob-off rule verbatim (E <= S, S disjoint from N, the depth-span
    refusal, taint restored, E and N merged into the current frame's TESTED)
    on fo4_state._W30_AGG_MEMOS, counting nothing. A hit also does the guard
    bookkeeping with the entry's own extent bound (as _w30x_hit does with a
    key's)."""
    entries = fo4_state._W30_AGG_MEMOS.get(key)
    if not entries:
        return None
    maxd = fo4_state._DELAY_MAX_DEPTH
    stack = fo4_state._TAINT_STACK
    for value, e_set, n_set, taint, span, xspan in entries:
        if e_set <= cp and cp.isdisjoint(n_set):
            if depth + span > maxd:
                continue
            if taint:
                fo4_state._CAPPED_TAINT |= taint
            if _W31_E_ON:
                _w31_tag(_W30_MARK)
            if stack:
                f = stack[-1]
                if taint:
                    f[0] |= taint
                f[1] |= e_set
                f[1] |= n_set
            b = depth + xspan
            if b > maxd:
                fo4_state._W30_GUARD[0] = True
            if b > _W30_HW[0]:
                _W30_HW[0] = b
            return value, e_set, n_set
    return None


def _w30_agg_put(key, value, cp, depth, frame, own=None):
    """_memo_store's knob-off rule verbatim for one aggregate (refused on a
    depth truncation or an oversized TESTED, E/N by C-level set algebra,
    span from the frame, FIFO per-key cap), counting nothing. `own` = the
    root's own key, still on the stack when the hook stores its root (the
    identifier route stores after its discard): recorded as tested and
    kept in N, exactly as that route's entry has it. The entry also keeps
    an extent bound, as _memo_store_x records one: the terminal's
    high-water mark (raised to the frame's max_depth_seen) minus `depth`."""
    _taint, _tested, _trunc, _maxd = frame
    if own is not None:
        _tested = set(_tested)
        _tested.add(own)
    if _trunc or len(_tested) > _O1_TESTED_CAP:
        return
    ft = frozenset(_tested)
    e_set = ft.intersection(cp)
    if own is not None:
        e_set = e_set.difference((own,))
    hw = _W30_HW[0]
    if _maxd > hw:
        hw = _W30_HW[0] = _maxd
    entry = (value, e_set, ft.difference(e_set), frozenset(_taint),
             _maxd - depth, hw - depth)
    lst = fo4_state._W30_AGG_MEMOS.get(key)
    if lst is None:
        fo4_state._W30_AGG_MEMOS[key] = [entry]
    else:
        lst.append(entry)
        if len(lst) > _O1_MEMO_CAP:
            del lst[0]


def _w30_stamp(st, tag):
    """A wrapper's `__capped` stamp: the first stage, unless stamped."""
    if tag and st and not st[0].get("_capped"):
        return [dict(st[0], _capped=tag)] + list(st[1:])
    return st


def _w30_opnd(st, name, tag):
    """An element's RHS result as the element above reads it: the
    identifier route's retag to the read spelling, then the read node's own
    wrapper stamp."""
    return _w30_stamp(_with_signal(st, name), tag)


def _w30_width_diag(op, width, l_w, r_w, node, sig):
    """The generic binary path's [WIDTH-DIAG] capture (first 5 binary-op
    widths > 64), as today's walk runs it for one element."""
    def _probe_shape(n):
        if not isinstance(n, dict): return None
        names = extract_signals(n) if 'extract_signals' in globals() else []
        return {
            "kind": n.get("kind"),
            "left_kind": (n.get("left") or {}).get("kind") if isinstance(n.get("left"), dict) else None,
            "right_kind": (n.get("right") or {}).get("kind") if isinstance(n.get("right"), dict) else None,
            "names": names[:2],
        }
    fo4_state._WIDTH_DIAG["samples"].append({
        "op": op,
        "width": width,
        "l_w": l_w, "r_w": r_w,
        "left":  _probe_shape(node.get("left")),
        "right": _probe_shape(node.get("right")),
        "sig": sig.render()[:80],
    })
    fo4_state._WIDTH_DIAG["hits"] += 1


def _w30_step(op, node, sn, o, x, gmap, inst_map):
    """Today's 2-operand gate for one chain element `node` (parentheses
    off; `sn` its operand reading the element below), applied to the
    operand chains o = (delay, stages, const-only) of the element below and
    x = (delay, stages) of its leaf. Built exactly as today's walk builds
    it -- for & | the flatten path (operands in order, the all-const fold,
    the first strict worst, max(0, .), op_fo4 at _node_width(node), a plain
    label, _sig_tree), for ^ the generic path (the all-const fold, the
    operand-width ladder, [WIDTH-DIAG], `l_d >= r_d`, _sig_binary). Returns
    (delay, stages, const-only, width or None)."""
    left, right = node.get("left"), node.get("right")
    xc = _is_const_only(x[1])
    if left is sn:
        l, r, lc, rc = o, x, o[2], xc
    else:
        l, r, lc, rc = x, o, xc, o[2]
    if op != "^":
        if lc and rc:
            return (0.0, [_make_stage(0.0, "Const/Param",
                                      signal=f"[const-{op}-tree]")], True, None)
        worst_d, worst_st = -1.0, []
        for d, st in ((l[0], l[1]), (r[0], r[1])):
            if d > worst_d:
                worst_d, worst_st = d, st
        worst_d = max(0.0, worst_d)
        width = _node_width(node, gmap, inst_map)
        layer_delay = max(1, _log2_ceil(2)) * op_fo4(op, width)
        out = list(worst_st) if worst_st else [_make_stage(0.0, "Empty", signal="[empty tree]")]
        out.append(_make_stage(layer_delay, _op_label(op), bit_width=width,
                               signal=LazySignal(_sig_tree, [left, right], op)))
        return (worst_d + layer_delay, out, False, width)
    sig = LazySignal(_sig_binary, left, right, op)
    if lc and rc:
        return (0.0, [_make_stage(0.0, "Const/Param", signal=sig)], True, None)
    l_const = lc or _w19_is_enum_const(left)
    r_const = rc or _w19_is_enum_const(right)
    l_w = _node_width(left, gmap, inst_map) if not l_const else 0
    r_w = _node_width(right, gmap, inst_map) if not r_const else 0
    if l_w > 0 and r_w > 0:
        width = max(l_w, r_w)
    elif l_w > 0:
        width = l_w
    elif r_w > 0:
        width = r_w
    else:
        width = _node_width(node, gmap, inst_map)
    if width > 64 and fo4_state._WIDTH_DIAG["hits"] < 5:
        _w30_width_diag(op, width, l_w, r_w, node, sig)
    op_delay = op_fo4(op, width)
    out = list(l[1]) if l[0] >= r[0] else list(r[1])
    out.append(_make_stage(op_delay, _op_label(op), bit_width=width, signal=sig))
    return (max(l[0], r[0]) + op_delay, out, False, width)


def _w30_sig(cons, op):
    """`(seed op x1 op ... op xk)`: the Prefix stage's leaves, bottom-up."""
    ops = []
    while cons is not None:
        ops.append(cons[0])
        cons = cons[1]
    ops.reverse()
    return _sig_tree(ops, op)


def _w30_prefix(node, op, ctx, _depth):
    """The W30-PREFIX hook (see the block comment above; the caller has
    checked that `node` is the RHS root with parentheses off and that the
    LHS ends in "]"). Returns (delay, stages) for this root, or None -- only
    from pass 1 or the first element, before anything is walked -- and the
    caller then bills `node` with today's code."""
    key = _W30_LHS[0]
    m = _W30_KEY_RE.match(key)
    if m is None:
        return None
    gmap = ctx.signal_map
    if _w30_unparen(gmap.get(key)) is not node:
        return None
    top = _w30_link_at(key, op, gmap)
    if top is None:
        return None
    if not isinstance(top, list):
        return _w30_bail(top)
    nl, dupfree, ident, _cn = _w30_summary(key, op, gmap)
    label, per, _idn = _W30_OPS[op]
    if nl < 2 or nl + (0 if ident else 1) < 3:
        return _w30_bail("short")
    if not dupfree:
        return _w30_bail("dup")
    inst_map = ctx.inst_map
    if _node_width(node, gmap, inst_map) != 1:
        return _w30_bail("width")
    # ---- pass 2 ----------------------------------------------------------
    cp = ctx.current_path
    ab = fo4_state._FEATAB_FROM[0]
    maxd = fo4_state._DELAY_MAX_DEPTH
    agg_on = not _W30_AGG_OFF
    lhs0, root0 = _W30_LHS[0], _W30_RR[0]
    levels = []     # elements passed: [key, link, name, norm, depth, frame]
    pend = None     # the descent's frame while not yet in `levels`
    _m3ix, _m3w = [], None
    lk, d = top, _depth + 1
    _w30in = False
    _w30_seq_susp = None
    _w30_lhs_fr = None
    try:
        # Descend: lk reads element jkey, whose identifier today's walk
        # enters at depth d. Stop where today's route would not recurse
        # through jkey's own assign at this depth: the identifier or its
        # RHS cut by the depth guard, --from launch, LoopBreak, a name the
        # route would resolve elsewhere, the natural seed, an element the
        # universal const-subtree fold bills -- each left to today's route
        # by walking the operand -- or a valid aggregate. Nothing is walked
        # here; a stop at the first element returns None.
        while True:
            jkey, sn = lk[2], lk[0]
            pend = [set(), set(), False, d]
            fo4_state._TAINT_STACK.append(pend)
            got = None
            natural = False
            walk = d > maxd
            if not walk:
                name, norm = _w30_names(lk)
                if ab and (name == ab or norm == ab):
                    walk = True
                elif name in cp or norm in cp:
                    walk = True
                elif (name if name in gmap else norm) != jkey:
                    walk = True
                else:
                    jl = _w30_link_at(jkey, op, gmap)
                    if not isinstance(jl, list):
                        walk = natural = True
                    elif d + 1 + jl[5] > maxd:
                        walk = True
                    else:
                        if lk[7] is not None:
                            fo4_state._CAPPED_TAINT.add(lk[7])
                            pend[0].add(lk[7])
                        if agg_on:
                            got = _w30_agg_get(jkey, cp, d)
                        if got is None and _node_is_const_subtree(jl[8], inst_map):
                            walk = True
            if walk or got is not None:
                if not levels and got is None:
                    # A stop at the first element: today's route re-runs
                    # exactly these tests in its own frame, so this frame is
                    # dropped, not merged (the caller's frame stays as today
                    # leaves it, incl. its PERF-2b alias decision).
                    fo4_state._TAINT_STACK.pop()
                    pend = None
                    return _w30_bail("stop")
                _w30_pop(pend)
                pend = None
                break
            cp.add(name)
            cp.add(norm)
            for _t in jl[6]:
                fo4_state._CAPPED_TAINT.add(_t)
                pend[0].add(_t)
            levels.append([jkey, jl, name, norm, d, pend])
            pend = None
            lk, d = jl, d + 2 + jl[5]
        # W30 walks from here on: the run-level census predicate (ledger
        # 50.36 condition 1) cli.py reads.
        fo4_state._W30_ACTIVE[0] = True
        if _W31_LP_KEYS and (key in _W31_LP_KEYS
                             or any(lv[0] in _W31_LP_KEYS for lv in levels)):
            _w31_lp_read(key)
        if _W31_E_ON:
            # W31 (e): provenance from here on (see _W30_MARK).
            _w31_tag(_W30_MARK)
            _W30_IN[0] += 1
            _w30in = True
            if not _W30_BOOKL[0]:
                _w30_book_late()
        # The base: the operand read by lk -- an aggregate (an element's RHS
        # result, then the read's retag and stamp) or today's route.
        _w30_seq_susp = _suspend_seq_self(ctx)
        _w30_lhs_fr = _swap_w4_lhs_tok(ctx, None, None)
        if got is not None:
            n, m_d, m_st, cons, b_d, b_st, b_c, csite, anytree = got[0]
            o = (b_d, _w30_opnd(b_st, name, lk[7]), b_c)
            if _M3_ON and _M3_STACK:
                # The hit's shadow pseudo-kid, as _m3_hit's no-signature
                # branch builds it for a ctx.memo hit.
                _M3_STACK[-1][1].append((got[1] | got[2], got[1] | got[2],
                                         m_d, False))
                _m3ix.append(_m3_kid())
                if n:
                    _m3w = _m3_kid()
        else:
            if levels:
                fo4_state._W4_LHS[0] = levels[-1][0]
                fo4_state._W4_RHS_ROOT[0] = gmap[levels[-1][0]]
            s_d, s_st = calculate_tree_delay(sn, ctx, d)
            if _M3_ON: _m3ix.append(_m3_kid())
            o = (s_d, s_st, _is_const_only(s_st))
            csite, anytree = None, False
            if natural and ident:
                n, m_d, m_st, cons = 0, -1.0, [], None
            else:
                n, m_d, m_st, cons = 1, s_d, s_st, (sn, None)
                if _M3_ON: _m3w = _m3_kid()
        # Ascend: each element's leaf with that element on the stack (the
        # one below already popped); best = min(tree, today's step); an
        # intermediate's aggregate is stored, its frame popped, and its
        # result handed up as the element above reads it.
        while True:
            if levels:
                lv = levels[-1]
                elk = lv[1]
                fo4_state._W4_LHS[0] = lv[0]
                fo4_state._W4_RHS_ROOT[0] = gmap[lv[0]]
                enode, leaf, ld = elk[8], elk[1], lv[4] + 2 + elk[5]
            else:
                elk = top
                fo4_state._W4_LHS[0] = lhs0
                fo4_state._W4_RHS_ROOT[0] = root0
                enode, leaf, ld = node, top[1], _depth + 1
            x_d, x_st = calculate_tree_delay(leaf, ctx, ld)
            if _M3_ON: _m3ix.append(_m3_kid())
            n += 1
            if x_d > m_d:
                m_d, m_st = x_d, x_st
                if _M3_ON: _m3w = _m3_kid()
            cons = (leaf, cons)
            if csite is None:
                csite = elk[7] or (elk[6][0] if elk[6] else None)
            b_d, b_st, b_c, s_w = _w30_step(op, enode, elk[0], o, (x_d, x_st),
                                            gmap, inst_map)
            if levels:
                for _t in elk[6]:
                    b_st = _w30_stamp(b_st, _t)
            tree = False
            if n >= 3 and s_w == 1:
                layer = _log2_ceil(n) * per
                t_d = max(0.0, m_d) + layer
                # R2: strictly cheaper. The two sides sum the same per-level
                # costs in different orders (1.6 is inexact in binary), so a
                # mathematical tie can differ by a few ulps; it keeps today's
                # gate.
                if t_d < b_d - 1e-9:
                    tree = anytree = True
                    b_st = list(m_st) if m_st else [_make_stage(0.0, "Empty", signal="[empty tree]")]
                    b_st = _w30_stamp(b_st, csite)
                    b_st.append(_make_stage(layer, "Prefix %s %d-op" % (label, n),
                                            bit_width=1,
                                            signal=LazySignal(_w30_sig, cons, op)))
                    b_d, b_c = t_d, False
            if not levels:
                break
            cp.discard(lv[2])
            cp.discard(lv[3])
            if agg_on:
                _w30_agg_put(lv[0], (n, m_d, m_st, cons, b_d, b_st, b_c, csite,
                                     anytree),
                             cp, lv[4], lv[5])
            _w30_pop(lv[5])
            levels.pop()
            upper = levels[-1][1] if levels else top
            o = (b_d, _w30_opnd(b_st, lv[2], upper[7]), b_c)
    finally:
        if _w30_lhs_fr is not None:
            _restore_w4_lhs_tok(ctx, _w30_lhs_fr)
        _resume_seq_self(ctx, _w30_seq_susp)
        if _w30in:
            _W30_IN[0] -= 1
        if pend is not None:
            _w30_pop(pend)
        for lv in reversed(levels):
            cp.discard(lv[2])
            cp.discard(lv[3])
            _w30_pop(lv[5])
        fo4_state._W4_LHS[0] = lhs0
        fo4_state._W4_RHS_ROOT[0] = root0
    _dg = fo4_state._DIAG_W30
    if tree:
        _dg["fired"] += 1
        _dg["n_seen"].add(n)
    elif anytree:
        _dg["composed"] += 1
    else:
        _dg["ripple"] += 1
    if agg_on and not (fo4_state._CUR_ROOT[0] == key and _depth == top[5]):
        # The root's own aggregate, where today's identifier route stores
        # this element in ctx.memo (every walk but cli's root walk): the
        # current frame holds this RHS evaluation's TESTED/taint/depth;
        # span from the identifier's depth, the RHS nodes' capped sites in
        # the taint (their wrapper frames are outer ones).
        _fr = fo4_state._TAINT_STACK[-1]
        _did = _depth - 1 - top[5]
        _w30_agg_put(key, (n, m_d, m_st, cons, b_d, b_st, b_c, csite, anytree),
                     cp, _did, [_fr[0].union(top[6]), _fr[1], _fr[2], _fr[3]],
                     own=key)
    if _M3_ON: _m3_keep(_m3w); _m3_keepB_from(_m3ix, _m3w)
    return (b_d, b_st)
