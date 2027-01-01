"""Move-only split from src/delay_calc.py (Wave A1a)."""

import re
import time
import logging
import hashlib
import fo4_state
from typing import Any, Protocol
from knobs import env_flag01 as _env_flag01, env_int_cap as _env_int_cap
from utils import _log2_ceil

_BRACKET_RE = re.compile(r'\[[^\[\]]*\]')


class ElabServicesProtocol(Protocol):
    """Typed interface for hierarchy-owned elaboration services passed via RunCtx."""

    is_parameter_name: Any
    get_bit_width_from_elaborator: Any
    lazy_splice_for: Any
    inst_params: Any
    inst_all_params: Any


class ElabServices:
    """Slotted elaboration-service bundle passed explicitly via RunCtx."""

    __slots__ = (
        "is_parameter_name",
        "get_bit_width_from_elaborator",
        "lazy_splice_for",
        "inst_params",
        "inst_all_params",
    )

    def __init__(
        self,
        is_parameter_name=None,
        get_bit_width_from_elaborator=None,
        lazy_splice_for=None,
        inst_params=None,
        inst_all_params=None,
    ):
        self.is_parameter_name = is_parameter_name
        self.get_bit_width_from_elaborator = get_bit_width_from_elaborator
        self.lazy_splice_for = lazy_splice_for
        self.inst_params = inst_params
        self.inst_all_params = inst_all_params


# Legacy compatibility bundle for unit tests calling delay_calc.set_elab_services()
# or assigning delay_calc.{_is_parameter_name, get_bit_width_from_elaborator, ...}.
# Production runs in cli.py construct a fresh ElabServices and pass it via RunCtx.
_COMPAT_ELAB_SERVICES = ElabServices()
_ACTIVE_SERVICES = fo4_state.external_state_var("delay_memo", "_ACTIVE_SERVICES", lambda: [_COMPAT_ELAB_SERVICES], "reset_per_run", "transient_scaffold", "delay_walk", reset_fn=lambda v: v.__setitem__(0, _COMPAT_ELAB_SERVICES))


class _ServicesScope:
    """Exception-safe scope binding an ElabServices bundle onto _ACTIVE_SERVICES."""

    __slots__ = ("_svcs", "_prev", "_entered")

    def __init__(self, svcs):
        self._svcs = svcs
        self._prev = None
        self._entered = False

    def __enter__(self):
        self._prev = _ACTIVE_SERVICES[0]
        if self._svcs is not None:
            _ACTIVE_SERVICES[0] = self._svcs
        self._entered = True
        return _ACTIVE_SERVICES[0]

    def __exit__(self, exc_type, exc, tb):
        if self._entered:
            self._entered = False
            _ACTIVE_SERVICES[0] = self._prev
        return False


def set_elab_services(is_parameter_name, get_bit_width, lazy_splice_for, inst_params=None, inst_all_params=None):
    """Legacy test-compatibility adapter mutating fields on _COMPAT_ELAB_SERVICES."""
    _COMPAT_ELAB_SERVICES.is_parameter_name = is_parameter_name
    _COMPAT_ELAB_SERVICES.get_bit_width_from_elaborator = get_bit_width
    _COMPAT_ELAB_SERVICES.lazy_splice_for = lazy_splice_for
    _COMPAT_ELAB_SERVICES.inst_params = inst_params
    _COMPAT_ELAB_SERVICES.inst_all_params = inst_all_params
    return _COMPAT_ELAB_SERVICES


class RunCtx:
    """Bundles the invariant delay-phase state so calculate_tree_delay and
    _aggregate_elem_max take (node, ctx, _depth) instead of a 7-positional
    signature. signal_map / memo / rhs_deps / inst_map are shared across roots;
    current_path is set per root before each top-level call (mutated in place
    during recursion). wmemo (W24-B, ledger 46.1b) is the WALKED-KEY memo --
    see _w4_walk_signal -- shared across roots exactly like `memo`."""
    __slots__ = (
        "signal_map", "memo", "current_path", "rhs_deps", "inst_map", "wmemo",
        "in_icg_en", "services", "dag_memo", "canon_memo", "const_int_memo", "signed_memo",
        "signed_gen", "gf2_skip_ids", "ssa_bind_memo", "ssa_frame_ids", "ssa_frame_seq",
        "sg_target_memo", "ast_has_sg_memo", "gf2_flatten_memo", "dag_memo_ctx",
        "signed_path_memo", "ssa_env_ids", "signed_ssa_memo",
        "opt_sib_memo", "opt_bucket_memo", "opt_scc_map",
        "opt_deeper_memo", "opt_scc_vals", "scc_step", "mux_nosel_memo",
        "agg_self_vals", "agg_self_seq", "agg_self_state_tok",
        "seq_self_active", "seq_self_ref_memo", "bool_opt_memo", "w4_lhs_tok",
    )

    def __init__(self, signal_map, memo, current_path, rhs_deps, inst_map, wmemo=None, in_icg_en=False, services=None):
        self.signal_map = signal_map
        self.memo = memo
        self.current_path = current_path
        self.rhs_deps = rhs_deps
        self.inst_map = inst_map
        self.wmemo = wmemo if wmemo is not None else {}
        self.in_icg_en = bool(in_icg_en)
        self.services = services if services is not None else _COMPAT_ELAB_SERVICES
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
_W27_EVAL = fo4_state.external_state_var("delay_memo", "_W27_EVAL", list, "clear_per_run", "transient_scaffold", "delay_walk")


_W27_LIVE = fo4_state.external_state_var("delay_memo", "_W27_LIVE", lambda: fo4_state._W27_LIVE, "reset_per_run", "transient_scaffold", "delay_walk", alias=True)


_W27_UNWOUND = fo4_state.external_state_var("delay_memo", "_W27_UNWOUND", lambda: fo4_state._W27_UNWOUND, "reset_per_run", "transient_scaffold", "delay_walk", alias=True)


_W27_PENDING_CAP = _env_int_cap("LDE_W27_PENDING_CAP", 200000)


_W27_DIFF_SAMPLE_CAP = _env_int_cap("LDE_W27_DIFF_SAMPLES", 20)


# Distinct keys with a non-conservative verdict. Separate from the sample
# list on purpose (V3): the sample list is for reading, this is for counting.
_W27_DIFF_KEYS = fo4_state.external_state_var("delay_memo", "_W27_DIFF_KEYS", set, "clear_per_run", "transient_scaffold", "delay_walk")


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
_W27_COST = fo4_state.external_state_var("delay_memo", "_W27_COST", lambda: fo4_state._W27_COST, "reset_per_run", "transient_scaffold", "delay_walk", alias=True)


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


_M2_STACK = fo4_state.external_state_var("delay_memo", "_M2_STACK", list, "clear_per_run", "transient_scaffold", "delay_walk")


_M2_ENTRY_SITE = fo4_state.external_state_var("delay_memo", "_M2_ENTRY_SITE", dict, "clear_per_run", "transient_scaffold", "delay_walk")


# Per-terminal, zeroed by cli.py (_m2_reset). first_S<k> counts a site-
# tested entry by the ABSOLUTE value of its first site (direct or via the
# memo), so the first_S<k> sum equals site_tested; site_tested_via_memo is
# the subset whose first site arrived through a memo hit.
_M2_CNT = fo4_state.external_state_var("delay_memo", "_M2_CNT", dict, "clear_per_run", "transient_scaffold", "delay_walk", reset_fn=lambda _v: _m2_reset())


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


_M3_STACK = fo4_state.external_state_var("delay_memo", "_M3_STACK", list, "clear_per_run", "transient_scaffold", "delay_walk")


_M3_FIRE = fo4_state.external_state_var("delay_memo", "_M3_FIRE", lambda: [0], "clear_per_run", "transient_scaffold", "delay_walk")    # reroute FIRES at the four W27 sites + memo replays


_M3_RRT = fo4_state.external_state_var("delay_memo", "_M3_RRT", lambda: [0], "clear_per_run", "transient_scaffold", "delay_walk")     # reroute-site TESTS evaluated + memo replays


_M3_L = fo4_state.external_state_var("delay_memo", "_M3_L", dict, "clear_per_run", "transient_scaffold", "delay_walk")


_M3_CL = fo4_state.external_state_var("delay_memo", "_M3_CL", lambda: {_c: {} for _c in _M3_COLS}, "clear_per_run", "transient_scaffold", "delay_walk")


_M3_SUSP = fo4_state.external_state_var("delay_memo", "_M3_SUSP", lambda: {_c: 0 for _c in _M3_COLS}, "clear_per_run", "transient_scaffold", "delay_walk")


_M3_EVAL = fo4_state.external_state_var("delay_memo", "_M3_EVAL", list, "clear_per_run", "transient_scaffold", "delay_walk")     # one set per open W27 evaluation frame: the served columns


# [M3-DIFF] samples, per terminal per column: the first _M3_DIFF_SAMPLE_CAP
# soundness violation EVENTS, one sample each under its most specific kind
# (rej_first_differ / rej_other_differ, hit_div / hit_other_differ,
# rej_unresolved_differ, c_served_differ, c_hit_div), printed with the
# per-terminal lines.
# Samples only -- they never enter an identity; the [M3-SHADOW] counts stay
# authoritative.
_M3_DIFF_SAMPLE_CAP = _env_int_cap("LDE_M3_DIFF_SAMPLES", 20)


_M3_DIFF = fo4_state.external_state_var("delay_memo", "_M3_DIFF", lambda: {_c: [] for _c in _M3_COLS}, "clear_per_run", "transient_scaffold", "delay_walk")


# Run-cumulative: per (id(memo dict), key), the distinct signature hashes
# of the real (E, N) and of each column's (E', N') -- hashes, not sets, to
# bound memory. Cumulative because the memo is run-wide: a key's variant
# count is a property of the run so far, not of the terminal printing it.
_M3_KEYSIG = fo4_state.external_state_var("delay_memo", "_M3_KEYSIG", dict, "clear_per_run", "transient_scaffold", "delay_walk")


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
_M3C = fo4_state.external_state_var("delay_memo", "_M3C", dict, "clear_per_run", "transient_scaffold", "delay_walk", reset_fn=lambda _v: _m3_reset())


_M3_COL = fo4_state.external_state_var(
    "delay_memo",
    "_M3_COL",
    lambda: {_c: {} for _c in _M3_COLS},
    "clear_per_run",
    "transient_scaffold",
    "delay_walk",
    reset_fn=lambda v: fo4_state._reset_in_place(
        v, {_c: {_k: 0 for _k in _M3_COL_KEYS} for _c in _M3_COLS}
    ),
)


_M3_STORE = fo4_state.external_state_var("delay_memo", "_M3_STORE", lambda: {_c: [0, 0, {}] for _c in _M3_HIST_COLS}, "clear_per_run", "transient_scaffold", "delay_walk", reset_fn=lambda _v: None)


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


_PERF2A_CHECKED = fo4_state.external_state_var("delay_memo", "_PERF2A_CHECKED", lambda: [0, 0], "clear_per_run", "transient_scaffold", "delay_walk")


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


_PERF2B_TERM = fo4_state.external_state_var("delay_memo", "_PERF2B_TERM", lambda: [0, 0, hashlib.sha256()], "clear_per_run", "transient_scaffold", "delay_walk", reset_fn=lambda _v: _perf2b_reset())


_PERF2B_RUN = fo4_state.external_state_var("delay_memo", "_PERF2B_RUN", lambda: [0, 0, 0], "clear_per_run", "transient_scaffold", "delay_walk")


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
_W30_XSPAN = fo4_state.external_state_var("delay_memo", "_W30_XSPAN", lambda: fo4_state._W30_XSPAN_CACHE, "clear_per_run", "transient_scaffold", "delay_walk", alias=True)


_W30_HW = fo4_state.external_state_var("delay_memo", "_W30_HW", lambda: fo4_state._W30_HW, "clear_per_run", "transient_scaffold", "delay_walk", alias=True)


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


_W30_IN = fo4_state.external_state_var("delay_memo", "_W30_IN", lambda: [0], "clear_per_run", "transient_scaffold", "delay_walk")


_W30_BOOKL = fo4_state.external_state_var("delay_memo", "_W30_BOOKL", lambda: [True], "clear_per_run", "transient_scaffold", "delay_walk")


# Item (a)'s WIDE-READ CACHE (ledger 50.43 pre-ship). An uncapped read's
# TESTED set grows with its element count; past _O1_TESTED_CAP (4,096) the
# store dropped it, so every reader re-walked every element (readers x n).
# The port-agg / struct-member / aggregate helpers record whether their
# walk went past the old cap (_W31_WIDE, assigned on every return), and
# the store that immediately follows each helper (_w31_store -- no walk in
# between) then caches the result EXACTLY (the same E/N validity check) up
# to _W31_WIDE_CAP tested names. Every other store is today's.
_W31_WIDE = fo4_state.external_state_var("delay_memo", "_W31_WIDE", lambda: [False], "clear_per_run", "worker_private", "delay_walk")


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


def _is_const_only(stages):
    """A chain represents a compile-time constant if every stage is a const/empty leaf."""
    if not stages:
        return True
    _cops = fo4_state._CONST_OPS
    for st in stages:
        if st.get("operator", "") not in _cops:
            return False
    return True


fo4_state._CONST_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_$]*(?:\.[A-Za-z_][A-Za-z0-9_$]*)*$")
