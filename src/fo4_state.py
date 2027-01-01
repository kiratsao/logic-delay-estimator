"""Shared mutable state (caches, diagnostics, per-run containers) for the
FO4 estimator modules.

Ownership rule: lookup-table constants live with their consumer module,
which assigns them onto this namespace at import time (e.g. delay_calc owns
_OP_LABELS/_BINOP_TEXTS, ast_extract owns _COMPOUND_ASSIGN_OPS, hierarchy
owns _PARAM_DECL_KINDS, utils owns _SV_LITERAL_RE/_IDENT_RE). Do NOT define
copies here: a stale copy silently diverges from the live one (review
2026-07-02 S2.2 found five such copies, all wrong). This file keeps only
genuinely single-source items: delay constants, depth limits, empty
containers, and exception classes.
"""
from dataclasses import dataclass
from types import MappingProxyType
from knobs import env_present, env_raw
import bisect
import re
import sys
import time
import logging

_VALID_LIFECYCLES = frozenset(("reset_per_run", "clear_per_run", "preserve_across_runs", "env_config"))
_VALID_ROLES = frozenset(("shared_readonly", "worker_private", "transient_scaffold", "shard_merged"))
_VALID_PHASES = frozenset(("frontend", "delay_walk", "postprocess", "cross_phase"))


@dataclass(frozen=True, slots=True)
class StateSpec:
    name: str
    lifecycle: str         # reset_per_run | clear_per_run | preserve_across_runs | env_config
    concurrency_role: str  # shared_readonly | worker_private | transient_scaffold | shard_merged
    phase: str             # frontend | delay_walk | postprocess | cross_phase


def _reset_in_place(target, fresh):
    if isinstance(target, dict) and isinstance(fresh, dict):
        for _k in list(target.keys()):
            if _k not in fresh:
                del target[_k]
        for _k, _fv in fresh.items():
            if (_k in target
                    and isinstance(target[_k], (dict, list, set))
                    and type(target[_k]) is type(_fv)):
                _reset_in_place(target[_k], _fv)
            else:
                target[_k] = _fv
    elif isinstance(target, list) and isinstance(fresh, list):
        if (len(target) == len(fresh)
                and all(isinstance(_a, (dict, list, set)) and type(_a) is type(_b)
                        for _a, _b in zip(target, fresh))):
            for _a, _b in zip(target, fresh):
                _reset_in_place(_a, _b)
        else:
            target[:] = fresh
    elif isinstance(target, set) and isinstance(fresh, set):
        target.clear()
        if fresh:
            target.update(fresh)


class _StateRegistry:
    __slots__ = (
        "_specs",
        "_objects",
        "_factories",
        "_resets",
        "_ext_specs",
        "_ext_objects",
        "_ext_factories",
        "_ext_resets",
        "_ext_aliases",
    )

    def __init__(self):
        self._specs = {}
        self._objects = {}
        self._factories = {}
        self._resets = {}
        self._ext_specs = {}
        self._ext_objects = {}
        self._ext_factories = {}
        self._ext_resets = {}
        self._ext_aliases = set()

    @staticmethod
    def _validate(name, lifecycle, concurrency_role, phase):
        if lifecycle not in _VALID_LIFECYCLES:
            raise ValueError(f"Invalid lifecycle {lifecycle!r} for {name}")
        if concurrency_role not in _VALID_ROLES:
            raise ValueError(f"Invalid concurrency_role {concurrency_role!r} for {name}")
        if phase not in _VALID_PHASES:
            raise ValueError(f"Invalid phase {phase!r} for {name}")

    def define(self, name, factory, lifecycle, concurrency_role, phase, reset_fn=None):
        if name in self._specs:
            raise ValueError(f"Duplicate state registration: {name}")
        self._validate(name, lifecycle, concurrency_role, phase)
        obj = factory()
        self._specs[name] = StateSpec(name, lifecycle, concurrency_role, phase)
        self._objects[name] = obj
        self._factories[name] = factory
        if reset_fn is not None:
            self._resets[name] = reset_fn
        return obj

    def define_external(
        self,
        module,
        name,
        factory,
        lifecycle,
        concurrency_role,
        phase,
        reset_fn=None,
        alias=False,
    ):
        key = (module, name)
        if key in self._ext_specs:
            raise ValueError(f"Duplicate external state registration: {module}.{name}")
        self._validate(f"{module}.{name}", lifecycle, concurrency_role, phase)
        obj = factory()
        self._ext_specs[key] = StateSpec(name, lifecycle, concurrency_role, phase)
        self._ext_objects[key] = obj
        self._ext_factories[key] = factory
        if alias:
            self._ext_aliases.add(key)
        if reset_fn is not None:
            self._ext_resets[key] = reset_fn
        return obj

    def reset_fo4(self):
        for name, spec in self._specs.items():
            if spec.lifecycle not in ("clear_per_run", "reset_per_run"):
                continue
            rfn = self._resets.get(name)
            if rfn is not None:
                rfn(self._objects[name])
            else:
                _reset_in_place(self._objects[name], self._factories[name]())

    def reset_external(self):
        for key, spec in self._ext_specs.items():
            if key in self._ext_aliases or spec.lifecycle not in ("clear_per_run", "reset_per_run"):
                continue
            rfn = self._ext_resets.get(key)
            if rfn is not None:
                rfn(self._ext_objects[key])
            else:
                _reset_in_place(self._ext_objects[key], self._ext_factories[key]())

    def reset_all(self):
        self.reset_fo4()
        self.reset_external()

    def get_object(self, name):
        return self._objects[name]

    def get_external_object(self, module, name):
        return self._ext_objects[(module, name)]


_REGISTRY = _StateRegistry()
STATE_REGISTRY = MappingProxyType(_REGISTRY._specs)
state_var = _REGISTRY.define
external_state_var = _REGISTRY.define_external

# ----- FO4 delay constants -------------------------------------------------
FF_LAUNCH = 2.0
FF_SETUP = 1.5
FF_TOTAL_OVERHEAD = FF_LAUNCH + FF_SETUP
MUX_DELAY = 1.7

_NAME_MAX_DEPTH = 50
_DELAY_MAX_DEPTH = 500

_INLINE_DIAG = state_var("_INLINE_DIAG", lambda: {
    "name_misses": 0,
    "lookup_misses": 0,
    "samples": [],
    "fn_probe_hits": 0,
    "return_miss": 0,
    "funcmap_miss": 0
}, "clear_per_run", "shard_merged", "cross_phase")

# W23-LOOPFORM: ONE shared unroll-iteration cap for all four unrollers
# (behavioral-for, popcount, loop-generate, fn-inline) -- previously four
# independent `1024` literals. Read once at import (process-constant, like
# LDE_MUX_TRACE below); LDE_UNROLL_CAP is TEST-ONLY (a tiny value lets a
# fixture trip the cap machinery without a 1024-iteration corpus fixture);
# every real run uses the default 1024.
_UNROLL_CAP = int(env_raw("LDE_UNROLL_CAP", "1024"))
# W23-LOOPFORM: current module name, set UNCONDITIONALLY by cli.py's
# per-module extraction loop (mirrors _TRACE_CUR_MODULE, which is set only
# under LDE_MUX_TRACE) so cap/warning diagnostics can always name a module.
_CUR_MODULE = state_var("_CUR_MODULE", lambda: [None], "reset_per_run", "transient_scaffold", "cross_phase")
# W23-LOOPFORM: every per-SITE unroll-cap hit this run (no dedup) -- dicts
# {module, kind, var, bound_text, resolved, init, step, lhs, minted}.
# Consumed by the end-of-run [UNROLL-CAP-CENSUS] line and the reported-path
# attribution check.
_CAPPED_LOOPS = state_var("_CAPPED_LOOPS", list, "clear_per_run", "shard_merged", "delay_walk")
# W23-LOOPFORM: lhs names already logged at [BIG-MUX] this run (dedup).
_BIG_MUX_LOGGED = state_var("_BIG_MUX_LOGGED", set, "clear_per_run", "shard_merged", "delay_walk")
# W23-LOOPFORM verifier fix V1b: every per-SITE [LOOPFORM] warning this run
# (no dedup -- the exact dedup-by-(kind,var) defect B fixed for the cap) --
# dicts {module, kind, var, reason}. Consumed by the end-of-run
# [LOOPFORM-CENSUS] line. reason="empty-step" entries are loud-only (V1c);
# they are NOT declines (the legacy +1 still unrolls) but are counted here
# too, per the census's literal "every [LOOPFORM] line" contract.
_LOOPFORM_DECLINED = state_var("_LOOPFORM_DECLINED", list, "clear_per_run", "shard_merged", "delay_walk")
# W23-LOOPFORM round-3 fix (V1, taint propagation): "module:var" site ids
# touched while computing the CURRENT terminal's delay -- populated by
# calculate_tree_delay's entry (delay_calc.py) whenever the node it is
# walking carries `__capped` (stamped at every cap-hit unroll site:
# ArtificialMux, ArtificialPopcount, and the fn-inline unroller's returned
# expr tree). cli.py's terminal loop clears this set before each root and
# snapshots it into a per-root dict right after, so the end-of-run
# in-report scan can attribute a capped loop to a path STRUCTURALLY
# (never by substring name match -- that mechanism false-positived and is
# deleted). Cleared per-terminal by cli.py, not by reset_global_state alone.
_CAPPED_TAINT = state_var("_CAPPED_TAINT", set, "reset_per_run", "transient_scaffold", "delay_walk")
# W23-LOOPFORM round-5 fix 1 (BLOCKER), extended W24-B (ledger 46.1b),
# extended W24-fresh-context-V1 (depth-truncation memo hole, boolean half)
# and W24-fresh-context-V1b (depth-SPAN half, closing the mirror direction
# V1 left open): a stack of 4-slot frames
# `[taint_set, tested_set, depth_trunc, max_depth_seen]`, one per node
# visited by calculate_tree_delay's wrapper (pushed on entry, in a
# try/finally so it ALWAYS pops -- including on _SignalTimeout/
# _GlobalTimeout unwind). Every node visit is a strict superset of
# "identifier evaluation": pushing/popping for a non-identifier node (e.g.
# a BinaryExpression) is a harmless no-op frame that just merges through to
# its parent on pop, since nothing stamps any slot against it.
#
# slot 0 (taint, round-5 original): when a `__capped` node is visited, its
# site id is added to BOTH _CAPPED_TAINT (unchanged, run-wide/per-terminal
# running total) and _TAINT_STACK[-1][0] (the CURRENT node's own taint) --
# an unconditional ADD to the frame's OWN set, never a diff against a
# snapshot, so it records the touch regardless of whether _CAPPED_TAINT
# already had the site from an earlier, unrelated part of the same
# terminal.
#
# slot 1 (tested, W24-B): every name ANY code in the walk tested against
# ctx.current_path while this frame was on top -- populated automatically
# by delay_calc.DepSet.__contains__ (ctx.current_path is a DepSet; every
# `x in current_path` / `x not in current_path` anywhere in the walk --
# identifier-revisit, array-base revisit, prefix/enum/struct-member
# sibling-blocking, the nameform/symbolic loop cuts, the M1 en-pin test --
# records `x` here with zero per-site bookkeeping). This is TESTED in the
# B1 design note: the set of names a memoized evaluation tested against the
# stack, from which delay_calc._memo_store computes E = TESTED intersect
# the entry's OWN current_path (the dependency a hit must reproduce) and
# N = TESTED - E (names that must stay OFF the stack for the hit to be
# valid: `E <= S and S.isdisjoint(N)`).
#
# A memo HIT (delay_calc._memo_lookup) restores the entry's taint into BOTH
# _CAPPED_TAINT and _TAINT_STACK[-1][0] (exactly the round-5 restore-on-hit
# pattern), and additionally merges E and N into _TAINT_STACK[-1][1] -- a
# nested memo hit's own tested set becomes part of what the ENCLOSING
# evaluation is considered to have tested, so an outer memo entry can never
# be served under a stack that would have invalidated an inner hit it
# silently relied on.
#
# delay_calc._memo_store (replacing the old per-closure _memo_put) stamps
# a MemoEntry = (delay, stages, E, N, taint, span) from `_TAINT_STACK[-1]`
# at the moment of the write (E/N as above, taint = frozenset(
# _TAINT_STACK[-1][0]), span -- see slot 3 below -- folded into the entry
# itself, replacing the old separate _MEMO_TAINT dict, since a name can now
# hold SEVERAL valid entries for different stack contexts and each needs
# its OWN taint/span, not one shared per key). _TAINT_STACK[-1] by
# construction already includes everything merged up from every child
# frame that has popped so far (frame pop always merges ALL FOUR slots
# into the new top-of-stack). Cleared per-terminal (cli.py) and in
# reset_global_state; should always be empty at both those points since
# every push has a matching pop, but cleared defensively per the round-5
# spec.
#
# slot 2 (depth_trunc, W24-fresh-context-V1): set True on the frame that was
# on top when _calculate_tree_delay_impl hit the `_depth > _DELAY_MAX_DEPTH`
# guard and returned the billed-0.0 DEPTH_LIMIT stand-in -- i.e. this node's
# OWN subtree (or something nested under it) was truncated. Merges to the
# parent frame on pop by plain OR, exactly like taint, so an identifier
# whose evaluation touched a truncation ANYWHERE underneath it ends up with
# slot 2 True on its own frame. delay_calc._memo_store refuses to store
# (counts fo4_state._W22["o1_depth_drops"] instead) any entry whose frame
# has slot 2 True: a truncated result is only correct for the depth it was
# computed at, and the memo has no per-entry depth to gate a later, shallower
# reader on, so the safe answer is to never let a truncated value survive
# into the memo (a dropped entry costs a re-walk, never a wrong number --
# the same trade-off _O1_TESTED_CAP already makes for oversized entries).
# This handles the direction where the STORER itself touched a truncation;
# it does NOT handle the mirror direction where a perfectly valid,
# untruncated entry (computed shallow, cheaply within budget) is later
# reused by a DEEPER caller whose OWN fresh walk -- had the entry not
# short-circuited it -- would have hit the cap. Slot 3 below closes that.
#
# slot 3 (max_depth_seen, W24-fresh-context-V1b): the deepest `_depth`
# value reached anywhere within this frame's subtree (inclusive of the
# frame's own `_depth`). Stamped at the TOP of _calculate_tree_delay_impl,
# every call, unconditionally (`max(_TAINT_STACK[-1][3], _depth)` --
# BEFORE the depth-limit check itself, so a frame that immediately
# truncates still records the `_depth` it truncated at), and merged into
# the parent frame on pop by plain `max()`, exactly like taint's OR-merge.
# delay_calc._memo_store records `span = max_depth_seen - entry_depth`
# (entry_depth = the `_depth` this identifier's OWN evaluation ran at,
# threaded in at every store call site) as a 6th entry field -- "how much
# additional recursion depth, beyond my own, did computing this value
# actually consume". delay_calc._memo_lookup takes the CALLER's current
# `_depth` and REJECTS (counts fo4_state._W22["o1_depth_span_rejects"],
# tries the next entry for the same key) any entry whose
# `current_depth + span > _DELAY_MAX_DEPTH`: reusing that entry HERE would
# let this walk skip past a depth the entry's own creation never had to
# survive, silently escaping a cap a fresh walk at this depth would hit.
# The rejected caller falls through to a fresh walk, which then hits the
# real truncation itself (restoring both the number AND the loud
# [DEPTH-LIMIT] line) -- together, slots 2 and 3 make a served hit
# ALWAYS numerically identical to what a fresh walk would compute, in
# BOTH directions.
_TAINT_STACK = state_var("_TAINT_STACK", list, "reset_per_run", "transient_scaffold", "delay_walk")
# W24-B (ledger 46.1b): master switch for the dependency-tracked walk memo
# (delay_calc.DepSet / _memo_lookup / _memo_store), env LDE_O1_MEMO read
# once per run by cli.py (default on; "0" disables). Disabled means every
# identifier / DynSel / walked-key memo lookup misses and every store is a
# no-op -- current_path membership / LoopBreak semantics (correctness) are
# UNCHANGED, only cross-read reuse is turned off, so a disabled run is a
# byte-identical "ground truth" a validity-checked hit can be compared
# against (scripts/w24_o1_tests.py).
_O1_MEMO_ON = state_var("_O1_MEMO_ON", lambda: [True], "clear_per_run", "worker_private", "delay_walk")

_FOR_LOOP_DEPTH = state_var("_FOR_LOOP_DEPTH", lambda: [0], "clear_per_run", "shard_merged", "cross_phase")
_LOOP_LOCAL_FRAMES = state_var("_LOOP_LOCAL_FRAMES", list, "clear_per_run", "shard_merged", "delay_walk")
_LOOP_JUMP_STACK = state_var("_LOOP_JUMP_STACK", list, "clear_per_run", "worker_private", "frontend")
_LOOP_ACC_FLAGS_STACK = state_var("_LOOP_ACC_FLAGS_STACK", list, "clear_per_run", "worker_private", "frontend")
_PROC_DIRTY_KEYS_STACK = state_var("_PROC_DIRTY_KEYS_STACK", list, "clear_per_run", "worker_private", "frontend")
# W21b (ledger 43.4): every successfully-parsed loop-induction name --
# procedural for and genvar alike -- collected at the two bounds-extractor
# chokepoints. Consumed ONLY by the fanout dump flush (is_loopvar marking,
# with the declared-signal collision guard); never by billing.
_LOOPVAR_LEAVES = state_var("_LOOPVAR_LEAVES", set, "clear_per_run", "shard_merged", "delay_walk")

_IFGEN_SELECTION = state_var("_IFGEN_SELECTION", dict, "clear_per_run", "shard_merged", "frontend")
_PSIG_MODULE_MAP = state_var("_PSIG_MODULE_MAP", dict, "clear_per_run", "shard_merged", "frontend")
_MODULE_CONST_MAPS = state_var("_MODULE_CONST_MAPS", dict, "clear_per_run", "shard_merged", "frontend")
_PSIG_CONST_MAPS = state_var("_PSIG_CONST_MAPS", dict, "clear_per_run", "shard_merged", "frontend")
_MODULE_WALK_SPEC = state_var("_MODULE_WALK_SPEC", dict, "clear_per_run", "shard_merged", "frontend")
_PSIG_LAZY_RECIPES = state_var("_PSIG_LAZY_RECIPES", dict, "clear_per_run", "transient_scaffold", "frontend")
_PATH_PSIG_BODIES = state_var("_PATH_PSIG_BODIES", dict, "clear_per_run", "shard_merged", "frontend")
_PARTIAL_PSIG_CACHE = state_var("_PARTIAL_PSIG_CACHE", dict, "clear_per_run", "shard_merged", "frontend")
_PSIG_ACTIVE_DEFS = state_var("_PSIG_ACTIVE_DEFS", set, "clear_per_run", "shard_merged", "frontend")
_PSIG_CTX = state_var("_PSIG_CTX", lambda: [None], "clear_per_run", "shard_merged", "frontend")
_PSIG_WARNED = state_var("_PSIG_WARNED", set, "clear_per_run", "shard_merged", "frontend")
# W15-C5: families whose unique warnings are capped at 5 WARNING lines
# (remainder at DEBUG + end-of-run summary). Constant; counts are per-run.
_PSIG_FAMILY_CAPPED = frozenset({"param-unresolved", "loopconflict"})
_PSIG_FAMILY_COUNTS = state_var("_PSIG_FAMILY_COUNTS", dict, "clear_per_run", "shard_merged", "frontend")
_PSIG_STATS = state_var("_PSIG_STATS", lambda: [0, 0, 0.0], "clear_per_run", "shard_merged", "frontend")
_PSIG_SCAN_HITS = state_var("_PSIG_SCAN_HITS", list, "clear_per_run", "shard_merged", "frontend")
_PSIG_SURVEY_DEFS = state_var("_PSIG_SURVEY_DEFS", list, "clear_per_run", "shard_merged", "frontend")
_PSIG_RESOLVE_STATS = state_var("_PSIG_RESOLVE_STATS", dict, "clear_per_run", "shard_merged", "frontend")
_PSIG_WALK_LOOKUPS = state_var("_PSIG_WALK_LOOKUPS", lambda: [0, 0], "clear_per_run", "shard_merged", "frontend")
_PSIG_CONFLICT_DROPPED = state_var("_PSIG_CONFLICT_DROPPED", list, "clear_per_run", "shard_merged", "frontend")
_PSIG_IN_LOOP = state_var("_PSIG_IN_LOOP", lambda: [0], "clear_per_run", "shard_merged", "frontend")
_GEN_SCOPE_STACK = state_var("_GEN_SCOPE_STACK", list, "clear_per_run", "worker_private", "frontend")
_GEN_ANON_SEQ = state_var("_GEN_ANON_SEQ", lambda: [0], "clear_per_run", "worker_private", "frontend")
_GEN_SLOT_INDEX_CACHE = state_var("_GEN_SLOT_INDEX_CACHE", dict, "clear_per_run", "worker_private", "delay_walk")
_GEN_MANGLED_WIDTH_CACHE = state_var("_GEN_MANGLED_WIDTH_CACHE", dict, "clear_per_run", "worker_private", "delay_walk")

_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_$]*")

_BIT_WIDTH_CACHE = state_var("_BIT_WIDTH_CACHE", dict, "clear_per_run", "worker_private", "delay_walk")
# SCANCACHE (ledger 50.54): the per-run memo of hierarchy.py's TOP-LEVEL
# _find_elab_symbol_deep(body, name) scan (see hierarchy.
# _find_elab_symbol_cached for the neutrality argument). Keyed by the
# (body, name) TUPLE itself -- pyslang symbols hash and compare by identity,
# and the key holds a strong reference to body, so an id can never be
# reused while its entry lives. Same lifetime as _BIT_WIDTH_CACHE (cleared
# beside it in reset_global_state). _SCAN_CACHE_STAT = [top-level calls,
# hits] for the per-process [SCANCACHE] census. Both names carry "_CACHE",
# so the shard capture skips them: every process prints its own census.
_SCAN_CACHE = state_var("_SCAN_CACHE", dict, "clear_per_run", "worker_private", "cross_phase")           # (body, name) -> symbol | None
_SCAN_BODY_INDEX = state_var("_SCAN_BODY_INDEX", dict, "clear_per_run", "worker_private", "cross_phase")       # body -> (direct_map, arr_warn_map, proc_map)
_SCAN_CACHE_STAT = state_var("_SCAN_CACHE_STAT", lambda: [0, 0], "clear_per_run", "worker_private", "cross_phase")  # [calls, hits]
_PSIG_WIDTH_BODIES = state_var("_PSIG_WIDTH_BODIES", dict, "clear_per_run", "shard_merged", "frontend")
# W22 A2 (W1/W2): generation-stamped negative memo for
# _w1_recover_width_body (keyed by the inst_path STRING it was asked to
# recover) + a memo for the ancestor deep-find loop inside it (keyed by
# (ancestor_path_string, child_name) -- STRING keys only, never id(), since
# pyslang hands back a fresh wrapper per access; see hierarchy.py's
# _find_elab_inst_deep docstring). Both are pure functions of the FROZEN
# elaborator state during the delay walk (elab_inst_map / _PSIG_WIDTH_BODIES
# are written only at hierarchy.py:126, :132 and here-below at :993, all
# before cli.py:1974 freezes the map for the delay loop) -- so caching,
# INCLUDING negatives, cannot change any billed number. _W1_GENERATION is
# bumped at each of those three write sites so a negative or a deep-find
# result recorded before a map growth can never be served stale afterward.
_W1_GENERATION = state_var("_W1_GENERATION", lambda: [0], "clear_per_run", "shard_merged", "cross_phase")
_W1_NEGATIVE_CACHE = state_var("_W1_NEGATIVE_CACHE", dict, "clear_per_run", "worker_private", "cross_phase")          # inst_path -> generation stamp at miss
_W2_DEEPFIND_CACHE = state_var("_W2_DEEPFIND_CACHE", dict, "clear_per_run", "worker_private", "cross_phase")          # (ancestor_path, child_name) -> (gen, found|None)
_ALL_WIDTH_BODIES_CACHE = state_var("_ALL_WIDTH_BODIES_CACHE", dict, "clear_per_run", "worker_private", "cross_phase")      # (inst_path, def_name) -> (gen, bodies_tuple)
_INST_ALL_PARAMS_CACHE = state_var("_INST_ALL_PARAMS_CACHE", dict, "clear_per_run", "worker_private", "cross_phase")       # inst_path -> (gen, params_tuple)
# W22 A2 (W3): replay tag for the two _BIT_WIDTH_CACHE exits that
# used to return uncached (minted dot-digit member / B4 member-drill /
# split-exception -- the first shares no counter with the other two, which
# both bump _DIAG_WIDTH_UNRES['crash']). Consulted ONLY on a cache HIT, so a
# second (and every later) probe of the same absolute_path replays the
# exact diagnostic-counter bump the uncached code path would have made,
# keeping [B4]/[W4]/tools/width_census.py output unchanged.
_WIDTH_CACHE_REPLAY = state_var("_WIDTH_CACHE_REPLAY", dict, "clear_per_run", "worker_private", "delay_walk")

# W23-C (ledger 45.0 part C): instance-scoped parameter overlay. Per-
# instance ELABORATED parameter values (header AND body localparams
# alike, via ast_extract._int_params_of_body on the SAME width body the
# W1/W2 ladder above resolves), keyed by inst_path STRING (never id()).
# _INST_PARAMS is the positive-result memo -- (generation, {name: int})
# for structural parity with the W1/W2 pair above, though a HIT is never
# generation-checked (a found body's parameter VALUES are permanent, the
# same reasoning that makes _BIT_WIDTH_CACHE itself ungated on read).
# _INST_PARAMS_NEG is the CHECKED negative memo -- a recovery failure that
# a later elab_inst_map / _PSIG_WIDTH_BODIES growth might unlock -- gated
# exactly like _W1_NEGATIVE_CACHE.
_INST_PARAMS = state_var("_INST_PARAMS", dict, "clear_per_run", "shard_merged", "frontend")          # inst_path -> (generation, {name: int})
_INST_PARAMS_NEG = state_var("_INST_PARAMS_NEG", dict, "clear_per_run", "shard_merged", "frontend")      # inst_path -> generation stamp at miss
# W24-C (hygiene C.i): inst_path -> the instance body's OWN defining-module
# name, stamped by hierarchy._inst_params alongside _INST_PARAMS whenever it
# resolves a body with >=1 int parameter. This is the ONLY place that name
# is recovered now (ast_extract._int_params_of_body used to also derive it
# for a whole-body dump into _INST_OVERLAY_RESOLVED_SCOPED -- removed, see
# below); _census_mark_overlay reads it to attribute a successful by-name
# overlay lookup to (module, name) at each of the three plug points.
_INST_PARAMS_MOD = state_var("_INST_PARAMS_MOD", dict, "clear_per_run", "shard_merged", "frontend")
# Every parameter NAME the overlay has supplied a non-empty value set for
# at least once this run (any of the three W23-C plug points: hierarchy's
# get_bit_width_from_elaborator slice fallback, delay_calc's
# _r3_sel_width, delay_calc's _part_select_width failure fallback) --
# consumed by the end-of-run [PARAM-UNRESOLVED-CENSUS] to mark a warned
# name overlay-resolved instead of a true survivor.
_INST_OVERLAY_RESOLVED_NAMES = state_var("_INST_OVERLAY_RESOLVED_NAMES", set, "clear_per_run", "shard_merged", "frontend")
# W23-C round-3 fix: same coverage as _INST_OVERLAY_RESOLVED_NAMES above,
# but keyed (module, name) instead of bare name -- a same-named unresolvable
# parameter in a DIFFERENT module must not be swallowed by another module's
# resolved name (bare-name collision).
# W24-C (hygiene C.i, ledger 46.1 part C): population source CHANGED. The
# old writer (ast_extract._int_params_of_body) marked EVERY int-valued
# parameter of ANY elaborated body loaded for ANY reason (a width probe OR
# the survey) -- not just the parameter actually looked up -- so on the
# real corpus every warned pair's module had SOME body load somewhere and
# zero survivors ever printed. The only writer now is
# fo4_state._census_mark_overlay, called from the three plug points
# themselves (hierarchy.get_bit_width_from_elaborator's range fallback,
# delay_calc._r3_sel_width, delay_calc._part_select_width) -- BY NAME, only
# for identifiers the range evaluation that just SUCCEEDED actually
# consumed from the overlay dict, never a whole-body dump.
_INST_OVERLAY_RESOLVED_SCOPED = state_var("_INST_OVERLAY_RESOLVED_SCOPED", set, "clear_per_run", "shard_merged", "frontend")


def _census_mark_overlay(ov, inst_path, names):
    """W24-C (hygiene C.i): record (module, name) into
    _INST_OVERLAY_RESOLVED_SCOPED for every identifier in `names` that is a
    key of the overlay dict `ov` -- called ONLY after the range evaluation
    that consumed it has already succeeded (never a speculative mark). `mod`
    is recovered from `_INST_PARAMS_MOD[inst_path]` (stamped by
    hierarchy._inst_params from the SAME elaborated body `ov` came from); a
    miss there (module name unavailable) records nothing rather than
    guessing at "?" ."""
    if not ov or not inst_path:
        return
    mod = _INST_PARAMS_MOD.get(inst_path)
    if not mod:
        return
    for nm in names:
        if nm in ov:
            _INST_OVERLAY_RESOLVED_SCOPED.add((mod, nm))


# W23-C (ledger 45.0 part C), keying REVISED W24-C (hygiene C.i, ledger
# 46.1 part C): unit = unique (module, name) pair whose initializer the
# text fold could not evaluate -- keyed dict (module, name) ->
# {"events": int, "init": str, "reason": str}. `events` counts every
# VISIT of that pair (extract_param_values runs once per reachable module
# TEXT occurrence, so a pair recurs only across genuinely distinct module
# bodies sharing a name, or cascaded dependents in the SAME body); `init`/
# `reason` keep the FIRST visit's text (later visits of the same pair are
# textually identical -- the declarator does not change between visits).
# The OLD shape (a flat list, one entry per event, no dedup) made "n"
# report EVENTS, not pairs -- the comment here used to claim "one entry
# per (module, name)" while the code appended unconditionally; fixed by
# construction now. Printed as [PARAM-UNRESOLVED-CENSUS].
_PARAM_UNRESOLVED = state_var("_PARAM_UNRESOLVED", dict, "clear_per_run", "shard_merged", "frontend")

# W25-C (ledger 47.2 part C): census PARAMETER REFERENCE recorders --
# (module, name)-keyed, NEVER bare name (a bare-name probe produced a
# false positive on w23_clog2_inst: the consumed WPhysPtr belonged to one
# module while the surviving pair belonged to a same-named module -- the
# identical collision trap _INST_OVERLAY_RESOLVED_SCOPED above already
# fixed for the overlay side). Diagnostic only: recorded as a pure
# side-effect at the five sites that actually fold a parameter reference
# (declaration packed dims, loop/generate bounds, and the three W23-C
# width plug points) -- never read back into extract_param_values' pmap,
# loop-bound folding, _R3_PARAMS, or _GLOBAL_PARAM_VALUES. Shape:
# (module, name) -> {site: [references, failed_folds]}.
_PARAM_REF_WIDTH = state_var("_PARAM_REF_WIDTH", dict, "clear_per_run", "shard_merged", "frontend")
_PARAM_REF_LOOP = state_var("_PARAM_REF_LOOP", dict, "clear_per_run", "shard_merged", "frontend")
# Hot-site perf guard: one regex + one set of dict bumps per unique
# (site, module, text), not per call (measured: +2.4% unguarded vs ~0.1%
# guarded on bench/gred_xxl.sv, W25 audit).
_PARAM_REF_SEEN = state_var("_PARAM_REF_SEEN", set, "clear_per_run", "shard_merged", "frontend")
# W25 fresh-context verification round, item 5: _census_record_ref_node's
# id(node) dedup key is only safe while `node` stays alive -- this list
# holds a strong reference to every such node for the rest of the run so
# CPython can never recycle its id onto a different node (see that
# function's docstring).
_PARAM_REF_NODE_KEEPALIVE = state_var("_PARAM_REF_NODE_KEEPALIVE", list, "clear_per_run", "shard_merged", "frontend")
# pkg::NAME references split on "::" so they can never collide with a
# same-named ordinary reference: `A::B` records only into (A, B) with the
# site suffixed ":pkgscoped" -- A is the LITERAL scope-qualifier text from
# the source (the real package name in the common case), matching how a
# real package census pair is keyed since the W25 fresh-context
# verification round fix (item 4a: cli.py stamps _CUR_MODULE[0] to the
# PACKAGE'S OWN NAME for the package pass, not a shared reserved literal
# -- see _census_ref_scope below for the bare-reference sibling fix,
# item 4b). The raw two bare idents that _IDENT_RE would otherwise split
# "A::B" into are EXCLUDED from the generic per-module recording below.
_SCOPED_REF_RE = re.compile(r'\b([A-Za-z_]\w*)\s*::\s*([A-Za-z_]\w*)')
# W25 fresh-context verification round, item 4(b) memo cache: _census_ref_
# scope's result never changes within a run (module/package membership is
# fixed once elaboration completes), so cache by (module, name) -- the
# same key _R3_PARAMS itself is keyed on -- to keep the added package scan
# off the (already dedup-guarded) hot path for repeat names.
_CENSUS_REF_SCOPE_CACHE = state_var("_CENSUS_REF_SCOPE_CACHE", dict, "clear_per_run", "worker_private", "cross_phase")


def _census_bump(bucket, key, site, failed):
    slot = bucket.setdefault(key, {}).setdefault(site, [0, 0])
    slot[0] += 1
    if failed:
        slot[1] += 1


def _census_ref_scope(module, nm):
    """W25 fresh-context verification round, item 4(b): resolve which
    scope a BARE (unqualified) reference identifier `nm` -- found while
    scanning `module`'s own text/node at a census recording site --
    actually belongs to, for CENSUS ATTRIBUTION ONLY (this never feeds
    folding, _R3_PARAMS, or _GLOBAL_PARAM_VALUES). Two mis-attribution
    shapes this fixes, both of which used to record the reference under
    the REFERENCING module: an UNQUALIFIED name after `import pkg::*`
    (no "::" for _SCOPED_REF_RE / _census_ids_for_ref to catch), and a
    reference made from INSIDE an INLINED package function (the walk's
    "current module" at inline time is whatever module did the calling,
    not the package the function/name actually lives in).

    LOOKUP USED (in order, first hit wins):
      1. `nm in _R3_PARAMS.get(module, {})` -- is `nm` a known parameter
         of the REFERENCING module itself? This is the same module-scope
         table delay_calc._r3_lookup_type / _r3_sel_width already check
         FIRST before falling back to the package table (delay_calc.py
         ~931, ~987) -- if the module has its own same-named parameter,
         the module wins here too, matching real elaboration shadowing
         (a module-local declaration always shadows an imported one).
      2. `pkg.find(nm)` over every ELABORATED package in _PACKAGE_BODIES
         (populated at startup from comp.getPackages(), cli.py ~1462) --
         the EXACT lookup hierarchy._is_parameter_name already uses to
         resolve package-imported parameter names (hierarchy.py ~1050).
         A hit whose symbol kind contains "Parameter", "EnumValue" or
         "Genvar" resolves to that package's OWN name (pkg.name).

    CANNOT:
      - Disambiguate the SAME name declared in TWO OR MORE different
        packages -- no per-module import-list is tracked here, so an
        ambiguous name falls back to the referencing module UNCHANGED
        (never a guess between candidate packages).
      - See a referencing module's own BODY-declared localparam (only
        header parameters land in _R3_PARAMS.get(module, {}) -- body
        localparams are census-only, per _census_scan_wrapper_params'
        own docstring, and never stored per-module anywhere reusable).
        A module body localparam that happens to share a name with a
        package parameter can therefore still resolve to the package
        here -- a narrower instance of the same name-collision class
        _PARAM_SCOPE_CACHE's own collision handling already documents
        elsewhere in this file, not newly introduced by this fix.
    Cached by (module, nm): package/module membership is fixed once
    elaboration completes, so the result never changes within a run."""
    _key = (module, nm)
    _cached = _CENSUS_REF_SCOPE_CACHE.get(_key)
    if _cached is not None:
        return _cached
    if nm in _R3_PARAMS.get(module, {}):
        _CENSUS_REF_SCOPE_CACHE[_key] = module
        return module
    _hit = None
    for _pkg in _PACKAGE_BODIES:
        try:
            _sym = _pkg.find(nm)
        except Exception:
            _sym = None
        if _sym is None:
            continue
        _sk = str(getattr(_sym, "kind", ""))
        if not ("Parameter" in _sk or "EnumValue" in _sk or "Genvar" in _sk):
            continue
        _pname = getattr(_pkg, "name", "") or "<packages>"
        if _hit is not None and _hit != _pname:
            _hit = None   # ambiguous across >=2 packages -- no guess
            break
        _hit = _pname
    _result = _hit or module
    _CENSUS_REF_SCOPE_CACHE[_key] = _result
    return _result


def _census_record_ref(bucket, site, module, text, failed):
    """Record every identifier referenced in `text` at `site`,
    (module, name)-keyed into `bucket` (_PARAM_REF_WIDTH or
    _PARAM_REF_LOOP). `failed` marks whether the fold that consumed
    `text` at this site failed (fell back to a default) -- never a
    guess: callers pass the exact pass/fail verdict they already
    computed. A pkg::NAME occurrence is attributed to (PKG, NAME) --
    PKG the literal scope-qualifier text -- under site+":pkgscoped"
    instead of the referencing module (see _SCOPED_REF_RE above). A BARE
    (unscoped) name that is NOT one of `module`'s own parameters but IS a
    known parameter of some ELABORATED package resolves to that
    package's scope under site+":pkgresolved" instead (see
    _census_ref_scope above, item 4b) -- distinct suffix from
    ":pkgscoped" so the two attribution MECHANISMS (explicit source
    syntax vs. resolved-by-lookup) stay distinguishable in [refs=...].
    Text with no identifiers (a pure literal) records nothing. TEXT-
    based: for a site whose text may already carry a hierarchical
    instance-path prefix (dot-joined, e.g. from prefix_identifiers),
    strip it first -- see _census_record_ref_node for the AST-node-based
    sibling used where that stripping cannot be done textually."""
    if not module or not text:
        return
    key = (site, module, text)
    if key in _PARAM_REF_SEEN:
        return
    _PARAM_REF_SEEN.add(key)
    scoped_names = set()
    for _pkg, _nm in _SCOPED_REF_RE.findall(text):
        scoped_names.add(_pkg)
        scoped_names.add(_nm)
        _census_bump(bucket, (_pkg, _nm), site + ":pkgscoped", failed)
    for nm in _IDENT_RE.findall(text):
        if nm in scoped_names:
            continue
        _scope = _census_ref_scope(module, nm)
        _rsite = site if _scope == module else site + ":pkgresolved"
        _census_bump(bucket, (_scope, nm), _rsite, failed)


def _census_scope_text(n):
    """Best-effort literal text of a ScopedName/MemberAccessExpression's
    LEFT side (the package/class qualifier), for _census_ids_for_ref
    below (item 4b sibling of _SCOPED_REF_RE's text-based split). Only
    the plain-IdentifierName shape ("pkg::NAME") is resolved; anything
    else (a nested scope, a class-handle expression) returns "" and the
    caller falls back to the generic "<packages>" bucket, same as before
    this function existed -- never a guess at an unfamiliar shape."""
    if isinstance(n, dict) and n.get("kind") == "IdentifierName":
        ident = n.get("identifier", {})
        t = ident.get("text", "") if isinstance(ident, dict) else ""
        return t.rsplit(".", 1)[-1] if t else ""
    return ""


def _census_ids_for_ref(node):
    """W25-C (ledger 47.2 part C): AST-NODE-based identifier extraction
    for delay_calc._part_select_width -- the one recording site that
    operates on a node from INSIDE the delay walk, where an
    IdentifierName's own `identifier.text` may already carry the full
    dot-joined instance-path prefix (prefix_identifiers rewrites it
    in place: "WDefect" -> "top.u_lib.WDefect"). A flat text
    reconstruction (_r3_expr_text) + a generic identifier regex would
    split that prefix into spurious per-segment "identifiers" ("top",
    "u_lib") and record bogus (module, name) references -- MEASURED on
    this wave's own gate fixture. Walking the AST directly and taking
    only the LAST dot-segment of each IdentifierName's own text (exactly
    _ids_in_node's existing convention) avoids it. A ScopedName /
    MemberAccessExpression's LEFT side is the package/class scope
    qualifier, never a parameter reference -- only its RIGHT (the member
    name) is a candidate. W25 fresh-context verification round item 4(a):
    the qualifier is now attributed to ITS OWN literal text (the real
    package name in the common case, via _census_scope_text above)
    instead of the shared "<packages>" literal, mirroring
    _SCOPED_REF_RE's text-based split for the other four sites -- falls
    back to "<packages>" only when the qualifier's own shape cannot be
    read as a plain name. Returns a list of (module_override, name)
    pairs; module_override is the resolved scope text for a scoped
    member, else None (caller's own module applies, subject to
    _census_ref_scope's further bare-name resolution -- item 4b)."""
    out = []
    def walk(n, scoped):
        if isinstance(n, dict):
            k = n.get("kind", "")
            if k == "IdentifierName":
                ident = n.get("identifier", {})
                nm = ident.get("text", "") if isinstance(ident, dict) else ""
                if nm:
                    nm = nm.rsplit(".", 1)[-1] if "." in nm else nm
                    out.append((scoped, nm) if scoped else (None, nm))
                return
            if k in ("ScopedName", "MemberAccessExpression"):
                _scope = _census_scope_text(n.get("left")) or "<packages>"
                walk(n.get("right"), _scope)
                return
            for v in n.values(): walk(v, scoped)
        elif isinstance(n, list):
            for it in n: walk(it, scoped)
    walk(node, False)
    return out


def _census_record_ref_node(bucket, site, module, node, failed):
    """Node-based sibling of _census_record_ref -- see _census_ids_for_ref
    for why this site cannot use the text-based path. Dedup key uses
    id(node) (a fresh node per walk visit, so this is a per-VISIT dedup,
    not a per-text one like the other four sites -- acceptable: the perf
    concern this dedup guards against is the SAME node being re-walked
    for a re-probe, not cross-instance text repetition). W25 fresh-
    context verification round item 5: id(node) is only safe as a dedup
    key while `node` itself stays alive -- with no reference held here, a
    recycled CPython id could collide with a later, DIFFERENT node and
    silently suppress a genuinely distinct reference (the same id()-
    instability trap this project already hit on the memo key). Fixed by
    holding a reference: every node whose id enters _PARAM_REF_SEEN is
    also appended to _PARAM_REF_NODE_KEEPALIVE, so its id cannot be
    reused for the lifetime of the run (both cleared together in
    reset_global_state)."""
    if not module or not isinstance(node, dict):
        return
    key = (site, module, id(node))
    if key in _PARAM_REF_SEEN:
        return
    _PARAM_REF_SEEN.add(key)
    _PARAM_REF_NODE_KEEPALIVE.append(node)
    for scope_override, nm in _census_ids_for_ref(node):
        if scope_override:
            _census_bump(bucket, (scope_override, nm), site + ":pkgscoped", failed)
        else:
            _scope = _census_ref_scope(module, nm)
            _rsite = site if _scope == module else site + ":pkgresolved"
            _census_bump(bucket, (_scope, nm), _rsite, failed)


_BRACKET_RE = re.compile(r'\[([^\[\]]*)\]')
_NODE_WIDTH_CACHE = state_var("_NODE_WIDTH_CACHE", dict, "clear_per_run", "worker_private", "delay_walk")
_NODE_NAME_WIDTH_CACHE = state_var("_NODE_NAME_WIDTH_CACHE", dict, "clear_per_run", "worker_private", "delay_walk")
_MISS_LEAF_FIRST_CACHE = state_var("_MISS_LEAF_FIRST_CACHE", dict, "clear_per_run", "worker_private", "delay_walk")
_NODE_MUX_CACHE = state_var("_NODE_MUX_CACHE", dict, "clear_per_run", "worker_private", "delay_walk")
_NODE_PROBE_CACHE = state_var("_NODE_PROBE_CACHE", dict, "clear_per_run", "worker_private", "delay_walk")
_NODE_WIDE_SIG_CACHE = state_var("_NODE_WIDE_SIG_CACHE", dict, "clear_per_run", "worker_private", "delay_walk")
_NODE_SNIPPET_CACHE = state_var("_NODE_SNIPPET_CACHE", dict, "clear_per_run", "worker_private", "delay_walk")
_NODE_CANON_CACHE = state_var("_NODE_CANON_CACHE", dict, "clear_per_run", "worker_private", "delay_walk")
_LSB0_VEC_CACHE = state_var("_LSB0_VEC_CACHE", dict, "clear_per_run", "worker_private", "delay_walk")
_FILL1_CACHE = state_var("_FILL1_CACHE", dict, "clear_per_run", "worker_private", "cross_phase")
_CAST_CACHE = state_var("_CAST_CACHE", dict, "clear_per_run", "worker_private", "cross_phase")
_SIGNED_SYNTAX_CACHE = state_var("_SIGNED_SYNTAX_CACHE", dict, "clear_per_run", "worker_private", "cross_phase")
_SSA_VAL_STACK = state_var("_SSA_VAL_STACK", list, "clear_per_run", "worker_private", "delay_walk")
_SSA_WIDTH_STACK = state_var("_SSA_WIDTH_STACK", list, "clear_per_run", "worker_private", "delay_walk")
_SSA_WIDTH_SIG = state_var("_SSA_WIDTH_SIG", list, "clear_per_run", "worker_private", "delay_walk")
_SSA_WIDTH_SEQ = state_var("_SSA_WIDTH_SEQ", lambda: [0], "reset_per_run", "worker_private", "delay_walk")
_SSA_WIDTH_CANON = state_var("_SSA_WIDTH_CANON", dict, "clear_per_run", "worker_private", "delay_walk")
_SSA_EXPR_STACK = state_var("_SSA_EXPR_STACK", list, "clear_per_run", "worker_private", "delay_walk")
_SSA_NEXT_ID = state_var("_SSA_NEXT_ID", lambda: [0], "reset_per_run", "worker_private", "frontend")
_FN_INLINE_CALL_COUNTS = state_var("_FN_INLINE_CALL_COUNTS", dict, "clear_per_run", "worker_private", "frontend")
_FN_INLINE_TEMPLATE_CACHE = state_var("_FN_INLINE_TEMPLATE_CACHE", dict, "clear_per_run", "worker_private", "frontend")

_MUX_DIAG = state_var("_MUX_DIAG", lambda: {"hits": 0, "samples": []}, "clear_per_run", "shard_merged", "delay_walk")
_WIDTH_DIAG = state_var("_WIDTH_DIAG", lambda: {"hits": 0, "samples": []}, "clear_per_run", "shard_merged", "delay_walk")

# S3.3 instrumentation ([DIAG], log-only -> stderr, emitted once at end of run;
# never touches the report block, so goldens stay byte-identical).
_DIAG_BODYNONE = state_var("_DIAG_BODYNONE", lambda: [0], "reset_per_run", "shard_merged", "cross_phase")              # build_hybrid_hierarchy processed with elaborator_body is None
_DIAG_BODYNONE_PATHS = state_var("_DIAG_BODYNONE_PATHS", list, "reset_per_run", "shard_merged", "cross_phase")         # first N such current_paths
_DIAG_LAZY_STUB = state_var("_DIAG_LAZY_STUB", lambda: [0], "reset_per_run", "shard_merged", "frontend")             # _LAZY_SITES parked as None (globally-unselected stub)
_DIAG_LAZY_ARMED = state_var("_DIAG_LAZY_ARMED", lambda: [0], "reset_per_run", "shard_merged", "frontend")            # _LAZY_SITES parked as a spliceable site (args)
_DIAG_LAZY_SPLICED = state_var("_DIAG_LAZY_SPLICED", lambda: [0], "reset_per_run", "shard_merged", "frontend")          # sites actually composed via build_hybrid_hierarchy
_DIAG_LAZY_KEYDELTA = state_var("_DIAG_LAZY_KEYDELTA", list, "reset_per_run", "shard_merged", "frontend")          # per-splice (prefix, keys_added to global_signal_map)
# Lookup-miss classifier at the delay-loop terminal miss (delta d5a38ac,
# refined per EPSILON A3 -- docs/EPSILON_classifier_refinement.md):
#   QPIN       -- flop Q read: raw self+'_dpin', or bracket-normalized /
#                 brackets-stripped / base[gv]_dpin-sibling / struct-field-
#                 stripped probe hits a _dpin key (benign; delay-neutral)
#   INPUT_PORT -- leaf is a NON-top input port (crossing likely broke; fault)
#   STARTPOINT -- top primary input, incl. bracketed and struct-field forms
#                 (benign; checked ABOVE nameform since EPSILON R1)
#   NAMEFORM   -- bracket-with-identifier name matching no key under any
#                 normal form (true residue, worth eyeballs)
#   OTHER      -- none of the above (true residue)
# F1 adjudication (A1/A2): flop-Q/input-read misses are DELAY-NEUTRAL
# (Startpoint truncation is correct behavior; resolving past the register
# boundary would double-count across FF stages -- retry ladder REJECTED).
_DIAG_MISS_CLASS = state_var("_DIAG_MISS_CLASS", lambda: {"QPIN": 0, "INPUT_PORT": 0, "NAMEFORM": 0, "STARTPOINT": 0, "OTHER": 0}, "reset_per_run", "shard_merged", "delay_walk")
_DIAG_MISS_SAMPLES = state_var("_DIAG_MISS_SAMPLES", lambda: {"QPIN": [], "INPUT_PORT": [], "NAMEFORM": [], "STARTPOINT": [], "OTHER": []}, "reset_per_run", "shard_merged", "delay_walk")  # (name, nearest_key), cap 20/class
_INPUT_PORT_LEAVES = state_var("_INPUT_PORT_LEAVES", set, "clear_per_run", "shard_merged", "frontend")        # per-run set of input-port names (any reachable module)
_TOP_INPUT_LEAVES = state_var("_TOP_INPUT_LEAVES", set, "clear_per_run", "shard_merged", "frontend")         # per-run set of the TOP module's input-port names
_NAMEFORM_RE = re.compile(r"\[[^\]]*[A-Za-z_][^\]]*\]")  # bracket containing an identifier
# EPSILON classifier refinement (log-only). The refined classifier records a
# per-miss (old_class -> new_class) migration so real-design counts stay
# comparable with the delta baseline (row sums == old-classifier counts).
_DIAG_MISS_MIGRATION = state_var("_DIAG_MISS_MIGRATION", dict, "reset_per_run", "shard_merged", "delay_walk")         # (old_cls, new_cls) -> count
# ITEM-2 (ruled 2026-08-10): the lookup-miss counters above classify by the
# refined LADDER heuristic; they do NOT say what the walk actually DID. Two
# very different outcomes were being merged under "QPIN":
#   qpin-boundary -- delay_calc's `_fk` ladder found a real <name>_dpin key,
#                    so the walk stops at a flop Q. CORRECT: that is the
#                    sequential boundary, and cli bills the 2.0 FF launch.
#   truncation    -- every resolution failed; the walk is CUT at that leaf and
#                    the cone above it is never billed, so the endpoint's
#                    total is UNDER-reported. This is the suspect class.
#   input-port    -- a top primary input: a real startpoint, benign.
# Counted by OUTCOME, reported separately, and the truncation roster carries
# the FULL name/scope/endpoint (truncated 60-char samples hid this for
# months). Billing is untouched by any of this.
_DIAG_MISS_OUTCOME = state_var("_DIAG_MISS_OUTCOME", lambda: {"qpin-boundary": 0, "truncation": 0, "input-port": 0}, "reset_per_run", "shard_merged", "delay_walk")
_DIAG_TRUNC_LADDER = state_var("_DIAG_TRUNC_LADDER", dict, "reset_per_run", "shard_merged", "delay_walk")      # ladder class -> count, within `truncation`
_DIAG_TRUNC_SITES = state_var("_DIAG_TRUNC_SITES", list, "reset_per_run", "shard_merged", "frontend")       # (full name, scope, endpoint, ladder class)
_DIAG_OTHER_SPLIT = state_var("_DIAG_OTHER_SPLIT", dict, "reset_per_run", "shard_merged", "cross_phase")       # named sub-reasons for the old "OTHER" bucket
_MAP_LEAF_INDEX = state_var("_MAP_LEAF_INDEX", lambda: [None], "reset_per_run", "transient_scaffold", "cross_phase")     # lazy set of leaf names present in signal_map
_CUR_ROOT = state_var("_CUR_ROOT", lambda: [""], "reset_per_run", "transient_scaffold", "cross_phase")             # endpoint whose walk is running (set per root)
_DPIN_ARRAY_BASES = state_var("_DPIN_ARRAY_BASES", set, "clear_per_run", "shard_merged", "delay_walk")         # pre-'[' bases of bracketed *_dpin keys (bracket-aware QPIN classing)
# EPSILON F2 (A4): per-port registration ledger (log-only). Every declared
# input port of a walked instance is recorded as expected; silent drops in
# the connection walk are tagged by reason at the drop site; cli audits the
# expected pairs against global_map keys after the walk and reports missing
# (instance, port, reason) rows. Targets: dec_partial-vs-dec0 sibling
# asymmetry + opc_predec.uop_crack_info (docs/EPSILON_f2_inputport_probe.md).
_PORT_LEDGER_EXPECTED = state_var("_PORT_LEDGER_EXPECTED", set, "clear_per_run", "shard_merged", "frontend")     # (child_path, port_name) declared input ports
_PORT_DROP_TAGS = state_var("_PORT_DROP_TAGS", dict, "clear_per_run", "shard_merged", "cross_phase")              # (child_path, port_name) -> drop reason (per-port)
_PORT_DROP_INSTANCE = state_var("_PORT_DROP_INSTANCE", dict, "clear_per_run", "shard_merged", "cross_phase")          # child_path -> drop reason (instance-level)

# W2-C2 model-fix attribution counters (run-level; DIAG-emitted at end):
_DIAG_B3_OPS = state_var("_DIAG_B3_OPS", dict, "reset_per_run", "shard_merged", "cross_phase")                 # ===/!==/==?/!=?/** billing counts ([B3])
_DIAG_M2 = state_var("_DIAG_M2", lambda: [0], "reset_per_run", "shard_merged", "cross_phase")                    # !wide -> OR-reduction re-billings ([M2])
_DIAG_M4M5 = state_var("_DIAG_M4M5", lambda: {"mult_floor": 0, "shift_floor": 0, "reduction_1b_wire": 0}, "reset_per_run", "shard_merged", "cross_phase")
_DIAG_B4 = state_var("_DIAG_B4", lambda: {"paths": set(), "by_site": {}, "samples": [],
            "bare_name": [0],     # width-probe failures ([B4]; fatal at end)
            # W18b: TOOL-MINTED dot-digit member segments (".0") -- a minted
            # positional artefact, LOUD-but-nonfatal until W19 fixes the
            # producer (member-leaf capture in _substitute_idents).
            "minted_dotted": [0], "minted_dotted_samples": [],
            "minted_dotted_paths": set()}, "reset_per_run", "shard_merged", "cross_phase")
# W5-C1 [SITEFOLD] worst-slot fold attribution (Option C' minimal form):
_DIAG_SITEFOLD = state_var("_DIAG_SITEFOLD", lambda: {"count": 0, "conservative": 0, "unranked": 0, "samples": [],
                  "trivial": 0, "trivial_samples": [], "site_counts": {}}, "reset_per_run", "shard_merged", "frontend")
# W5-C2 [XORTREE] reclassified parity folds:
_DIAG_XORTREE = state_var("_DIAG_XORTREE", lambda: {"count": 0, "samples": []}, "reset_per_run", "shard_merged", "cross_phase")
# W6a-C1/C2: walk-keyed stop_class billing + fail-loud loop reporting.
_DIAG_STOPCLASS = state_var("_DIAG_STOPCLASS", lambda: {"counts": {}, "samples": {}}, "reset_per_run", "shard_merged", "delay_walk")      # per reported path
# ITEM-2 (ruled 2026-08-11): the cross-check is SPLIT by DIRECTION. The
# benign direction (walk=QPIN, legacy=no) is the known-buggy legacy side
# losing to the authoritative walk verdict (W6a) -- it is counted against a
# baseline, never warned per site, because 155 WARNING lines only train
# people to ignore warnings. The UNDER direction (walk=no, legacy=QPIN) is
# the one that DROPS a 2.0 FF launch, so it stays LOUD per site.
# W24-C (hygiene C.ii): a THIRD bucket, budget_artefact, for terminals in
# _timed_out_roots -- a budget-aborted terminal's synthetic TIMEOUT stage
# has no walk verdict at all (the walk never finished), so it is neither
# benign nor UNDER; the probe is skipped for it entirely (never compared).
_DIAG_XCHECK = state_var("_DIAG_XCHECK", lambda: {"count": 0, "samples": [],           # old-reprobe vs walk verdict
                "benign": 0, "under": 0, "under_samples": [],
                "budget_artefact": 0, "budget_samples": []}, "reset_per_run", "shard_merged", "cross_phase")
# Deviation baseline for the benign direction (ruled: 155, measured on the
# real design at wave 13). ADVERSARIAL-REVIEW FIX (confirmed defect): 155 is
# a REAL-DESIGN number, so comparing every run against it made the check
# structurally wrong on any other design -- 9 of the 228 fixtures have a
# non-zero disagreement count and each emitted `delta -154`, and ITEM-2's own
# witness emitted `delta -155`. That is the exact noise pathology ITEM-2 was
# ruled to remove. The VALUE stays pinned in code and is printed on every
# run; the COMPARISON is armed only when the caller opts in by setting
# LDE_P1_XCHECK_BASELINE (which also re-pins the value).
_P1_XCHECK_BASELINE = int(env_raw("LDE_P1_XCHECK_BASELINE", "155"))
_P1_XCHECK_BASELINE_ARMED = env_present("LDE_P1_XCHECK_BASELINE")
_DIAG_CONST_REANCH = state_var("_DIAG_CONST_REANCH", lambda: [0], "reset_per_run", "shard_merged", "delay_walk")                             # concat const->non-const re-anchors
_DIAG_CONST_START = state_var("_DIAG_CONST_START", lambda: {"count": 0, "samples": []}, "reset_per_run", "shard_merged", "delay_walk")      # terminal paths anchored at const
_DIAG_LOOPBRK_MADE = state_var("_DIAG_LOOPBRK_MADE", lambda: [0], "reset_per_run", "shard_merged", "delay_walk")                             # LoopBreak stage creations (walk)
_DIAG_PARAMLEAF_CHAINBREAK = state_var("_DIAG_PARAMLEAF_CHAINBREAK", lambda: [0], "reset_per_run", "shard_merged", "cross_phase")   # PERF-CAMPAIGN 49.20: EnumType .parent chain ended short of CompilationUnit
_DIAG_LOOPBRK = state_var("_DIAG_LOOPBRK", lambda: {"count": 0, "samples": []}, "reset_per_run", "shard_merged", "delay_walk")          # LoopBreak-START reported paths
# W6b'-C1: unselected-arm connection park + census exposure of the frozen
# default-input classes ((b)/(c) behavior unchanged, counts only).
_SITE_SELTYPE = state_var("_SITE_SELTYPE", dict, "clear_per_run", "shard_merged", "frontend")   # (parent def, inst name) -> {elaborated def name(s)}
# W24-A-ii: fold-contagion retry. _find_elab_inst_in_array's worst-slot fold
# picks ONE representative body for an instance path; keyed by that
# instance's OWN hierarchical path STRING (never id() -- pyslang hands back a
# fresh wrapper per attribute access, see hierarchy.py's _find_elab_inst_deep
# docstring), the OTHER selected (never unselected/dead-arm) slot bodies the
# fold already collected are kept here so a psig deep-find that fails from
# the chosen body can retry the siblings instead of going body-less.
_SITEFOLD_ALT_BODIES = state_var("_SITEFOLD_ALT_BODIES", dict, "clear_per_run", "shard_merged", "frontend")   # owner instance path -> [alternate body, ...]
# W7-DCREC C1: per-run AST nesting profile of prefix_identifiers inputs.
_DIAG_ASTDEPTH = state_var("_DIAG_ASTDEPTH", lambda: {"max": 0, "top": []}, "reset_per_run", "shard_merged", "cross_phase")   # top: [(depth, module, lhs)] x5
# W8-W1: width-probe default accounting. `branch` counts WHERE the resolver
# gave up (crash / bare-name / not-found); `sensitive` is the subset that
# actually reached a width-SENSITIVE operator (the only rows that can move a
# number); `red_*` classifies every 1-bit reduction wire event so a defaulted
# probe (charged 0.0 where log2(w)*1.5 is correct) cannot hide among the
# legitimately-1-bit ones. Names whose probe defaulted are remembered so the
# operator sites can attribute without re-probing.
_DIAG_WIDTH_UNRES = state_var("_DIAG_WIDTH_UNRES", lambda: {"crash": 0, "bare": 0, "notfound": 0,
                     "sensitive": 0, "samples": [],
                     "red_classes": {}, "red_samples": [],
                     # W8-R1: second-default + evidence-free resolver exits
                     "nodewidth_default": 0, "no_bitwidth_attr": 0,
                     "nesting_break": 0}, "reset_per_run", "shard_merged", "delay_walk")
_WIDTH_DEFAULTED_NAMES = state_var("_WIDTH_DEFAULTED_NAMES", set, "clear_per_run", "shard_merged", "delay_walk")   # names whose width probe returned a default
_LAST_WIDTH_DEFAULTED = state_var("_LAST_WIDTH_DEFAULTED", lambda: [False], "reset_per_run", "transient_scaffold", "delay_walk")  # set by every get_bit_width_from_elaborator call
# W8-R1: the SECOND default-to-1 (delay_calc._node_width's tail) and the two
# resolver paths that returned 1 without any type evidence. Tracked so a
# reduction can be reported as UNVERIFIED rather than certified declared-1b.
_LAST_NODE_WIDTH_DEFAULTED = state_var("_LAST_NODE_WIDTH_DEFAULTED", lambda: [False], "reset_per_run", "transient_scaffold", "delay_walk")
# W8 LDE_MUX_TRACE (opt-in, identification round 4): substring from the
# environment; None when unset -> every trace codepath is skipped and the
# build is byte-identical to an untraced one. Read once at import (env is
# process-constant); NOT cleared by reset.
_MUX_TRACE = env_raw("LDE_MUX_TRACE") or None
# W8-W R2 (opt-in): LDE_WIDTH_DUMP=<filepath> buffers one record per
# width-evidence event and flushes them (sorted, JSONL, deterministic) at
# report time with the endpoint-in-reported-set flag annotated. Default
# off = zero records, zero output, byte-identical behavior.
_WIDTH_DUMP = env_raw("LDE_WIDTH_DUMP") or None
# W11 (opt-in): LDE_MISS_DUMP=<filepath> writes EVERY walk-truncation
# record -- no cap, undeduped, deterministic order -- so the truncation
# families can be sized exactly and the lookup-string-vs-registered-key
# diff is visible per site. The 40-site stdout roster stays as the
# at-a-glance view; this is the full roster.
_MISS_DUMP = env_raw("LDE_MISS_DUMP") or None
# W21-FSPROBE (opt-in, probe-only; ledger 43.0.1): LDE_FANOUT_DUMP=<filepath>
# arms per-net static reader accounting, counted at hierarchy COMPOSITION --
# the prefix_identifiers leaf-identifier visit that already touches every
# instantiated read site exactly once, plus the cold PortCrossing
# construction sites (inline nodes never pass prefix_identifiers). Log-only
# and numerically neutral: off by default = zero records, zero output,
# byte-identical behavior. Read once at import; NOT cleared by reset.
_FANOUT_DUMP = env_raw("LDE_FANOUT_DUMP") or None
# name -> [reads, sites set((reader_path, lhs)), path exemplars (<= 4),
#          exemplar_overflow]. The sites set is EXACT (reader_sites is the
# pre-registered ranking metric); only the exemplar list is capped.
_FANOUT_READS = state_var("_FANOUT_READS", dict, "clear_per_run", "shard_merged", "postprocess")


def _fanout_note(name, reader_path, lhs):
    """Cold-site read note for connection hops built as inline nodes (elab
    tier, wildcard tier, output-port hop). The '<conn .port>' lhs marker
    doubles as the hierarchy-crossing tag at flush time."""
    e = _FANOUT_READS.get(name)
    if e is None:
        e = _FANOUT_READS[name] = [0, set(), set(), False]
    e[0] += 1
    e[1].add((reader_path, lhs))
    if len(e[2]) < 4:
        e[2].add(reader_path)
    elif reader_path not in e[2]:
        e[3] = True
# W15 (ruled 2026-08-14): SIZING INSTRUMENT for residual (a) -- the
# array-aggregate reach-outside. LOG-ONLY and numerically neutral; billing is
# untouched. Off by default and costed at zero when off, same shape as the
# two dumps above. LDE_AGG_DIAG=<filepath> arms it and writes the JSONL.
#
# Counted per RESOLVER SITE and never summed into one figure: if only the
# Bug-3b argmax were counted and came back small we could close (a) on a
# false negative while the bulk sat in _aggregate_elem_max.
#   outside      -- the winning sibling is PROVABLY not touched by the read.
#                   This bucket, and only this bucket, is residual (a) firing.
#   inside       -- the winner is provably covered by the read. Benign.
#   undecidable  -- THE DEFAULT. Anything not provable either way. It is
#                   evidence of NEITHER, which makes `outside` a LOWER BOUND.
_AGG_DIAG = env_raw("LDE_AGG_DIAG") or None
_AGG_SITES = ("bug3b", "aggmax")
_AGG_COUNTS = state_var("_AGG_COUNTS", lambda: {s: {"outside": 0, "inside": 0, "undecidable": 0}
               for s in _AGG_SITES}, "clear_per_run", "shard_merged", "delay_walk")
_AGG_RECORDS = state_var("_AGG_RECORDS", list, "clear_per_run", "shard_merged", "delay_walk")          # uncapped; the log SAMPLES are capped, counts never
_AGG_SIG_CACHE = state_var("_AGG_SIG_CACHE", dict, "clear_per_run", "worker_private", "delay_walk")
_AGG_SELFTEST_DONE = state_var("_AGG_SELFTEST_DONE", lambda: [False], "clear_per_run", "shard_merged", "delay_walk")
_MISS_RECORDS = state_var("_MISS_RECORDS", list, "clear_per_run", "shard_merged", "delay_walk")
# W12 (ruled): the two DECIDABLE truncation families, rescued in the
# lookup ladder. Every rescue is counted and sampled so each LDE point of
# movement maps to a named site (unattributed movement = STOP).
_DIAG_MISS_FIX = state_var("_DIAG_MISS_FIX", lambda: {"nx_qpin": 0, "symbolic_index": 0,
                  "symbolic_loopbrk": 0, "nameform_fold": 0,
                  "nameform_loopbrk": 0, "samples": []}, "reset_per_run", "shard_merged", "delay_walk")
# ITEM-1 (ruled 2026-08-11): the folded candidate that did NOT land on a
# registered key. 'arrayrow' = the folded name is a ROW of a registered
# array (only `<cand>[...]` keys exist), which is a SEPARATE semantics
# question and is deliberately counted rather than guessed; 'nohit' =
# folded, nothing matches. Both keep the pre-wave behaviour (truncation).
_DIAG_FOLD_RESIDUAL = state_var("_DIAG_FOLD_RESIDUAL", dict, "reset_per_run", "shard_merged", "cross_phase")
# ADVERSARIAL-REVIEW FIX: (name, kind, key) already booked as a rescue. The
# loop-cut branches are deliberately NOT memoized, so without this the same
# site is booked once per VISIT while truncations are booked once per NAME,
# and the two halves of the ledger stop being comparable.
_RESCUED_SEEN = state_var("_RESCUED_SEEN", set, "clear_per_run", "shard_merged", "cross_phase")
# ITEM-1: `{k.rsplit('[',1)[0] for k in map if '[' in k}` -- the set of
# names that some registered key indexes into. Built ONCE per run (the
# per-miss alternative is an O(map) scan), same pattern as _MAP_LEAF_INDEX.
_MAP_ROW_PARENTS = state_var("_MAP_ROW_PARENTS", lambda: [None], "clear_per_run", "shard_merged", "cross_phase")
_WDUMP_RECORDS = state_var("_WDUMP_RECORDS", list, "clear_per_run", "shard_merged", "postprocess")
_WDUMP_ENDPOINT = state_var("_WDUMP_ENDPOINT", lambda: [""], "clear_per_run", "shard_merged", "postprocess")
# R2e: per-module ELABORATED parameter tables (the tool is the only
# authority on which config an instance uses). Captured during extraction
# when the dump is enabled; flushed as a `<dump>.params` sidecar.
_WDUMP_PARAMS = state_var("_WDUMP_PARAMS", dict, "clear_per_run", "shard_merged", "postprocess")
# W8-W R3 (NUMERIC): AST-declaration width tables -- the fix for the four
# default-to-1 surfaces. Built at extraction with each module's elaborated
# params; consumed by delay_calc's width fallback at the two instrumented
# consumer sites (reduction wire branch + width-sensitive binary ops) ONLY.
# R3b (coverage fix): entries are (dims_tuple|None, unpacked_count,
# type_name|None); a decl whose packed dims did not evaluate but that
# carries a NAMED type is still recorded -- its width resolves lazily
# through _R3_TYPES at the consumer site. A same-module re-declaration
# at a DIFFERENT shape poisons the leaf to the "__CONFLICT__" sentinel
# (never-guess: function-local shadows notwithstanding).
_R3_DECL = state_var("_R3_DECL", dict, "clear_per_run", "shard_merged", "frontend")      # module -> {leaf: (dims, upd, tname) | "__CONFLICT__"}
_R3_GLOBAL = state_var("_R3_GLOBAL", dict, "clear_per_run", "shard_merged", "frontend")    # leaf -> {(dims, upd, tname, home_scope)}
_R3_MEMBER = state_var("_R3_MEMBER", dict, "clear_per_run", "shard_merged", "frontend")    # struct-member leaf -> {(dims, upd, tname, home_scope)}
# R3-E: (scope, leaf) -> True when ANY packed-dim bound of that
# declaration was a non-literal EXPRESSION. Used to split a width-1
# verdict into "the source genuinely says one bit" vs "my arithmetic
# computed 1 from an expression range" -- the second is LOUD, never a
# silent skip.
_R3_EXPRDIM = state_var("_R3_EXPRDIM", dict, "clear_per_run", "shard_merged", "frontend")
# W19 item 3: enum MEMBER name -> base width (ints), keyed scoped
# ("<scope>.<member>") AND bare; a bare name seen with two different
# widths goes to "__CONFLICT__" (never-guess). Built in the R3 typedef
# walk; consumed by delay_calc's enum-const recognition + width floor.
_ENUM_MEMBER_W = state_var("_ENUM_MEMBER_W", dict, "clear_per_run", "shard_merged", "frontend")
# W19 review fix: parameter/localparam declarator names (all of them,
# evaluable or not) -- unioned into the enum-const bare-key blocklist.
_W19_PARAM_LEAVES = state_var("_W19_PARAM_LEAVES", set, "clear_per_run", "shard_merged", "frontend")
_W19_DECL_LEAVES = state_var("_W19_DECL_LEAVES", lambda: None, "clear_per_run", "worker_private", "delay_walk", reset_fn=lambda _v: globals().__setitem__("_W19_DECL_LEAVES", None))
_R3_TYPES = state_var("_R3_TYPES", dict, "clear_per_run", "shard_merged", "frontend")     # scope -> {tname: {"k": "struct"|"union", "members":
                   #   {m: (dims, upd, tname)}} | {"k": "alias", "dims":
                   #   dims|None, "base": tname|None}}
_R3_PARAMS = state_var("_R3_PARAMS", dict, "clear_per_run", "shard_merged", "frontend")    # module -> pmap  (part-select bound evaluation)
_R3_TOP = state_var("_R3_TOP", lambda: [""], "reset_per_run", "transient_scaffold", "frontend")
_R3_INSTMAP = state_var("_R3_INSTMAP", dict, "reset_per_run", "transient_scaffold", "frontend")   # ref to cli's inst_map (instance path -> module walk)
_R3_SCOPE = state_var("_R3_SCOPE", lambda: [""], "reset_per_run", "transient_scaffold", "frontend")   # current endpoint's instance-path prefix (no leaf) --
                   # set unconditionally per walked root; gives BARE
                   # operands their defining-module scope (the same
                   # endpoint-scope rule R2's dump/joiner validated).
# W23-C (ledger 45.0 part C): the instance-path PREFIX consumed by the
# CURRENT _r3_resolve call (delay_calc.py) -- set at the top of that
# function from whichever of its two branches ran (the walked "scoped"
# instance-path prefix, or the endpoint's own _R3_SCOPE for a bare
# operand). Read by _r3_sel_width to key the instance-scoped parameter
# overlay; minimal-diff alternative to threading `inst` through the whole
# _r3_chain/_r3_apply/_r3_apply_indexes call chain. '' = unknown (no
# overlay attempted). _R3_ELABMAP is a ref to cli's elab_inst_map (same
# object as RunCtx.inst_map, set ONCE before the terminal loop starts) --
# the R3 layer's pure functions have no ctx parameter to carry it, exactly
# why _R3_TOP/_R3_INSTMAP/_R3_SCOPE are globals too.
_R3_INST = state_var("_R3_INST", lambda: [""], "reset_per_run", "transient_scaffold", "frontend")
_R3_ELABMAP = state_var("_R3_ELABMAP", lambda: [None], "reset_per_run", "transient_scaffold", "frontend")
_DIAG_R3 = state_var("_DIAG_R3", lambda: {"red_fixed": 0, "op_fixed": 0, "bare_fixed": 0,
            "member_fixed": 0, "acc_fixed": 0, "lit_fixed": 0,
            "samples": [],
            # R3b per-hook funnel: where candidates die, by reason.
            # W-2 adds the "acc" hook (ArtificialPopcount accumulator
            # lhs) and the sized-literal backstop (lit_fixed +
            # kinds["sized-literal"]).
            # R3-E: LOUD roster of width-1 verdicts that came out of
            # expression arithmetic rather than a one-bit declaration.
            "computed1b": [],
            "hooks": {"red": {"attempted": 0, "resolved": 0, "skips": {}},
                      "op": {"attempted": 0, "resolved": 0, "skips": {}},
                      "acc": {"attempted": 0, "resolved": 0, "skips": {}},
                      "shift": {"attempted": 0, "resolved": 0,
                                "skips": {}},
                      "shift-lhs": {"attempted": 0, "resolved": 0,
                                    "skips": {}}},
            "kinds": {}, "skip_samples": []}, "reset_per_run", "shard_merged", "cross_phase")
# W-4 (T4): shift DATA-width attribution -- every shift site is billed at
# the DATA operand's width, never the AMOUNT's; each billing records HOW
# the data width was found. "unresolved" keeps the pre-W-4 billing.
_DIAG_W4 = state_var("_DIAG_W4", lambda: {"data_measured": 0, "data_const_literal": 0,
            "data_decl_fallback": 0, "data_lhs_context": 0,
            "unresolved": 0, "reasons": {}, "samples": []}, "reset_per_run", "shard_merged", "cross_phase")
# W-4b: the CURRENT assignment target of the walk -- set per root and
# re-set whenever the walk descends into another signal's RHS, so a
# const-data shift (`1'b1 << amt`, the real one-hot-decoder idiom) can
# bill its ASSIGNMENT-CONTEXT width (SV 11.6.1). Exact by construction:
# the descent sites already hold the name, nothing is inferred. Memo-safe
# -- the memo is keyed by signal, and inside a signal's RHS the lhs is
# that signal (using the ENDPOINT here would poison it across roots).
_W4_LHS = state_var("_W4_LHS", lambda: [""], "reset_per_run", "transient_scaffold", "delay_walk")
# W-4b review fix: the RHS ROOT node of the current assignment. The
# context rung fires ONLY when the shift IS that root -- SV 11.6.1
# propagation stops at self-determined operands (concat/replication
# members, shift amounts, ?: conditions, call arguments,
# assignment-pattern members), so a nested const-data shift must NOT
# inherit the target width. Identity check, no inference.
_W4_RHS_ROOT = state_var("_W4_RHS_ROOT", lambda: [None], "reset_per_run", "transient_scaffold", "delay_walk")
# FEAT-AB (--from A --to B): constrained A->B path analysis. _FEATAB_FROM
# holds the resolved --from key ("" = off, i.e. every ordinary run is
# byte-identical). The walk hands that signal a large POSITIVE arrival so
# that max-plus reconstruction necessarily returns the worst path THROUGH
# it; cli subtracts _FEATAB_K back out and fails LOUD when no reported
# path carried it. K is exact in binary and far above any real path.
_FEATAB_FROM = state_var("_FEATAB_FROM", lambda: [""], "reset_per_run", "transient_scaffold", "cross_phase")
_FEATAB_K = 1048576.0
_DIAG_FEATAB = state_var("_DIAG_FEATAB", lambda: {"launch_hits": 0}, "reset_per_run", "shard_merged", "cross_phase")
_TRACE_CUR_MODULE = state_var("_TRACE_CUR_MODULE", lambda: [None], "clear_per_run", "shard_merged", "cross_phase")   # set by cli's per-module extraction loop
# W8-(f) systemic invariant: a mux with NO selectors is not a mux. Counted by
# CAUSE so the three distinct defects behind it stay separable:
#   accumulate      -- compound/self-ref accumulation (class (f); tree model)
#   last-write-wins -- procedural re-assignment sequence (class (g); LAST wins)
#   multi-driver    -- several unconditional drivers merged on one key
#                      (dead generate arms = class (a), composition echoes)
# W8-M merge rule (ruled 2026-07-30, trace-settled): per-target attribution
# for the selector-free per-bit-merge remodel. Every fired site and every
# excluded site is counted and named, so each moved LDE point maps here.
_DIAG_MERGE = state_var("_DIAG_MERGE", lambda: {"fired": 0, "excluded_compound": 0, "excluded_loopbrk": 0,
               "excluded_selfref": 0, "remodeled": 0, "unmodeled": 0,
               "remodel_sites": [],
               "excluded_case": 0, "fired_sites": [], "excluded_sites": []}, "reset_per_run", "shard_merged", "cross_phase")
# W30-PREFIX (ledger 50.35): a 1-bit literal-index prefix chain
# B[k] = B[k-1] OP x[k] (OP in & | ^) billed at the RHS root of B[k]
# (delay_calc._w30_prefix) as min(tree, today's step) per element. Census,
# per root W30 handles: `fired` = a Prefix stage on this root's own result,
# `composed` = no Prefix here but a lower element of its chain picked one
# (the result may move), `ripple` = no element picked the tree (today's
# result byte for byte); `n_seen` = the set of N fired (its max is printed;
# a set merges across shards by union, where a max would be summed);
# `bails` = {reason: count} for roots that read a literal B[k-1] and that
# W30 leaves to today's code before walking anything. Every counter key is
# always present, so a shard ships numeric deltas the merge adds (a key new
# in two shards with equal counts would be kept once). The three caches are
# per run: the pass-1 link of each map key and the chain summary (both
# structural), and the aggregate memo of each chain element walked as an
# intermediate (E/N-validated like ctx.memo).
_W30_BAIL_REASONS = ("shape", "short", "dup", "width", "stop")
# `healed_eps` (ledger 50.36 condition 1, made complete by construction) =
# every endpoint walked once W30 is active in the process (_W30_ACTIVE,
# below) whose walk touched the depth guard -- a DEPTH_LIMIT truncation in
# its walk, or a memo hit whose extent bound (_W30_XSPAN_CACHE / the
# aggregate's own) crosses the guard from the hit's depth -- whether or not
# its own cone has a chain; cli.py decides it per terminal. A superset: an
# endpoint named may not have moved. A set (union across shards);
# `healed_first` = the first few, in order.
_DIAG_W30 = state_var("_DIAG_W30", lambda: {"fired": 0, "composed": 0, "ripple": 0, "n_seen": set(),
             "bails": {_r: 0 for _r in _W30_BAIL_REASONS},
             "healed_eps": set(), "healed_first": []}, "reset_per_run", "shard_merged", "cross_phase")
# _W30_ACTIVE[0]: W30's pass 2 has walked in this process (set by
# delay_calc._w30_prefix, never reset within a run). Any terminal walked
# after that may meet a ctx.memo state W30 changed -- even one whose cone
# has no chain -- so the census names every such terminal that touched the
# guard; a terminal walked before it is walked exactly as with
# LDE_W30_OFF=1. Per process (a shard's own), bookkeeping only.
_W30_ACTIVE = state_var("_W30_ACTIVE", lambda: [False], "reset_per_run", "transient_scaffold", "delay_walk")
# The guard bookkeeping (ledger 50.36 condition 1). A memo hit does not
# raise the enclosing frame's max_depth_seen (slot 3; D-DEPTHMEMO), so a
# stored span can under-state how deep a fresh walk of the value goes.
# _W30_HW[0] = the current terminal's high-water mark: the deepest point its
# walk reached directly (a storing frame's slot 3) or through a memo hit
# (hit depth + the served value's extent bound); reset per terminal.
# _W30_XSPAN_CACHE[key] = the largest (high-water mark at the store - store
# depth) of any value stored under the key, in ctx.memo or wmemo -- an upper
# bound for whichever entry a later hit serves (everything the storing
# evaluation reached is at or above the mark). _W30_GUARD[0] = a hit in the
# current terminal's walk whose bound crossed the guard. None of these
# touches what is stored, served or billed.
_W30_HW = state_var("_W30_HW", lambda: [0], "reset_per_run", "transient_scaffold", "delay_walk")
_W30_XSPAN_CACHE = state_var("_W30_XSPAN_CACHE", dict, "clear_per_run", "worker_private", "delay_walk")
_W30_GUARD = state_var("_W30_GUARD", lambda: [False], "reset_per_run", "transient_scaffold", "delay_walk")
# LDE_TRUNC_ROOTS=1 (debug, log only): {terminal: DEPTH_LIMIT truncations in
# its walk}, printed as [TRUNC-ROOTS] -- the gate's F4 scope (ledger 50.36)
# -- and the terminals with a guard-crossing memo hit, as [GUARD-ROOTS].
_TRUNC_ROOTS = state_var("_TRUNC_ROOTS", dict, "clear_per_run", "shard_merged", "delay_walk")
_GUARD_ROOTS = state_var("_GUARD_ROOTS", set, "clear_per_run", "shard_merged", "delay_walk")
# P-1 (ledger 50.36 condition 3): enumerated reads whose element list a cap
# truncated -- {"<kind>:<signal base>": element count}, first seen first;
# kind = port-agg (the aggregated whole-vector read, 32), dynsel (a dynamic
# select over an unregistered base, 32), struct-member (a whole struct read
# from its member children, 32), agg64 (the per-element aggregate of a
# whole-vector / partial-slice read, 64). A structural count: equal across
# shards.
_DIAG_PORTCAP32 = state_var("_DIAG_PORTCAP32", dict, "reset_per_run", "shard_merged", "cross_phase")
# P-2 (ledger 50.36 condition 3): generate-for loops whose body is a single
# statement without begin/end (dropped by the unroll) -- [(module, genvar,
# "file:line")], one per site; _GEN_NOBLOCK_SEEN dedups the module walks.
_DIAG_GEN_NOBLOCK = state_var("_DIAG_GEN_NOBLOCK", list, "reset_per_run", "shard_merged", "frontend")
_GEN_NOBLOCK_SEEN = state_var("_GEN_NOBLOCK_SEEN", set, "clear_per_run", "shard_merged", "frontend")
# W31-UNDER item (b) (ledger 50.40): generate-for bounds that still do not
# resolve -- {(module, genvar, bound text): {"modes": {"per-psig" |
# "per-def"}, "locs": ["file:line", ...]}}, filled by the module walks;
# cli.py prints one ERROR [GEN-BOUND-UNRESOLVED] per CONSUMED site (a
# per-psig walk, or a per-def walk of a def no psig map replaces) and the
# report-header flag. Never in _RUN_FAILURES.
_DIAG_GEN_BOUND = state_var("_DIAG_GEN_BOUND", dict, "reset_per_run", "shard_merged", "frontend")
# W31 [DEPTHMEMO] (ledger 50.45 R2 (i)): the terminals whose walk touched the
# depth guard -- by a DEPTH_LIMIT truncation ("trunc") or a memo hit whose
# recorded extent crosses it ("cross"); "eps" = their union.
_DIAG_DEPTHMEMO = state_var("_DIAG_DEPTHMEMO", lambda: {"eps": set(), "trunc": set(), "cross": set()}, "reset_per_run", "shard_merged", "cross_phase")
# W31 [DYNSEL-MEMO] (ledger 50.57): the terminals whose value consumed a
# dynamic-select memo hit stored by a read of another text (delay_calc
# _w31_dsm_hit: the "<W31-DYNSEL>" tag, carried like every W31 taint) -- its
# value can depend on run composition (pre-existing; W32).
_DIAG_DYNSELMEMO = state_var("_DIAG_DYNSELMEMO", lambda: {"eps": set()}, "reset_per_run", "shard_merged", "delay_walk")
# W31-UNDER (ledger 50.40 charter, 50.41 decisions): what each W31 item
# changed in this run, for its census line -- [W31-UNCAP] item (a),
# [W31-SLICE2D] item (c), [W31-LOOPLP] item (b). Per item:
#   "<item>_sites" = {"<kind>:<site>": a structural size} -- the sites whose
#       value the item raised (a structural size, so equal across shards);
#   "<item>_eps"   = endpoints whose walk carries the item's taint tag (a
#       memo hit restores the tag, so a later reader of a raised value is
#       named too);
#   "<item>_guard" = endpoints walked after the item first changed a walk in
#       the process whose walk touched the depth guard (D-DEPTHMEMO: a memo
#       state the item changed can move them; a superset);
#   "slice2d_floor" / "slice2d_anc" / "slice2d_partial" = item (c)'s reads
#       where today's resolution (the G1 floor) was not below the covering
#       writes (nothing raised), where a covering write was refused as an
#       ancestor (a real cycle), and where the covering writes do not cover
#       every bit read;
#   "slice1d_*"  = item (d)'s rises (a 1-D read resolved to its covering
#       writes), like slice2d for (c);
#   "cover_sites" = {read: 'P-4' | 'P-4 via (c)' | 'port-slice'} and
#       "cover_p4" / "cover_p4c" / "cover_ps" = the endpoints whose value
#       carries a W31 FALL tag ([W31-COVER], ruled 50.43 R1 = (i), 'P-4 via
#       (c)' for item (c)'s rung 50.47, and the port-slice item);
#   "dskip_sites" = {read: (d_r, D_out, W)}: the covered reads item (d)'s
#       static guard (ledger 50.49) left on today's non-covering route;
#   "book_late" = W31 item (e)'s cost variant: the terminals in which a W30
#       pass 2 or a W31 change found the guard bookkeeping unarmed (the
#       pre-scan missed a candidate) and armed it late, poisoning the
#       terminal (complete, imprecise; expected empty).
# Sets merge across shards by union.
_DIAG_W31 = state_var("_DIAG_W31", lambda: {"uncap_sites": {}, "uncap_eps": set(), "uncap_guard": set(),
             "uncap_walks": {},
             "slice2d_sites": {}, "slice2d_eps": set(), "slice2d_guard": set(),
             "slice2d_floor": set(), "slice2d_anc": set(),
             "slice2d_partial": set(),
             "looplp_sites": {}, "looplp_eps": set(), "looplp_guard": set(),
             "slice1d_sites": {}, "slice1d_eps": set(), "slice1d_guard": set(),
             "cover_sites": {}, "cover_p4": set(), "cover_p4c": set(),
             "cover_ps": set(),
             "dskip_sites": {},
             "book_late": set()}, "reset_per_run", "shard_merged", "delay_walk")
_W30_LINK_CACHE = state_var("_W30_LINK_CACHE", dict, "clear_per_run", "worker_private", "delay_walk")
_W30_CHAIN_CACHE = state_var("_W30_CHAIN_CACHE", dict, "clear_per_run", "worker_private", "delay_walk")
_W30_AGG_MEMOS = state_var("_W30_AGG_MEMOS", dict, "clear_per_run", "worker_private", "delay_walk")
_DIAG_NOSEL_MUX = state_var("_DIAG_NOSEL_MUX", lambda: {"accumulate": 0, "last_write": 0, "multi_driver": 0,
                   "samples": [],
                   # W8-M(a1) identification: the shared `samples` list is
                   # filled by the FIRST 5 emissions, so on a design with
                   # thousands of last-write emissions the multi_driver
                   # sites can never appear in it -- the exact observability
                   # gap that blocked naming dec's 7. Per-class ring, capped
                   # 3, rendered with a LOCAL identifier walk (pin-safe).
                   "class_keys": {"accumulate": [], "last_write": [],
                                  "multi_driver": []}}, "reset_per_run", "shard_merged", "cross_phase")
# W8-M(a) probe: names whose param/const status came from the M4 collision
# DEFAULT (not a real resolution) -- an arm condition touching one of these
# can never be "confidently" evaluated.
_PARAM_COLLISION_DEFAULTED = state_var("_PARAM_COLLISION_DEFAULTED", set, "clear_per_run", "shard_merged", "frontend")
# Names declared with `parameter` (not `localparam`) anywhere in the design,
# or derived from them; excluded from _safe_param_map() so instance overrides
# cannot silently prune or fold against a default value.
_OVERRIDABLE_PARAM_NAMES = state_var("_OVERRIDABLE_PARAM_NAMES", set, "clear_per_run", "shard_merged", "frontend")
# Post-eager-compose non-parameter symbol leaves (driven/FF/generate/undriven/
# block-local variables, nets, and ports) excluded from delay_calc._safe_param_map().
_NONPARAM_LEAF_NAMES = state_var("_NONPARAM_LEAF_NAMES", set, "clear_per_run", "shard_merged", "frontend")
# Version-keyed cache for delay_calc._safe_param_map().
_SAFE_PARAM_MAP_CACHE = state_var("_SAFE_PARAM_MAP_CACHE", dict, "clear_per_run", "worker_private", "delay_walk")
# Bounded small-frozenset interning pool for dependency memo entries.
_FS_INTERN_CACHE = state_var("_FS_INTERN_CACHE", dict, "clear_per_run", "worker_private", "delay_walk")
# Optional walk-time memo-aware dynamic dependency tracker (set by cli.py).
_DYN_TRACKER = state_var("_DYN_TRACKER", lambda: [None], "reset_per_run", "transient_scaffold", "delay_walk")
# [ARMRES]: can a priority-mux site's arm conditions be resolved at
# ELABORATION? Classifies every loop-origin priority mux by what its selects
# are made of, so the real designs answer "how many sites could (a) actually
# fire on" before any number moves.
_DIAG_ARMRES = state_var("_DIAG_ARMRES", lambda: {"evaluable": 0, "const_unevaluable": 0, "runtime": 0,
                "collision_tainted": 0, "samples": []}, "reset_per_run", "shard_merged", "cross_phase")
_DIAG_PORTPARK = state_var("_DIAG_PORTPARK", lambda: {"a": 0, "samples": [],
                  "c_nongen": 0, "c_noselinfo": 0, "c_selmatch": 0}, "reset_per_run", "shard_merged", "cross_phase")
# W2-C3 structural-fix attribution counters:
_ENPIN_EVENT = state_var("_ENPIN_EVENT", lambda: [0], "clear_per_run", "shard_merged", "delay_walk")                # monotonic: en-pin mux billings (M1 window)
_DIAG_M1_SKIP = state_var("_DIAG_M1_SKIP", lambda: [0], "reset_per_run", "shard_merged", "cross_phase")               # memo writes skipped (context-dependent)
_DIAG_M4_REC = state_var("_DIAG_M4_REC", lambda: [0, 0], "reset_per_run", "shard_merged", "cross_phase")             # collision fall-through: [recovered, defaulted]
_DIAG_M5_POS = state_var("_DIAG_M5_POS", lambda: [0], "reset_per_run", "shard_merged", "cross_phase")                # positional connections captured by index
_DIAG_M5_POS_SAMPLES = state_var("_DIAG_M5_POS_SAMPLES", list, "reset_per_run", "shard_merged", "cross_phase")         # first 8 child.port
# W2-C1 P1 (ff-split billing) run-level attribution: [launch-billed paths,
# capture-billed paths, reported paths] over the FILTERED report set.
_DIAG_P1_SPLIT = state_var("_DIAG_P1_SPLIT", lambda: [0, 0, 0], "reset_per_run", "shard_merged", "cross_phase")
# W15 auto-parent binding state (populated by cli._ab_prepare every run):
# {"active": bool, "top": str, "sentinels": [names], "chain":
#  [(parent, file, line)] bottom-up, "top_mod_json": dict|None}
_AUTOBIND = state_var("_AUTOBIND", lambda: {"active": False}, "clear_per_run", "shard_merged", "frontend")
# W4 --hier instance-select state (populated by cli._hier_resolve every run):
# {"active": bool, "path": str, "hierarchicalPath": str, "inst_name": str,
#  "definition": str, "params": {name: int}}
_HIER = state_var("_HIER", lambda: {"active": False}, "clear_per_run", "shard_merged", "frontend")
# M4 (c) (2026-07-06, log-only): write-site post-write verification. At the
# end of each instance visit, every expected input port must have its
# crossing key in the map OR carry a drop tag; a violation is tagged
# TICK_NO_WRITE at the visit (exact-site attribution, not end-of-run
# inference) and counted loudly. docs/M4_registration_trace.md sec. 6.
_DIAG_TICK_NO_WRITE = state_var("_DIAG_TICK_NO_WRITE", lambda: [0], "reset_per_run", "shard_merged", "cross_phase")
_DIAG_TICK_NO_WRITE_SAMPLES = state_var("_DIAG_TICK_NO_WRITE_SAMPLES", list, "reset_per_run", "shard_merged", "cross_phase")  # (child_path, port_name), cap 8
# M4-P1 fix (kappa): whole-struct alias keys dual-registered for per-field-
# written struct ports at instance boundaries. Counter + samples ride the
# kappa paste-back (real-design expectation: the 4 P1 boundaries register).
_DIAG_STRUCT_ALIAS = state_var("_DIAG_STRUCT_ALIAS", lambda: [0], "reset_per_run", "shard_merged", "cross_phase")
_DIAG_STRUCT_ALIAS_SAMPLES = state_var("_DIAG_STRUCT_ALIAS_SAMPLES", list, "reset_per_run", "shard_merged", "cross_phase")   # whole-key paths, cap 8
# M4-P1b (kappa follow-up): struct base X -> [X.member[i] child keys]. Built
# post-registration (cli); consumed ONLY on a delay-loop read-miss so it never
# mutates the map or perturbs other readers. Closes the indexed struct-array-
# member whole-read under-count (ldst_rsp_pkt residue).
_STRUCT_MEMBER_CHILDREN = state_var("_STRUCT_MEMBER_CHILDREN", dict, "clear_per_run", "shard_merged", "cross_phase")
_DIAG_STRUCT_MEMBER_HITS = state_var("_DIAG_STRUCT_MEMBER_HITS", lambda: [0], "reset_per_run", "shard_merged", "cross_phase")     # delay-loop reads resolved via this fallback
# Housekeeping 2026-07-05: diagnostics must never kill or skew a run. Any
# exception inside the classifier compute or the [DIAG] emit paths is counted
# here (first repr sampled) and reported once at end of run.
_DIAG_EMIT_ERRORS = state_var("_DIAG_EMIT_ERRORS", lambda: [0], "reset_per_run", "shard_merged", "postprocess")
_DIAG_EMIT_ERR_FIRST = state_var("_DIAG_EMIT_ERR_FIRST", list, "reset_per_run", "shard_merged", "postprocess")         # first exception repr, cap 1
# ETA T1 (M3 exposure sizing): the elab-connection raw-string fallback deletes
# bracket chars, gluing slices into malformed ext names (sig[3:1] -> sig3:1).
# [entries, bracket-carrying entries]; samples = (child.port, raw, extracted).
_DIAG_RAWSTR_FALLBACK = state_var("_DIAG_RAWSTR_FALLBACK", lambda: [0, 0], "reset_per_run", "shard_merged", "cross_phase")
_DIAG_RAWSTR_SAMPLES = state_var("_DIAG_RAWSTR_SAMPLES", list, "reset_per_run", "shard_merged", "cross_phase")         # cap 5
# B7 (Wave-1): tier-3 port-connection fallback -- when both the JSON extraction
# and the raw-string fallback produced nothing, the mapper GUESSES the RHS
# (symbol-reference name, else a same-named parent signal). A wrong guess
# miswires the cone, so every tier-3 event is counted + sampled.
_DIAG_SYMREF_FALLBACK = state_var("_DIAG_SYMREF_FALLBACK", lambda: [0], "reset_per_run", "shard_merged", "cross_phase")
_DIAG_SYMREF_SAMPLES = state_var("_DIAG_SYMREF_SAMPLES", list, "reset_per_run", "shard_merged", "cross_phase")         # cap 5; (child.port, raw syntax, guessed list)
# Wave-1 minors: observability counters (log-only; reported at end of run).
_DEPTH_LIMIT_HITS = state_var("_DEPTH_LIMIT_HITS", lambda: [0], "clear_per_run", "shard_merged", "delay_walk")           # m6: DEPTH_LIMIT truncations (billed 0.0)
_DYNSEL_PROBE_EXC = state_var("_DYNSEL_PROBE_EXC", lambda: [0], "clear_per_run", "shard_merged", "delay_walk")           # m7: selector-runtime probe exceptions (treated static)
_IFGEN_FALLBACK_COUNT = state_var("_IFGEN_FALLBACK_COUNT", lambda: [0], "clear_per_run", "shard_merged", "frontend")       # m11: survey selection-record failures (per-def fallback)
_GENERIC_EXPR_KINDS_SEEN = state_var("_GENERIC_EXPR_KINDS_SEEN", set, "clear_per_run", "shard_merged", "cross_phase")  # m8: *Expression kinds that hit the generic walker (log-once each)
# Wave-1 fail-loud: deferred failure reasons (pkg-func extract, non-reachable
# extraction errors, timeouts). Non-empty at end of run -> non-zero exit AFTER
# the (partial) report is written.
_RUN_FAILURES = state_var("_RUN_FAILURES", list, "reset_per_run", "transient_scaffold", "postprocess")
_DIAG_ELAB_FALLBACK = state_var("_DIAG_ELAB_FALLBACK", lambda: [0], "reset_per_run", "shard_merged", "cross_phase")         # instances that used the AST connection-mapping fallback
_DIAG_ELAB_FALLBACK_SAMPLES = state_var("_DIAG_ELAB_FALLBACK_SAMPLES", list, "reset_per_run", "shard_merged", "cross_phase")  # first N such child_paths
_DIAG_ELAB_EXC = state_var("_DIAG_ELAB_EXC", lambda: [0], "reset_per_run", "shard_merged", "cross_phase")              # getPortConnections mapping that hit `except Exception: pass`
_DIAG_STRUCTFIELD_KEYS = state_var("_DIAG_STRUCTFIELD_KEYS", lambda: [0], "reset_per_run", "shard_merged", "cross_phase")      # signal_map keys of form top.<output_port>.<field>

_LEAF_NAME_KINDS = frozenset((
    "IdentifierName", "IdentifierSelectName",
    "MemberAccessExpression", "ElementSelectExpression",
    "ElementSelect", "ScopedName"
))

_SNIPPET_MAX_CDEPTH = 2
_SNIPPET_MAX_LEN = 64

_CONST_OPS = ("Const/Param", "Empty")
_SIGNAL_DEADLINE = state_var("_SIGNAL_DEADLINE", lambda: [0.0], "reset_per_run", "transient_scaffold", "delay_walk")
_GLOBAL_TIMED_OUT = state_var("_GLOBAL_TIMED_OUT", lambda: [False], "clear_per_run", "shard_merged", "cross_phase")
_ABORT_COUNTER = state_var("_ABORT_COUNTER", lambda: [0], "reset_per_run", "transient_scaffold", "delay_walk")
_ABORT_CHECK_PERIOD = 128
_HOTSPOT_THRESHOLD = state_var("_HOTSPOT_THRESHOLD", lambda: [0.0], "reset_per_run", "transient_scaffold", "cross_phase")

# W22 A1: per-terminal route counters for the reconvergent-cone hang
# investigation (log-only instrument; ledger 44.x). Cleared in
# reset_global_state AND at the start of every terminal in the cli roots
# loop (cli.py [TERMINAL-START] insertion point) so every terminal's
# [SLOW]/[SKIPPED-BUDGET]/[HEARTBEAT] line reports THIS terminal's counts,
# not a running total.
_W22 = state_var("_W22", lambda: {"walk_entries": 0, "w4_calls": 0, "width_probes": 0, "w1_calls": 0,
        "deep_finds": 0, "dynsel_rewalks": 0, "prefix_rewalks": 0,
        "enpin_memo_skips": 0,
        # W24-B (ledger 46.1b): dependency-tracked memo counters, per-
        # terminal like the rest of this dict. o1_invalid_hits = a lookup
        # found entries for the key but every one failed the E<=S /
        # S.isdisjoint(N) check (a stale hit rejected -> forced re-walk).
        # o1_oversize_drops = a store whose TESTED set exceeded
        # delay_calc._O1_TESTED_CAP was DROPPED (not stored) rather than
        # kept oversized. enpin_memo_skips is kept at a permanent 0 (the
        # M1 en-pin memo-void it counted is REMOVED -- the en-pin test is
        # now just one more name in TESTED/E, which subsumes it) so the
        # field signature stays comparable to pre-W24-B runs.
        # o1_depth_drops (W24-fresh-context-V1) = a store whose frame's
        # depth_trunc slot (_TAINT_STACK[-1][2]) was True was DROPPED
        # (never stored) rather than kept truncated -- see the _TAINT_STACK
        # slot-2 docstring above. o1_depth_span_rejects (W24-fresh-context-
        # V1b) = a lookup found a dependency-valid entry but REJECTED it
        # because current_depth + entry.span would exceed _DELAY_MAX_DEPTH
        # -- see the _TAINT_STACK slot-3 docstring above; the rejected
        # caller falls through to a fresh walk (counted separately from
        # o1_invalid_hits, which is the E/N-dependency rejection, a
        # different cause).
        # o1_key_evictions (W25, ledger 47.2 section A): delay_calc.py's
        # per-key entry list (bounded by _O1_MEMO_CAP) evicts its OLDEST
        # entry (FIFO) when a store would push it over the cap. This used
        # to be completely silent -- the per-key axis was unmeasured in
        # the field, unlike the TESTED-set axis (o1_oversize_drops) which
        # had a counter from day one -- so nothing could say whether the
        # per-key cap was ALSO binding. Added so a field run can answer
        # that with data instead of leaving a second silent drop class,
        # exactly what W23's dedup-by-name and W24's whole-body marking
        # were both ruled against.
        "o1_invalid_hits": 0, "o1_oversize_drops": 0, "o1_depth_drops": 0,
        "o1_depth_span_rejects": 0, "o1_key_evictions": 0}, "reset_per_run", "transient_scaffold", "delay_walk")

# W27 (ledger 48.1): the feasibility study's pre-registered resolving
# measurement, populated ONLY when LDE_W27_AGREE=1. Kept in a SEPARATE dict
# from _W22 on purpose: _W22's key set is the field signature that every
# [SLOW] / [SKIPPED-BUDGET] / [HEARTBEAT] line since W22 has carried, and
# adding keys to it would silently change every stored field record's
# shape. These are appended to that line only when the study knob is on.
#
# W28-M1 (ledger 50.0, the measurement that decides A1''): the knob is read
# ONCE, here, and delay_calc copies the boolean into its own module global
# (the hot-path test). The RAW value is kept so cli.py can refuse anything
# other than "", "0", "1" at startup -- the W27 field run
# (a field diagnostic run) produced ZERO W27 lines, and an
# env-gated instrument that silently no-ops is indistinguishable in a log
# from one that ran and saw nothing. When armed, cli.py prints
# "[W27-AGREE] armed ..." once per process and a "[W27-AGREE] <terminal>:"
# line at the end of EVERY terminal (completed or aborted), so absence is
# now a detectable fact, not an inference.
_W27_AGREE_RAW = env_raw("LDE_W27_AGREE", "")
_W27_AGREE_ON = _W27_AGREE_RAW == "1"
# One-token name of the pairing scheme, printed on the armed line: every
# rejection is judged against the RESULT OF THE EVALUATION THAT MADE IT
# (the innermost open W27 evaluation frame -- see delay_calc P1 and
# delay_calc._w27_eval_frame), whatever exit path that evaluation takes.
_W27_PAIRING = "eval_frame"
# Per-rejection verdicts, each a count of REJECTIONS (one invalid hit = one
# rejection = one park), judged against the result the rejecting
# evaluation RETURNED:
#   conservative = EVERY entry the (E, N) test rejected equals that result
#            in delay AND stage count -> serving any of them would have
#            produced the same result; the rejection was bookkeeping.
#   partial  = SOME but not all rejected entries equal it.
#   necessary = NONE equals it -> the value at that key genuinely depends
#            on the arrival path.
#   delay_only = a resolved rejection with at least one entry equal in
#            delay but NOT in stage count. Secondary, overlaps the three
#            above, and NOT an equality (an equal number over a different
#            chain is not the same answer).
#   rerouted = a resolved rejection (any verdict) whose evaluation had one
#            of the four "only-lowers is false" reroute sites fire inside
#            it (_W27_REROUTE moved between the frame opening and closing).
#   conservative_eligible = conservative AND NOT rerouted -- the only class
#            A1'' may drop (ledger 49.44 / 50.0 eligibility fence).
#   any_equal_eligible = (conservative OR partial) AND NOT rerouted.
#   nonconservative_keys = DISTINCT keys with a partial or necessary
#            verdict, counted independently of the [W27-DIFF] sample cap
#            (W26 verifier V3: a field tie-breaker read off 20 samples
#            would undercount towards GO). Not on the [W27-AGREE] line.
# Every way a rejection can FAIL to resolve has its own counter:
#   stale_unpaired = a rejection made with NO evaluation frame open (a
#            lookup site outside both framed functions). 0 by construction
#            -- none exists; nonzero is a PAIRING DEFECT, logged LOUD.
#   pending_overflow = not parked: the open frames already held
#            delay_calc._W27_PENDING_CAP parks.
#   park_overwritten = a park displaced before it was judged. 0 by
#            construction -- nothing is keyed, so nothing can be displaced
#            (the W26 scheme lost 31.6% of proxy-A rejections this way);
#            kept on the line, nonzero is a PAIRING DEFECT, logged LOUD.
#   still_parked = rejections whose evaluation exited by exception (a
#            budget abort, an AstDepthError, a KeyboardInterrupt) plus any
#            still held by an open frame when the line is printed
#            (delay_calc._W27_UNWOUND + _W27_LIVE, not stored here).
# THE ACCOUNTING CLOSES BY CONSTRUCTION, and cli.py checks it on every
# per-terminal line before printing any ratio:
#   conservative + partial + necessary + stale_unpaired + pending_overflow
#     + park_overwritten + still_parked == o1_invalid_hits
_W27 = state_var("_W27", lambda: {"conservative": 0, "partial": 0, "necessary": 0, "delay_only": 0,
        "rerouted": 0, "conservative_eligible": 0, "any_equal_eligible": 0,
        "nonconservative_keys": 0, "stale_unpaired": 0,
        "pending_overflow": 0, "park_overwritten": 0}, "reset_per_run", "transient_scaffold", "delay_walk")
_W27_DIFF_SAMPLES = state_var("_W27_DIFF_SAMPLES", list, "reset_per_run", "transient_scaffold", "delay_walk")
# The reroute-site counter: bumped (armed only) each time one of the four
# sites where a stack test REROUTES the walk to a different, possibly
# larger cone is taken -- S1 / S6 / S11 / S15 of ledger 49.2 / 49.6, see
# delay_calc.py. Zeroed per terminal with _W27 (cli.py, armed only) and
# printed as w27_reroute_fires; a rejection reads only the DIFFERENCE
# between its evaluation frame's opening and closing, and no frame
# survives a terminal, so the reset never splits one. Left shard-capturable
# on purpose: knob off it never moves, so it is never in a shard delta (the
# shard file is byte-identical to a build without it); knob on it merges
# as a [0]-slot counter that nothing reads after the walk.
_W27_REROUTE = state_var("_W27_REROUTE", lambda: [0], "clear_per_run", "shard_merged", "delay_walk")
# W28-M2 / W28-M3 (ledger 50.5): the two count-only instruments that follow
# M1, read ONCE here like the W27 knob. Booleans (and the RAW strings) only:
# every M2/M3 container lives in delay_calc, because the shard capture
# below walks this module's containers by name and a container here would
# change a knob-off shard file. cli.py refuses any value other than "",
# "0", "1" (exit 5), and refuses M3 without LDE_W27_AGREE=1 (exit 5): M3's
# soundness leg is the W27 evaluation-frame pairing.
_M2_RAW = env_raw("LDE_M2_REGION", "")
_M2_ON = _M2_RAW == "1"
_M3_RAW = env_raw("LDE_M3_SHADOW", "")
_M3_ON = _M3_RAW == "1"

# W22 A3 (iii): per-terminal heartbeat. _HEARTBEAT_PERIOD is set
# once per run from args.heartbeat_interval (cli.py, mirroring how
# _SIGNAL_DEADLINE is fed from args.signal_timeout); 0 = disabled.
# _NEXT_HEARTBEAT / _TERMINAL_T0 are reset at the start of every terminal.
_HEARTBEAT_PERIOD = state_var("_HEARTBEAT_PERIOD", lambda: [0.0], "reset_per_run", "transient_scaffold", "delay_walk")
_NEXT_HEARTBEAT = state_var("_NEXT_HEARTBEAT", lambda: [0.0], "reset_per_run", "transient_scaffold", "delay_walk")
_TERMINAL_T0 = state_var("_TERMINAL_T0", lambda: [0.0], "reset_per_run", "transient_scaffold", "cross_phase")

_CONST_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_$]*(?:\.[A-Za-z_][A-Za-z0-9_$]*)*$")
_NODE_CONST_CACHE = state_var("_NODE_CONST_CACHE", dict, "clear_per_run", "worker_private", "delay_walk")
_PARAM_NAME_CACHE = state_var("_PARAM_NAME_CACHE", dict, "clear_per_run", "worker_private", "frontend")
_PARAM_LEAF_NEGATIVE_CACHE = state_var("_PARAM_LEAF_NEGATIVE_CACHE", set, "clear_per_run", "worker_private", "frontend")
_GLOBAL_PARAM_LEAVES = state_var("_GLOBAL_PARAM_LEAVES", set, "clear_per_run", "shard_merged", "frontend")
_GLOBAL_PARAM_LEAVES_BUILT = state_var("_GLOBAL_PARAM_LEAVES_BUILT", lambda: [False], "clear_per_run", "shard_merged", "frontend")
_SIGNAL_LEAF_NAMES = state_var("_SIGNAL_LEAF_NAMES", set, "clear_per_run", "shard_merged", "cross_phase")
_PARAM_SCOPE_CACHE = state_var("_PARAM_SCOPE_CACHE", dict, "clear_per_run", "worker_private", "frontend")
_GLOBAL_PARAM_VALUES = state_var("_GLOBAL_PARAM_VALUES", dict, "clear_per_run", "shard_merged", "frontend")

_PACKAGE_BODIES = state_var("_PACKAGE_BODIES", list, "clear_per_run", "shard_merged", "frontend")
_PKG_EXPORT_NAMES = state_var("_PKG_EXPORT_NAMES", dict, "clear_per_run", "shard_merged", "frontend")
_PKG_PARAMS = state_var("_PKG_PARAMS", dict, "clear_per_run", "shard_merged", "frontend")
_KNOWN_PORTS = state_var("_KNOWN_PORTS", set, "clear_per_run", "shard_merged", "frontend")
_ARRAY_BASE_INDEX = state_var("_ARRAY_BASE_INDEX", dict, "clear_per_run", "shard_merged", "cross_phase")
_ARRAY_SYM_INDEX = state_var("_ARRAY_SYM_INDEX", dict, "clear_per_run", "shard_merged", "cross_phase")
_SIGMAP_PARAM_SYM = state_var("_SIGMAP_PARAM_SYM", dict, "clear_per_run", "transient_scaffold", "frontend")
_PARAM_SYM_OUT = state_var("_PARAM_SYM_OUT", lambda: [None], "reset_per_run", "transient_scaffold", "frontend")
_PARAM_SYM_KEYS = state_var("_PARAM_SYM_KEYS", set, "clear_per_run", "shard_merged", "cross_phase")
_PARAM_SYM_READS = state_var("_PARAM_SYM_READS", set, "clear_per_run", "shard_merged", "cross_phase")
_ARRAY_PARAM_SYM_INDEX = state_var("_ARRAY_PARAM_SYM_INDEX", dict, "clear_per_run", "shard_merged", "cross_phase")
_FOLDED_READS_OUT = state_var("_FOLDED_READS_OUT", lambda: [None], "reset_per_run", "transient_scaffold", "frontend")
_SIGMAP_FOLDED_READS = state_var("_SIGMAP_FOLDED_READS", dict, "clear_per_run", "transient_scaffold", "frontend")
_FOLDED_SELECT_READS = state_var("_FOLDED_SELECT_READS", set, "clear_per_run", "shard_merged", "cross_phase")
_OPT_WRITE_OUT = state_var("_OPT_WRITE_OUT", lambda: [None], "reset_per_run", "transient_scaffold", "frontend")
_OPTIONAL_WRITE_DEPTH = state_var("_OPTIONAL_WRITE_DEPTH", lambda: [0], "reset_per_run", "transient_scaffold", "frontend")
_COND_ELSE_DEPTH = state_var("_COND_ELSE_DEPTH", lambda: [0], "reset_per_run", "transient_scaffold", "frontend")
_WHILE_FB_DEPTH = state_var("_WHILE_FB_DEPTH", lambda: [0], "reset_per_run", "worker_private", "frontend")
_ENCL_TYPEDEF_STACK = state_var("_ENCL_TYPEDEF_STACK", list, "clear_per_run", "worker_private", "frontend")
_SIGMAP_OPT_WRITES = state_var("_SIGMAP_OPT_WRITES", dict, "clear_per_run", "transient_scaffold", "frontend")
_OPTIONAL_WRITE_KEYS = state_var("_OPTIONAL_WRITE_KEYS", set, "clear_per_run", "shard_merged", "cross_phase")
_PENDING_2D_RANGE_MERGES = state_var("_PENDING_2D_RANGE_MERGES", dict, "clear_per_run", "worker_private", "frontend")
_DOT_CHILD_BASES = state_var("_DOT_CHILD_BASES", set, "clear_per_run", "shard_merged", "cross_phase")

_LIT_BRACKET_RE = re.compile(r'^-?\d+(?:\s*:\s*-?\d+)?$')
_SV_LIT_STRIP_RE = re.compile(r"(?:\d+\s*)?'(?:[sS]?[bBoOdDhH][0-9a-fA-F_xXzZ?]+|[01xXzZ])")
_BRACKET_IDENT_RE = re.compile(r'[A-Za-z_][A-Za-z0-9_]*')


def has_symbolic_bracket(k):
    """True iff any top-level balanced [...] group in k is unclosed or non-literal."""
    if not k or '[' not in k:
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
            if k[i] == '[':
                depth += 1
            elif k[i] == ']':
                depth -= 1
                if depth == 0:
                    end = i
                    break
        if end < 0:
            return True
        if not _LIT_BRACKET_RE.match(k[br + 1:end].strip()):
            return True
        pos = end + 1
    return False


def bracket_uses_any_ident(k, names):
    """True iff any top-level balanced [...] group in k references an ident in names."""
    if not k or not names or '[' not in k:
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
            if k[i] == '[':
                depth += 1
            elif k[i] == ']':
                depth -= 1
                if depth == 0:
                    end = i
                    break
        if end < 0:
            inner = k[br + 1:]
            pos = n
        else:
            inner = k[br + 1:end]
            pos = end + 1
        cleaned = _SV_LIT_STRIP_RE.sub(' ', inner)
        for m in _BRACKET_IDENT_RE.finditer(cleaned):
            st = m.start()
            if st > 0 and cleaned[st - 1] == '.':
                continue
            if st >= 2 and cleaned[st - 2:st] == '::':
                continue
            if m.group(0) in names:
                return True
    return False


def index_array_sym_key(k):
    """Record non-_dpin key k in _ARRAY_SYM_INDEX when it carries a symbolic bracket."""
    if not k or k.endswith("_dpin") or '[' not in k:
        return
    if has_symbolic_bracket(k):
        _ARRAY_SYM_INDEX.setdefault(k[:k.find('[') + 1], []).append(k)


def index_array_param_sym_key(k):
    """Record non-_dpin stripped-param symbolic key k in _ARRAY_PARAM_SYM_INDEX."""
    if not k or k.endswith("_dpin") or '[' not in k:
        return
    if k in _PARAM_SYM_KEYS and has_symbolic_bracket(k):
        _ARRAY_PARAM_SYM_INDEX.setdefault(k[:k.find('[') + 1], []).append(k)


def _parse_select_tokens(tail):
    """Parse select suffix starting at '[' into [('idx', text) | ('fld', name)]."""
    toks = []
    pos = 0
    n = len(tail)
    while pos < n:
        ch = tail[pos]
        if ch == '[':
            depth = 0
            end = -1
            for i in range(pos, n):
                if tail[i] == '[':
                    depth += 1
                elif tail[i] == ']':
                    depth -= 1
                    if depth == 0:
                        end = i
                        break
            if end < 0:
                toks.append(("idx", tail[pos + 1:]))
                break
            toks.append(("idx", tail[pos + 1:end]))
            pos = end + 1
        elif ch == '.':
            pos += 1
            start = pos
            while pos < n and tail[pos] not in '.[':
                pos += 1
            if pos > start:
                toks.append(("fld", tail[start:pos]))
        else:
            break
    return toks


def _lit_bracket_range(tok):
    """Return inclusive (lo, hi) for a literal int or int:int bracket, else None."""
    s = tok.strip()
    if not _LIT_BRACKET_RE.match(s):
        return None
    if ':' in s:
        a, b = s.split(':', 1)
        ia, ib = int(a.strip()), int(b.strip())
        return (ia, ib) if ia <= ib else (ib, ia)
    iv = int(s)
    return (iv, iv)


def sym_key_may_alias(read_key, cand_key, ext_part_sel=True):
    """True iff two indexed keys sharing a base may overlap at runtime."""
    if read_key == cand_key:
        return False
    br_r = read_key.find('[')
    br_s = cand_key.find('[')
    if br_r < 0 or br_s < 0 or read_key[:br_r] != cand_key[:br_s]:
        return False
    toks_r = _parse_select_tokens(read_key[br_r:])
    toks_s = _parse_select_tokens(cand_key[br_s:])
    _range_fn = _lit_bracket_range_ext if ext_part_sel else _lit_bracket_range
    for (kr, vr), (ks, vs) in zip(toks_r, toks_s):
        if kr != ks:
            return True
        if kr == "fld":
            if vr != vs:
                return False
        else:
            rr = _range_fn(vr)
            rs = _range_fn(vs)
            if rr is not None and rs is not None and (rr[1] < rs[0] or rs[1] < rr[0]):
                return False
    return True


_LIT_PART_SELECT_RE = re.compile(r"^\s*(-?\d+)\s*([+-]):\s*(-?\d+)\s*$")


def _lit_bracket_range_ext(tok):
    """Return inclusive (lo, hi) for literal int, int:int, or int[+-]:int bracket, else None."""
    r = _lit_bracket_range(tok)
    if r is not None:
        return r
    m = _LIT_PART_SELECT_RE.match(tok)
    if not m:
        return None
    a = int(m.group(1))
    op = m.group(2)
    w = int(m.group(3))
    if w < 1:
        return None
    return (a, a + w - 1) if op == "+" else (a - w + 1, a)


def opt_overlapping_siblings(opt_key, candidates):
    """Return sibling keys in `candidates` sharing base with `opt_key` that overlap via range or prefix."""
    if not opt_key or '[' not in opt_key or not candidates:
        return []
    br = opt_key.find('[')
    prefix = opt_key[:br] + "["
    toks_o = _parse_select_tokens(opt_key[br:])
    if not toks_o:
        return []
    parsed_o = [(k, _lit_bracket_range_ext(v) if k == "idx" else v) for k, v in toks_o]
    is_point = all(k != "idx" or (':' not in raw_v and v is not None and v[0] == v[1]) for (k, raw_v), (_, v) in zip(toks_o, parsed_o))
    has_opt_range = any(k == "idx" and (':' in raw_v or (v is not None and v[1] > v[0])) for (k, raw_v), (_, v) in zip(toks_o, parsed_o))
    n_o = len(parsed_o)
    out = []
    for cand in candidates:
        if cand == opt_key or not cand.startswith(prefix):
            continue
        tail_c = cand[br:]
        if is_point and n_o == 1 and ':' not in tail_c:
            continue
        toks_c = _parse_select_tokens(tail_c)
        if not toks_c:
            continue
        ok = True
        any_range = False
        for (ko, vo), (kc, vc) in zip(parsed_o, toks_c):
            if ko != kc:
                # Packed struct field (`.f`) vs bit/range select (`[31:16]`/`[31]`)
                # at the same post-index position can overlap the same packed bits.
                any_range = True
                break
            if ko == "fld":
                if vo != vc:
                    ok = False
                    break
            else:
                rc = _lit_bracket_range_ext(vc)
                if vo is None or rc is None or vo[1] < rc[0] or rc[1] < vo[0]:
                    ok = False
                    break
                if rc[1] > rc[0] or ':' in vc:
                    any_range = True
        if ok and (any_range or has_opt_range or len(toks_c) != n_o):
            out.append(cand)
    return out


def build_opt_bucket_info(prefix, candidates):
    """Pre-parse and interval-index one _ARRAY_BASE_INDEX bucket for fast overlap queries."""
    if not prefix or not candidates:
        return ((), False, {})
    br = len(prefix) - 1
    pt_raw = []
    rng_raw = []
    other = []
    other_by_pt0_mut = {}
    other_pt0_pure_dim = {}
    other_wild = []
    has_nested_brk = False
    dot_map = {}
    has_range_or_multi = False
    orig_i = 0
    for cand in candidates:
        if not cand.startswith(prefix):
            continue
        tail_c = cand[br:]
        if tail_c.find('[', 1) >= 0:
            has_nested_brk = True
        if '.' in tail_c:
            pos = br
            while True:
                di = cand.find('.', pos)
                if di < 0:
                    break
                dot_map.setdefault(cand[:di], []).append(cand)
                pos = di + 1
        toks_c = _parse_select_tokens(tail_c)
        if not toks_c:
            continue
        parsed_c = tuple(
            (k, _lit_bracket_range_ext(v) if k == "idx" else v,
             (':' in v) if k == "idx" else False)
            for k, v in toks_c
        )
        if len(parsed_c) == 1 and parsed_c[0][0] == "idx" and parsed_c[0][1] is not None:
            lo, hi = parsed_c[0][1]
            vc_colon = parsed_c[0][2]
            if vc_colon or hi > lo:
                has_range_or_multi = True
                rng_raw.append((lo, hi, orig_i, cand, vc_colon))
            else:
                pt_raw.append((lo, orig_i, cand))
        else:
            has_range_or_multi = True
            ent = (orig_i, cand, ':' in tail_c, parsed_c)
            other.append(ent)
            kc0, rc0, cc0 = parsed_c[0]
            if kc0 == "idx" and rc0 is not None and not cc0 and rc0[0] == rc0[1]:
                k0 = rc0[0]
                other_by_pt0_mut.setdefault(k0, []).append(ent)
                is_pure_pt = all(
                    tk == "idx" and tr is not None and not tc and tr[0] == tr[1]
                    for tk, tr, tc in parsed_c
                )
                if is_pure_pt:
                    dim_len = len(parsed_c)
                    prev_dim = other_pt0_pure_dim.get(k0)
                    if prev_dim is None:
                        other_pt0_pure_dim[k0] = dim_len
                    elif prev_dim != dim_len:
                        other_pt0_pure_dim[k0] = -1
                else:
                    other_pt0_pure_dim[k0] = -1
            else:
                other_wild.append(ent)
        orig_i += 1
    if not pt_raw and not rng_raw and not other:
        return ((), has_nested_brk, dot_map)
    pt_raw.sort(key=lambda t: (t[0], t[1]))
    pt_pos = tuple(t[0] for t in pt_raw)
    rng_raw.sort(key=lambda t: (t[0], t[1], t[2]))
    rng_los = tuple(t[0] for t in rng_raw)
    rng_max_hi = []
    cur_m = None
    for t in rng_raw:
        hi = t[1]
        if cur_m is None or hi > cur_m:
            cur_m = hi
        rng_max_hi.append(cur_m)
    other_pt0_keys = tuple(sorted(other_by_pt0_mut))
    other_by_pt0 = {k0: tuple(v0) for k0, v0 in other_by_pt0_mut.items()}
    pbucket = (
        prefix,
        tuple(pt_raw), pt_pos,
        tuple(rng_raw), rng_los, tuple(rng_max_hi),
        tuple(other), other_by_pt0, other_pt0_keys, other_pt0_pure_dim, tuple(other_wild),
        has_range_or_multi,
    )
    return (pbucket, has_nested_brk, dot_map)


def build_deeper_brk_map(prefix, candidates):
    """Map every nested top-level bracket prefix under `prefix` to its matching candidates in O(M)."""
    if not prefix or not candidates:
        return {}
    br = len(prefix) - 1
    deeper_map = {}
    for cand in candidates:
        if not cand.startswith(prefix):
            continue
        depth = 0
        n_c = len(cand)
        for i in range(br, n_c):
            ch = cand[i]
            if ch == '[':
                if depth == 0 and i > br:
                    deeper_map.setdefault(cand[:i + 1], []).append(cand)
                depth += 1
            elif ch == ']' and depth > 0:
                depth -= 1
    return deeper_map


def opt_overlapping_siblings_bucket(opt_key, pbucket):
    """Return overlapping sibling keys for `opt_key` using an interval-indexed bucket tuple."""
    if not opt_key or '[' not in opt_key or not pbucket:
        return ()
    (
        b_prefix, pt_raw, pt_pos, rng_raw, rng_los, rng_max_hi,
        other, other_by_pt0, other_pt0_keys, other_pt0_pure_dim, other_wild,
        has_range_or_multi,
    ) = pbucket
    br = opt_key.find('[')
    prefix = opt_key[:br] + "["
    if prefix != b_prefix:
        return ()
    if not has_range_or_multi and opt_key[-1] == ']':
        _inner = opt_key[br + 1:-1]
        if _inner and _inner.isascii() and _inner.isdigit():
            return ()
    toks_o = _parse_select_tokens(opt_key[br:])
    if not toks_o:
        return ()
    parsed_o = [(k, _lit_bracket_range_ext(v) if k == "idx" else v) for k, v in toks_o]
    is_point = all(k != "idx" or (':' not in raw_v and v is not None and v[0] == v[1]) for (k, raw_v), (_, v) in zip(toks_o, parsed_o))
    has_opt_range = any(k == "idx" and (':' in raw_v or (v is not None and v[1] > v[0])) for (k, raw_v), (_, v) in zip(toks_o, parsed_o))
    is_pure_pt_o = all(
        k == "idx" and ':' not in raw_v and v is not None and v[0] == v[1]
        for (k, raw_v), (_, v) in zip(toks_o, parsed_o)
    )
    n_o = len(parsed_o)
    if not has_range_or_multi and is_point and n_o == 1:
        return ()
    ko0, vo0 = parsed_o[0]
    if (is_pure_pt_o and not pt_raw and not rng_raw and not other_wild
            and other_pt0_pure_dim.get(vo0[0]) == n_o):
        return ()
    hits = []
    if pt_raw and not (is_point and n_o == 1):
        if ko0 != "idx":
            for _, oi, cand in pt_raw:
                if cand != opt_key:
                    hits.append((oi, cand))
        elif vo0 is not None and (has_opt_range or n_o != 1):
            q_lo, q_hi = vo0
            start = bisect.bisect_left(pt_pos, q_lo)
            end = bisect.bisect_right(pt_pos, q_hi)
            for j in range(start, end):
                _, oi, cand = pt_raw[j]
                if cand != opt_key:
                    hits.append((oi, cand))
    if rng_raw:
        if ko0 != "idx":
            for _, _, oi, cand, _ in rng_raw:
                if cand != opt_key:
                    hits.append((oi, cand))
        elif vo0 is not None:
            q_lo, q_hi = vo0
            start = bisect.bisect_left(rng_max_hi, q_lo)
            end = bisect.bisect_right(rng_los, q_hi)
            for j in range(start, end):
                lo, hi, oi, cand, hc = rng_raw[j]
                if hi < q_lo or cand == opt_key:
                    continue
                if is_point and n_o == 1 and not hc:
                    continue
                hits.append((oi, cand))
    if other:
        if ko0 == "idx" and vo0 is not None:
            q_lo, q_hi = vo0
            if q_lo == q_hi:
                if is_pure_pt_o and other_pt0_pure_dim.get(q_lo) == n_o:
                    other_groups = (other_wild,) if other_wild else ()
                else:
                    grp = other_by_pt0.get(q_lo)
                    other_groups = (grp, other_wild) if (grp and other_wild) else ((grp,) if grp else ((other_wild,) if other_wild else ()))
            else:
                other_groups = []
                start_o = bisect.bisect_left(other_pt0_keys, q_lo)
                end_o = bisect.bisect_right(other_pt0_keys, q_hi)
                for j in range(start_o, end_o):
                    other_groups.append(other_by_pt0[other_pt0_keys[j]])
                if other_wild:
                    other_groups.append(other_wild)
        else:
            other_groups = (other,)
        for grp in other_groups:
            for oi, cand, has_colon_tail, parsed_c in grp:
                if cand == opt_key:
                    continue
                if is_point and n_o == 1 and not has_colon_tail:
                    continue
                ok = True
                any_range = False
                for (ko, vo), (kc, rc, vc_colon) in zip(parsed_o, parsed_c):
                    if ko != kc:
                        any_range = True
                        break
                    if ko == "fld":
                        if vo != rc:
                            ok = False
                            break
                    else:
                        if vo is None or rc is None or vo[1] < rc[0] or rc[1] < vo[0]:
                            ok = False
                            break
                        if rc[1] > rc[0] or vc_colon:
                            any_range = True
                if ok and (any_range or has_opt_range or len(parsed_c) != n_o):
                    hits.append((oi, cand))
    if len(hits) > 1:
        hits.sort(key=lambda t: t[0])
    return tuple(c for _, c in hits)


def index_partial_override_key(k):
    """Record all dot-member and nested-bracket ancestors of non-_dpin key `k`."""
    if not k or k.endswith("_dpin"):
        return
    depth = 0
    seen_bracket = False
    for i, ch in enumerate(k):
        if ch == '[':
            if depth == 0:
                if seen_bracket:
                    _DOT_CHILD_BASES.add(k[:i])
                seen_bracket = True
            depth += 1
        elif ch == ']':
            if depth > 0:
                depth -= 1
        elif ch == '.' and depth == 0:
            _DOT_CHILD_BASES.add(k[:i])


_LAZY_SITES = state_var("_LAZY_SITES", dict, "clear_per_run", "shard_merged", "frontend")
_SITE_OCC = state_var("_SITE_OCC", dict, "clear_per_run", "shard_merged", "frontend")
# W25-B (ledger 47.2 part B): root cause of parameterized submodule/
# reduction fb_nobody residue -- _SITE_OCC above is keyed per (parent DEF,
# child name) and AGGREGATED across every instance of that def, so an arm
# selected in ONE parameterization keeps the occupancy count non-zero for
# EVERY instance; an instance where the arm is actually UNSELECTED then
# falls through the _SITE_OCC guard above and composes as a phantom
# (reproduced on scratch f9/f12: attempts=2 hit=1 fb_nobody=1,
# first_reason='no elaborator_body', byte-for-byte matching the field
# def's counter signature). hierarchy.py's per-instance park (placed
# BEFORE connection mapping, immediately after the _SITE_OCC check above)
# fixes this using the body the composer already holds for THIS instance
# -- no body is recovered, so "a recovered body must never reach elab
# connection mapping" holds trivially. Also subsumes the same-name/
# different-type twin under-count (f14, feeds _DIAG_PORTPARK["a"] so the
# ruled W6b'-C1 class-(a) ledger stays whole). LDE_W25_PERINST_OFF=1 is
# the kill switch: it restores the pre-W25 per-def-only behavior exactly
# (read once at import, like the other LDE_* toggles in this module).
# W25 fresh-context verification round, item 2 (V4 major): `bool(os.
# environ.get(...))` is truthy for the STRING "0" (any non-empty string
# is truthy), so LDE_W25_PERINST_OFF=0 used to ARM the kill switch --
# the opposite of what this comment and the ledger say -- while only
# leaving the var UNSET actually kept the fix on. Fixed to the repo's
# own idiom (compare the raw string against "0"/"" like LDE_O1_MEMO does
# at cli.py's `os.environ.get("LDE_O1_MEMO", "1") != "0"`, inverted here
# since this is an OFF flag, not an ON one): unset or "0" leaves the fix
# ON; any other value (typically "1") turns it off.
_W25_PERINST_OFF = env_raw("LDE_W25_PERINST_OFF", "0") not in ("0", "")
_W25_PERINST = state_var("_W25_PERINST", lambda: [0], "clear_per_run", "shard_merged", "cross_phase")                # per-instance parks fired by this fix
_W25_PERINST_SAMPLES = state_var("_W25_PERINST_SAMPLES", list, "clear_per_run", "shard_merged", "cross_phase")         # (child_path, child_type), cap 8
# W25 fresh-context verification round, item 6 (V2 minor, observability):
# an UNRELATED generate nest >=17 levels deep anywhere in the PARENT
# instance's body makes _find_elab_inst_deep give up, which silently
# disabled the per-instance park for EVERY arm of that instance (the
# evidence probe learns nothing, so it must never guess) -- no counter,
# no line, before this fix. See hierarchy.py's build_hybrid_hierarchy.
_W25_PERINST_DEPTHCAP_REFUSED = state_var("_W25_PERINST_DEPTHCAP_REFUSED", lambda: [0], "clear_per_run", "shard_merged", "cross_phase")
_W25_PERINST_DEPTHCAP_REFUSED_SAMPLES = state_var("_W25_PERINST_DEPTHCAP_REFUSED_SAMPLES", list, "clear_per_run", "shard_merged", "cross_phase")   # (current_path, child_path), cap 8
# S-DEPTH17 (ledger 47.2 part B): _find_elab_inst_deep's depth cap
# (hierarchy.py) used to be SILENT -- 15/16 nested generate levels
# resolve, 17/18 return None with no counter and no warning. This makes
# the wall visible without raising the cap (unmeasured beyond depth 18).
# W25 fresh-context verification round, item 6: this counter/sample pair
# was itself incremented and sampled but never PRINTED anywhere -- cli.py
# now emits it in the end-of-run [DIAG] block alongside every other
# _DIAG_* counter.
_DIAG_DEEPFIND_DEPTHCAP = state_var("_DIAG_DEEPFIND_DEPTHCAP", lambda: [0], "reset_per_run", "shard_merged", "cross_phase")
_DIAG_DEEPFIND_DEPTHCAP_SAMPLES = state_var("_DIAG_DEEPFIND_DEPTHCAP_SAMPLES", list, "reset_per_run", "shard_merged", "cross_phase")   # (owner_path, child_name), cap 8
# W25 fresh-context verification round, item 7 (V3 minor): a genuine
# FAILING width reference at the part-select plug point (delay_calc.
# _part_select_width) whose instance has no fo4_state._INST_PARAMS_MOD
# entry -- typically an instance whose module has ZERO int parameters,
# so hierarchy._inst_params never stamps it -- used to be dropped
# SILENTLY (no module to key a (module, name) _PARAM_REF_WIDTH pair by).
# Counted and named here (reason "unattributable-no-inst-params")
# instead, as its own tally, never merged into _PARAM_REF_WIDTH.
_WIDTH_REF_UNATTRIBUTABLE = state_var("_WIDTH_REF_UNATTRIBUTABLE", lambda: [0], "clear_per_run", "shard_merged", "delay_walk")
_WIDTH_REF_UNATTRIBUTABLE_SAMPLES = state_var("_WIDTH_REF_UNATTRIBUTABLE_SAMPLES", list, "clear_per_run", "shard_merged", "delay_walk")   # (site, names), cap 8


def _census_bump_unattributable(site, names):
    """Bump fo4_state._WIDTH_REF_UNATTRIBUTABLE -- see its docstring
    above (W25 fresh-context verification round, item 7)."""
    _WIDTH_REF_UNATTRIBUTABLE[0] += 1
    if len(_WIDTH_REF_UNATTRIBUTABLE_SAMPLES) < 8:
        _WIDTH_REF_UNATTRIBUTABLE_SAMPLES.append((site, tuple(names)))


_PLAIN_REACHABLE = state_var("_PLAIN_REACHABLE", set, "clear_per_run", "shard_merged", "frontend")
_BRACKET_TOKEN_RE = re.compile(r'[A-Za-z_][A-Za-z_0-9.]*')
# P1.4 Option B: once all armed sites are eager-composed the signal map is frozen
# for the delay loop; the mid-loop lazy splice is bypassed.
_LAZY_FROZEN = state_var("_LAZY_FROZEN", lambda: [False], "clear_per_run", "shard_merged", "frontend")


def reset_global_state():
    """Reset EVERY mutable per-run container in this namespace (caches, DIAG
    counters/samples, psig state, lazy-site maps, failure lists) -- called as
    the first statement of cli.main() so a process that runs main() twice
    starts clean. Immutable constants, compiled regexes, and the static lookup
    tables owned by other modules are deliberately not touched. ADDING A NEW
    MUTABLE GLOBAL? Add its reset here in the same commit (completeness was
    audit-verified at f105bf1; keep it that way)."""
    _REGISTRY.reset_fo4()
    # PERF-CAMPAIGN 49.36 defect 2: the deep-find census counters live in
    # hierarchy, which imports THIS module -- so reach them the same way
    # _w27_still_parked reaches delay_calc, and only if that module is
    # actually loaded (nothing has been classified otherwise). The type ->
    # cell memo is NOT reset: it is keyed on type and correct across runs.
    _hier = sys.modules.get("hierarchy")
    if _hier is not None:
        _hier.deepfind_census_reset()
    _dm = sys.modules.get("delay_memo")
    if _dm is not None:
        _dm._ACTIVE_SERVICES[0] = _dm._COMPAT_ELAB_SERVICES

def _w22_counters_str():
    """W22 A1: compact key=value rendering of the per-terminal route
    counters, used verbatim in [SLOW] / [SKIPPED-BUDGET] / [HEARTBEAT]."""
    _s = " ".join(f"{_k}={_v}" for _k, _v in _W22.items())
    # W27 study knob only: appended, never interleaved, so a field record
    # taken with the knob OFF is byte-for-byte the same shape as every
    # record since W22. W28-M1: UNCONDITIONAL when armed -- the old
    # any(_W27.values()) gate made an armed instrument that counted nothing
    # print exactly what an unarmed one prints.
    if _W27_AGREE_ON:
        _s += " " + " ".join(f"w27_{_k}={_v}" for _k, _v in _W27.items())
        _s += f" w27_still_parked={_w27_still_parked()}"
        _s += f" w27_reroute_fires={_W27_REROUTE[0]}"
    return _s


def _w27_agree_line(signal, status):
    """W28-M1: the per-terminal [W27-AGREE] line (armed only; cli.py prints
    it on EVERY exit path of a terminal). The accounting identity is
    checked HERE, before any ratio is formed: on a mismatch the line
    carries MISMATCH(...) and no ratio at all, so a silently-dropped class
    (the 31.6% of W26 V1) can never be printed as a clean fraction. With
    the memo OFF (LDE_O1_MEMO=0) nothing is ever looked up, so every ratio
    is n/a even though the (all-zero) identity closes."""
    _w = _W27
    _inv = _W22["o1_invalid_hits"]
    _still = _w27_still_parked()
    _res = _w["conservative"] + _w["partial"] + _w["necessary"]
    _sum = (_res + _w["stale_unpaired"] + _w["pending_overflow"]
            + _w["park_overwritten"] + _still)
    _ok = _sum == _inv
    _s = ("[W27-AGREE] %s: status=%s invalid_hits=%d conservative=%d "
          "partial=%d necessary=%d delay_only=%d rerouted=%d "
          "conservative_eligible=%d any_equal_eligible=%d stale_unpaired=%d "
          "pending_overflow=%d park_overwritten=%d still_parked=%d "
          "reconcile=%s"
          % (signal, status, _inv, _w["conservative"], _w["partial"],
             _w["necessary"], _w["delay_only"], _w["rerouted"],
             _w["conservative_eligible"], _w["any_equal_eligible"],
             _w["stale_unpaired"], _w["pending_overflow"],
             _w["park_overwritten"], _still,
             "OK" if _ok else "MISMATCH(sum=%d!=invalid_hits=%d)" % (_sum, _inv)))
    if _ok:
        if _res and _O1_MEMO_ON[0]:
            _s += (" resolved_share=%.4f conservative_frac=%.4f "
                   "any_equal_frac=%.4f eligible_frac=%.4f "
                   "any_eligible_frac=%.4f"
                   % (_res / _inv, _w["conservative"] / _res,
                      (_w["conservative"] + _w["partial"]) / _res,
                      _w["conservative_eligible"] / _res,
                      _w["any_equal_eligible"] / _res))
        else:
            _s += (" resolved_share=n/a conservative_frac=n/a "
                   "any_equal_frac=n/a eligible_frac=n/a "
                   "any_eligible_frac=n/a")
    return _s


_W27_LIVE = state_var("_W27_LIVE", lambda: [0], "reset_per_run", "transient_scaffold", "delay_walk")
_W27_UNWOUND = state_var("_W27_UNWOUND", lambda: [0], "reset_per_run", "transient_scaffold", "delay_walk")
_W27_COST = state_var("_W27_COST", lambda: {"rejects": 0, "reject_scan_ns": 0, "entries_scanned": 0,
             "sum_entry_n": 0, "sum_path_at_reject": 0, "stores": 0,
             "store_ns": 0, "sum_tested_at_store": 0, "merges": 0,
             "merge_ns": 0, "sum_merged": 0, "hit_merges": 0,
             "hit_merge_ns": 0, "alias_merges": 0}, "reset_per_run", "transient_scaffold", "delay_walk")


def _w27_cost_line(signal):
    """W28-M1 P5: the per-terminal [W27-COST] line (armed only; cli.py
    prints it right after the [W27-AGREE] line, on every exit path).
    rejects equals that line's invalid_hits by construction (both count
    every _memo_lookup that ends in a rejection); evictions is the
    terminal's o1_key_evictions (the per-key FIFO, bumped by stores).
    PERF-2a (ledger 50.13): the re-walk remainder is APPENDED after
    evictions, every earlier key unchanged -- merges / merge_ns /
    sum_merged (the frame-pop TESTED unions) and hit_merges / hit_merge_ns
    (the E/N unions at a memo hit); see delay_calc._W27_COST.
    PERF-2b (ledger 50.24): alias_merges APPENDED after hit_merge_ns, every
    earlier key unchanged -- the wrapper pops that aliased the child's
    TESTED into an empty parent (a subset of merges)."""
    _c = _W27_COST
    return ("[W27-COST] %s: rejects=%d reject_scan_ns=%d entries_scanned=%d "
            "sum_entry_n=%d sum_path_at_reject=%d stores=%d store_ns=%d "
            "sum_tested_at_store=%d evictions=%d merges=%d merge_ns=%d "
            "sum_merged=%d hit_merges=%d hit_merge_ns=%d alias_merges=%d"
            % (signal, _c["rejects"], _c["reject_scan_ns"],
               _c["entries_scanned"], _c["sum_entry_n"],
               _c["sum_path_at_reject"], _c["stores"], _c["store_ns"],
               _c["sum_tested_at_store"], _W22["o1_key_evictions"],
               _c["merges"], _c["merge_ns"], _c["sum_merged"],
               _c["hit_merges"], _c["hit_merge_ns"], _c["alias_merges"]))


def _w27_still_parked():
    """still_parked (see _W27): rejections whose evaluation frame exited by
    exception, plus any held by a frame still open -- read from delay_calc
    without an import cycle (fo4_state must not import delay_calc at module
    scope)."""
    return _W27_UNWOUND[0] + _W27_LIVE[0]


def _w22_heartbeat_check(depth=None):
    """W22 A3(iii): log [HEARTBEAT] at most once every
    _HEARTBEAT_PERIOD[0] seconds. Called from an ALREADY-throttled window
    (calculate_tree_delay's existing _ABORT_CHECK_PERIOD gate at
    delay_calc.py ~1485-1490, or _w22_width_poll below) so the common case
    (heartbeat disabled, or not yet due) costs one float compare."""
    if _HEARTBEAT_PERIOD[0] <= 0.0:
        return
    # Only inside a terminal's walk: the width layer is also polled during
    # hierarchy building (hierarchy.py get_elab_child -> _find_elab_inst_deep),
    # where there is no terminal to name and _TERMINAL_T0 is 0.0.
    if _TERMINAL_T0[0] <= 0.0:
        return
    _now = time.time()
    if _now < _NEXT_HEARTBEAT[0]:
        return
    logging.getLogger(__name__).info(
        "[HEARTBEAT] terminal=%s elapsed=%.0fs depth=%s %s",
        _CUR_ROOT[0], _now - _TERMINAL_T0[0],
        depth if depth is not None else "-", _w22_counters_str())
    sys.stdout.flush()
    _NEXT_HEARTBEAT[0] = _now + _HEARTBEAT_PERIOD[0]


def _w22_width_poll(depth=None):
    """W22 A3(ii): width-layer counterpart of calculate_tree_delay's
    inline cooperative-abort check. Shares the SAME _ABORT_COUNTER /
    _ABORT_CHECK_PERIOD window as the walk layer (one combined-layer check
    window, not a second independent one) so a long _find_elab_inst_deep /
    _w1_recover_width_body chain is interruptible even while control never
    returns to calculate_tree_delay -- exactly the faulthandler leaf
    (hierarchy._find_elab_inst_deep) the field hang was diagnosed at.
    Raises the SAME typed exceptions the walk layer raises, caught by the
    same cli.py handlers; both are BaseException subclasses (below) so no
    `except Exception` along the walk/probe chain can swallow them."""
    _ABORT_COUNTER[0] += 1
    if _ABORT_COUNTER[0] < _ABORT_CHECK_PERIOD:
        return
    _ABORT_COUNTER[0] = 0
    # Outside a terminal (hierarchy building, post-loop) there is nothing
    # to abort and no cli handler on the stack: the flags are only read
    # while a terminal is being walked (_TERMINAL_T0 > 0, cleared by the
    # roots loop's finally).
    if _TERMINAL_T0[0] <= 0.0:
        return
    if _GLOBAL_TIMED_OUT[0]:
        raise _GlobalTimeout()
    if _SIGNAL_DEADLINE[0] > 0.0 and time.time() > _SIGNAL_DEADLINE[0]:
        raise _SignalTimeout()
    _w22_heartbeat_check(depth)


# W22 A3(ii): BaseException, not Exception. The walk+probe chain is
# threaded with `except Exception` at many sites (audited: hierarchy.py's
# get_bit_width_from_elaborator split-loop try/except at ~1082-1221,
# _find_elab_inst_in_array's psig-probe try/except, utils.get_safe's
# attribute-fetch guard, delay_calc's DynSel selector-probe guard) -- every
# one of them would silently swallow an Exception-based timeout raised deep
# inside a probe and let the walk continue, which is exactly why the
# [SIGNAL-TIMEOUT-BYPASS] backstop (cli.py) existed. A BaseException cannot
# be caught by any bare `except Exception:` (grep-confirmed: zero bare
# `except:` clauses and zero `except BaseException` clauses anywhere in
# modular/*.py), so it is guaranteed to unwind to the cli.py roots-loop
# handler that actually catches it by name.
class _SignalTimeout(BaseException):
    pass

class _GlobalTimeout(BaseException):
    pass


# ======================================================================
# W26-A (ledger 48.1): SHARD STATE CAPTURE / MERGE
# ======================================================================
# Sharding splits the terminal list across n processes and merges their
# results into ONE report.  The REPORT is easy: it is built from
# temp_delays, and cli.py rebuilds it in the canonical root order.  The
# hard part is everything ELSE a run prints -- the censuses.  This module
# holds 180-odd module-level accumulators ([PSIG-RESOLVE],
# [PARAM-UNRESOLVED-CENSUS], [UNROLL-CAP-CENSUS], [LOOPBRK], the _DIAG_*
# family), every one of which a sharded run would otherwise report as the
# merge process's own (empty) totals.  That is exactly the class of silent
# loss this project keeps ruling against, so the capture below is GENERIC
# rather than a hand-written list of names:
#
#   * a shard snapshots this module's mutable containers before and after
#     its delay loop and ships the DELTA;
#   * the merge process applies every shard's delta additively;
#   * anything that changed but could not be captured is NAMED in the
#     shard file and reported LOUD at merge, never dropped in silence.
#
# Generic-by-construction matters for maintenance: a future wave that adds
# a census gets it merged without touching this code, and a future wave
# that adds an UNMERGEABLE piece of state is told so by the gate instead
# of discovering it in the field.
#
# Two things are deliberately NOT captured:
#   * caches (names matching _SHARD_CACHE_MARKERS).  They hold derived
#     data, often keyed by live pyslang objects, and merging them cannot
#     change any printed number -- only waste time and memory.
#   * live-run scaffolding (deadlines, the taint stack, the abort
#     counter).  These are per-process control state with no run-level
#     meaning; a merged value would be nonsense.
# Both exclusions are BY NAME and are listed in the shard file, so the
# merge log can always answer "what was not merged, and why".
_SHARD_CACHE_MARKERS = ("_CACHE", "_MEMO_", "_MEMOS")
_SHARD_SCAFFOLD = frozenset((
    "_ABORT_COUNTER", "_SIGNAL_DEADLINE", "_TERMINAL_T0", "_NEXT_HEARTBEAT",
    "_HEARTBEAT_PERIOD", "_TAINT_STACK", "_CAPPED_TAINT", "_CUR_MODULE",
    "_CUR_ROOT", "_R3_SCOPE", "_W4_LHS", "_FEATAB_FROM", "_FEATAB_K",
    "_FEATAB_TO", "_FS_ACTIVE", "_HOTSPOT_THRESHOLD", "_SLOW_THRESHOLD",
    "_W22", "_W27", "_W27_DIFF_SAMPLES",
    # Set by cli.py immediately before the delay loop (_R3_*) or rebound
    # per terminal (_W4_RHS_ROOT). They are the walk's input scaffolding,
    # identical in every shard and in the merge process, so a "delta" on
    # them is an artefact of where the snapshot is taken, not a census.
    "_R3_TOP", "_R3_ELABMAP", "_R3_INSTMAP", "_R3_SCOPE", "_W4_RHS_ROOT",
    # _RUN_FAILURES is merged EXPLICITLY by cli.py's shard-merge block
    # (deduped, and counted causes such as "b4-width-probe:N" summed rather
    # than listed twice). Leaving it to the generic append path would both
    # double-merge it and emit "b4-width-probe:3, b4-width-probe:5" where an
    # unsharded run says "b4-width-probe:8".
    "_RUN_FAILURES",
    # Per-walk FLAGS and one lazy index, not censuses. They flip during a
    # walk and hold whatever the last probe left; a "delta" on them is
    # meaningless and, before they were listed, produced a false
    # "could not be merged" ERROR on nearly every sharded run -- which is
    # worse than no message, because it makes a REAL census loss
    # indistinguishable from noise.
    "_LAST_WIDTH_DEFAULTED", "_LAST_NODE_WIDTH_DEFAULTED", "_R3_INST",
    "_MAP_LEAF_INDEX",
    # W30's per-frame / per-terminal guard bookkeeping (ledger 50.36).
    "_W30_HW", "_W30_GUARD", "_W30_ACTIVE",
    "_W27_LIVE", "_W27_UNWOUND", "_W27_COST", "_DYN_TRACKER",
    "_PARAM_SYM_OUT", "_SIGMAP_PARAM_SYM",
    "_FOLDED_READS_OUT", "_SIGMAP_FOLDED_READS",
    "_OPT_WRITE_OUT", "_OPTIONAL_WRITE_DEPTH", "_COND_ELSE_DEPTH", "_SIGMAP_OPT_WRITES",
    # Non-census pre-walk index/metadata tables and lazily populated per-walk
    # caches/indices excluded from shard census merging.
    "_ARRAY_BASE_INDEX", "_ARRAY_PARAM_SYM_INDEX", "_ARRAY_SYM_INDEX",
    "_DOT_CHILD_BASES", "_DPIN_ARRAY_BASES", "_MAP_ROW_PARENTS",
    "_R3_DECL", "_R3_TYPES",
    "_OPTIONAL_WRITE_KEYS", "_FOLDED_SELECT_READS",
    "_PARAM_SYM_KEYS", "_PARAM_SYM_READS",
    "_SIGNAL_LEAF_NAMES", "_NONPARAM_LEAF_NAMES",
    "_PSIG_MODULE_MAP", "_PSIG_LAZY_RECIPES", "_PSIG_CONST_MAPS",
    "_PSIG_WIDTH_BODIES", "_PATH_PSIG_BODIES",
    "_MODULE_CONST_MAPS", "_MODULE_WALK_SPEC", "_PACKAGE_BODIES",
    "_SITEFOLD_ALT_BODIES", "_SCAN_BODY_INDEX", "_PARAM_REF_NODE_KEEPALIVE",
    "STATE_REGISTRY", "EXTERNAL_STATE_REGISTRY",
))

# Censuses that count WALK EVENTS rather than per-endpoint facts. These are
# NOT shard-invariant and are not expected to be: the walk memo is
# per-process, so partitioning the terminals across n processes makes each
# shard re-walk the intermediates it shares with the others, and the summed
# count therefore EXCEEDS the unsharded one (measured: spr_decode_huge
# lookup-miss 1029 -> 2060 at n=4; w25_depth17_top loop-cut creations
# 12 -> 18 at n=4). The sum is arithmetically correct and describes real
# work; what would be wrong is presenting it as if it were the number an
# unsharded run prints. cli.py's merge emits a named banner listing these
# whenever it merges more than one shard, so no reader can mistake one for
# the other.
_SHARD_WALK_EVENT_CENSUSES = (
    "_DIAG_LOOPBRK_MADE", "_DIAG_MISS_CLASS", "_DIAG_MISS_OUTCOME",
    "_DIAG_MISS_FIX", "_DIAG_MISS_MIGRATION", "_DIAG_R3", "_DIAG_W4",
    "_DIAG_B4", "_DIAG_ARMRES", "_DIAG_SITEFOLD", "_DIAG_MERGE",
    "_DIAG_NOSEL_MUX", "_DIAG_STOPCLASS", "_DIAG_XORTREE", "_DIAG_W30",
    "_PSIG_RESOLVE_STATS", "_DIAG_DEEPFIND_DEPTHCAP",
    "_DIAG_STRUCT_MEMBER_HITS", "_DIAG_FOLD_RESIDUAL",
)
# _W22/_W27 are per-TERMINAL by design (cli.py zeroes them at every
# [TERMINAL-START]), so a run-level sum of them does not exist in an
# unsharded run either; the runner reads them per terminal off the shard
# logs, which is where they have always come from.
_SHARD_MAX_BYTES = 8 * 1024 * 1024


def _shard_capturable():
    """The module-level containers a shard may capture, by name."""
    import sys as _sys
    _self = _sys.modules[__name__]
    out = []
    for _n in dir(_self):
        if _n.startswith("__") or _n in _SHARD_SCAFFOLD:
            continue
        if any(_m in _n for _m in _SHARD_CACHE_MARKERS):
            continue
        _v = getattr(_self, _n)
        if isinstance(_v, (dict, list, set)):
            out.append(_n)
    return sorted(out)


# JSON cannot express three shapes this module's censuses actually use --
# tuples (sample records), sets (seen-markers) and TUPLE-KEYED dicts
# (_DIAG_MISS_MIGRATION, _PARAM_UNRESOLVED and friends are keyed by
# (module, name)). The first cut of this code let json.dumps fail on those
# and marked them opaque, which quietly dropped nine censuses on a 2-shard
# run and seventeen on a 4-shard run. They are TAGGED instead, so the
# round trip is exact and the shard file stays plain readable JSON.
class _ShardTooBigError(Exception):
    pass


def _shard_enc(v, _budget=None):
    if _budget is not None:
        _budget[0] += 1
        if _budget[0] > 150000:
            raise _ShardTooBigError("node-budget")
    if isinstance(v, dict):
        if all(isinstance(_k, str) for _k in v):
            return {_k: _shard_enc(_x, _budget) for _k, _x in v.items()}
        return {"__tk__": [[_shard_enc(_k, _budget), _shard_enc(_x, _budget)]
                           for _k, _x in v.items()]}
    if isinstance(v, tuple):
        return {"__t__": [_shard_enc(_x, _budget) for _x in v]}
    if isinstance(v, (set, frozenset)):
        # sorted by repr so the encoding is deterministic run to run; the
        # decoded value is a set again, so order carries no meaning.
        return {"__s__": sorted((_shard_enc(_x, _budget) for _x in v), key=repr),
                "__frozen__": isinstance(v, frozenset)}
    if isinstance(v, list):
        return [_shard_enc(_x, _budget) for _x in v]
    if v is None or isinstance(v, (str, bool, int, float)):
        return v
    raise TypeError(type(v).__name__)


def _shard_dec(v):
    if isinstance(v, dict):
        if "__tk__" in v and len(v) == 1:
            return {_shard_dec(_k): _shard_dec(_x) for _k, _x in v["__tk__"]}
        if "__t__" in v and len(v) == 1:
            return tuple(_shard_dec(_x) for _x in v["__t__"])
        if "__s__" in v:
            _it = (_shard_dec(_x) for _x in v["__s__"])
            return frozenset(_it) if v.get("__frozen__") else set(_it)
        return {_k: _shard_dec(_x) for _k, _x in v.items()}
    if isinstance(v, list):
        return [_shard_dec(_x) for _x in v]
    return v


def _shard_snapshot():
    """Exact deep copy of every capturable container, taken through the
    tagged JSON encoding so that whatever a shard can snapshot is exactly
    what it can also ship. A container holding something the encoding
    cannot represent (a live pyslang node) is recorded as the sentinel
    _SHARD_OPAQUE, which the delta pass then NAMES rather than guessing at."""
    import json as _json, sys as _sys
    _self = _sys.modules[__name__]
    snap = {}
    for _n in _shard_capturable():
        _v = getattr(_self, _n)
        try:
            _txt = _json.dumps(_shard_enc(_v, [0]))
        except _ShardTooBigError:
            snap[_n] = "_SHARD_TOOBIG"
            continue
        except (TypeError, ValueError, RecursionError):
            snap[_n] = "_SHARD_OPAQUE"
            continue
        if len(_txt) > _SHARD_MAX_BYTES:
            snap[_n] = "_SHARD_TOOBIG"
            continue
        snap[_n] = _shard_dec(_json.loads(_txt))
    return snap


def _shard_delta(before, after):
    """What this shard's delay loop ADDED. Returns (delta, unmergeable).

    Type-directed, and conservative at every fork: a shape it does not
    recognise is reported as unmergeable rather than merged on a guess.
    Sets are serialised as lists by _shard_snapshot, so a set-valued
    container arrives here as a list and is diffed as one -- order is not
    preserved for sets in either the sharded or unsharded run, which is
    why the gate compares the REPORT and the counters, not sample order.
    """
    delta, bad = {}, []
    for _n, _a in after.items():
        _b = before.get(_n)
        if _a in ("_SHARD_OPAQUE", "_SHARD_TOOBIG") or \
           _b in ("_SHARD_OPAQUE", "_SHARD_TOOBIG"):
            if _a != _b:
                bad.append((_n, "opaque-or-toobig"))
            continue
        _d, _why = _shard_diff_value(_a, _b)
        if _why:
            bad.append((_n, _why))
        elif _d is not None:
            delta[_n] = _d
    return delta, bad


def _shard_diff_value(a, b):
    """(delta, reason_unmergeable). delta None = nothing changed."""
    if a == b:
        return None, None
    if isinstance(a, (int, float)) and isinstance(b, (int, float)) and \
            not isinstance(a, bool) and not isinstance(b, bool):
        return a - b, None
    if isinstance(a, (set, frozenset)) and isinstance(b, (set, frozenset)):
        if not b <= a:
            return None, "set-shrank"
        return {"__append__": sorted(a - b, key=repr)}, None
    if isinstance(a, list) and isinstance(b, list):
        # Append-only is the shape every sample list in this module has.
        # Anything else (an in-place rewrite, a [0]-slot counter) is
        # handled by the element branches below.
        if len(a) == len(b):
            if len(a) == 1:
                return _shard_diff_value(a[0], b[0]) if not isinstance(a[0], (dict, list)) \
                    else (None, "list-inplace-rewrite")
            return None, "list-same-length-changed"
        if a[:len(b)] == b:
            return {"__append__": a[len(b):]}, None
        return None, "list-not-append-only"
    if isinstance(a, dict) and isinstance(b, dict):
        out = {}
        for _k, _av in a.items():
            _bv = b.get(_k)
            if _k not in b:
                out[_k] = {"__new__": _av}
                continue
            _d, _why = _shard_diff_value(_av, _bv)
            if _why:
                return None, "dict:%r:%s" % (_k, _why)
            if _d is not None:
                out[_k] = _d
        for _k in b:
            if _k not in a:
                return None, "dict-key-removed:%r" % (_k,)
        return (out or None), None
    if isinstance(a, str) and isinstance(b, str):
        return None, "str-rebound"
    return None, "type-change:%s->%s" % (type(b).__name__, type(a).__name__)


def _shard_apply(delta):
    """Apply one shard's delta to the live state. Returns the list of
    names it could not apply (reported LOUD by the caller)."""
    import sys as _sys
    _self = _sys.modules[__name__]
    failed = []
    for _n, _d in delta.items():
        _live = getattr(_self, _n, None)
        if _live is None:
            failed.append((_n, "absent-in-merge-process"))
            continue
        _why = _shard_apply_value(_live, _d)
        if _why:
            failed.append((_n, _why))
    return failed


def _shard_apply_value(live, d):
    if isinstance(d, dict) and "__append__" in d and len(d) == 1:
        # list AND set: _shard_diff_value emits the same __append__ shape
        # for both (a set's delta is a - b), so the apply side must accept
        # both. Rejecting sets here left _BIG_MUX_LOGGED unmerged.
        if isinstance(live, set):
            live.update(d["__append__"])
            return None
        if not isinstance(live, list):
            return "append-into-nonlist"
        live.extend(d["__append__"])
        return None
    if isinstance(d, dict) and "__new__" in d and len(d) == 1:
        return "new-key-at-container-root"
    if isinstance(live, list) and isinstance(d, (int, float)):
        if len(live) != 1 or isinstance(live[0], (dict, list, str)):
            return "scalar-delta-into-nonslot-list"
        live[0] += d
        return None
    if isinstance(live, set):
        if not isinstance(d, dict) or "__append__" not in d:
            return "set-delta-shape"
        live.update(d["__append__"])
        return None
    if isinstance(live, dict) and isinstance(d, dict):
        for _k, _dv in d.items():
            if isinstance(_dv, dict) and "__new__" in _dv and len(_dv) == 1:
                _val = _dv["__new__"]
                if _k in live:
                    _w = _shard_apply_value_scalar(live, _k, _val)
                    if _w:
                        return _w
                else:
                    live[_k] = _val
                continue
            if _k not in live:
                return "merge-key-missing:%r" % (_k,)
            _cur = live[_k]
            if isinstance(_cur, (int, float)) and not isinstance(_cur, bool) \
                    and isinstance(_dv, (int, float)):
                live[_k] = _cur + _dv
            elif isinstance(_cur, list) and isinstance(_dv, dict) and "__append__" in _dv:
                _cur.extend(_dv["__append__"])
            elif isinstance(_cur, set) and isinstance(_dv, dict) and "__append__" in _dv:
                _cur.update(_dv["__append__"])
            elif isinstance(_cur, dict) and isinstance(_dv, dict):
                _w = _shard_apply_value(_cur, _dv)
                if _w:
                    return _w
            else:
                return "unhandled-dict-value:%r" % (_k,)
        return None
    return "unhandled-shape:%s/%s" % (type(live).__name__, type(d).__name__)


def _shard_apply_value_scalar(live, k, val):
    _cur = live[k]
    # Two shards independently deriving the SAME entry is the normal case for
    # the deterministic per-(module,name) maps (_INST_PARAMS,
    # _PARAM_REF_WIDTH, ...): both compute it, both ship it as new, and the
    # values agree. That is not a collision and must not be reported as an
    # unmergeable census -- before this branch existed it was, on every
    # multi-shard run of any design with a shared instance.
    if _cur == val:
        return None
    if isinstance(_cur, dict) and isinstance(val, dict):
        for _k2, _v2 in val.items():
            if _k2 in _cur:
                _w = _shard_apply_value_scalar(_cur, _k2, _v2)
                if _w:
                    return _w
            else:
                _cur[_k2] = _v2
        return None
    if isinstance(_cur, (int, float)) and isinstance(val, (int, float)) \
            and not isinstance(_cur, bool):
        live[k] = _cur + val
        return None
    if isinstance(_cur, list) and isinstance(val, list):
        _cur.extend(val)
        return None
    if isinstance(_cur, set) and isinstance(val, (list, set)):
        _cur.update(val)
        return None
    return "new-key-collides:%r" % (k,)


# ---------------------------------------------------------------------------
# Centralized Explicit State Registry (Blueprint Section 1.2)
# ---------------------------------------------------------------------------


STATE_REGISTRY = MappingProxyType({
    '_ABORT_COUNTER': StateSpec('_ABORT_COUNTER', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    '_AGG_COUNTS': StateSpec('_AGG_COUNTS', 'clear_per_run', 'shard_merged', 'delay_walk'),
    '_AGG_RECORDS': StateSpec('_AGG_RECORDS', 'clear_per_run', 'shard_merged', 'delay_walk'),
    '_AGG_SELFTEST_DONE': StateSpec('_AGG_SELFTEST_DONE', 'clear_per_run', 'shard_merged', 'delay_walk'),
    '_AGG_SIG_CACHE': StateSpec('_AGG_SIG_CACHE', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_ALL_WIDTH_BODIES_CACHE': StateSpec('_ALL_WIDTH_BODIES_CACHE', 'clear_per_run', 'worker_private', 'cross_phase'),
    '_ARRAY_BASE_INDEX': StateSpec('_ARRAY_BASE_INDEX', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_ARRAY_PARAM_SYM_INDEX': StateSpec('_ARRAY_PARAM_SYM_INDEX', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_ARRAY_SYM_INDEX': StateSpec('_ARRAY_SYM_INDEX', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_AUTOBIND': StateSpec('_AUTOBIND', 'clear_per_run', 'shard_merged', 'frontend'),
    '_BIG_MUX_LOGGED': StateSpec('_BIG_MUX_LOGGED', 'clear_per_run', 'shard_merged', 'delay_walk'),
    '_BIT_WIDTH_CACHE': StateSpec('_BIT_WIDTH_CACHE', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_CAPPED_LOOPS': StateSpec('_CAPPED_LOOPS', 'clear_per_run', 'shard_merged', 'delay_walk'),
    '_CAPPED_TAINT': StateSpec('_CAPPED_TAINT', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    '_CAST_CACHE': StateSpec('_CAST_CACHE', 'clear_per_run', 'worker_private', 'cross_phase'),
    '_CENSUS_REF_SCOPE_CACHE': StateSpec('_CENSUS_REF_SCOPE_CACHE', 'clear_per_run', 'worker_private', 'cross_phase'),
    '_COND_ELSE_DEPTH': StateSpec('_COND_ELSE_DEPTH', 'reset_per_run', 'transient_scaffold', 'frontend'),
    '_CUR_MODULE': StateSpec('_CUR_MODULE', 'reset_per_run', 'transient_scaffold', 'cross_phase'),
    '_CUR_ROOT': StateSpec('_CUR_ROOT', 'reset_per_run', 'transient_scaffold', 'cross_phase'),
    '_DEPTH_LIMIT_HITS': StateSpec('_DEPTH_LIMIT_HITS', 'clear_per_run', 'shard_merged', 'delay_walk'),
    '_DIAG_ARMRES': StateSpec('_DIAG_ARMRES', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_ASTDEPTH': StateSpec('_DIAG_ASTDEPTH', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_B3_OPS': StateSpec('_DIAG_B3_OPS', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_B4': StateSpec('_DIAG_B4', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DOT_CHILD_BASES': StateSpec('_DOT_CHILD_BASES', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_BODYNONE': StateSpec('_DIAG_BODYNONE', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_BODYNONE_PATHS': StateSpec('_DIAG_BODYNONE_PATHS', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_CONST_REANCH': StateSpec('_DIAG_CONST_REANCH', 'reset_per_run', 'shard_merged', 'delay_walk'),
    '_DIAG_CONST_START': StateSpec('_DIAG_CONST_START', 'reset_per_run', 'shard_merged', 'delay_walk'),
    '_DIAG_DEEPFIND_DEPTHCAP': StateSpec('_DIAG_DEEPFIND_DEPTHCAP', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_DEEPFIND_DEPTHCAP_SAMPLES': StateSpec('_DIAG_DEEPFIND_DEPTHCAP_SAMPLES', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_DEPTHMEMO': StateSpec('_DIAG_DEPTHMEMO', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_DYNSELMEMO': StateSpec('_DIAG_DYNSELMEMO', 'reset_per_run', 'shard_merged', 'delay_walk'),
    '_DIAG_ELAB_EXC': StateSpec('_DIAG_ELAB_EXC', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_ELAB_FALLBACK': StateSpec('_DIAG_ELAB_FALLBACK', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_ELAB_FALLBACK_SAMPLES': StateSpec('_DIAG_ELAB_FALLBACK_SAMPLES', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_EMIT_ERRORS': StateSpec('_DIAG_EMIT_ERRORS', 'reset_per_run', 'shard_merged', 'postprocess'),
    '_DIAG_EMIT_ERR_FIRST': StateSpec('_DIAG_EMIT_ERR_FIRST', 'reset_per_run', 'shard_merged', 'postprocess'),
    '_DIAG_FEATAB': StateSpec('_DIAG_FEATAB', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_FOLD_RESIDUAL': StateSpec('_DIAG_FOLD_RESIDUAL', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_GEN_BOUND': StateSpec('_DIAG_GEN_BOUND', 'reset_per_run', 'shard_merged', 'frontend'),
    '_DIAG_GEN_NOBLOCK': StateSpec('_DIAG_GEN_NOBLOCK', 'reset_per_run', 'shard_merged', 'frontend'),
    '_DIAG_LAZY_ARMED': StateSpec('_DIAG_LAZY_ARMED', 'reset_per_run', 'shard_merged', 'frontend'),
    '_DIAG_LAZY_KEYDELTA': StateSpec('_DIAG_LAZY_KEYDELTA', 'reset_per_run', 'shard_merged', 'frontend'),
    '_DIAG_LAZY_SPLICED': StateSpec('_DIAG_LAZY_SPLICED', 'reset_per_run', 'shard_merged', 'frontend'),
    '_DIAG_LAZY_STUB': StateSpec('_DIAG_LAZY_STUB', 'reset_per_run', 'shard_merged', 'frontend'),
    '_DIAG_LOOPBRK': StateSpec('_DIAG_LOOPBRK', 'reset_per_run', 'shard_merged', 'delay_walk'),
    '_DIAG_LOOPBRK_MADE': StateSpec('_DIAG_LOOPBRK_MADE', 'reset_per_run', 'shard_merged', 'delay_walk'),
    '_DIAG_M1_SKIP': StateSpec('_DIAG_M1_SKIP', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_M2': StateSpec('_DIAG_M2', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_M4M5': StateSpec('_DIAG_M4M5', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_M4_REC': StateSpec('_DIAG_M4_REC', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_M5_POS': StateSpec('_DIAG_M5_POS', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_M5_POS_SAMPLES': StateSpec('_DIAG_M5_POS_SAMPLES', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_MERGE': StateSpec('_DIAG_MERGE', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_MISS_CLASS': StateSpec('_DIAG_MISS_CLASS', 'reset_per_run', 'shard_merged', 'delay_walk'),
    '_DIAG_MISS_FIX': StateSpec('_DIAG_MISS_FIX', 'reset_per_run', 'shard_merged', 'delay_walk'),
    '_DIAG_MISS_MIGRATION': StateSpec('_DIAG_MISS_MIGRATION', 'reset_per_run', 'shard_merged', 'delay_walk'),
    '_DIAG_MISS_OUTCOME': StateSpec('_DIAG_MISS_OUTCOME', 'reset_per_run', 'shard_merged', 'delay_walk'),
    '_DIAG_MISS_SAMPLES': StateSpec('_DIAG_MISS_SAMPLES', 'reset_per_run', 'shard_merged', 'delay_walk'),
    '_DIAG_NOSEL_MUX': StateSpec('_DIAG_NOSEL_MUX', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_OTHER_SPLIT': StateSpec('_DIAG_OTHER_SPLIT', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_P1_SPLIT': StateSpec('_DIAG_P1_SPLIT', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_PARAMLEAF_CHAINBREAK': StateSpec('_DIAG_PARAMLEAF_CHAINBREAK', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_PORTCAP32': StateSpec('_DIAG_PORTCAP32', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_PORTPARK': StateSpec('_DIAG_PORTPARK', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_R3': StateSpec('_DIAG_R3', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_RAWSTR_FALLBACK': StateSpec('_DIAG_RAWSTR_FALLBACK', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_RAWSTR_SAMPLES': StateSpec('_DIAG_RAWSTR_SAMPLES', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_SITEFOLD': StateSpec('_DIAG_SITEFOLD', 'reset_per_run', 'shard_merged', 'frontend'),
    '_DIAG_STOPCLASS': StateSpec('_DIAG_STOPCLASS', 'reset_per_run', 'shard_merged', 'delay_walk'),
    '_DIAG_STRUCTFIELD_KEYS': StateSpec('_DIAG_STRUCTFIELD_KEYS', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_STRUCT_ALIAS': StateSpec('_DIAG_STRUCT_ALIAS', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_STRUCT_ALIAS_SAMPLES': StateSpec('_DIAG_STRUCT_ALIAS_SAMPLES', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_STRUCT_MEMBER_HITS': StateSpec('_DIAG_STRUCT_MEMBER_HITS', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_SYMREF_FALLBACK': StateSpec('_DIAG_SYMREF_FALLBACK', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_SYMREF_SAMPLES': StateSpec('_DIAG_SYMREF_SAMPLES', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_TICK_NO_WRITE': StateSpec('_DIAG_TICK_NO_WRITE', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_TICK_NO_WRITE_SAMPLES': StateSpec('_DIAG_TICK_NO_WRITE_SAMPLES', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_TRUNC_LADDER': StateSpec('_DIAG_TRUNC_LADDER', 'reset_per_run', 'shard_merged', 'delay_walk'),
    '_DIAG_TRUNC_SITES': StateSpec('_DIAG_TRUNC_SITES', 'reset_per_run', 'shard_merged', 'frontend'),
    '_DIAG_W30': StateSpec('_DIAG_W30', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_W31': StateSpec('_DIAG_W31', 'reset_per_run', 'shard_merged', 'delay_walk'),
    '_DIAG_W4': StateSpec('_DIAG_W4', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_WIDTH_UNRES': StateSpec('_DIAG_WIDTH_UNRES', 'reset_per_run', 'shard_merged', 'delay_walk'),
    '_DIAG_XCHECK': StateSpec('_DIAG_XCHECK', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DIAG_XORTREE': StateSpec('_DIAG_XORTREE', 'reset_per_run', 'shard_merged', 'cross_phase'),
    '_DPIN_ARRAY_BASES': StateSpec('_DPIN_ARRAY_BASES', 'clear_per_run', 'shard_merged', 'delay_walk'),
    '_DYNSEL_PROBE_EXC': StateSpec('_DYNSEL_PROBE_EXC', 'clear_per_run', 'shard_merged', 'delay_walk'),
    '_DYN_TRACKER': StateSpec('_DYN_TRACKER', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    '_ENCL_TYPEDEF_STACK': StateSpec('_ENCL_TYPEDEF_STACK', 'clear_per_run', 'worker_private', 'frontend'),
    '_ENPIN_EVENT': StateSpec('_ENPIN_EVENT', 'clear_per_run', 'shard_merged', 'delay_walk'),
    '_ENUM_MEMBER_W': StateSpec('_ENUM_MEMBER_W', 'clear_per_run', 'shard_merged', 'frontend'),
    '_FANOUT_READS': StateSpec('_FANOUT_READS', 'clear_per_run', 'shard_merged', 'postprocess'),
    '_FEATAB_FROM': StateSpec('_FEATAB_FROM', 'reset_per_run', 'transient_scaffold', 'cross_phase'),
    '_FILL1_CACHE': StateSpec('_FILL1_CACHE', 'clear_per_run', 'worker_private', 'cross_phase'),
    '_FN_INLINE_CALL_COUNTS': StateSpec('_FN_INLINE_CALL_COUNTS', 'clear_per_run', 'worker_private', 'frontend'),
    '_FN_INLINE_TEMPLATE_CACHE': StateSpec('_FN_INLINE_TEMPLATE_CACHE', 'clear_per_run', 'worker_private', 'frontend'),
    '_FOLDED_READS_OUT': StateSpec('_FOLDED_READS_OUT', 'reset_per_run', 'transient_scaffold', 'frontend'),
    '_FOLDED_SELECT_READS': StateSpec('_FOLDED_SELECT_READS', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_FOR_LOOP_DEPTH': StateSpec('_FOR_LOOP_DEPTH', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_FS_INTERN_CACHE': StateSpec('_FS_INTERN_CACHE', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_GENERIC_EXPR_KINDS_SEEN': StateSpec('_GENERIC_EXPR_KINDS_SEEN', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_GEN_ANON_SEQ': StateSpec('_GEN_ANON_SEQ', 'clear_per_run', 'worker_private', 'frontend'),
    '_GEN_MANGLED_WIDTH_CACHE': StateSpec('_GEN_MANGLED_WIDTH_CACHE', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_GEN_NOBLOCK_SEEN': StateSpec('_GEN_NOBLOCK_SEEN', 'clear_per_run', 'shard_merged', 'frontend'),
    '_GEN_SCOPE_STACK': StateSpec('_GEN_SCOPE_STACK', 'clear_per_run', 'worker_private', 'frontend'),
    '_GEN_SLOT_INDEX_CACHE': StateSpec('_GEN_SLOT_INDEX_CACHE', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_GLOBAL_PARAM_LEAVES': StateSpec('_GLOBAL_PARAM_LEAVES', 'clear_per_run', 'shard_merged', 'frontend'),
    '_GLOBAL_PARAM_LEAVES_BUILT': StateSpec('_GLOBAL_PARAM_LEAVES_BUILT', 'clear_per_run', 'shard_merged', 'frontend'),
    '_GLOBAL_PARAM_VALUES': StateSpec('_GLOBAL_PARAM_VALUES', 'clear_per_run', 'shard_merged', 'frontend'),
    '_GLOBAL_TIMED_OUT': StateSpec('_GLOBAL_TIMED_OUT', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_GUARD_ROOTS': StateSpec('_GUARD_ROOTS', 'clear_per_run', 'shard_merged', 'delay_walk'),
    '_HEARTBEAT_PERIOD': StateSpec('_HEARTBEAT_PERIOD', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    '_HIER': StateSpec('_HIER', 'clear_per_run', 'shard_merged', 'frontend'),
    '_HOTSPOT_THRESHOLD': StateSpec('_HOTSPOT_THRESHOLD', 'reset_per_run', 'transient_scaffold', 'cross_phase'),
    '_IFGEN_FALLBACK_COUNT': StateSpec('_IFGEN_FALLBACK_COUNT', 'clear_per_run', 'shard_merged', 'frontend'),
    '_IFGEN_SELECTION': StateSpec('_IFGEN_SELECTION', 'clear_per_run', 'shard_merged', 'frontend'),
    '_INLINE_DIAG': StateSpec('_INLINE_DIAG', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_INPUT_PORT_LEAVES': StateSpec('_INPUT_PORT_LEAVES', 'clear_per_run', 'shard_merged', 'frontend'),
    '_INST_ALL_PARAMS_CACHE': StateSpec('_INST_ALL_PARAMS_CACHE', 'clear_per_run', 'worker_private', 'cross_phase'),
    '_INST_OVERLAY_RESOLVED_NAMES': StateSpec('_INST_OVERLAY_RESOLVED_NAMES', 'clear_per_run', 'shard_merged', 'frontend'),
    '_INST_OVERLAY_RESOLVED_SCOPED': StateSpec('_INST_OVERLAY_RESOLVED_SCOPED', 'clear_per_run', 'shard_merged', 'frontend'),
    '_INST_PARAMS': StateSpec('_INST_PARAMS', 'clear_per_run', 'shard_merged', 'frontend'),
    '_INST_PARAMS_MOD': StateSpec('_INST_PARAMS_MOD', 'clear_per_run', 'shard_merged', 'frontend'),
    '_INST_PARAMS_NEG': StateSpec('_INST_PARAMS_NEG', 'clear_per_run', 'shard_merged', 'frontend'),
    '_KNOWN_PORTS': StateSpec('_KNOWN_PORTS', 'clear_per_run', 'shard_merged', 'frontend'),
    '_LAST_NODE_WIDTH_DEFAULTED': StateSpec('_LAST_NODE_WIDTH_DEFAULTED', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    '_LAST_WIDTH_DEFAULTED': StateSpec('_LAST_WIDTH_DEFAULTED', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    '_LAZY_FROZEN': StateSpec('_LAZY_FROZEN', 'clear_per_run', 'shard_merged', 'frontend'),
    '_LAZY_SITES': StateSpec('_LAZY_SITES', 'clear_per_run', 'shard_merged', 'frontend'),
    '_LSB0_VEC_CACHE': StateSpec('_LSB0_VEC_CACHE', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_LOOPFORM_DECLINED': StateSpec('_LOOPFORM_DECLINED', 'clear_per_run', 'shard_merged', 'delay_walk'),
    '_LOOPVAR_LEAVES': StateSpec('_LOOPVAR_LEAVES', 'clear_per_run', 'shard_merged', 'delay_walk'),
    '_LOOP_ACC_FLAGS_STACK': StateSpec('_LOOP_ACC_FLAGS_STACK', 'clear_per_run', 'worker_private', 'frontend'),
    '_LOOP_JUMP_STACK': StateSpec('_LOOP_JUMP_STACK', 'clear_per_run', 'worker_private', 'frontend'),
    '_LOOP_LOCAL_FRAMES': StateSpec('_LOOP_LOCAL_FRAMES', 'clear_per_run', 'shard_merged', 'delay_walk'),
    '_MAP_LEAF_INDEX': StateSpec('_MAP_LEAF_INDEX', 'reset_per_run', 'transient_scaffold', 'cross_phase'),
    '_MAP_ROW_PARENTS': StateSpec('_MAP_ROW_PARENTS', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_MISS_LEAF_FIRST_CACHE': StateSpec('_MISS_LEAF_FIRST_CACHE', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_MISS_RECORDS': StateSpec('_MISS_RECORDS', 'clear_per_run', 'shard_merged', 'delay_walk'),
    '_MODULE_CONST_MAPS': StateSpec('_MODULE_CONST_MAPS', 'clear_per_run', 'shard_merged', 'frontend'),
    '_MODULE_WALK_SPEC': StateSpec('_MODULE_WALK_SPEC', 'clear_per_run', 'shard_merged', 'frontend'),
    '_MUX_DIAG': StateSpec('_MUX_DIAG', 'clear_per_run', 'shard_merged', 'delay_walk'),
    '_NEXT_HEARTBEAT': StateSpec('_NEXT_HEARTBEAT', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    '_NODE_CANON_CACHE': StateSpec('_NODE_CANON_CACHE', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_NODE_CONST_CACHE': StateSpec('_NODE_CONST_CACHE', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_NODE_MUX_CACHE': StateSpec('_NODE_MUX_CACHE', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_NODE_PROBE_CACHE': StateSpec('_NODE_PROBE_CACHE', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_NODE_SNIPPET_CACHE': StateSpec('_NODE_SNIPPET_CACHE', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_NODE_WIDE_SIG_CACHE': StateSpec('_NODE_WIDE_SIG_CACHE', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_NODE_NAME_WIDTH_CACHE': StateSpec('_NODE_NAME_WIDTH_CACHE', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_NODE_WIDTH_CACHE': StateSpec('_NODE_WIDTH_CACHE', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_NONPARAM_LEAF_NAMES': StateSpec('_NONPARAM_LEAF_NAMES', 'clear_per_run', 'shard_merged', 'frontend'),
    '_O1_MEMO_ON': StateSpec('_O1_MEMO_ON', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_OPTIONAL_WRITE_DEPTH': StateSpec('_OPTIONAL_WRITE_DEPTH', 'reset_per_run', 'transient_scaffold', 'frontend'),
    '_OPTIONAL_WRITE_KEYS': StateSpec('_OPTIONAL_WRITE_KEYS', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_OPT_WRITE_OUT': StateSpec('_OPT_WRITE_OUT', 'reset_per_run', 'transient_scaffold', 'frontend'),
    '_OVERRIDABLE_PARAM_NAMES': StateSpec('_OVERRIDABLE_PARAM_NAMES', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PACKAGE_BODIES': StateSpec('_PACKAGE_BODIES', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PARAM_COLLISION_DEFAULTED': StateSpec('_PARAM_COLLISION_DEFAULTED', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PARAM_LEAF_NEGATIVE_CACHE': StateSpec('_PARAM_LEAF_NEGATIVE_CACHE', 'clear_per_run', 'worker_private', 'frontend'),
    '_PARAM_NAME_CACHE': StateSpec('_PARAM_NAME_CACHE', 'clear_per_run', 'worker_private', 'frontend'),
    '_PARAM_REF_LOOP': StateSpec('_PARAM_REF_LOOP', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PARAM_REF_NODE_KEEPALIVE': StateSpec('_PARAM_REF_NODE_KEEPALIVE', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PARAM_REF_SEEN': StateSpec('_PARAM_REF_SEEN', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PARAM_REF_WIDTH': StateSpec('_PARAM_REF_WIDTH', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PARAM_SCOPE_CACHE': StateSpec('_PARAM_SCOPE_CACHE', 'clear_per_run', 'worker_private', 'frontend'),
    '_PARAM_SYM_KEYS': StateSpec('_PARAM_SYM_KEYS', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_PARAM_SYM_OUT': StateSpec('_PARAM_SYM_OUT', 'reset_per_run', 'transient_scaffold', 'frontend'),
    '_PARAM_SYM_READS': StateSpec('_PARAM_SYM_READS', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_PARAM_UNRESOLVED': StateSpec('_PARAM_UNRESOLVED', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PARTIAL_PSIG_CACHE': StateSpec('_PARTIAL_PSIG_CACHE', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PATH_PSIG_BODIES': StateSpec('_PATH_PSIG_BODIES', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PENDING_2D_RANGE_MERGES': StateSpec('_PENDING_2D_RANGE_MERGES', 'clear_per_run', 'worker_private', 'frontend'),
    '_PKG_EXPORT_NAMES': StateSpec('_PKG_EXPORT_NAMES', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PKG_PARAMS': StateSpec('_PKG_PARAMS', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PLAIN_REACHABLE': StateSpec('_PLAIN_REACHABLE', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PORT_DROP_INSTANCE': StateSpec('_PORT_DROP_INSTANCE', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_PORT_DROP_TAGS': StateSpec('_PORT_DROP_TAGS', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_PORT_LEDGER_EXPECTED': StateSpec('_PORT_LEDGER_EXPECTED', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PROC_DIRTY_KEYS_STACK': StateSpec('_PROC_DIRTY_KEYS_STACK', 'clear_per_run', 'worker_private', 'frontend'),
    '_PSIG_ACTIVE_DEFS': StateSpec('_PSIG_ACTIVE_DEFS', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PSIG_CONFLICT_DROPPED': StateSpec('_PSIG_CONFLICT_DROPPED', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PSIG_CONST_MAPS': StateSpec('_PSIG_CONST_MAPS', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PSIG_CTX': StateSpec('_PSIG_CTX', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PSIG_FAMILY_COUNTS': StateSpec('_PSIG_FAMILY_COUNTS', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PSIG_IN_LOOP': StateSpec('_PSIG_IN_LOOP', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PSIG_LAZY_RECIPES': StateSpec('_PSIG_LAZY_RECIPES', 'clear_per_run', 'transient_scaffold', 'frontend'),
    '_PSIG_MODULE_MAP': StateSpec('_PSIG_MODULE_MAP', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PSIG_RESOLVE_STATS': StateSpec('_PSIG_RESOLVE_STATS', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PSIG_SCAN_HITS': StateSpec('_PSIG_SCAN_HITS', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PSIG_STATS': StateSpec('_PSIG_STATS', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PSIG_SURVEY_DEFS': StateSpec('_PSIG_SURVEY_DEFS', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PSIG_WALK_LOOKUPS': StateSpec('_PSIG_WALK_LOOKUPS', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PSIG_WARNED': StateSpec('_PSIG_WARNED', 'clear_per_run', 'shard_merged', 'frontend'),
    '_PSIG_WIDTH_BODIES': StateSpec('_PSIG_WIDTH_BODIES', 'clear_per_run', 'shard_merged', 'frontend'),
    '_R3_DECL': StateSpec('_R3_DECL', 'clear_per_run', 'shard_merged', 'frontend'),
    '_R3_ELABMAP': StateSpec('_R3_ELABMAP', 'reset_per_run', 'transient_scaffold', 'frontend'),
    '_R3_EXPRDIM': StateSpec('_R3_EXPRDIM', 'clear_per_run', 'shard_merged', 'frontend'),
    '_R3_GLOBAL': StateSpec('_R3_GLOBAL', 'clear_per_run', 'shard_merged', 'frontend'),
    '_R3_INST': StateSpec('_R3_INST', 'reset_per_run', 'transient_scaffold', 'frontend'),
    '_R3_INSTMAP': StateSpec('_R3_INSTMAP', 'reset_per_run', 'transient_scaffold', 'frontend'),
    '_R3_MEMBER': StateSpec('_R3_MEMBER', 'clear_per_run', 'shard_merged', 'frontend'),
    '_R3_PARAMS': StateSpec('_R3_PARAMS', 'clear_per_run', 'shard_merged', 'frontend'),
    '_R3_SCOPE': StateSpec('_R3_SCOPE', 'reset_per_run', 'transient_scaffold', 'frontend'),
    '_R3_TOP': StateSpec('_R3_TOP', 'reset_per_run', 'transient_scaffold', 'frontend'),
    '_R3_TYPES': StateSpec('_R3_TYPES', 'clear_per_run', 'shard_merged', 'frontend'),
    '_RESCUED_SEEN': StateSpec('_RESCUED_SEEN', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_RUN_FAILURES': StateSpec('_RUN_FAILURES', 'reset_per_run', 'transient_scaffold', 'postprocess'),
    '_SAFE_PARAM_MAP_CACHE': StateSpec('_SAFE_PARAM_MAP_CACHE', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_SCAN_BODY_INDEX': StateSpec('_SCAN_BODY_INDEX', 'clear_per_run', 'worker_private', 'cross_phase'),
    '_SCAN_CACHE': StateSpec('_SCAN_CACHE', 'clear_per_run', 'worker_private', 'cross_phase'),
    '_SCAN_CACHE_STAT': StateSpec('_SCAN_CACHE_STAT', 'clear_per_run', 'worker_private', 'cross_phase'),
    '_SIGMAP_FOLDED_READS': StateSpec('_SIGMAP_FOLDED_READS', 'clear_per_run', 'transient_scaffold', 'frontend'),
    '_SIGMAP_OPT_WRITES': StateSpec('_SIGMAP_OPT_WRITES', 'clear_per_run', 'transient_scaffold', 'frontend'),
    '_SIGMAP_PARAM_SYM': StateSpec('_SIGMAP_PARAM_SYM', 'clear_per_run', 'transient_scaffold', 'frontend'),
    '_SIGNED_SYNTAX_CACHE': StateSpec('_SIGNED_SYNTAX_CACHE', 'clear_per_run', 'worker_private', 'cross_phase'),
    '_SIGNAL_DEADLINE': StateSpec('_SIGNAL_DEADLINE', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    '_SIGNAL_LEAF_NAMES': StateSpec('_SIGNAL_LEAF_NAMES', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_SITEFOLD_ALT_BODIES': StateSpec('_SITEFOLD_ALT_BODIES', 'clear_per_run', 'shard_merged', 'frontend'),
    '_SITE_OCC': StateSpec('_SITE_OCC', 'clear_per_run', 'shard_merged', 'frontend'),
    '_SITE_SELTYPE': StateSpec('_SITE_SELTYPE', 'clear_per_run', 'shard_merged', 'frontend'),
    '_SSA_EXPR_STACK': StateSpec('_SSA_EXPR_STACK', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_SSA_NEXT_ID': StateSpec('_SSA_NEXT_ID', 'reset_per_run', 'worker_private', 'frontend'),
    '_SSA_VAL_STACK': StateSpec('_SSA_VAL_STACK', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_SSA_WIDTH_CANON': StateSpec('_SSA_WIDTH_CANON', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_SSA_WIDTH_SEQ': StateSpec('_SSA_WIDTH_SEQ', 'reset_per_run', 'worker_private', 'delay_walk'),
    '_SSA_WIDTH_SIG': StateSpec('_SSA_WIDTH_SIG', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_SSA_WIDTH_STACK': StateSpec('_SSA_WIDTH_STACK', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_STRUCT_MEMBER_CHILDREN': StateSpec('_STRUCT_MEMBER_CHILDREN', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_TAINT_STACK': StateSpec('_TAINT_STACK', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    '_TERMINAL_T0': StateSpec('_TERMINAL_T0', 'reset_per_run', 'transient_scaffold', 'cross_phase'),
    '_TOP_INPUT_LEAVES': StateSpec('_TOP_INPUT_LEAVES', 'clear_per_run', 'shard_merged', 'frontend'),
    '_TRACE_CUR_MODULE': StateSpec('_TRACE_CUR_MODULE', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_TRUNC_ROOTS': StateSpec('_TRUNC_ROOTS', 'clear_per_run', 'shard_merged', 'delay_walk'),
    '_W19_PARAM_LEAVES': StateSpec('_W19_PARAM_LEAVES', 'clear_per_run', 'shard_merged', 'frontend'),
    '_W19_DECL_LEAVES': StateSpec('_W19_DECL_LEAVES', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_W1_GENERATION': StateSpec('_W1_GENERATION', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_W1_NEGATIVE_CACHE': StateSpec('_W1_NEGATIVE_CACHE', 'clear_per_run', 'worker_private', 'cross_phase'),
    '_W22': StateSpec('_W22', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    '_W25_PERINST': StateSpec('_W25_PERINST', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_W25_PERINST_DEPTHCAP_REFUSED': StateSpec('_W25_PERINST_DEPTHCAP_REFUSED', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_W25_PERINST_DEPTHCAP_REFUSED_SAMPLES': StateSpec('_W25_PERINST_DEPTHCAP_REFUSED_SAMPLES', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_W25_PERINST_SAMPLES': StateSpec('_W25_PERINST_SAMPLES', 'clear_per_run', 'shard_merged', 'cross_phase'),
    '_W27': StateSpec('_W27', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    '_W27_COST': StateSpec('_W27_COST', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    '_W27_DIFF_SAMPLES': StateSpec('_W27_DIFF_SAMPLES', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    '_W27_LIVE': StateSpec('_W27_LIVE', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    '_W27_REROUTE': StateSpec('_W27_REROUTE', 'clear_per_run', 'shard_merged', 'delay_walk'),
    '_W27_UNWOUND': StateSpec('_W27_UNWOUND', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    '_W2_DEEPFIND_CACHE': StateSpec('_W2_DEEPFIND_CACHE', 'clear_per_run', 'worker_private', 'cross_phase'),
    '_W30_ACTIVE': StateSpec('_W30_ACTIVE', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    '_W30_AGG_MEMOS': StateSpec('_W30_AGG_MEMOS', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_W30_CHAIN_CACHE': StateSpec('_W30_CHAIN_CACHE', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_W30_GUARD': StateSpec('_W30_GUARD', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    '_W30_HW': StateSpec('_W30_HW', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    '_W30_LINK_CACHE': StateSpec('_W30_LINK_CACHE', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_W30_XSPAN_CACHE': StateSpec('_W30_XSPAN_CACHE', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_W4_LHS': StateSpec('_W4_LHS', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    '_W4_RHS_ROOT': StateSpec('_W4_RHS_ROOT', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    '_WDUMP_ENDPOINT': StateSpec('_WDUMP_ENDPOINT', 'clear_per_run', 'shard_merged', 'postprocess'),
    '_WDUMP_PARAMS': StateSpec('_WDUMP_PARAMS', 'clear_per_run', 'shard_merged', 'postprocess'),
    '_WDUMP_RECORDS': StateSpec('_WDUMP_RECORDS', 'clear_per_run', 'shard_merged', 'postprocess'),
    '_WHILE_FB_DEPTH': StateSpec('_WHILE_FB_DEPTH', 'reset_per_run', 'worker_private', 'frontend'),
    '_WIDTH_CACHE_REPLAY': StateSpec('_WIDTH_CACHE_REPLAY', 'clear_per_run', 'worker_private', 'delay_walk'),
    '_WIDTH_DEFAULTED_NAMES': StateSpec('_WIDTH_DEFAULTED_NAMES', 'clear_per_run', 'shard_merged', 'delay_walk'),
    '_WIDTH_DIAG': StateSpec('_WIDTH_DIAG', 'clear_per_run', 'shard_merged', 'delay_walk'),
    '_WIDTH_REF_UNATTRIBUTABLE': StateSpec('_WIDTH_REF_UNATTRIBUTABLE', 'clear_per_run', 'shard_merged', 'delay_walk'),
    '_WIDTH_REF_UNATTRIBUTABLE_SAMPLES': StateSpec('_WIDTH_REF_UNATTRIBUTABLE_SAMPLES', 'clear_per_run', 'shard_merged', 'delay_walk'),
})

EXTERNAL_STATE_REGISTRY = MappingProxyType({
    ('ast_loops', '_GEN_NOBLOCK_QUIET'): StateSpec('_GEN_NOBLOCK_QUIET', 'reset_per_run', 'transient_scaffold', 'frontend'),
    ('ast_loops', '_GEN_NOBLOCK_TREES'): StateSpec('_GEN_NOBLOCK_TREES', 'reset_per_run', 'transient_scaffold', 'frontend'),
    ('ast_decl', '_R3_ATOM_DIMS'): StateSpec('_R3_ATOM_DIMS', 'clear_per_run', 'transient_scaffold', 'frontend'),
    ('ast_loops', '_W31_INJECTED'): StateSpec('_W31_INJECTED', 'clear_per_run', 'transient_scaffold', 'frontend'),
    ('ast_loops', '_W31_SYM_BODIES'): StateSpec('_W31_SYM_BODIES', 'clear_per_run', 'worker_private', 'frontend'),
    ('cli_support', '_MOCK_FILE'): StateSpec('_MOCK_FILE', 'reset_per_run', 'transient_scaffold', 'cross_phase'),
    ('cli_support', '_WALK_TAG'): StateSpec('_WALK_TAG', 'reset_per_run', 'transient_scaffold', 'frontend'),
    ('cli_support', '_WALK_TAG_MISS'): StateSpec('_WALK_TAG_MISS', 'reset_per_run', 'transient_scaffold', 'frontend'),
    ('cli_support', '_WALK_TRACE'): StateSpec('_WALK_TRACE', 'reset_per_run', 'transient_scaffold', 'frontend'),
    ('cli_support', '_WALK_TRACE_FH'): StateSpec('_WALK_TRACE_FH', 'reset_per_run', 'transient_scaffold', 'frontend'),
    ('cli_support', '_WALK_TRACE_ON'): StateSpec('_WALK_TRACE_ON', 'reset_per_run', 'transient_scaffold', 'frontend'),
    ('cli_support', '_WALK_TRACE_PATH'): StateSpec('_WALK_TRACE_PATH', 'reset_per_run', 'transient_scaffold', 'frontend'),
    ('delay_scc_prep', '_AGG_SELFTEST_NOT_OUTSIDE'): StateSpec('_AGG_SELFTEST_NOT_OUTSIDE', 'preserve_across_runs', 'shared_readonly', 'delay_walk'),
    ('delay_scc_prep', '_AGG_SELFTEST_OUTSIDE'): StateSpec('_AGG_SELFTEST_OUTSIDE', 'preserve_across_runs', 'shared_readonly', 'delay_walk'),
    ('delay_scc_prep', '_AGG_SELFTEST_SIG'): StateSpec('_AGG_SELFTEST_SIG', 'preserve_across_runs', 'shared_readonly', 'delay_walk'),
    ('delay_memo', '_ACTIVE_SERVICES'): StateSpec('_ACTIVE_SERVICES', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_M2_CNT'): StateSpec('_M2_CNT', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_M2_ENTRY_SITE'): StateSpec('_M2_ENTRY_SITE', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_M2_STACK'): StateSpec('_M2_STACK', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_M3C'): StateSpec('_M3C', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_M3_CL'): StateSpec('_M3_CL', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_M3_COL'): StateSpec('_M3_COL', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_M3_DIFF'): StateSpec('_M3_DIFF', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_M3_EVAL'): StateSpec('_M3_EVAL', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_M3_FIRE'): StateSpec('_M3_FIRE', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_M3_KEYSIG'): StateSpec('_M3_KEYSIG', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_M3_L'): StateSpec('_M3_L', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_M3_RRT'): StateSpec('_M3_RRT', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_M3_STACK'): StateSpec('_M3_STACK', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_M3_STORE'): StateSpec('_M3_STORE', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_M3_SUSP'): StateSpec('_M3_SUSP', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_PERF2A_CHECKED'): StateSpec('_PERF2A_CHECKED', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_PERF2B_RUN'): StateSpec('_PERF2B_RUN', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_PERF2B_TERM'): StateSpec('_PERF2B_TERM', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_W27_COST'): StateSpec('_W27_COST', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_W27_DIFF_KEYS'): StateSpec('_W27_DIFF_KEYS', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_W27_EVAL'): StateSpec('_W27_EVAL', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_W27_LIVE'): StateSpec('_W27_LIVE', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_W27_UNWOUND'): StateSpec('_W27_UNWOUND', 'reset_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_W30_BOOKL'): StateSpec('_W30_BOOKL', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_W30_HW'): StateSpec('_W30_HW', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_W30_IN'): StateSpec('_W30_IN', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_w31', '_W30_LHS'): StateSpec('_W30_LHS', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_w31', '_W30_OPS'): StateSpec('_W30_OPS', 'preserve_across_runs', 'shared_readonly', 'delay_walk'),
    ('delay_w31', '_W30_PI'): StateSpec('_W30_PI', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_w31', '_W30_RR'): StateSpec('_W30_RR', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_memo', '_W30_XSPAN'): StateSpec('_W30_XSPAN', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_w31', '_W31B'): StateSpec('_W31B', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_w31', '_W31B_KEYS'): StateSpec('_W31B_KEYS', 'preserve_across_runs', 'shared_readonly', 'delay_walk'),
    ('delay_w31', '_W31B_MSTACK'): StateSpec('_W31B_MSTACK', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_w31', '_W31C_MUTE'): StateSpec('_W31C_MUTE', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('const_eval', '_W31_CEVAL_BIN'): StateSpec('_W31_CEVAL_BIN', 'preserve_across_runs', 'shared_readonly', 'delay_walk'),
    ('delay_w31', '_W31_DK'): StateSpec('_W31_DK', 'clear_per_run', 'worker_private', 'delay_walk'),
    ('delay_w31', '_W31_DLEAF'): StateSpec('_W31_DLEAF', 'clear_per_run', 'worker_private', 'delay_walk'),
    ('delay_w31', '_W31_DOUT'): StateSpec('_W31_DOUT', 'clear_per_run', 'worker_private', 'delay_walk'),
    ('delay_w31', '_W31_DOUT_STAT'): StateSpec('_W31_DOUT_STAT', 'clear_per_run', 'worker_private', 'delay_walk'),
    ('delay_w31', '_W31_DREAD'): StateSpec('_W31_DREAD', 'clear_per_run', 'worker_private', 'delay_walk'),
    ('delay_w31', '_W31_DSM_REC'): StateSpec('_W31_DSM_REC', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_w31', '_W31_DT'): StateSpec('_W31_DT', 'clear_per_run', 'worker_private', 'delay_walk'),
    ('delay_w31', '_W31_LP_KEYS'): StateSpec('_W31_LP_KEYS', 'preserve_across_runs', 'shared_readonly', 'delay_walk'),
    ('delay_w31', '_W31_OUTSIDE'): StateSpec('_W31_OUTSIDE', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_w31', '_W31_PARKED'): StateSpec('_W31_PARKED', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_w31', '_W31_PM'): StateSpec('_W31_PM', 'clear_per_run', 'worker_private', 'delay_walk'),
    ('delay_w31', '_W31_PS_CHAIN'): StateSpec('_W31_PS_CHAIN', 'clear_per_run', 'worker_private', 'delay_walk'),
    ('delay_w31', '_W31_R2_STAT'): StateSpec('_W31_R2_STAT', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_w31', '_W31_R2_WD'): StateSpec('_W31_R2_WD', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_w31', '_W31_RAN'): StateSpec('_W31_RAN', 'clear_per_run', 'transient_scaffold', 'delay_walk'),
    ('delay_w31', '_W31_SEEDIX'): StateSpec('_W31_SEEDIX', 'clear_per_run', 'worker_private', 'delay_walk'),
    ('delay_w31', '_W31_SG_KR'): StateSpec('_W31_SG_KR', 'clear_per_run', 'worker_private', 'delay_walk'),
    ('delay_w31', '_W31_SG_LEAF'): StateSpec('_W31_SG_LEAF', 'clear_per_run', 'worker_private', 'delay_walk'),
    ('delay_w31', '_W31_SG_OV'): StateSpec('_W31_SG_OV', 'clear_per_run', 'worker_private', 'delay_walk'),
    ('delay_w31', '_W31_SG_REFS'): StateSpec('_W31_SG_REFS', 'clear_per_run', 'worker_private', 'delay_walk'),
    ('delay_w31', '_W31_SIG'): StateSpec('_W31_SIG', 'clear_per_run', 'worker_private', 'delay_walk'),
    ('delay_w31', '_W31_UM_KEYS'): StateSpec('_W31_UM_KEYS', 'preserve_across_runs', 'shared_readonly', 'delay_walk'),
    ('delay_memo', '_W31_WIDE'): StateSpec('_W31_WIDE', 'clear_per_run', 'worker_private', 'delay_walk'),
    ('hierarchy', '_DEEPFIND_BRANCH'): StateSpec('_DEEPFIND_BRANCH', 'clear_per_run', 'worker_private', 'frontend'),
    ('hierarchy', '_DEEPFIND_CENSUS'): StateSpec('_DEEPFIND_CENSUS', 'clear_per_run', 'worker_private', 'frontend'),
})
