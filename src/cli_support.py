"""Move-only split from src/cli.py (Wave A1a)."""

import sys
import argparse
import delay_calc
import fo4_state
import cli_elab
from knobs import (
    env_float_default as _env_float_default, env_int_default as _env_int_default, env_raw,
)
from reporting import _write_report_file
from utils import _build_path_records, _print_path_block, export_report

# W25-D (ledger 47.2 part D): env-as-argparse-default hardening for the
# NEW budget/skip-stop knobs below, following LDE_PARAM_CENSUS_TOP's shape
# (cli.py ~2910) but applied at PARSER-BUILD time rather than at a use site
# -- an argparse `default=float(os.environ.get(...))` expression would
# otherwise raise ValueError and crash the whole run before the logger (or
# even argparse itself) exists, for a mistyped env value. A bad value here
# must fall back LOUD, never crash and never silently mean 0.
def _build_arg_parser():
    """Construct the CLI argument parser. Extracted verbatim from main() so the
    CLI surface lives in one place and main() reads as orchestration."""
    parser = argparse.ArgumentParser(
        description="Hybrid Elaboration-AST LDE (Logic Delay Estimator)",
        epilog=(
            "Offline zero-pyslang subcommands (pass as first argument): "
            "doctor, summary, explain, diff, sta. "
            "Run 'lde <subcommand> --help' for details."
        ),
    )
    parser.add_argument("--version", action="version", version="LDE 0.5.0")
    parser.add_argument("--format", choices=['stdout', 'csv', 'json'], default='stdout')
    parser.add_argument("-o", "--output", default="timing_report.csv")
    parser.add_argument("-v", "--verbose", action="store_true")
    parser.add_argument("--top", help="Explicitly specify the top module")
    parser.add_argument("--terminal-only", action="store_true")
    parser.add_argument("--lint", action="store_true")
    parser.add_argument("--find", type=str, default="", help="Filter output by trace keyword")
    parser.add_argument("--report-dir", type=str, default="", metavar="DIR",
                        help="Directory for the timestamped report file "
                             "(default: current working directory). stdout "
                             "format only; write failure is non-fatal.")
    parser.add_argument("--no-report", action="store_true",
                        help="Do not write the timestamped .rpt report file "
                             "(for CI/batch runs that don't want the artifact); "
                             "stdout is unchanged. Default: the file IS written.")
    parser.add_argument("--hier", type=str, default="", metavar="PATH",
                        help="Analyze a specific instance by hierarchical path "
                             "UNDER --top (the elaboration root). Path is "
                             "relative to --top's body; a leading '<top>.' is "
                             "accepted and stripped. Supports generate arrays "
                             "gen_lbl[i] and gen_ labels. Zero match is a LOUD "
                             "error listing valid candidates. Does not trigger "
                             "autobind (params are bound by the --top elab).")
    parser.add_argument("--endpoint", action="append", default=None, metavar="PATTERN",
                        help="Analyze only endpoints matching this fnmatch pattern "
                             "(repeatable; patterns OR together). Applied to the "
                             "endpoint SET before path enumeration; zero matches is "
                             "a LOUD error listing near-miss candidates. Composes "
                             "with --terminal-only.")
    # FEAT-AB: constrained A->B analysis. --to generalizes the endpoint
    # notion to ANY registered key (an internal signal is a legal target;
    # a terminal target behaves exactly as before). --from additionally
    # constrains the LAUNCH point, so the report is the worst path INSIDE
    # the A->B sub-cone -- the differential-workflow query.
    parser.add_argument("--to", type=str, default="", metavar="KEY",
                        help="FEAT-AB: analyze paths that END at this key "
                             "(any registered signal, not only a terminal). "
                             "Unknown key is a LOUD error with near-miss "
                             "candidates. Mutually exclusive with --endpoint.")
    parser.add_argument("--from", dest="from_key", type=str, default="",
                        metavar="KEY",
                        help="FEAT-AB: analyze only paths that pass THROUGH "
                             "this key, which becomes the launch point at "
                             "arrival 0. Requires --to. If the key is not in "
                             "the target's cone the run fails LOUD.")
    parser.add_argument("--config", type=str, default="",
                        help="Path to JSON config: macro_defines, debug_signals, prune_instance_substrings, debug_module_dump")
    parser.add_argument("--max-paths", type=int, default=25,
                        help="Maximum number of paths to print/include in report (default 25)")
    parser.add_argument("--detail", action="store_true",
                        help="CSV mode: also write a per-stage detail CSV next to the summary")
    parser.add_argument("--am-trace", type=str, default="",
                        help="When set, print every ArtificialMux entry whose lvalue contains "
                             "this substring -- branch count, branch kinds, select kinds. "
                             "Use to diagnose unexpected priority/decoded MUX classification.")
    parser.add_argument("--timeout", type=int, default=0,
                        help="Abort the delay-calculation phase after N seconds and report "
                             "whatever endpoints completed so far (0 = no timeout, default).")
    parser.add_argument("--signal-timeout", type=float,
                        default=float(env_raw("LDE_TERMINAL_BUDGET_S", "600")),
                        help="Per-terminal time budget in seconds. DEFAULT-ON "
                             "(W22): env LDE_TERMINAL_BUDGET_S if set, "
                             "else 600s; 0 = unlimited. Any single endpoint "
                             "exceeding this is aborted with a loud "
                             "[SKIPPED-BUDGET] (+ [BUDGET-CENSUS] at end of run) "
                             "and a TIMEOUT stage; the next endpoint is "
                             "processed and the run exits non-zero (PARTIAL).")
    parser.add_argument("--heartbeat-interval", type=float,
                        default=float(env_raw("LDE_HEARTBEAT_S", "30")),
                        help="Emit a [HEARTBEAT] log line at most once every N "
                             "seconds while a terminal's delay walk is in "
                             "progress, naming the terminal and the W22 route "
                             "counters (default: env LDE_HEARTBEAT_S if set, "
                             "else 30; 0 = disabled).")
    # W25-D (ledger 47.2 part D): ADAPTIVE PER-TERMINAL BUDGET. The estimator
    # is the only side that sees per-terminal wall time as it happens and
    # already recomputes the deadline fresh at the top of every terminal, so
    # it owns the adaptation (see the ledger for why a runner-side two-phase
    # probe was rejected). k=0 (the default) is OFF: the static
    # --signal-timeout/LDE_TERMINAL_BUDGET_S value is used unchanged, exactly
    # as before this wave. Armed (k>0), after --terminal-budget-warmup
    # COMPLETED terminals the per-terminal budget becomes
    # min(--signal-timeout, max(--terminal-budget-floor, k * median of
    # completed terminals' elapsed seconds)) -- adaptation may only LOWER
    # the budget, never raise it, so --signal-timeout/LDE_TERMINAL_BUDGET_S
    # stays the ceiling.
    parser.add_argument("--terminal-budget-adapt", type=float,
                        default=_env_float_default("LDE_TERMINAL_BUDGET_ADAPT", 0.0),
                        help="Adaptive per-terminal budget multiplier k "
                             "(env LDE_TERMINAL_BUDGET_ADAPT; default 0 = "
                             "off, static budget only). When >0, after "
                             "--terminal-budget-warmup completed terminals "
                             "the budget becomes "
                             "min(--signal-timeout, max(--terminal-budget-"
                             "floor, k * median completed elapsed)) -- "
                             "may only lower the budget, never raise it.")
    parser.add_argument("--terminal-budget-warmup", type=int,
                        default=_env_int_default("LDE_TERMINAL_BUDGET_WARMUP", 8),
                        help="Number of COMPLETED terminals required before "
                             "--terminal-budget-adapt may fire (env "
                             "LDE_TERMINAL_BUDGET_WARMUP; default 8). "
                             "Aborted terminals never count toward this: "
                             "sampling them would ratchet the median to the "
                             "budget itself.")
    parser.add_argument("--terminal-budget-floor", type=float,
                        default=_env_float_default("LDE_TERMINAL_BUDGET_FLOOR_S", 10.0),
                        help="Floor in seconds the adaptive budget may never "
                             "go below (env LDE_TERMINAL_BUDGET_FLOOR_S; "
                             "default 10).")
    # W25-D: EARLY NAMED STOP. Distinct from the global --timeout / per-
    # terminal --signal-timeout machinery: this stops the WHOLE RUN, loud
    # and named, once too many terminals have been individually skipped on
    # budget -- rather than burning the remaining wall on terminals that are
    # very likely to skip too (field: 76/126 = 60.3% skipped on the fixed
    # 120s budget that motivated this wave). Both default to 0 (off); when
    # BOTH are set the run stops at whichever threshold is reached first.
    parser.add_argument("--max-skipped", type=int,
                        default=_env_int_default("LDE_MAX_SKIPPED", 0),
                        help="Absolute count of [SKIPPED-BUDGET] terminals "
                             "after which the run stops early, LOUD, with "
                             "reason 'skip-threshold' (env LDE_MAX_SKIPPED; "
                             "default 0 = off).")
    parser.add_argument("--max-skipped-frac", type=float,
                        default=_env_float_default("LDE_MAX_SKIPPED_FRAC", 0.0),
                        help="Fraction (0.0-1.0) of terminals STARTED so far "
                             "that may be [SKIPPED-BUDGET] before the run "
                             "stops early (env LDE_MAX_SKIPPED_FRAC; "
                             "default 0.0 = off). Evaluated only once at "
                             "least one terminal has completed or skipped, "
                             "so a 1-of-1 skip on a debug run does not "
                             "trivially trip a small fraction.")
    # ------------------------------------------------------------------
    # W26-A (ledger 48.1): SHARD PARALLELISM.
    # The premise is a proof this project already has twice: 424 module
    # tops (46.4) and 434 (47.3) are byte-identical with the O1 memo on and
    # off, so no terminal's RESULT depends on state another terminal built.
    # Terminals are therefore independent and may be billed in separate
    # processes -- but ONLY if the merge is exact, which is why the merge
    # process rebuilds the report through the SINGLE existing assembly path
    # rather than stitching text: see the --shard-merge block below.
    parser.add_argument("--shard", default="", metavar="I/N",
                        help="Bill only shard I of N of the terminal list "
                             "(1 <= I <= N), striding the list so the shards "
                             "interleave rather than take contiguous blocks. "
                             "Numerically neutral by construction: the split "
                             "happens AFTER every endpoint filter, so each "
                             "shard sees the same canonical root order. Pair "
                             "with --shard-out; merge with --shard-merge.")
    parser.add_argument("--shard-out", default="", metavar="PATH",
                        help="Write this shard's per-endpoint results (and "
                             "the census DELTA its terminals produced) to "
                             "PATH as JSON and EXIT WITHOUT REPORTING. "
                             "Requires --shard.")
    parser.add_argument("--shard-merge", default="", metavar="PATHS",
                        help="Comma-separated shard files written by "
                             "--shard-out. Bills NO terminals of its own: "
                             "loads every shard's results, replays them in "
                             "the canonical root order (so ties sort exactly "
                             "as they do unsharded) and produces ONE report. "
                             "Refuses a set of shards that is not a complete, "
                             "non-overlapping 1..N cover.")
    parser.add_argument("--slow-threshold", type=float, default=1.0,
                        help="Log [SLOW] for any terminal whose delay calculation takes longer "
                             "than this many seconds (default 1.0).")
    parser.add_argument("--progress-every", type=int, default=50,
                        help="Emit [PROGRESS] log every N terminals processed (default 50).")
    parser.add_argument("--profile", type=int, default=0, metavar="N",
                        help="Run cProfile on the first N terminals and print the top 25 "
                             "cumulative entries to stderr. Use to locate hot helpers when "
                             "calculate_tree_delay times appear inflated. 0 = off (default).")
    parser.add_argument("--hotspot", type=float, default=0.0, metavar="SEC",
                        help="When >0, emit [HOTSPOT] line for any single helper call "
                             "(_node_width, get_bit_width_from_elaborator, _node_is_const_subtree, "
                             "_is_parameter_name, _operand_snippet) that exceeds SEC seconds. "
                             "Adds per-call wall-clock probe -- only enable when diagnosing.")
    parser.add_argument("--check-leaf", type=str, default="", metavar="NAMES",
                        help="Comma-separated list of leaf names; after building the "
                             "global param-leaf set, print [LEAF] name -> True/False for "
                             "each. Use to diagnose 'genvar showing as runtime' issues.")
    parser.add_argument("--dump-genvars", action="store_true",
                        help="Print every Genvar symbol found by the visitor "
                             "(with hierarchical path) and the total count. Use "
                             "to verify which genvars the walker is reaching.")
    parser.add_argument("--cache", type=str, default="", metavar="PATH",
                        help="Path to seekable incremental cache file "
                             "(Tier-1 warm hit and Tier-3 incremental recompute).")
    parser.add_argument("--cache-readonly", action="store_true",
                        help="Read cache if valid, never write or replace it.")
    parser.add_argument("--no-cache", action="store_true",
                        help="Disable reading and writing the cache even if --cache is given.")
    parser.add_argument("--workers", type=int, default=_env_int_default("LDE_WORKERS", 1),
                        metavar="N",
                        help="Linux CoW fork worker count using Union-Find affinity clustering "
                             "and LPT scheduling (default 1 = sequential; falls back to sequential "
                             "when fork is unsafe).")
    return parser


_CACHE_BYPASS_KNOBS = (
    "LDE_WIDTH_DUMP",
    "LDE_MISS_DUMP",
    "LDE_FANOUT_DUMP",
    "LDE_AGG_DIAG",
    "LDE_WALKER_TRACE",
    "LDE_SURVEY_DUMP",
    "LDE_PSIG_BODIES_DUMP",
    "LDE_PARAMLEAF_DUMP",
    "LDE_DEEPFIND_TRACE",
    "LDE_MUX_TRACE",
    "LDE_W27_AGREE",
    "LDE_M2_REGION",
    "LDE_M3_SHADOW",
    "LDE_PERF2A_CHECK",
    "LDE_PERF2B_CHECK",
    "LDE_TRUNC_ROOTS",
)


def _cache_bypass_reason(args, cfg=None):
    """Return a short reason string if caching must be bypassed, else empty string."""
    for flag, val in (
        ("--shard", args.shard),
        ("--shard-out", args.shard_out),
        ("--shard-merge", args.shard_merge),
        ("--workers", getattr(args, "workers", 1) > 1),
        ("--lint", args.lint),
        ("--am-trace", args.am_trace),
        ("--check-leaf", args.check_leaf),
        ("--dump-genvars", args.dump_genvars),
        ("--profile", args.profile > 0),
        ("--hotspot", args.hotspot > 0.0),
    ):
        if val:
            return flag
    if cfg and cfg.get("debug_signals"):
        return "debug_signals"
    for kname in _CACHE_BYPASS_KNOBS:
        raw = env_raw(kname, "")
        if raw and raw != "0":
            return kname
    return ""


def _near_miss_candidates(pool, patterns, cap=15):
    """Ranked-by-nothing-but-useful near-miss list for an unknown key (the
    GT-key episode's legacy): substring / leaf-stem / prefix hits against
    the live key pool, alphabetical, capped. Returns (shown, had_hits) --
    on zero hits the caller says so and shows the first `cap` keys, which
    is what tells a user their whole prefix is wrong rather than one name.
    Factored out of the --endpoint block so FEAT-AB reuses it VERBATIM;
    the emitted text for the endpoint path is unchanged."""
    cands = set()
    for p in patterns:
        core = p.strip("*?[]!")
        if not core:
            continue
        stem = core.split(".")[-1].split("[")[0]
        for s in pool:
            if core in s or (stem and stem in s) or s.startswith(core):
                cands.add(s)
    return (sorted(cands)[:cap] if cands else sorted(pool)[:cap]), bool(cands)


def _resolve_featab_key(key, pool, flag, logger):
    """FEAT-AB name resolution: exact registered key first, then a unique
    fnmatch glob. Ambiguity and misses are LOUD (never a silent pick), and
    a miss carries the near-miss candidates."""
    import fnmatch as _fn      # module-scope helper: cli imports fnmatch
    if key in pool:            # inside _main_impl, not at module level
        return key
    hits = sorted(s for s in pool if _fn.fnmatchcase(s, key))
    if len(hits) == 1:
        return hits[0]
    if len(hits) > 1:
        logger.error("[featab] %s %r is AMBIGUOUS -- %d keys match: %s%s. "
                     "Give an exact key.", flag, key, len(hits), hits[:15],
                     " ..." if len(hits) > 15 else "")
        sys.exit(1)
    shown, had = _near_miss_candidates(pool, [key])
    logger.error("[featab] %s %r is not a registered key (%d keys in the "
                 "map) -- refusing to guess. Near-miss candidates: %s%s",
                 flag, key, len(pool), shown,
                 "" if had else " (no substring/prefix hits; first keys shown)")
    sys.exit(1)


def _is_terminal_signal(sname, top_name, port_map):
    """True if `sname` is a report endpoint: an FF D-pin (`*_dpin`) or a top
    output/inout port (indexed top outputs match by their pre-bracket leaf --
    Bug X S2.3). Extracted from main() (step 9) so it's a testable module fn."""
    if sname.endswith("_dpin"): return True
    if top_name in port_map:
        prefix = f"{top_name}."
        if sname.startswith(prefix):
            leaf = sname[len(prefix):]
            b = leaf.find('[')
            if b >= 0:
                leaf = leaf[:b]
            if port_map[top_name].get(leaf, "") in ("output", "inout"):
                return True
    return False


def _path_text(p):
    """Flattened endpoint + per-stage signal/operator text for the --find filter."""
    return p["endpoint"] + " " + " ".join(st.get("signal", "") + " " + st.get("operator", "") for st in p["stages"])


# ---------------------------------------------------------------------------
# C1b (ledger 49.8): member classification in the two cli.py scope walkers.
#
# Both walkers used to classify EVERY member with `str(getattr(m,'kind',''))`
# + substring tests. On pyslang 11.0.0 `Symbol.kind` is a BASE-class pybind
# property read through a DERIVED wrapper and costs ~10.2 us per member;
# `type(m)` is 9-27 ns. A member's kind string is a property of its WRAPPER
# CLASS, so the substring cascade's verdict is a pure function of `type(m)`
# and can be memoised per type.
#
# The tag is EXACTLY the branch the cascade takes, in the cascade's own order
# -- the order is load-bearing, because 'Instance' is a substring of
# 'InstanceArray' and 'GenerateBlock' of 'GenerateBlockArray'. The five
# classes the walkers care about are seeded so the common design pays no
# string at all; any OTHER type is classified ONCE by running the original
# cascade on its kind string and is then cached, so an unseeded type costs
# one string read per RUN per TYPE (counted in _WALK_TAG_MISS and reported on
# the survey's [PROFILE] line), never one per member.
_WALK_TAG = fo4_state.external_state_var("cli_support", "_WALK_TAG", dict, "reset_per_run", "transient_scaffold", "frontend")


_WALK_TAG_MISS = fo4_state.external_state_var("cli_support", "_WALK_TAG_MISS", lambda: [0], "reset_per_run", "transient_scaffold", "frontend")


def _walk_tag(m):
    """'uninst' / 'instarray' / 'genarray' / 'genblock' / '' for one member,
    identical to the `str(getattr(m,'kind',''))` substring cascade both
    walkers used before."""
    t = type(m)
    tag = _WALK_TAG.get(t)
    if tag is None:
        _WALK_TAG_MISS[0] += 1
        mkind = str(getattr(m, 'kind', ''))
        if 'Uninstantiated' in mkind:
            tag = 'uninst'
        elif 'InstanceArray' in mkind:
            tag = 'instarray'
        elif 'Generate' in mkind:
            tag = 'genarray' if 'GenerateBlockArray' in mkind else 'genblock'
        else:
            tag = ''
        _WALK_TAG[t] = tag
    return tag


def _walk_tag_seed():
    """Seed the type table from the pyslang classes so the hot designs never
    run the string cascade. getattr-guarded: a build missing one of these
    classes just takes the one-per-type fall-through in _walk_tag."""
    pyslang = cli_elab._load_pyslang()
    _ast = getattr(pyslang, 'ast', None)
    for _cls, _tag in (('UninstantiatedDefSymbol', 'uninst'),
                       ('InstanceArraySymbol', 'instarray'),
                       ('GenerateBlockArraySymbol', 'genarray'),
                       ('GenerateBlockSymbol', 'genblock'),
                       ('InstanceSymbol', '')):
        _c = getattr(_ast, _cls, None) if _ast is not None else None
        if _c is not None:
            _WALK_TAG[_c] = _tag


# LDE_WALKER_TRACE=<path>: per-object BRANCH-TAKEN log from both scope
# walkers, the direct witness that type dispatch reproduces the substring
# cascade object for object. Inert (and zero-cost: one list truthiness test
# per member) when the env var is unset.
# Worker B (ledger 49.24): this was an unbounded in-memory list -- on a
# gred-sized design ~1M strings before a single write, and a real design
# would be worse. It is now a streamed file handle opened when the knob is
# armed; the list API below is kept so the three append sites are
# unchanged in shape.
def _reset_walk_trace_fh(v):
    fh = v[0]
    if fh is not None:
        try:
            fh.close()
        finally:
            v[0] = None


def _reset_walk_trace_sink(v):
    del v[:]
    v.written = 0


_WALK_TRACE_FH = fo4_state.external_state_var("cli_support", "_WALK_TRACE_FH", lambda: [None], "reset_per_run", "transient_scaffold", "frontend", reset_fn=_reset_walk_trace_fh)


_WALK_TRACE_ON = fo4_state.external_state_var("cli_support", "_WALK_TRACE_ON", lambda: [False], "reset_per_run", "transient_scaffold", "frontend")


_WALK_TRACE_PATH = fo4_state.external_state_var("cli_support", "_WALK_TRACE_PATH", lambda: [""], "reset_per_run", "transient_scaffold", "frontend")


class _WalkTraceSink(list):
    """append() writes the line straight to the armed file; nothing is
    retained. `del sink[:]` and len() keep working for the arming code.

    `written` counts the records that actually reached the file (ledger 49.36
    defect 1): the streamed sink never grows, so the [WALKER-TRACE] line's
    len() was pinned at 0 while the file held every record."""
    __slots__ = ("written",)

    def __init__(self):
        list.__init__(self)
        self.written = 0

    def append(self, line):
        _fh = _WALK_TRACE_FH[0]
        if _fh is not None:
            _fh.write(line)
            _fh.write("\n")
            self.written += 1


_WALK_TRACE = fo4_state.external_state_var("cli_support", "_WALK_TRACE", _WalkTraceSink, "reset_per_run", "transient_scaffold", "frontend", reset_fn=_reset_walk_trace_sink)


def _walk_trace_dump():
    """Flush and close the armed trace file and return the path it was
    actually written to. The path is fixed when the file is opened, so the
    caller reports THAT rather than re-reading the env var (ledger 49.36
    defect 1: the old `path` argument was accepted and then ignored)."""
    _fh = _WALK_TRACE_FH[0]
    if _fh is not None:
        _fh.flush()
        _fh.close()
        _WALK_TRACE_FH[0] = None
    return _WALK_TRACE_PATH[0]


# M6: --config macro-defines temp-file handle; cleaned by main()'s finally on
# every exit path (normal return, sys.exit, exception).
_MOCK_FILE = fo4_state.external_state_var("cli_support", "_MOCK_FILE", lambda: [None], "reset_per_run", "transient_scaffold", "cross_phase")


def _build_filtered_report(
    temp_delays, args, top_name, port_map, logger,
    global_signal_map=None, _timed_out_roots=None,
    _ep_note=None, _ab_note=None, _capped_taint_by_root=None,
    emit_xcheck=True,
):
    """Build final_delays, filter/rank paths, update diagnostics, and compute cap notes."""
    _to_roots = _timed_out_roots if _timed_out_roots is not None else set()
    _ct_by_root = _capped_taint_by_root if _capped_taint_by_root is not None else {}
    final_delays = {}
    for signal_name, (comb_delay, stages) in temp_delays.items():
        is_dpin = signal_name.endswith("_dpin")
        is_terminal = _is_terminal_signal(signal_name, top_name, port_map)
        _start_sig = stages[0].get("signal", "") if stages else ""
        _stop_meta = (stages[0].get("_stop") or {}) if stages else {}
        _scls = _stop_meta.get("cls")
        if _scls is None:
            _op0 = stages[0].get("operator", "") if stages else ""
            _scls = {"Const/Param": "CONST", "Empty": "CONST",
                     "LoopBreak": "LOOPBRK"}.get(_op0, "TRUNCATION")
        _launch = is_terminal and _scls == "QPIN"
        if is_terminal and emit_xcheck and global_signal_map is not None:
            if signal_name in _to_roots:
                fo4_state._DIAG_XCHECK["budget_artefact"] += 1
                fo4_state._DIAG_XCHECK["budget_samples"].append(
                    (signal_name, _start_sig, _scls))
                _old_probe = None
            else:
                _old_probe = delay_calc._p1_is_ff_q(_start_sig, global_signal_map)
            if _old_probe is not None and _old_probe != _launch:
                fo4_state._DIAG_XCHECK["count"] += 1
                fo4_state._DIAG_XCHECK["samples"].append(
                    (signal_name, _start_sig, _scls, _old_probe))
                if _old_probe and not _launch:
                    fo4_state._DIAG_XCHECK["under"] += 1
                    fo4_state._DIAG_XCHECK["under_samples"].append(
                        (signal_name, _start_sig, _scls, _old_probe))
                    logger.warning(
                        "[P1-XCHECK][UNDER] launch DROPPED at %s: the walk"
                        " stopped with stop_class=%s (no launch billed) but"
                        " the legacy flop-Q probe resolves startpoint %r as"
                        " a register Q -- if the probe is right this path"
                        " is UNDER-billed by %.1f FO4 (walk verdict billed)",
                        signal_name, _scls, _start_sig, fo4_state.FF_LAUNCH)
                else:
                    fo4_state._DIAG_XCHECK["benign"] += 1
        _capture = is_dpin
        ff_split = ((fo4_state.FF_LAUNCH if _launch else 0.0)
                    + (fo4_state.FF_SETUP if _capture else 0.0))
        total_delay = comb_delay + ff_split
        final_delays[signal_name] = {
            "comb_delay": comb_delay,
            "total_delay": total_delay,
            "stages": stages,
            "is_terminal": is_terminal,
            "ff_split": ff_split,
            "ff_launch": _launch,
            "ff_capture": _capture,
        }

    paths = _build_path_records(final_delays)
    filtered = []
    zero_comb_filtered = 0
    _p3_excluded = []
    for p in paths:
        if p["comb_fo4"] <= 0 and p["endpoint"] not in _to_roots:
            if args.endpoint or args.to:
                p["zero_comb"] = True
            else:
                zero_comb_filtered += 1
                continue
        if args.terminal_only and not p["is_terminal"]:
            continue
        if args.find and args.find not in _path_text(p):
            if args.endpoint:
                _p3_excluded.append((p["endpoint"], f"--find {args.find!r} mismatch"))
            continue
        filtered.append(p)
        if not args.find and len(filtered) >= args.max_paths:
            if args.endpoint:
                for _rest in paths[paths.index(p) + 1:]:
                    _p3_excluded.append((_rest["endpoint"], "below --max-paths cap"))
            break
    if _to_roots:
        _in_report = {p["endpoint"] for p in filtered}
        for p in paths:
            if (p["endpoint"] in _to_roots
                    and p["endpoint"] not in _in_report
                    and not (args.terminal_only and not p["is_terminal"])):
                filtered.append(p)

    if args.endpoint and _ep_note is not None and _ep_note[1] > 0 and not filtered:
        if not _p3_excluded:
            _p3_excluded = [(r, "not in the computed path set") for r in
                            sorted({p["endpoint"] for p in paths})[:15]] or \
                           [("(unknown)", "no path records built")]
        logger.warning(f"[endpoint] {_ep_note[1]} endpoint(s) matched the "
                       f"filter but 0 survived to the report:")
        for _ep, _why in _p3_excluded[:15]:
            logger.warning(f"[endpoint]   {_ep}: {_why}")
        logger.error("[endpoint] selected endpoints were all filtered out -- "
                     "refusing to produce an empty report (exit non-zero)")
        sys.exit(1)

    fo4_state._DIAG_P1_SPLIT[0] = sum(
        1 for p in filtered if p["endpoint"] not in _to_roots
        and final_delays.get(p["endpoint"], {}).get("ff_launch"))
    fo4_state._DIAG_P1_SPLIT[1] = sum(
        1 for p in filtered if p["endpoint"] not in _to_roots
        and final_delays.get(p["endpoint"], {}).get("ff_capture"))
    fo4_state._DIAG_P1_SPLIT[2] = sum(
        1 for p in filtered if p["endpoint"] not in _to_roots)

    for p in filtered:
        _st0 = (p["stages"][0] if p.get("stages") else {}) or {}
        _sm = _st0.get("_stop") or {}
        _cls = _sm.get("cls")
        if _cls is None:
            _cls = {"Const/Param": "CONST", "Empty": "CONST",
                    "LoopBreak": "LOOPBRK"}.get(_st0.get("operator", ""),
                                                "TRUNCATION")
        if p["endpoint"] in _to_roots:
            _cls = "budget-aborted"
        _key = "QPIN-reanchored" if (_cls == "QPIN" and _sm.get("reanchored")) \
            else _cls
        fo4_state._DIAG_STOPCLASS["counts"][_key] = \
            fo4_state._DIAG_STOPCLASS["counts"].get(_key, 0) + 1
        _samp = fo4_state._DIAG_STOPCLASS["samples"].setdefault(_key, [])
        if len(_samp) < 5:
            _entry = (p["endpoint"], _st0.get("signal", ""))
            if _cls == "TRUNCATION" and _sm.get("ladder_cls") not in (None, "OTHER"):
                _entry = _entry + ("ladder_cls=" + str(_sm.get("ladder_cls")),)
            _samp.append(_entry)
        if _cls == "LOOPBRK":
            p["_loopbrk"] = True
            fo4_state._DIAG_LOOPBRK["count"] += 1
            if len(fo4_state._DIAG_LOOPBRK["samples"]) < 5:
                fo4_state._DIAG_LOOPBRK["samples"].append(
                    (p["endpoint"], _sm.get("raw", "?"),
                     _st0.get("signal", ""), _sm.get("line", "?")))
        if _cls == "CONST" and p.get("is_terminal"):
            fo4_state._DIAG_CONST_START["count"] += 1
            if len(fo4_state._DIAG_CONST_START["samples"]) < 5:
                fo4_state._DIAG_CONST_START["samples"].append(
                    (p["endpoint"], _st0.get("signal", "")))
            logger.warning(
                "[CONST-START] terminal path (endpoint %s) starts at constant "
                "%r with no non-const operand to re-anchor to -- billed "
                "conservatively at setup-only (1.5); check the cone.",
                p["endpoint"], _st0.get("signal", ""))
    logger.info("[DIAG] %d endpoints with comb<=0 filtered", zero_comb_filtered)

    for new_rank, p in enumerate(filtered, start=1):
        p["rank"] = new_rank

    _capped_report_note = None
    _capped_report_sites = set()
    _capped_hit_paths = []
    for p in filtered:
        _ep = p.get("endpoint", "")
        _p_sites = set()
        _stamp_site = None
        for st in p.get("stages", []):
            _cs = st.get("_capped")
            if _cs:
                _p_sites.add(_cs)
                if _stamp_site is None:
                    _stamp_site = _cs
        if _stamp_site is not None:
            _capped_report_sites.add(_stamp_site)
            _capped_hit_paths.append((_ep, _stamp_site, "stamp"))
        _taint = _ct_by_root.get(_ep)
        if _taint:
            for _site in sorted(_taint):
                _p_sites.add(_site)
                if _site == _stamp_site:
                    continue
                _capped_report_sites.add(_site)
                _capped_hit_paths.append((_ep, _site, "taint"))
        if _p_sites:
            p["capped"] = True
            p["capped_sites"] = sorted(_p_sites)
    if _capped_report_sites:
        _k_capped = len(_capped_hit_paths)
        fo4_state._RUN_FAILURES.append("unroll-cap-in-report")
        _mech_detail = ", ".join(
            f"{ep}:{site}({mech})" for ep, site, mech in _capped_hit_paths)
        logger.error(
            "[UNROLL-CAP-IN-REPORT] %d reported path(s) carry a capped-loop "
            "stage: %s -- %s", _k_capped,
            ", ".join(sorted(_capped_report_sites)), _mech_detail)
        _capped_report_note = (
            f"{_k_capped} reported path(s) carry an [UNROLL-CAP] stage "
            f"from {', '.join(sorted(_capped_report_sites))}")
    return final_delays, filtered, _capped_report_sites, _capped_report_note


def _write_filtered_report(
    filtered, args, top_name, logger,
    _timed_out_roots=None, _ep_note=None, _ab_note=None,
    _capped_report_note=None, _not_attempted_roots=None,
):
    """Emit report via CSV/JSON export or identical stdout + optional timestamped .rpt file."""
    if args.format in ('csv', 'json'):
        export_report(filtered, args.format, args.output, top_name, logger, detail=args.detail)
        return

    def _emit_report():
        bar = "=" * 80
        _units_line = ("Units: LDE = pre-synthesis logic-delay estimate "
                       "(FO4-calibrated). NOT comparable to post-synthesis "
                       "timing or logic-level reports.")
        print(f"\n{bar}\nLDE (Logic Delay Estimator) -- Report for: {top_name}\n{bar}")
        print(_units_line)
        print(f"FF Launch: {fo4_state.FF_LAUNCH} LDE | FF Setup: {fo4_state.FF_SETUP} LDE | Total Overhead: {fo4_state.FF_TOTAL_OVERHEAD} LDE")
        print(f"Paths reported: {len(filtered)} (use --max-paths N to change, --terminal-only for FF/output endpoints only)")
        _n_loopbrk = sum(1 for _p in filtered if _p.get("_loopbrk"))
        if _n_loopbrk:
            print(f"!!! WARNING: {_n_loopbrk} path(s) start at broken "
                  f"combinational loops -- storage/loop semantics suspect. "
                  f"Their startpoints are 0-cost loop cuts, NOT real launch "
                  f"points; see [DIAG] [LOOPBRK] for the cut sites.")
        if _ep_note is not None:
            print(f"Endpoint filter: {_ep_note[0]} -- {_ep_note[1]}/{_ep_note[2]} endpoint(s) analyzed")
        if _ab_note is not None:
            print(f"CONSTRAINED A->B  FROM={_ab_note[0] or '(any launch)'}"
                  f"  TO={_ab_note[1]}")
            print("  (worst path INSIDE this sub-cone -- NOT the module "
                  "worst path; absolute values still governed by the "
                  "accuracy ledger in README.md)")
        print(bar + "\n")
        for p in filtered:
            _print_path_block(p)
        if filtered:
            worst = filtered[0]
            print(bar)
            print(f"Summary: {len(filtered)} paths reported | Worst: {worst['total_fo4']} LDE ({worst['endpoint']})")
            print(_units_line)
            print(bar)
        else:
            print("(no paths matched filters)")

    _emit_report()
    if not args.no_report:
        try:
            import io as _io
            import contextlib as _ctxlib
            _rpt_buf = _io.StringIO()
            with _ctxlib.redirect_stdout(_rpt_buf):
                _emit_report()
            _write_report_file(_rpt_buf.getvalue(), args, top_name, logger,
                               skipped_roots=_timed_out_roots or set(),
                               capped_note=_capped_report_note,
                               not_attempted=_not_attempted_roots or [])
        except Exception as _rpt_e:
            logger.error(f"[report] could not write report file: {_rpt_e} "
                         f"(stdout report is authoritative)")
