"""Layer 0: Central registry and parsers for all LDE_* environment knobs.

Separates SEMANTIC knobs (which can alter delay values or reported endpoints
and therefore contribute to cache provenance fingerprints) from RUNTIME knobs
(performance, tracing, timeouts, and diagnostic dumps, excluded from cache
fingerprints).
"""

from dataclasses import dataclass
from enum import Enum
import hashlib
import logging
import os
from types import MappingProxyType


class KnobKind(Enum):
    SEMANTIC = "semantic"
    RUNTIME = "runtime"


@dataclass(frozen=True, slots=True)
class KnobSpec:
    name: str
    kind: KnobKind
    default: str
    description: str


_RAW_SPECS = (
    # Semantic knobs: affect delay numbers, caps, or reported endpoints.
    KnobSpec("LDE_UNROLL_CAP", KnobKind.SEMANTIC, "1024", "Loop unroll element cap."),
    KnobSpec("LDE_W25_PERINST_OFF", KnobKind.SEMANTIC, "0", "Disable per-instance site occupancy."),
    KnobSpec("LDE_W30_OFF", KnobKind.SEMANTIC, "0", "Disable W30 prefix-tree lowering."),
    KnobSpec("LDE_W31_OFF", KnobKind.SEMANTIC, "0", "Disable all W31 under-count fixes."),
    KnobSpec("LDE_W31_A_OFF", KnobKind.SEMANTIC, "0", "Disable W31 item (a) cap lifting."),
    KnobSpec("LDE_W31_B_OFF", KnobKind.SEMANTIC, "0", "Disable W31 item (b) gen-scope localparams."),
    KnobSpec("LDE_W31_C_OFF", KnobKind.SEMANTIC, "0", "Disable W31 item (c) slice lowering."),
    KnobSpec("LDE_W31_D_OFF", KnobKind.SEMANTIC, "0", "Disable W31 item (d) false LoopBreak removal."),
    KnobSpec("LDE_W31_E_OFF", KnobKind.SEMANTIC, "0", "Disable W31 item (e) depth-memo bookkeeping."),
    KnobSpec("LDE_W31_PS_OFF", KnobKind.SEMANTIC, "0", "Disable W31 port-slice precision."),
    KnobSpec("LDE_W31_UNCAP_MAX", KnobKind.SEMANTIC, "4096", "Structural cap for W31 item (a)."),
    # Runtime knobs: caching, parallelism, timeouts, diagnostics, dumps.
    KnobSpec("LDE_O1_MEMO", KnobKind.RUNTIME, "1", "Enable O1 dependency-tracked memoization."),
    KnobSpec("LDE_O1_TESTED_CAP", KnobKind.RUNTIME, "4096", "Cap on tracked tested keys per frame."),
    KnobSpec("LDE_O1_MEMO_CAP", KnobKind.RUNTIME, "64", "Cap on O1 memo entries per key."),
    KnobSpec("LDE_SCANCACHE_OFF", KnobKind.RUNTIME, "0", "Disable deep-find (body, name) scan cache."),
    KnobSpec("LDE_PERF2A_CHECK", KnobKind.RUNTIME, "0", "Verify PERF-2a E/N memo partition."),
    KnobSpec("LDE_PERF2B_OFF", KnobKind.RUNTIME, "0", "Disable PERF-2b child TESTED aliasing."),
    KnobSpec("LDE_PERF2B_CHECK", KnobKind.RUNTIME, "0", "Verify PERF-2b aliasing invariant."),
    KnobSpec("LDE_W30_AGG_OFF", KnobKind.RUNTIME, "0", "Disable W30 aggregate memo."),
    KnobSpec("LDE_W31_WIDE_CAP", KnobKind.RUNTIME, "262144", "Cap on W31 wide-read cache size."),
    KnobSpec("LDE_TRUNC_ROOTS", KnobKind.RUNTIME, "0", "Log per-terminal depth truncation counts."),
    KnobSpec("LDE_TERMINAL_BUDGET_S", KnobKind.RUNTIME, "600", "Default per-terminal timeout (s)."),
    KnobSpec("LDE_HEARTBEAT_S", KnobKind.RUNTIME, "30", "Default heartbeat log interval (s)."),
    KnobSpec("LDE_TERMINAL_BUDGET_ADAPT", KnobKind.RUNTIME, "0.0", "Adaptive budget multiplier."),
    KnobSpec("LDE_TERMINAL_BUDGET_WARMUP", KnobKind.RUNTIME, "8", "Adaptive budget warmup terminals."),
    KnobSpec("LDE_TERMINAL_BUDGET_FLOOR_S", KnobKind.RUNTIME, "10.0", "Adaptive budget floor (s)."),
    KnobSpec("LDE_MAX_SKIPPED", KnobKind.RUNTIME, "0", "Early-stop max skipped terminals."),
    KnobSpec("LDE_MAX_SKIPPED_FRAC", KnobKind.RUNTIME, "0.0", "Early-stop max skipped fraction."),
    KnobSpec("LDE_WALKER_TRACE", KnobKind.RUNTIME, "", "Optional walker trace output path."),
    KnobSpec("LDE_SURVEY_DUMP", KnobKind.RUNTIME, "", "Optional site survey dump path."),
    KnobSpec("LDE_PARAM_CENSUS_TOP", KnobKind.RUNTIME, "20", "Top-N entries in param census log."),
    KnobSpec("LDE_DEEPFIND_NODISPATCH", KnobKind.RUNTIME, "", "Disable deep-find fast dispatch."),
    KnobSpec("LDE_DEEPFIND_TRACE", KnobKind.RUNTIME, "", "Optional deep-find trace output path."),
    KnobSpec("LDE_PSIG_BODIES_DUMP", KnobKind.RUNTIME, "", "Optional psig bodies dump path."),
    KnobSpec("LDE_PARAMLEAF_DUMP", KnobKind.RUNTIME, "", "Optional param-leaf table dump path."),
    KnobSpec("LDE_P1_XCHECK_BASELINE", KnobKind.RUNTIME, "155", "Expected P1 xcheck baseline count."),
    KnobSpec("LDE_MUX_TRACE", KnobKind.RUNTIME, "", "Optional mux trace target filter."),
    KnobSpec("LDE_WIDTH_DUMP", KnobKind.RUNTIME, "", "Optional width dump output path."),
    KnobSpec("LDE_MISS_DUMP", KnobKind.RUNTIME, "", "Optional lookup-miss dump output path."),
    KnobSpec("LDE_FANOUT_DUMP", KnobKind.RUNTIME, "", "Optional fanout dump output path."),
    KnobSpec("LDE_AGG_DIAG", KnobKind.RUNTIME, "", "Optional aggregate diagnostic path."),
    KnobSpec("LDE_W27_AGREE", KnobKind.RUNTIME, "", "Enable W27 agreement diagnostic."),
    KnobSpec("LDE_W27_PENDING_CAP", KnobKind.RUNTIME, "200000", "Cap on pending W27 park records."),
    KnobSpec("LDE_W27_DIFF_SAMPLES", KnobKind.RUNTIME, "20", "Sample limit for W27 diff logs."),
    KnobSpec("LDE_M2_REGION", KnobKind.RUNTIME, "", "Enable M2 region measurement."),
    KnobSpec("LDE_M3_SHADOW", KnobKind.RUNTIME, "", "Enable M3 shadow memo diagnostic."),
    KnobSpec("LDE_M3_DIFF_SAMPLES", KnobKind.RUNTIME, "20", "Sample limit for M3 diff logs."),
    KnobSpec("LDE_GC_FREEZE", KnobKind.RUNTIME, "1", "Freeze pre-walk frontend objects via gc.freeze() before delay walk."),
    KnobSpec("LDE_WORKERS", KnobKind.RUNTIME, "1", "Linux CoW fork worker count (1 = sequential)."),
)

KNOB_REGISTRY = MappingProxyType({spec.name: spec for spec in _RAW_SPECS})


def _require_registered(name):
    if name not in KNOB_REGISTRY:
        raise KeyError(f"Unregistered LDE knob: {name!r}")


def env_present(name):
    _require_registered(name)
    return name in os.environ


def env_raw(name, default=None):
    _require_registered(name)
    return os.environ.get(name, default)


def env_copy():
    """Return a shallow copy of the process environment for subprocess dispatch."""
    return os.environ.copy()


def env_flag01(name, tag="PERF2A", fallback="checking off"):
    _require_registered(name)
    raw = os.environ.get(name)
    if raw is None or raw in ("", "0"):
        return False
    if raw == "1":
        return True
    logging.getLogger(__name__).warning(
        "[%s] %s=%r is not 0 or 1 -- falling back to the default 0 "
        "(%s)", tag, name, raw, fallback)
    return False


def env_int_cap(name, default):
    _require_registered(name)
    raw = os.environ.get(name)
    if raw is None:
        return default
    try:
        val = int(raw)
        if val < 1:
            raise ValueError(raw)
        return val
    except ValueError:
        logging.getLogger(__name__).warning(
            "[O1-MEMO] %s=%r is not a positive integer -- falling back "
            "to the default %s", name, raw, default)
        return default


def env_float_default(name, default):
    _require_registered(name)
    raw = os.environ.get(name)
    if raw is None:
        return default
    try:
        return float(raw)
    except ValueError:
        logging.getLogger(__name__).warning(
            "[ENV] %s=%r is not a valid float -- falling back to the "
            "default %s", name, raw, default)
        return default


def env_int_default(name, default):
    _require_registered(name)
    raw = os.environ.get(name)
    if raw is None:
        return default
    try:
        return int(raw)
    except ValueError:
        logging.getLogger(__name__).warning(
            "[ENV] %s=%r is not a valid integer -- falling back to the "
            "default %s", name, raw, default)
        return default


# Backward-compatible private aliases.
_env_flag01 = env_flag01
_env_int_cap = env_int_cap
_env_float_default = env_float_default
_env_int_default = env_int_default


# Shared W31 flags evaluated once at import time so Layer 1 (ast_extract)
# and Layer 2 (delay_calc) share the exact same knob values without cycling.
W31_OFF = env_flag01("LDE_W31_OFF", "W31-UNDER", "W31 on")


def _w31_item_on(item):
    return not W31_OFF and not env_flag01(
        "LDE_W31_%s_OFF" % item, "W31-UNDER", "item (%s) on" % item.lower())


W31_A_ON = _w31_item_on("A")
W31_B_ON = _w31_item_on("B")
W31_C_ON = _w31_item_on("C")
W31_E_ON = _w31_item_on("E")
W31_D_ON = _w31_item_on("D")
W31_PS_ON = _w31_item_on("PS")
W31_ANY = W31_A_ON or W31_B_ON or W31_C_ON
W31_DM_ON = not W31_OFF
W31_UNCAP_MAX = env_int_cap("LDE_W31_UNCAP_MAX", 4096)


def semantic_fingerprint(env=None):
    """SHA-256 digest over sorted (name, effective_value) of SEMANTIC knobs only."""
    src_env = os.environ if env is None else env
    h = hashlib.sha256()
    for name in sorted(k for k, v in KNOB_REGISTRY.items() if v.kind is KnobKind.SEMANTIC):
        spec = KNOB_REGISTRY[name]
        val = src_env.get(name, spec.default)
        h.update(f"{name}={val}\n".encode("utf-8"))
    return h.hexdigest()


__all__ = [
    "KnobKind",
    "KnobSpec",
    "KNOB_REGISTRY",
    "env_present",
    "env_raw",
    "env_flag01",
    "env_int_cap",
    "env_float_default",
    "env_int_default",
    "_env_flag01",
    "_env_int_cap",
    "_env_float_default",
    "_env_int_default",
    "W31_OFF",
    "W31_A_ON",
    "W31_B_ON",
    "W31_C_ON",
    "W31_D_ON",
    "W31_E_ON",
    "W31_PS_ON",
    "W31_ANY",
    "W31_DM_ON",
    "W31_UNCAP_MAX",
    "semantic_fingerprint",
]
