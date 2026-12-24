"""Layer 0: Generic report_timing streaming parser and SDFF-aware netlist level analyzer.

Zero external dependencies (stdlib only), zero mutable module globals.
"""

from dataclasses import dataclass
import gzip
import json
import math
import os
import re
from types import MappingProxyType
import zlib

TIME_TO_NS = MappingProxyType({
    "fs": 1e-6,
    "ps": 1e-3,
    "ns": 1.0,
    "us": 1e3,
    "ms": 1e6,
    "s": 1e9,
})

CAP_TO_FF = MappingProxyType({
    "ff": 1.0,
    "pf": 1e3,
    "nf": 1e6,
    "uf": 1e9,
})

_NON_SETUP_TYPES = frozenset({
    "min",
    "hold",
    "removal",
    "recovery",
    "min_pulse_width",
    "min_period",
    "min_delay",
})

_BUF_INV_RE = re.compile(
    r"^(?:CLK)?(?:BUF|INV|NBUF|TBUF|DLY|DEL)(?:_|[0-9]|$)|^\$_(?:BUF|NOT)_$"
)
_KV_UNIT_RE = re.compile(
    r"^\s*(Time\s+Unit|Capacitance\s+Unit|timescale)\s*[:=]\s*([0-9.eE+-]+|[+-]?(?:nan|inf(?:inity)?)(?=\s|$|[fpnum]?s\b|[fpnu]F\b))?\s*([a-zA-Z]+)?",
    re.IGNORECASE,
)
_HEADER_RE = re.compile(
    r"^\s*(Startpoint|Endpoint|Path\s+Group|Path\s+Type|Scenario|View|Corner|Analysis\s+View)\s*:\s*(.+?)\s*$",
    re.IGNORECASE,
)
_ARRIVAL_RE = re.compile(
    r"^\s*data\s+arrival\s+time\s+([+-]?(?:[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?|(?:nan|inf(?:inity)?)))(?:\s*([fpnum]?s))?(?:\s|$)",
    re.IGNORECASE,
)
_REQUIRED_RE = re.compile(
    r"^\s*data\s+required\s+time\s+([+-]?(?:[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?|(?:nan|inf(?:inity)?)))(?:\s*([fpnum]?s))?(?:\s|$)",
    re.IGNORECASE,
)
_SLACK_RE = re.compile(
    r"^\s*slack\s*(?:\([^)]*\))?\s+([+-]?(?:[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?|(?:nan|inf(?:inity)?)))(?:\s*([fpnum]?s))?(?:\s|$)",
    re.IGNORECASE,
)
_OPENSTA_ARRIVAL_RE = re.compile(
    r"^\s*([+-]?(?:[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?|(?:nan|inf(?:inity)?)))(?:\s*([fpnum]?s))?\s+data\s+arrival\s+time(?:\s|$)",
    re.IGNORECASE,
)
_OPENSTA_REQUIRED_RE = re.compile(
    r"^\s*([+-]?(?:[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?|(?:nan|inf(?:inity)?)))(?:\s*([fpnum]?s))?\s+data\s+required\s+time(?:\s|$)",
    re.IGNORECASE,
)
_OPENSTA_SLACK_RE = re.compile(
    r"^\s*([+-]?(?:[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?|(?:nan|inf(?:inity)?)))(?:\s*([fpnum]?s))?\s+slack(?:\s*\([^)]*\))?(?:\s|$)",
    re.IGNORECASE,
)
_OPENSTA_POINT_RE = re.compile(
    r"^\s*((?:[+-]?(?:[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?|(?:nan|inf(?:inity)?))(?:[fpnum]?s|[fpnu]?F)?\s+)+)([v^rfRF]\s+)?(\S+)\s+\(([^)]+)\)(?:\s+(?:<-|[HL&*@]|\([rf]\)))*\s*$",
    re.IGNORECASE,
)
_BARE_PORT_LINE_RE = re.compile(
    r"^\s*\S+\s+\((?:net|in|out|input|output)\)\s*$",
    re.IGNORECASE,
)
_UNCONSTRAINED_RE = re.compile(
    r"^\s*\(?\s*path\s+is\s+unconstrained\s*\)?\s*$",
    re.IGNORECASE,
)
_OPENSTA_SKIP_DESC_RE = re.compile(
    r"^\s*(?:[+-]?(?:[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?)\s+)+(?:clock\s+|library\s+|input\s+external|output\s+external|time\s+given|max_delay)",
    re.IGNORECASE,
)
_POINT_RE = re.compile(
    r"^\s*(\S+)\s+\(([^)\s]+)\)\s+(.*)$"
)
_CONT_RE = re.compile(
    r"^\s*\(([^)\s]+)\)\s+(.*)$"
)
_NUM_TOK_RE = re.compile(
    r"^([+-]?(?:[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?|nan|inf(?:inity)?))([fpnum]?s|[fpnu]?F)?$",
    re.IGNORECASE,
)
_CAP_TOK_RE = re.compile(
    r"^([+-]?(?:[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?|nan|inf(?:inity)?))([fpnu]F)$",
    re.IGNORECASE,
)
_FF_TYPE_RE = re.compile(r"SDFF|DFF|FLOP|LATCH|ICG|CLKGATE", re.IGNORECASE)
_IN_PORT_TAG_RE = re.compile(r"^\((?:in|input\s+port|clock\s+source|net)\)$", re.IGNORECASE)
_OUT_PORT_TAG_RE = re.compile(r"^\((?:out|output\s+port)\)$", re.IGNORECASE)
_PIN_WRAP_RE = re.compile(r"^\s*([A-Za-z_\\][^\s()]*)\s*$")
_SKIP_ROW_PREFIXES = (
    "Point",
    "---",
    "===",
    "clock ",
    "library ",
    "output external",
    "input external",
    "time given",
    "max_delay",
)
_NON_SETUP_GROUP_WORDS = ("hold", "removal", "recovery", "min_pulse", "min_period")
_CLOCK_GATE_WORDS = ("icg", "clock_gating", "clkgate", "gated_clock", "cgate")
_MEM_WORDS = ("sram", "mem", "memory", "rf_", "regfile", "macro")


class STAParseError(RuntimeError):
    """Raised when a timing report or netlist JSON cannot be parsed safely."""


@dataclass(slots=True)
class STAStage:
    pin: str
    cell_type: str
    incr_ns: float
    arrival_ns: float
    cap_ff: float | None = None
    edge: str = ""
    is_buf_inv: bool = False


@dataclass(slots=True)
class STAPath:
    startpoint: str
    endpoint: str
    path_group: str
    canonical_group: str
    path_type: str
    view: str
    launch_clk_q_ns: float
    comb_delay_ns: float
    data_arrival_ns: float
    data_required_ns: float | None
    slack_ns: float | None
    raw_levels: int
    func_levels: int
    is_clock_gating: bool
    stages: tuple


@dataclass(slots=True)
class STAReport:
    path: str
    time_unit_ns: float
    cap_unit_ff: float
    views: tuple
    paths: tuple
    skipped_checks: dict


def _is_buf_inv_cell(cell_type):
    if not cell_type:
        return False
    base = cell_type.strip()
    if _BUF_INV_RE.match(base):
        return True
    upper = base.upper()
    for pfx in ("BUF_X", "INV_X", "CLKBUF_X", "CLKINV_X", "BUFX", "INVX", "DLY_", "DEL_"):
        if upper.startswith(pfx):
            return True
    return False


def _is_non_comb_cell(cell_type):
    if not cell_type:
        return True
    low = cell_type.lower()
    if low in ("net", "in", "out", "input port", "output port", "clock source"):
        return True
    return False


def _is_ff_cell(cell_type):
    return bool(cell_type and _FF_TYPE_RE.search(cell_type))


def _canonical_group(path_group, startpoint, endpoint, is_cg):
    pg = (path_group or "").lower()
    sp = (startpoint or "").lower()
    ep = (endpoint or "").lower()
    if is_cg or any(w in pg for w in _CLOCK_GATE_WORDS):
        return "clock_gating"
    if any(w in pg for w in _MEM_WORDS) or any(w in ep for w in ("/we", "/cs", "/ce", "/addr")):
        if "mem" in pg or "sram" in pg or "memory" in pg:
            return "memory"
    if pg in ("reg2reg", "in2reg", "reg2out", "in2out"):
        return pg
    if "reg2reg" in pg or "r2r" in pg:
        return "reg2reg"
    if "in2reg" in pg or "i2r" in pg:
        return "in2reg"
    if "reg2out" in pg or "r2o" in pg:
        return "reg2out"
    if "in2out" in pg or "i2o" in pg:
        return "in2out"
    sp_is_in = "input port" in sp or ("/" not in startpoint and "." not in startpoint and not _is_ff_like_name(startpoint))
    ep_is_out = "output port" in ep or ("/" not in endpoint and "." not in endpoint and not _is_ff_like_name(endpoint))
    if sp_is_in and ep_is_out:
        return "in2out"
    if sp_is_in:
        return "in2reg"
    if ep_is_out:
        return "reg2out"
    return "reg2reg"


def _is_ff_like_name(name):
    low = (name or "").lower()
    return ("_reg" in low) or ("_ff" in low) or low.endswith("_dpin") or low.endswith("/d")


def _clean_endpoint_name(raw_ep):
    ep = (raw_ep or "").strip()
    ep = re.sub(r"\s*\([^)]*\)\s*$", "", ep).strip()
    return ep


def _parse_numeric_tail(tail, time_scale_ns, cap_scale_ff):
    toks = tail.split()
    cap_ff = None
    nums = []
    edge = ""
    for tok in toks:
        if tok in ("r", "f", "R", "F", "rise", "fall"):
            edge = tok[0].lower()
            continue
        if tok == "^":
            edge = "r"
            continue
        if tok in ("v", "V"):
            edge = "f"
            continue
        if tok in ("&", "*", "@", "<-", "H", "L", "(r)", "(f)"):
            continue
        cm = _CAP_TOK_RE.match(tok)
        if cm:
            val = float(cm.group(1))
            unit = cm.group(2).lower()
            if not math.isfinite(val):
                raise STAParseError(f"Non-finite capacitance value: {tok!r}")
            cap_ff = val * CAP_TO_FF.get(unit, cap_scale_ff)
            if not math.isfinite(cap_ff):
                raise STAParseError(f"Non-finite scaled capacitance value: {tok!r}")
            continue
        nm = _NUM_TOK_RE.match(tok)
        if not nm:
            raise STAParseError(f"Malformed numeric token in STA stage row: {tok!r}")
        if nm:
            val = float(nm.group(1))
            unit = nm.group(2)
            if not math.isfinite(val):
                raise STAParseError(f"Non-finite timing value: {tok!r}")
            if unit:
                ul = unit.lower()
                if ul in TIME_TO_NS:
                    scaled = val * TIME_TO_NS[ul]
                    if not math.isfinite(scaled):
                        raise STAParseError(f"Non-finite scaled timing value: {tok!r}")
                    nums.append(scaled)
                elif ul in CAP_TO_FF:
                    cap_ff = val * CAP_TO_FF[ul]
                    if not math.isfinite(cap_ff):
                        raise STAParseError(f"Non-finite scaled capacitance value: {tok!r}")
                else:
                    scaled = val * time_scale_ns
                    if not math.isfinite(scaled):
                        raise STAParseError(f"Non-finite scaled timing value: {tok!r}")
                    nums.append(scaled)
            else:
                scaled = val * time_scale_ns
                if not math.isfinite(scaled):
                    raise STAParseError(f"Non-finite scaled timing value: {tok!r}")
                nums.append(scaled)
    if len(nums) == 1:
        return 0.0, nums[0], cap_ff, edge
    if len(nums) == 2:
        return nums[0], nums[1], cap_ff, edge
    if len(nums) >= 3:
        # Common OpenSTA / PT column order: [cap/fanout/trans,] incr, path
        return nums[-2], nums[-1], cap_ff, edge
    return None


def _is_gzip_file(path):
    if path.lower().endswith(".gz"):
        return True
    try:
        with open(path, "rb") as fh:
            return fh.read(2) == b"\x1f\x8b"
    except OSError as exc:
        raise STAParseError(f"Cannot open STA report {path!r}: {exc}") from exc


def _open_report_stream(path):
    if not os.path.isfile(path):
        raise STAParseError(f"STA report not found: {path!r}")
    if _is_gzip_file(path):
        return gzip.open(path, "rt", encoding="utf-8", errors="replace")
    return open(path, "rt", encoding="utf-8", errors="replace")


def _scale_val(val_str, unit_str, default_scale):
    try:
        val = float(val_str)
    except ValueError as exc:
        raise STAParseError(f"Invalid timing value: {val_str!r}") from exc
    if not math.isfinite(val):
        raise STAParseError(f"Non-finite timing value: {val_str!r}")
    if unit_str:
        ul = unit_str.lower()
        if ul in TIME_TO_NS:
            scaled = val * TIME_TO_NS[ul]
            if not math.isfinite(scaled):
                raise STAParseError(f"Non-finite scaled timing value: {val_str!r}")
            return scaled
    scaled = val * default_scale
    if not math.isfinite(scaled):
        raise STAParseError(f"Non-finite scaled timing value: {val_str!r}")
    return scaled


def _pin_inst_and_port(pin):
    for sep in ("/", "."):
        if sep in pin:
            inst, port = pin.rsplit(sep, 1)
            return inst, port.lower()
    return "", pin.lower()


def _finalize_path(cur, time_scale_ns, skipped):
    if not cur or not cur.get("endpoint"):
        return None
    pt_low = (cur.get("path_type") or "max").lower()
    pg_low = (cur.get("path_group") or "").lower()
    if pt_low in _NON_SETUP_TYPES:
        skipped[pt_low] = skipped.get(pt_low, 0) + 1
        return None
    for nw in _NON_SETUP_GROUP_WORDS:
        if nw in pg_low:
            skipped[nw] = skipped.get(nw, 0) + 1
            return None
    stages = cur.get("stages") or []
    startpoint = _clean_endpoint_name(cur.get("startpoint", ""))
    endpoint = _clean_endpoint_name(cur.get("endpoint", ""))
    arrival = cur.get("arrival")
    if cur.get("unconstrained"):
        if arrival is None:
            raise STAParseError(
                f"Incomplete unconstrained timing path for endpoint {endpoint!r}: missing data arrival time"
            )
        skipped["unconstrained"] = skipped.get("unconstrained", 0) + 1
        return None
    if arrival is None or cur.get("slack") is None:
        raise STAParseError(
            f"Incomplete timing path for endpoint {endpoint!r}: missing data arrival time or slack"
        )
    launch_clk_q = 0.0
    launch_arrival = 0.0
    first_data_idx = 0
    for idx, st in enumerate(stages):
        if _is_ff_cell(st.cell_type):
            launch_inst, first_port = _pin_inst_and_port(st.pin)
            is_last = (idx == len(stages) - 1)
            if is_last and first_port not in ("q", "qn", "qb", "q_n", "out", "ck", "clk", "cp", "gclk", "c"):
                break
            launch_clk_q = max(0.0, st.incr_ns)
            launch_arrival = st.arrival_ns
            first_data_idx = idx + 1
            # Consume the paired same-instance /Q (/QN) launch output row after /CK (/CLK).
            if first_port in ("ck", "clk", "cp", "gclk", "c") and idx + 1 < len(stages):
                nxt = stages[idx + 1]
                nxt_inst, nxt_port = _pin_inst_and_port(nxt.pin)
                if (
                    _is_ff_cell(nxt.cell_type)
                    and launch_inst
                    and nxt_inst == launch_inst
                    and nxt_port in ("q", "qn", "qb", "q_n", "out", "gclk")
                ):
                    launch_clk_q = max(0.0, nxt.incr_ns)
                    launch_arrival = nxt.arrival_ns
                    first_data_idx = idx + 2
            break
    comb_delay = 0.0
    raw_levels = 0
    func_levels = 0
    for idx, st in enumerate(stages):
        if idx < first_data_idx:
            continue
        if _is_non_comb_cell(st.cell_type):
            continue
        if idx == len(stages) - 1 and _is_ff_cell(st.cell_type):
            continue
        # Only count output pin transitions (or non-input pin arcs) when pin looks like an output.
        pin_low = st.pin.lower()
        if idx > first_data_idx and (
            pin_low.endswith(("/a", "/b", "/c", "/d", "/s", "/a1", "/a2", "/b1", "/b2", "/si", "/se", "/e", "/en"))
            or pin_low.endswith((".a", ".b", ".c", ".d", ".s", ".si", ".se", ".e", ".en"))
        ):
            continue
        comb_delay += max(0.0, st.incr_ns)
        raw_levels += 1
        if not st.is_buf_inv:
            func_levels += 1
    if comb_delay == 0.0 and arrival > 0.0:
        comb_delay = max(0.0, arrival - (launch_arrival if first_data_idx > 0 else launch_clk_q))
    if not all(math.isfinite(v) for v in (launch_clk_q, comb_delay, arrival)):
        raise STAParseError("Non-finite path timing aggregate")
    is_cg = any(w in endpoint.lower() for w in ("/en", "/e", "/te", "/gclk")) and any(
        w in (cur.get("endpoint", "").lower() + " " + pg_low) for w in _CLOCK_GATE_WORDS
    )
    if not is_cg and any(w in pg_low for w in _CLOCK_GATE_WORDS):
        is_cg = True
    cgroup = _canonical_group(cur.get("path_group", ""), cur.get("startpoint", ""), cur.get("endpoint", ""), is_cg)
    return STAPath(
        startpoint=startpoint,
        endpoint=endpoint,
        path_group=cur.get("path_group", ""),
        canonical_group=cgroup,
        path_type=cur.get("path_type", "max"),
        view=cur.get("view", ""),
        launch_clk_q_ns=round(launch_clk_q, 6),
        comb_delay_ns=round(comb_delay, 6),
        data_arrival_ns=round(arrival, 6),
        data_required_ns=round(cur["required"], 6) if cur.get("required") is not None else None,
        slack_ns=round(cur["slack"], 6) if cur.get("slack") is not None else None,
        raw_levels=raw_levels,
        func_levels=func_levels,
        is_clock_gating=is_cg,
        stages=tuple(stages),
    )


def parse_report_timing(path, view_filter=None, strict_views=False):
    """Stream-parse a generic report_timing text or .gz report into STAReport."""
    time_unit_ns = 1.0
    cap_unit_ff = 1.0
    global_view = ""
    views_seen = []
    views_seen_set = set()
    skipped = {}
    parsed_paths = []
    cur = None
    pending_pin = None
    in_points = False

    def _note_view(v):
        if v and v not in views_seen_set:
            views_seen_set.add(v)
            views_seen.append(v)

    def _flush():
        nonlocal cur, pending_pin, in_points
        if cur is not None:
            p = _finalize_path(cur, time_unit_ns, skipped)
            if p is not None:
                if view_filter is None or p.view == view_filter:
                    parsed_paths.append(p)
        cur = None
        pending_pin = None
        in_points = False

    def _is_port_tag(ctype):
        low = ctype.strip().lower()
        return low in ("in", "out", "net", "input", "output")

    try:
        with _open_report_stream(path) as fh:
            for line_idx, raw_line in enumerate(fh):
                if line_idx == 0 and raw_line.startswith("\ufeff"):
                    raw_line = raw_line[1:]
                line = raw_line.rstrip("\r\n")
                stripped = line.strip()
                if not stripped:
                    pending_pin = None
                    continue

                um = _KV_UNIT_RE.match(line)
                if um:
                    kind = um.group(1).lower()
                    raw_mult = um.group(2)
                    unit = (um.group(3) or "").lower()
                    if raw_mult:
                        try:
                            mult = float(raw_mult)
                        except ValueError as exc:
                            raise STAParseError(f"Invalid unit multiplier in {line.strip()!r}") from exc
                    else:
                        mult = 1.0
                    if not math.isfinite(mult) or mult <= 0.0:
                        raise STAParseError(f"Non-finite or non-positive unit multiplier in {line.strip()!r}")
                    if "time" in kind and unit in TIME_TO_NS:
                        scaled = mult * TIME_TO_NS[unit]
                        if not math.isfinite(scaled) or scaled <= 0.0:
                            raise STAParseError(f"Non-finite time unit scale in {line.strip()!r}")
                        time_unit_ns = scaled
                    elif "cap" in kind and unit in CAP_TO_FF:
                        scaled = mult * CAP_TO_FF[unit]
                        if not math.isfinite(scaled) or scaled <= 0.0:
                            raise STAParseError(f"Non-finite capacitance unit scale in {line.strip()!r}")
                        cap_unit_ff = scaled
                    continue

                hm = _HEADER_RE.match(line)
                if hm:
                    key = re.sub(r"\s+", " ", hm.group(1).lower())
                    val = hm.group(2).strip()
                    if key == "startpoint":
                        _flush()
                        cur = {
                            "startpoint": val,
                            "endpoint": "",
                            "path_group": "",
                            "path_type": "max",
                            "view": global_view,
                            "stages": [],
                            "arrival": None,
                            "required": None,
                            "slack": None,
                            "unconstrained": False,
                        }
                        if global_view:
                            _note_view(global_view)
                    elif key in ("scenario", "view", "corner", "analysis view"):
                        if cur is not None and not in_points:
                            cur["view"] = val
                        else:
                            global_view = val
                        _note_view(val)
                    elif cur is not None:
                        if key == "endpoint":
                            cur["endpoint"] = val
                        elif key == "path group":
                            cur["path_group"] = val
                        elif key == "path type":
                            cur["path_type"] = val
                    continue

                if cur is None:
                    continue

                if (
                    stripped.startswith("Point ")
                    or stripped.startswith("Point\t")
                    or ("Description" in stripped and ("Time" in stripped or "Delay" in stripped))
                ):
                    in_points = True
                    pending_pin = None
                    continue

                am = _ARRIVAL_RE.match(line) or _OPENSTA_ARRIVAL_RE.match(line)
                if am:
                    if cur.get("arrival") is None:
                        cur["arrival"] = _scale_val(am.group(1), am.group(2), time_unit_ns)
                    pending_pin = None
                    in_points = False
                    continue

                rm = _REQUIRED_RE.match(line) or _OPENSTA_REQUIRED_RE.match(line)
                if rm:
                    cur["required"] = _scale_val(rm.group(1), rm.group(2), time_unit_ns)
                    pending_pin = None
                    continue

                sm = _SLACK_RE.match(line) or _OPENSTA_SLACK_RE.match(line)
                if sm:
                    cur["slack"] = _scale_val(sm.group(1), sm.group(2), time_unit_ns)
                    _flush()
                    continue

                if _UNCONSTRAINED_RE.match(line):
                    cur["unconstrained"] = True
                    _flush()
                    continue

                if not in_points:
                    continue

                if stripped.startswith(_SKIP_ROW_PREFIXES) or _OPENSTA_SKIP_DESC_RE.match(line):
                    pending_pin = None
                    continue

                if pending_pin is not None:
                    cm = _CONT_RE.match(line)
                    if cm:
                        ctype = cm.group(1).strip()
                        tail_s = cm.group(2).strip()
                        parsed_tail = _parse_numeric_tail(tail_s, time_scale_ns=time_unit_ns, cap_scale_ff=cap_unit_ff)
                        if parsed_tail is not None:
                            incr_ns, arr_ns, cap_ff, edge = parsed_tail
                            cur["stages"].append(
                                STAStage(
                                    pin=pending_pin,
                                    cell_type=ctype,
                                    incr_ns=round(incr_ns, 6),
                                    arrival_ns=round(arr_ns, 6),
                                    cap_ff=round(cap_ff, 6) if cap_ff is not None else None,
                                    edge=edge,
                                    is_buf_inv=_is_buf_inv_cell(ctype),
                                )
                            )
                        elif tail_s and not _is_port_tag(ctype):
                            raise STAParseError(
                                f"Malformed stage timing numbers on line {line_idx + 1}: {stripped!r}"
                            )
                        pending_pin = None
                        continue
                    pending_pin = None

                opm = _OPENSTA_POINT_RE.match(line)
                if opm:
                    lead_nums = opm.group(1).strip()
                    edge_tok = (opm.group(2) or "").strip()
                    pin = opm.group(3).strip()
                    ctype = opm.group(4).strip()
                    parsed_tail = _parse_numeric_tail(
                        f"{lead_nums} {edge_tok}".strip(),
                        time_scale_ns=time_unit_ns,
                        cap_scale_ff=cap_unit_ff,
                    )
                    if parsed_tail is None:
                        raise STAParseError(
                            f"Malformed OpenSTA stage timing numbers on line {line_idx + 1}: {stripped!r}"
                        )
                    incr_ns, arr_ns, cap_ff, edge = parsed_tail
                    cur["stages"].append(
                        STAStage(
                            pin=pin,
                            cell_type=ctype,
                            incr_ns=round(incr_ns, 6),
                            arrival_ns=round(arr_ns, 6),
                            cap_ff=round(cap_ff, 6) if cap_ff is not None else None,
                            edge=edge,
                            is_buf_inv=_is_buf_inv_cell(ctype),
                        )
                    )
                    continue

                pm = _POINT_RE.match(line)
                if pm:
                    pin = pm.group(1).strip()
                    ctype = pm.group(2).strip()
                    tail_s = pm.group(3).strip()
                    parsed_tail = _parse_numeric_tail(tail_s, time_scale_ns=time_unit_ns, cap_scale_ff=cap_unit_ff)
                    if parsed_tail is not None:
                        incr_ns, arr_ns, cap_ff, edge = parsed_tail
                        cur["stages"].append(
                            STAStage(
                                pin=pin,
                                cell_type=ctype,
                                incr_ns=round(incr_ns, 6),
                                arrival_ns=round(arr_ns, 6),
                                cap_ff=round(cap_ff, 6) if cap_ff is not None else None,
                                edge=edge,
                                is_buf_inv=_is_buf_inv_cell(ctype),
                            )
                        )
                    elif tail_s and not _is_port_tag(ctype):
                        raise STAParseError(
                            f"Malformed stage timing numbers on line {line_idx + 1}: {stripped!r}"
                        )
                    continue

                wm = _PIN_WRAP_RE.match(line)
                if wm and not _IN_PORT_TAG_RE.match(stripped) and not _OUT_PORT_TAG_RE.match(stripped):
                    pending_pin = wm.group(1)
                    continue

                if (
                    stripped
                    and not set(stripped) <= {"-", "=", "_"}
                    and not _BARE_PORT_LINE_RE.match(line)
                    and "(" in stripped
                    and ")" in stripped
                ):
                    raise STAParseError(
                        f"Malformed STA stage line {line_idx + 1}: {stripped!r}"
                    )

            _flush()
    except STAParseError:
        raise
    except (OSError, EOFError, zlib.error, gzip.BadGzipFile) as exc:
        raise STAParseError(f"Failed reading STA report {path!r}: {exc}") from exc

    if strict_views and len(views_seen) > 1 and not view_filter:
        raise STAParseError(
            f"Multiple STA views present ({', '.join(views_seen)}); pass --view under --strict-views"
        )
    if view_filter and views_seen and view_filter not in views_seen_set:
        raise STAParseError(
            f"Requested STA view {view_filter!r} not found; available views: {', '.join(views_seen)}"
        )

    return STAReport(
        path=os.path.abspath(path),
        time_unit_ns=time_unit_ns,
        cap_unit_ff=cap_unit_ff,
        views=tuple(views_seen),
        paths=tuple(parsed_paths),
        skipped_checks=dict(sorted(skipped.items())),
    )


def aggregate_worst_view(paths):
    """Collapse multi-view STA paths deterministically to worst slack per endpoint."""
    best = {}
    for p in paths:
        key = (
            p.slack_ns if p.slack_ns is not None else math.inf,
            -(p.data_arrival_ns if p.data_arrival_ns is not None else 0.0),
            p.view,
            p.startpoint,
        )
        cur = best.get(p.endpoint)
        if cur is None or key < cur[0]:
            best[p.endpoint] = (key, p)
    return {ep: pair[1] for ep, pair in sorted(best.items())}


def _is_const_zero_bits(bits):
    if not isinstance(bits, list) or not bits:
        return False
    return all(b == "0" for b in bits)


def _is_const_bits(bits):
    if not isinstance(bits, list) or not bits:
        return False
    return all(isinstance(b, str) for b in bits)


def _select_netlist_module(data, top_module=None):
    if not isinstance(data, dict):
        raise STAParseError("Netlist JSON root must be an object")
    if "modules" in data and isinstance(data["modules"], dict):
        mods = data["modules"]
        if not mods:
            raise STAParseError("Netlist JSON contains no modules")
        if top_module:
            if top_module not in mods:
                raise STAParseError(
                    f"Module {top_module!r} not found in netlist JSON (available: {sorted(mods)[:10]})"
                )
            return top_module, mods[top_module]
        if len(mods) == 1:
            name = next(iter(mods.keys()))
            return name, mods[name]
        for name, mobj in sorted(mods.items()):
            attrs = mobj.get("attributes") if isinstance(mobj, dict) else None
            if isinstance(attrs, dict) and str(attrs.get("top", "")).endswith("1"):
                return name, mobj
        first = sorted(mods.keys())[0]
        return first, mods[first]
    if "ports" in data and "cells" in data:
        return top_module or "top", data
    raise STAParseError("Unsupported netlist JSON schema (expected Yosys modules or ports+cells)")


def analyze_netlist_levels(netlist_path, top_module=None, liberty_arcs=None):
    """Compute raw and BUF/INV-excluded combinational depths per endpoint from netlist JSON.

    Handles the SDFF scan-mux trap: if a scan flop cell (SDFF* or ports D/SI/SE) has SE not
    tied to constant zero, depth is max(depth(D), depth(SI), depth(SE)).
    """
    try:
        with open(netlist_path, "r", encoding="utf-8") as fh:
            data = json.load(fh)
    except (OSError, ValueError) as exc:
        raise STAParseError(f"Failed loading netlist JSON {netlist_path!r}: {exc}") from exc

    mod_name, mod = _select_netlist_module(data, top_module=top_module)
    ports = mod.get("ports") or {}
    cells = mod.get("cells") or {}
    if not isinstance(ports, dict) or not isinstance(cells, dict):
        raise STAParseError("Netlist module ports and cells must be objects")

    net_drivers = {}
    output_nets = {}
    for pname, pinfo in sorted(ports.items()):
        if not isinstance(pinfo, dict):
            continue
        direction = str(pinfo.get("direction", "")).lower()
        bits = pinfo.get("bits") or []
        if direction == "input":
            for b in bits:
                if isinstance(b, int):
                    net_drivers[b] = ("__PI__", pname)
        elif direction in ("output", "inout"):
            for idx, b in enumerate(bits):
                if isinstance(b, int):
                    ep = f"{mod_name}.{pname}[{idx}]" if len(bits) > 1 else f"{mod_name}.{pname}"
                    output_nets[ep] = b

    seq_endpoints = {}
    comb_cells = {}
    for cname, cinfo in sorted(cells.items()):
        if not isinstance(cinfo, dict):
            continue
        ctype = str(cinfo.get("type", ""))
        pdirs = cinfo.get("port_directions") or {}
        conns = cinfo.get("connections") or {}
        has_d_si_se = ("D" in conns and "SI" in conns and "SE" in conns)
        is_sdff = ("SDFF" in ctype.upper()) or has_d_si_se
        is_ff = is_sdff or _is_ff_cell(ctype)
        if is_ff:
            q_bits = conns.get("Q") or conns.get("QN") or []
            for b in q_bits:
                if isinstance(b, int):
                    net_drivers[b] = ("__FF__", cname)
            d_bits = conns.get("D") or []
            in_bits = list(d_bits)
            sdff_func = False
            if is_sdff:
                se_bits = conns.get("SE") or []
                if not _is_const_zero_bits(se_bits) and se_bits:
                    in_bits.extend(conns.get("SI") or [])
                    in_bits.extend(se_bits)
                    sdff_func = True
            _ctrl_pins = ("E", "EN", "CE", "R", "S", "SR", "SRST", "RST", "SET", "LOAD")
            for _pn, _pbits in sorted(conns.items()):
                if _pn.upper() in _ctrl_pins and _pbits and not _is_const_zero_bits(_pbits):
                    in_bits.extend(_pbits)
                    if is_sdff:
                        sdff_func = True
            seq_endpoints[f"{mod_name}.{cname}"] = (
                [b for b in in_bits if isinstance(b, int)],
                sdff_func,
                ctype,
            )
            continue

        out_ports = []
        in_ports = []
        for pn, bits in sorted(conns.items()):
            pdir = str(pdirs.get(pn, "")).lower()
            if pdir == "output":
                out_ports.append(pn)
                for b in bits:
                    if isinstance(b, int):
                        net_drivers[b] = (cname, pn)
            elif pdir == "input":
                in_ports.append(pn)
        if not out_ports and not pdirs:
            for pn in sorted(conns.keys()):
                if pn.upper() in ("Y", "Z", "ZN", "Q", "QN", "O", "OUT", "S", "CO"):
                    out_ports.append(pn)
                    for b in conns[pn]:
                        if isinstance(b, int):
                            net_drivers[b] = (cname, pn)
                else:
                    in_ports.append(pn)
        comb_cells[cname] = (ctype, conns, tuple(in_ports), tuple(out_ports))

    memo = {}
    visiting = set()
    cycles_broken = 0

    def _cell_input_nets(cname, out_pin):
        ctype, conns, in_ports, _out_ports = comb_cells[cname]
        if liberty_arcs and ctype in liberty_arcs:
            arcs = liberty_arcs[ctype]
            chosen = [ip for ip, op in arcs if op == out_pin]
            nets = []
            for ip in chosen:
                for b in conns.get(ip) or ():
                    if isinstance(b, int):
                        nets.append(b)
            return nets
        nets = []
        for ip in in_ports:
            for b in conns.get(ip) or ():
                if isinstance(b, int):
                    nets.append(b)
        return nets

    def _depth(net_id):
        nonlocal cycles_broken
        if net_id in memo:
            return memo[net_id]
        drv = net_drivers.get(net_id)
        if drv is None or drv[0] in ("__PI__", "__FF__"):
            return (0, 0)
        cname, out_pin = drv
        if cname not in comb_cells:
            return (0, 0)
        if net_id in visiting:
            cycles_broken += 1
            return (0, 0)
        visiting.add(net_id)
        best_r = 0
        best_f = 0
        for in_net in _cell_input_nets(cname, out_pin):
            ir, inf = _depth(in_net)
            if ir > best_r:
                best_r = ir
            if inf > best_f:
                best_f = inf
        visiting.discard(net_id)
        ctype = comb_cells[cname][0]
        is_bi = _is_buf_inv_cell(ctype)
        res = (best_r + 1, best_f + (0 if is_bi else 1))
        memo[net_id] = res
        return res

    endpoints = {}
    sdff_func_count = 0
    max_raw = 0
    max_func = 0
    for ep, (in_nets, sdff_func, ctype) in sorted(seq_endpoints.items()):
        br, bf = 0, 0
        for n in in_nets:
            nr, nf = _depth(n)
            if nr > br:
                br = nr
            if nf > bf:
                bf = nf
        if sdff_func:
            sdff_func_count += 1
        max_raw = max(max_raw, br)
        max_func = max(max_func, bf)
        endpoints[ep] = {
            "raw_levels": br,
            "func_levels": bf,
            "cell_type": ctype,
            "sdff_functional_se": sdff_func,
        }
    for ep, n in sorted(output_nets.items()):
        nr, nf = _depth(n)
        max_raw = max(max_raw, nr)
        max_func = max(max_func, nf)
        endpoints[ep] = {
            "raw_levels": nr,
            "func_levels": nf,
            "cell_type": "OUTPUT_PORT",
            "sdff_functional_se": False,
        }

    return {
        "top_module": mod_name,
        "endpoints": endpoints,
        "max_raw_levels": max_raw,
        "max_func_levels": max_func,
        "sdff_functional_se_count": sdff_func_count,
        "cycles_broken": cycles_broken,
    }


__all__ = [
    "TIME_TO_NS",
    "CAP_TO_FF",
    "STAParseError",
    "STAStage",
    "STAPath",
    "STAReport",
    "parse_report_timing",
    "aggregate_worst_view",
    "analyze_netlist_levels",
]
