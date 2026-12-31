"""Layer 4: Zero-pyslang offline CLI UX (doctor, summary, explain, diff, sta).

All machine-readable JSON outputs include schema_version and strictly reject NaN/Inf.
Zero mutable module globals; zero pyslang imports.
"""

import argparse
import csv
import fnmatch
import hashlib
import importlib.metadata
import json
import math
import os
import re
import subprocess
import sys
import tempfile

import cache_contract
import cache_store
import knobs
import sta_align
import sta_parser

UX_SCHEMA_VERSION = 1
SUBCOMMANDS = frozenset({"doctor", "summary", "explain", "diff", "sta"})

_INCOMPLETE_OPS = frozenset({"LoopBreak", "TIMEOUT", "Unresolved", "Blackbox", "Truncated"})
_CUT_TOKENS = ("UNROLL-CAP", "LOOPBRK", "TIMEOUT", "TRUNC", "INCOMPLETE", "BLACKBOX")
_INDEX_TUPLE_RE = re.compile(r"\[([^\]]+)\]")
_PIN_SUFFIX_RE = re.compile(r"_dpin$")


def _assert_finite(obj):
    stack = [obj]
    while stack:
        cur = stack.pop()
        if isinstance(cur, float):
            if not math.isfinite(cur):
                raise ValueError(f"Non-finite float in JSON output: {cur!r}")
        elif isinstance(cur, dict):
            for v in cur.values():
                if isinstance(v, (float, dict, list, tuple)):
                    stack.append(v)
        elif isinstance(cur, (list, tuple)):
            for v in cur:
                if isinstance(v, (float, dict, list, tuple)):
                    stack.append(v)


def _json_dumps_strict(obj, indent=2):
    """Serialize obj to strict JSON with NaN/Inf rejected (callers supply schema_version)."""
    _assert_finite(obj)
    return json.dumps(obj, indent=indent, allow_nan=False, ensure_ascii=True)


def _emit_output(payload_obj, text_str, use_json, out_path):
    body = _json_dumps_strict(payload_obj) + "\n" if use_json else (text_str.rstrip("\n") + "\n")
    if out_path:
        parent = os.path.dirname(os.path.abspath(out_path))
        if parent:
            os.makedirs(parent, exist_ok=True)
        with open(out_path, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(body)
    sys.stdout.write(body)


def _reject_nonfinite_const(tok):
    raise ValueError(f"Non-finite JSON constant rejected: {tok!r}")


def _json_load_strict(fh):
    return json.load(fh, parse_constant=_reject_nonfinite_const)


def _require_finite_float(val, label):
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise ValueError(f"Invalid {label}: {val!r}")
    try:
        fval = float(val)
    except OverflowError as exc:
        raise ValueError(f"Non-finite {label}: {val!r}") from exc
    if not math.isfinite(fval):
        raise ValueError(f"Non-finite {label}: {val!r}")
    return fval


def _parse_finite_csv_float(raw, label):
    txt = str(raw) if raw is not None and raw != "" else "0.0"
    try:
        fval = float(txt)
    except ValueError as exc:
        raise ValueError(f"Invalid {label}: {raw!r}") from exc
    if not math.isfinite(fval):
        raise ValueError(f"Non-finite {label}: {raw!r}")
    return fval


def _validate_loaded_path_numbers(paths, source_label):
    for i, p in enumerate(paths):
        if not isinstance(p, dict):
            raise ValueError(f"Invalid path record #{i} in {source_label!r}")
        for fld in ("total_fo4", "comb_fo4"):
            if fld not in p:
                raise ValueError(f"Missing required field {fld!r} in path #{i} of {source_label!r}")
            _require_finite_float(p[fld], f"path[{i}].{fld}")
        for opt_fld in ("ff_overhead", "worst_op_delay"):
            if opt_fld in p and p[opt_fld] is not None:
                _require_finite_float(p[opt_fld], f"path[{i}].{opt_fld}")
        stages = p.get("stages")
        if stages is not None:
            if not isinstance(stages, list):
                raise ValueError(f"Invalid stages list in path[{i}] of {source_label!r}")
            for j, st in enumerate(stages):
                if not isinstance(st, dict):
                    raise ValueError(f"Invalid stage[{j}] in path[{i}] of {source_label!r}")
                if "delay" in st:
                    _require_finite_float(st["delay"], f"path[{i}].stages[{j}].delay")


def _load_lde_paths(json_path="", csv_path=""):
    """Load LDE path records and metadata from JSON or CSV with strict finite validation."""
    if json_path:
        with open(json_path, "r", encoding="utf-8") as fh:
            data = _json_load_strict(fh)
        if not isinstance(data, dict) or not isinstance(data.get("paths"), list):
            raise ValueError(f"Invalid LDE JSON report format: {json_path!r}")
        _validate_loaded_path_numbers(data["paths"], json_path)
        return data.get("metadata") or {}, data["paths"]
    if csv_path:
        paths = []
        with open(csv_path, "r", encoding="utf-8", newline="") as fh:
            reader = csv.DictReader(fh)
            for row in reader:
                total_v = _parse_finite_csv_float(row.get("Total_LD"), "Total_LD")
                comb_v = _parse_finite_csv_float(row.get("Comb_LD"), "Comb_LD")
                ff_v = _parse_finite_csv_float(row.get("FF_Overhead"), "FF_Overhead")
                worst_v = _parse_finite_csv_float(row.get("Worst_Op_Delay"), "Worst_Op_Delay")
                paths.append({
                    "rank": int(row.get("Rank", len(paths) + 1) or (len(paths) + 1)),
                    "endpoint": str(row.get("Endpoint", "")),
                    "is_terminal": str(row.get("Terminal", "")).lower() in ("true", "1", "yes"),
                    "total_fo4": total_v,
                    "comb_fo4": comb_v,
                    "ff_overhead": ff_v,
                    "startpoint": str(row.get("Startpoint", "")),
                    "worst_operator": str(row.get("Worst_Operator", "")),
                    "worst_op_delay": worst_v,
                    "stages": [],
                })
        return {"source_csv": os.path.abspath(csv_path), "total_paths": len(paths)}, paths
    raise ValueError("Provide --lde-json or --lde-csv")


def _validate_nonneg_number(val, label):
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise ValueError(f"Invalid {label}: {val!r}")
    fval = float(val)
    if not math.isfinite(fval) or fval < 0.0:
        raise ValueError(f"Invalid {label}: {val!r}")
    return fval


def resolve_threshold(cli_val=None, profile_path=None, corner=None, default_val=20.0):
    """Resolve delay threshold with strict CLI > profile > default precedence."""
    if cli_val is not None:
        return _validate_nonneg_number(cli_val, "CLI threshold"), "cli"
    if profile_path:
        with open(profile_path, "r", encoding="utf-8") as fh:
            prof = _json_load_strict(fh)
        if not isinstance(prof, dict):
            raise ValueError(f"Profile JSON must be an object: {profile_path!r}")
        if corner and isinstance(prof.get("corners"), dict) and corner in prof["corners"]:
            cobj = prof["corners"][corner]
            if isinstance(cobj, dict):
                if "threshold" not in cobj:
                    raise ValueError(f"Missing threshold for profile corner {corner!r}")
                return _validate_nonneg_number(cobj["threshold"], "profile threshold value"), f"profile:corner:{corner}"
            return _validate_nonneg_number(cobj, "profile threshold value"), f"profile:corner:{corner}"
        if "threshold" in prof:
            return _validate_nonneg_number(prof["threshold"], "profile threshold value"), "profile:default"
        if isinstance(prof.get("default"), dict) and "threshold" in prof["default"]:
            return _validate_nonneg_number(prof["default"]["threshold"], "profile threshold value"), "profile:default"
    return _validate_nonneg_number(default_val, "default threshold"), "default"


def validate_stage_sum_equation(paths, tol=0.05):
    """Verify sum(stage.delay) == path.total_fo4 for every path that carries stages."""
    checked = 0
    mismatches = []
    for p in paths:
        stages = p.get("stages") or []
        if not stages:
            continue
        checked += 1
        ep = str(p.get("endpoint", ""))
        ssum = sum(_require_finite_float(st.get("delay", 0.0), f"{ep}.stage.delay") for st in stages)
        total = _require_finite_float(p.get("total_fo4", 0.0), f"{ep}.total_fo4")
        if not math.isfinite(ssum) or abs(ssum - total) > tol:
            mismatches.append({
                "endpoint": ep,
                "stage_sum": round(ssum, 4),
                "total_fo4": round(total, 4),
                "diff": round(ssum - total, 4),
            })
    return {"checked": checked, "ok": len(mismatches) == 0, "mismatches": mismatches}


def _path_has_incomplete_cut(p):
    if p.get("_loopbrk") or p.get("incomplete"):
        return True
    for st in p.get("stages") or ():
        op = str(st.get("operator", ""))
        sig = str(st.get("signal", ""))
        if op in _INCOMPLETE_OPS or st.get("_capped") or st.get("_stop"):
            return True
        up = (op + " " + sig).upper()
        if any(tok in up for tok in _CUT_TOKENS):
            return True
    return False


def _path_is_timeout(p):
    for st in p.get("stages") or ():
        if str(st.get("operator", "")) == "TIMEOUT":
            return True
    return False


def _path_is_clock_gating(p):
    if p.get("is_clock_gating"):
        return True
    ep = str(p.get("endpoint", "")).lower()
    return ("icg" in ep and (ep.endswith("_en") or ep.endswith("_en_dpin") or "/en" in ep))


def classify_confidence_and_risk(paths, threshold, icg_threshold=None, fanout_warn=64):
    """Read-only confidence and FN-risk classification (mutually exclusive violation sets)."""
    thresh = _validate_nonneg_number(threshold, "threshold")
    eff_icg = (
        _validate_nonneg_number(icg_threshold, "icg_threshold")
        if icg_threshold is not None
        else thresh * 0.85
    )
    high_conf_viol = []
    incomplete_viol = []
    cg_viol = []
    timeout_audit = []
    fn_risk_passing = []

    for p in paths:
        ep = str(p.get("endpoint", ""))
        total = _require_finite_float(p.get("total_fo4", 0.0), f"{ep}.total_fo4")
        is_to = _path_is_timeout(p)
        is_inc = _path_has_incomplete_cut(p)
        is_cg = _path_is_clock_gating(p)
        fo = int(p.get("fanout", 0) or 0)
        if is_to:
            timeout_audit.append(ep)
        if is_cg and total >= eff_icg:
            cg_viol.append(ep)
        if total >= thresh:
            if is_inc:
                incomplete_viol.append(ep)
            else:
                high_conf_viol.append(ep)
        else:
            reasons = []
            if is_inc:
                reasons.append("incomplete_cut")
            if fo >= int(fanout_warn):
                reasons.append(f"high_fanout({fo})")
            if reasons:
                fn_risk_passing.append({"endpoint": ep, "total_fo4": total, "reasons": reasons})

    return {
        "threshold": thresh,
        "icg_threshold": round(eff_icg, 4),
        "high_confidence_violations": high_conf_viol,
        "incomplete_cut_violations": incomplete_viol,
        "clock_gating_violations": cg_viol,
        "timeout_audit": timeout_audit,
        "fn_risk_passing": fn_risk_passing,
    }


def _check_hashes_manifest(repo_root):
    hpath = os.path.join(repo_root, "docs", "HASHES.txt")
    src_dir = os.path.join(repo_root, "src")
    if not os.path.isfile(hpath):
        return "missing", 0, ["docs/HASHES.txt not found"]
    mismatches = []
    count = 0
    with open(hpath, "r", encoding="utf-8") as fh:
        for raw in fh:
            line = raw.strip()
            if not line:
                continue
            sha_exp, _, rel = line.partition(" ")
            rel = rel.strip()
            if not sha_exp or not rel:
                continue
            count += 1
            cand = os.path.join(repo_root, rel)
            if not os.path.isfile(cand):
                cand = os.path.join(src_dir, os.path.basename(rel))
            if not os.path.isfile(cand):
                mismatches.append(f"missing:{rel}")
                continue
            with open(cand, "rb") as sfb:
                got = hashlib.sha256(sfb.read()).hexdigest()
            if got != sha_exp:
                mismatches.append(f"mismatch:{rel}")
    return ("ok" if not mismatches else "stale"), count, mismatches


def _cmd_doctor(argv):
    ap = argparse.ArgumentParser(prog="lde doctor", description="Zero-pyslang environment and input preflight")
    ap.add_argument("--cache", default="", help="Optional cache container to verify")
    ap.add_argument("--filelist", default="", help="Optional filelist readability check")
    ap.add_argument("--config", default="", help="Optional JSON config validity check")
    ap.add_argument("--sta-report", default="", help="Optional STA report readability/parse check")
    ap.add_argument("--json", action="store_true", help="Emit strict versioned JSON")
    ap.add_argument("-o", "--output", default="", help="Optional output file path")
    args = ap.parse_args(argv)

    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    errors = []
    warnings = []
    checks = {}

    py_ver = f"{sys.version_info.major}.{sys.version_info.minor}.{sys.version_info.micro}"
    checks["python_version"] = py_ver
    if sys.version_info < (3, 11):
        errors.append(f"Python >= 3.11 required, found {py_ver}")

    try:
        ps_ver = importlib.metadata.version("pyslang")
        checks["pyslang_version"] = ps_ver
        if ps_ver != "11.0.0":
            warnings.append(f"pyslang pinned to 11.0.0, found {ps_ver}")
    except importlib.metadata.PackageNotFoundError:
        checks["pyslang_version"] = None
        errors.append("pyslang package not installed")

    h_status, h_cnt, h_bad = _check_hashes_manifest(repo_root)
    checks["hashes_manifest"] = {"status": h_status, "files": h_cnt, "issues": h_bad}
    if h_status != "ok":
        warnings.append(f"HASHES.txt {h_status}: {len(h_bad)} issue(s)")

    checks["knob_count"] = len(knobs.KNOB_REGISTRY)
    checks["cache_schema_version"] = cache_contract.CACHE_SCHEMA_VERSION

    if args.cache:
        if not os.path.isfile(args.cache):
            err = f"missing cache file: {args.cache}"
            checks["cache"] = {"path": os.path.abspath(args.cache), "valid": False, "error": err}
            errors.append(err)
        else:
            try:
                with cache_store.CacheReader(args.cache) as r:
                    prov = r.read_json_frame("provenance")
                    ok = isinstance(prov, dict) and prov.get("complete") is True
                    checks["cache"] = {"path": os.path.abspath(args.cache), "valid": True, "complete": ok}
                    if not ok:
                        warnings.append("cache container valid but not marked complete")
            except cache_store.CacheCorruptError as exc:
                checks["cache"] = {"path": os.path.abspath(args.cache), "valid": False, "error": str(exc)}
                errors.append(f"corrupt cache: {exc}")

    if args.filelist:
        ok = os.path.isfile(args.filelist) and os.access(args.filelist, os.R_OK)
        checks["filelist"] = {"path": os.path.abspath(args.filelist), "readable": ok}
        if not ok:
            errors.append(f"filelist not readable: {args.filelist}")

    if args.config:
        try:
            with open(args.config, "r", encoding="utf-8") as fh:
                cobj = _json_load_strict(fh)
            ok = isinstance(cobj, dict)
            checks["config"] = {"path": os.path.abspath(args.config), "valid_json": ok}
            if not ok:
                errors.append(f"config JSON root must be object: {args.config}")
        except (OSError, ValueError) as exc:
            checks["config"] = {"path": os.path.abspath(args.config), "valid_json": False, "error": str(exc)}
            errors.append(f"config error: {exc}")

    if args.sta_report:
        try:
            sr = sta_parser.parse_report_timing(args.sta_report)
            checks["sta_report"] = {
                "path": sr.path,
                "paths": len(sr.paths),
                "views": list(sr.views),
                "skipped_checks": sr.skipped_checks,
            }
        except sta_parser.STAParseError as exc:
            checks["sta_report"] = {"path": os.path.abspath(args.sta_report), "valid": False, "error": str(exc)}
            errors.append(f"STA report error: {exc}")

    rc = 1 if errors else (2 if warnings else 0)
    payload = {
        "schema_version": UX_SCHEMA_VERSION,
        "command": "doctor",
        "exit_code": rc,
        "checks": checks,
        "warnings": warnings,
        "errors": errors,
    }
    lines = [
        f"LDE doctor: exit_code={rc} python={py_ver} pyslang={checks['pyslang_version']} hashes={h_status}({h_cnt})",
    ]
    for w in warnings:
        lines.append(f"  WARN: {w}")
    for e in errors:
        lines.append(f"  ERROR: {e}")
    _emit_output(payload, "\n".join(lines), args.json, args.output)
    return rc


def _cmd_summary(argv):
    ap = argparse.ArgumentParser(prog="lde summary", description="Offline health summary for LDE JSON/CSV")
    ap.add_argument("--lde-json", default="", help="LDE JSON report path")
    ap.add_argument("--lde-csv", default="", help="LDE CSV report path")
    ap.add_argument("--threshold", type=float, default=None, help="Explicit delay threshold override")
    ap.add_argument("--profile", default="", help="Optional JSON threshold profile")
    ap.add_argument("--corner", default="", help="Optional corner selector inside profile")
    ap.add_argument("--icg-threshold", type=float, default=None, help="Optional ICG delay threshold")
    ap.add_argument("--fanout-warn", type=int, default=64, help="Fanout warning threshold for FN-risk")
    ap.add_argument("--top-n", type=int, default=10, help="Number of worst paths shown")
    ap.add_argument("--json", action="store_true", help="Emit strict versioned JSON")
    ap.add_argument("-o", "--output", default="", help="Optional output file path")
    args = ap.parse_args(argv)

    meta, paths = _load_lde_paths(json_path=args.lde_json, csv_path=args.lde_csv)
    thresh, thresh_src = resolve_threshold(args.threshold, args.profile or None, args.corner or None)
    sum_check = validate_stage_sum_equation(paths)
    risk = classify_confidence_and_risk(paths, thresh, args.icg_threshold, args.fanout_warn)
    worst = sorted(paths, key=lambda p: (-float(p.get("total_fo4", 0.0)), str(p.get("endpoint", ""))))
    top_slice = [
        {
            "endpoint": str(p.get("endpoint", "")),
            "total_fo4": float(p.get("total_fo4", 0.0)),
            "comb_fo4": float(p.get("comb_fo4", 0.0)),
            "worst_operator": str(p.get("worst_operator", "")),
        }
        for p in worst[: max(0, int(args.top_n))]
    ]
    payload = {
        "schema_version": UX_SCHEMA_VERSION,
        "command": "summary",
        "top_module": str(meta.get("top_module", "")),
        "total_paths": len(paths),
        "threshold": thresh,
        "threshold_source": thresh_src,
        "stage_sum_check": sum_check,
        "confidence": risk,
        "top_paths": top_slice,
    }
    lines = [
        f"LDE summary: top={payload['top_module'] or '-'} paths={len(paths)} "
        f"threshold={thresh} ({thresh_src}) stage_sum_ok={sum_check['ok']}",
        f"  high_conf_viol={len(risk['high_confidence_violations'])} "
        f"incomplete_viol={len(risk['incomplete_cut_violations'])} "
        f"cg_viol={len(risk['clock_gating_violations'])} "
        f"timeout={len(risk['timeout_audit'])} "
        f"fn_risk_pass={len(risk['fn_risk_passing'])}",
    ]
    for row in top_slice:
        lines.append(
            f"  {row['total_fo4']:>7.2f} (comb {row['comb_fo4']:.2f})  {row['endpoint']}  [{row['worst_operator']}]"
        )
    _emit_output(payload, "\n".join(lines), args.json, args.output)
    return 0 if sum_check["ok"] else 2


_SV_COMMENT_OR_STR_RE = re.compile(r'"(?:\\.|[^"\\])*"|//[^\n]*|/\*.*?\*/', re.DOTALL)


def _strip_sv_comments(text):
    def _repl(match):
        tok = match.group(0)
        if tok.startswith('"'):
            return '""' + ("\n" * tok.count("\n"))
        if "\n" in tok:
            return "\n" * tok.count("\n")
        return " "

    return _SV_COMMENT_OR_STR_RE.sub(_repl, text)


def _locate_rtl_source(rtl_root, signal_name):
    """Layered source locator: driver > port_connection > declaration (<file>:<min>-<max>)."""
    if not rtl_root or not os.path.isdir(rtl_root):
        return None
    stem = sta_align.bus_stem(signal_name).rsplit(".", 1)[-1]
    if not stem or not re.match(r"^[A-Za-z_][A-Za-z0-9_]*$", stem):
        return None
    id_re = re.compile(r"\b" + re.escape(stem) + r"\b")
    drv_re = re.compile(r"\b(?:assign\s+)?" + re.escape(stem) + r"(?:\[[^\]]*\])?\s*(?:<=|=)(?!=)")
    port_re = re.compile(r"\.\w+\s*\(\s*" + re.escape(stem) + r"\b")
    decl_re = re.compile(r"\b(?:logic|wire|reg|input|output|inout)\b[^;\n]*\b" + re.escape(stem) + r"\b")

    buckets = {"driver": {}, "port_connection": {}, "declaration": {}}
    for dirpath, _dirnames, filenames in os.walk(rtl_root):
        for fn in sorted(filenames):
            if not fn.endswith((".sv", ".svh", ".v", ".vh")):
                continue
            fpath = os.path.join(dirpath, fn)
            rel = os.path.relpath(fpath, rtl_root)
            try:
                with open(fpath, "r", encoding="utf-8", errors="replace") as fh:
                    cleaned = _strip_sv_comments(fh.read())
                for ln, line in enumerate(cleaned.splitlines(), start=1):
                    if not id_re.search(line):
                        continue
                    if drv_re.search(line):
                        buckets["driver"].setdefault(rel, []).append(ln)
                    elif port_re.search(line):
                        buckets["port_connection"].setdefault(rel, []).append(ln)
                    elif decl_re.search(line):
                        buckets["declaration"].setdefault(rel, []).append(ln)
            except OSError:
                continue

    for kind in ("driver", "port_connection", "declaration"):
        hits = buckets[kind]
        if hits:
            rel = sorted(hits.keys())[0]
            lns = hits[rel]
            lo, hi = min(lns), max(lns)
            span = f"{rel}:{lo}" if lo == hi else f"{rel}:{lo}-{hi}"
            return {"kind": kind, "location": span, "lines": sorted(lns)[:20]}
    return None


def _cmd_explain(argv):
    ap = argparse.ArgumentParser(prog="lde explain", description="Single-endpoint offline root-cause explanation")
    ap.add_argument("--lde-json", required=True, help="Primary LDE JSON report")
    ap.add_argument("--endpoint", required=True, help="Endpoint exact name, glob, or substring")
    ap.add_argument("--from", dest="from_key", default="", help="Optional startpoint filter")
    ap.add_argument("--through", default="", help="Optional required stage signal filter")
    ap.add_argument("--compare", default="", help="Optional second LDE JSON report for side-by-side delta")
    ap.add_argument("--rtl-root", default="", help="Optional RTL root dir for layered source location")
    ap.add_argument("--sta-report", default="", help="Optional STA report for side-by-side context")
    ap.add_argument("--json", action="store_true", help="Emit strict versioned JSON")
    ap.add_argument("-o", "--output", default="", help="Optional output file path")
    args = ap.parse_args(argv)

    _meta, paths = _load_lde_paths(json_path=args.lde_json)
    cands = [p for p in paths if str(p.get("endpoint", "")) == args.endpoint]
    if not cands:
        cands = [
            p for p in paths
            if fnmatch.fnmatchcase(str(p.get("endpoint", "")), args.endpoint)
            or args.endpoint in str(p.get("endpoint", ""))
        ]
    if args.from_key:
        cands = [p for p in cands if args.from_key in str(p.get("startpoint", ""))]
    if args.through:
        cands = [
            p for p in cands
            if any(args.through in str(st.get("signal", "")) for st in (p.get("stages") or ()))
        ]
    if not cands:
        sys.stderr.write(f"[explain] no endpoint matched {args.endpoint!r}\n")
        return 1

    cands.sort(key=lambda p: (-float(p.get("total_fo4", 0.0)), str(p.get("endpoint", ""))))
    target = cands[0]
    ep = str(target.get("endpoint", ""))
    target_total = float(target.get("total_fo4", 0.0))

    # Runner-ups / siblings inside the same parent scope or bus stem.
    parent = ep.rsplit(".", 1)[0] if "." in ep else ""
    stem = sta_align.bus_stem(ep)
    siblings = [
        p for p in paths
        if str(p.get("endpoint", "")) != ep
        and (sta_align.bus_stem(str(p.get("endpoint", ""))) == stem or (parent and str(p.get("endpoint", "")).startswith(parent + ".")))
    ]
    siblings.sort(key=lambda p: (-float(p.get("total_fo4", 0.0)), str(p.get("endpoint", ""))))
    runner_ups = [
        {
            "endpoint": str(s.get("endpoint", "")),
            "total_fo4": float(s.get("total_fo4", 0.0)),
            "margin": round(target_total - float(s.get("total_fo4", 0.0)), 4),
        }
        for s in siblings[:5]
    ]

    compare_info = None
    if args.compare:
        _cm, cpaths = _load_lde_paths(json_path=args.compare)
        cmap = {str(p.get("endpoint", "")): p for p in cpaths}
        if ep in cmap:
            cp = cmap[ep]
            compare_info = {
                "endpoint": ep,
                "other_total_fo4": float(cp.get("total_fo4", 0.0)),
                "other_comb_fo4": float(cp.get("comb_fo4", 0.0)),
                "delta_total_fo4": round(target_total - float(cp.get("total_fo4", 0.0)), 4),
                "delta_comb_fo4": round(float(target.get("comb_fo4", 0.0)) - float(cp.get("comb_fo4", 0.0)), 4),
            }

    sta_info = None
    if args.sta_report:
        sr = sta_parser.parse_report_timing(args.sta_report)
        worst_map = sta_parser.aggregate_worst_view(sr.paths)
        aligned = sta_align.align_sta_to_lde(list(worst_map.values()), paths)
        ep_matches = [m for m in aligned["matched"] if m.get("lde_endpoint") == ep]
        if ep_matches:
            sta_info = min(
                ep_matches,
                key=lambda m: (
                    m["sta_slack_ns"] if m.get("sta_slack_ns") is not None else math.inf,
                    -(m.get("sta_arrival_ns") or 0.0),
                    str(m.get("sta_endpoint", "")),
                ),
            )

    rtl_loc = _locate_rtl_source(args.rtl_root, ep) if args.rtl_root else None
    stage_sum_check = validate_stage_sum_equation([target])
    payload = {
        "schema_version": UX_SCHEMA_VERSION,
        "command": "explain",
        "endpoint": ep,
        "total_fo4": target_total,
        "comb_fo4": float(target.get("comb_fo4", 0.0)),
        "ff_overhead": float(target.get("ff_overhead", 0.0) or 0.0),
        "startpoint": str(target.get("startpoint", "")),
        "worst_operator": str(target.get("worst_operator", "")),
        "stages": target.get("stages") or [],
        "stage_sum_check": stage_sum_check,
        "runner_ups": runner_ups,
        "compare": compare_info,
        "sta_context": sta_info,
        "rtl_location": rtl_loc,
    }
    lines = [
        f"LDE explain: {ep} total={target_total:.2f} comb={payload['comb_fo4']:.2f} "
        f"ff={payload['ff_overhead']:.2f} worst_op={payload['worst_operator'] or '-'}",
    ]
    if rtl_loc:
        lines.append(f"  RTL ({rtl_loc['kind']}): {rtl_loc['location']}")
    if compare_info:
        lines.append(
            f"  Compare delta: total={compare_info['delta_total_fo4']:+.2f} "
            f"comb={compare_info['delta_comb_fo4']:+.2f}"
        )
    if runner_ups:
        ru = runner_ups[0]
        lines.append(f"  Runner-up: {ru['endpoint']} ({ru['total_fo4']:.2f}, margin={ru['margin']:+.2f})")
    if sta_info:
        lines.append(
            f"  STA: comb={sta_info['sta_comb_ns']}ns slack={sta_info['sta_slack_ns']}ns "
            f"levels={sta_info['sta_func_levels']}/{sta_info['sta_raw_levels']}"
        )
    _emit_output(payload, "\n".join(lines), args.json, args.output)
    return 0


def _index_tuple_of(ep):
    s = _PIN_SUFFIX_RE.sub("", ep)
    return tuple(_INDEX_TUPLE_RE.findall(s))


def _bucket_rename_match(unmatched_before, unmatched_after):
    """O(N) bucketed 1-to-1 index-preserving rename matcher (refuses many-to-one)."""
    b_buckets = {}
    a_buckets = {}
    for ep in sorted(unmatched_before):
        parent = ep.rsplit(".", 1)[0] if "." in ep else ""
        key = (parent, _index_tuple_of(ep))
        b_buckets.setdefault(key, []).append(ep)
    for ep in sorted(unmatched_after):
        parent = ep.rsplit(".", 1)[0] if "." in ep else ""
        key = (parent, _index_tuple_of(ep))
        a_buckets.setdefault(key, []).append(ep)
    pairs = []
    ambiguous = []
    for key in sorted(set(b_buckets) & set(a_buckets)):
        bs = b_buckets[key]
        as_ = a_buckets[key]
        if len(bs) == 1 and len(as_) == 1:
            pairs.append((bs[0], as_[0]))
        else:
            ambiguous.append({"bucket": [key[0], list(key[1])], "before": bs, "after": as_})
    return pairs, ambiguous


def _stage_deltas(before_p, after_p):
    b_ops = {}
    a_ops = {}
    for st in before_p.get("stages") or ():
        op = str(st.get("operator", ""))
        b_ops[op] = b_ops.get(op, 0.0) + float(st.get("delay", 0.0))
    for st in after_p.get("stages") or ():
        op = str(st.get("operator", ""))
        a_ops[op] = a_ops.get(op, 0.0) + float(st.get("delay", 0.0))
    deltas = {}
    for op in sorted(set(b_ops) | set(a_ops)):
        d = round(a_ops.get(op, 0.0) - b_ops.get(op, 0.0), 4)
        if abs(d) > 1e-6:
            deltas[op] = d
    return deltas


def _submodule_of(ep):
    parts = ep.split(".")
    if len(parts) >= 3:
        return ".".join(parts[:2])
    return parts[0] if parts else ""


def _cmd_diff(argv):
    ap = argparse.ArgumentParser(prog="lde diff", description="Rename-aware before/after LDE comparison")
    ap.add_argument("--before", required=True, help="Baseline LDE JSON path")
    ap.add_argument("--after", required=True, help="Candidate LDE JSON path")
    ap.add_argument("--bus-dedup", action="store_true", help="Collapse buses to worst representative per stem")
    ap.add_argument("--threshold", type=float, default=None, help="Explicit delay threshold override")
    ap.add_argument("--profile", default="", help="Optional JSON threshold profile")
    ap.add_argument("--corner", default="", help="Optional corner selector inside profile")
    ap.add_argument("--top-n", type=int, default=20, help="Max changed entries in text view")
    ap.add_argument("--json", action="store_true", help="Emit strict versioned JSON")
    ap.add_argument("-o", "--output", default="", help="Optional output file path")
    args = ap.parse_args(argv)

    _bm, b_paths = _load_lde_paths(json_path=args.before)
    _am, a_paths = _load_lde_paths(json_path=args.after)
    if args.bus_dedup:
        b_paths = sta_align.dedup_by_bus_stem(b_paths, mode="lde")
        a_paths = sta_align.dedup_by_bus_stem(a_paths, mode="lde")
    thresh, thresh_src = resolve_threshold(args.threshold, args.profile or None, args.corner or None)

    b_map = {str(p.get("endpoint", "")): p for p in b_paths}
    a_map = {str(p.get("endpoint", "")): p for p in a_paths}
    exact_eps = sorted(set(b_map) & set(a_map))
    rem_b = sorted(set(b_map) - set(a_map))
    rem_a = sorted(set(a_map) - set(b_map))
    renamed_pairs, ambiguous_renames = _bucket_rename_match(rem_b, rem_a)

    matched_rows = []
    used_b = set(exact_eps)
    used_a = set(exact_eps)
    for ep in exact_eps:
        bp, ap_ = b_map[ep], a_map[ep]
        matched_rows.append({
            "before_endpoint": ep,
            "after_endpoint": ep,
            "match_mode": "exact",
            "before_total": float(bp.get("total_fo4", 0.0)),
            "after_total": float(ap_.get("total_fo4", 0.0)),
            "delta_total": round(float(ap_.get("total_fo4", 0.0)) - float(bp.get("total_fo4", 0.0)), 4),
            "before_comb": float(bp.get("comb_fo4", 0.0)),
            "after_comb": float(ap_.get("comb_fo4", 0.0)),
            "delta_comb": round(float(ap_.get("comb_fo4", 0.0)) - float(bp.get("comb_fo4", 0.0)), 4),
            "stage_deltas": _stage_deltas(bp, ap_),
        })
    for bep, aep in renamed_pairs:
        used_b.add(bep)
        used_a.add(aep)
        bp, ap_ = b_map[bep], a_map[aep]
        matched_rows.append({
            "before_endpoint": bep,
            "after_endpoint": aep,
            "match_mode": "rename_inferred",
            "before_total": float(bp.get("total_fo4", 0.0)),
            "after_total": float(ap_.get("total_fo4", 0.0)),
            "delta_total": round(float(ap_.get("total_fo4", 0.0)) - float(bp.get("total_fo4", 0.0)), 4),
            "before_comb": float(bp.get("comb_fo4", 0.0)),
            "after_comb": float(ap_.get("comb_fo4", 0.0)),
            "delta_comb": round(float(ap_.get("comb_fo4", 0.0)) - float(bp.get("comb_fo4", 0.0)), 4),
            "stage_deltas": _stage_deltas(bp, ap_),
        })

    matched_rows.sort(key=lambda r: (-abs(r["delta_total"]), r["before_endpoint"]))
    by_sub = {}
    regressed = 0
    improved = 0
    unchanged = 0
    for r in matched_rows:
        sm = _submodule_of(r["after_endpoint"])
        entry = by_sub.setdefault(sm, {"count": 0, "max_delta": 0.0, "regressed": 0, "improved": 0})
        entry["count"] += 1
        if abs(r["delta_total"]) > abs(entry["max_delta"]):
            entry["max_delta"] = r["delta_total"]
        if r["delta_total"] > 1e-6:
            regressed += 1
            entry["regressed"] += 1
        elif r["delta_total"] < -1e-6:
            improved += 1
            entry["improved"] += 1
        else:
            unchanged += 1

    new_viol = [
        r["after_endpoint"] for r in matched_rows
        if r["before_total"] < thresh and r["after_total"] >= thresh
    ]
    fixed_viol = [
        r["before_endpoint"] for r in matched_rows
        if r["before_total"] >= thresh and r["after_total"] < thresh
    ]

    payload = {
        "schema_version": UX_SCHEMA_VERSION,
        "command": "diff",
        "threshold": thresh,
        "threshold_source": thresh_src,
        "exact_count": len(exact_eps),
        "renamed_count": len(renamed_pairs),
        "ambiguous_renames": ambiguous_renames,
        "removed_endpoints": sorted(set(b_map) - used_b),
        "added_endpoints": sorted(set(a_map) - used_a),
        "regressed_count": regressed,
        "improved_count": improved,
        "unchanged_count": unchanged,
        "new_violations": new_viol,
        "fixed_violations": fixed_viol,
        "by_submodule": dict(sorted(by_sub.items())),
        "entries": matched_rows,
    }
    lines = [
        f"LDE diff: exact={len(exact_eps)} renamed={len(renamed_pairs)} "
        f"regressed={regressed} improved={improved} unchanged={unchanged} "
        f"threshold={thresh} ({thresh_src})",
    ]
    for r in matched_rows[: max(0, int(args.top_n))]:
        lines.append(
            f"  {r['delta_total']:+7.2f}  {r['before_endpoint']} -> {r['after_endpoint']} [{r['match_mode']}]"
        )
    _emit_output(payload, "\n".join(lines), args.json, args.output)
    return 0


def _run_lde_subprocess(cmd, label):
    env = knobs.env_copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    return subprocess.run(cmd, env=env, capture_output=True, text=True)


def _cmd_sta(argv):
    ap = argparse.ArgumentParser(prog="lde sta", description="Offline or live STA report alignment and correlation")
    ap.add_argument("--sta-report", required=True, help="Generic report_timing file (plain or .gz)")
    ap.add_argument("--lde-json", default="", help="LDE JSON report path")
    ap.add_argument("--lde-csv", default="", help="LDE CSV report path")
    ap.add_argument("--after-lde-json", default="", help="Optional second LDE JSON for dual-RTL delta")
    ap.add_argument("--synth-map", default="", help="Optional JSON with merged_flops/deleted_flops/icg_groups")
    ap.add_argument("--netlist-json", default="", help="Optional Yosys/generic netlist JSON for SDFF-aware levels")
    ap.add_argument("--netlist-top", default="", help="Optional top module inside netlist JSON")
    ap.add_argument("--view", default="", help="Filter STA report to a single named view/scenario")
    ap.add_argument("--strict-views", action="store_true", help="Fail closed when multiple views exist without --view")
    ap.add_argument("--root-prefix", default="", help="Optional RTL root instance prefix for scoping")
    ap.add_argument("--bus-dedup", action="store_true", help="Collapse buses to worst representative per stem")
    ap.add_argument("--max-per-group", type=int, default=0, help="Per-group cap applied strictly after alignment")
    ap.add_argument("--no-worst-view", action="store_true", help="Keep all STA paths instead of worst-view per endpoint")
    ap.add_argument("--live", action="store_true", help="Run live constrained LDE subprocess re-walks (zero pyslang in parent)")
    ap.add_argument("--top", default="", help="Top module name (required with --live)")
    ap.add_argument("--rtl-files", nargs="+", default=[], help="RTL source files (required with --live)")
    ap.add_argument("--lde-arg", action="append", default=[], help="Extra flag forwarded to lde.py subprocess under --live")
    ap.add_argument("--live-max", type=int, default=20, help="Maximum matched STA paths to re-walk live")
    ap.add_argument("--live-constrain-from", action="store_true", help="Forward resolved STA startpoint via --from under --live")
    ap.add_argument("--json", action="store_true", help="Emit strict versioned JSON")
    ap.add_argument("-o", "--output", default="", help="Optional output file path")
    args = ap.parse_args(argv)

    sr = sta_parser.parse_report_timing(
        args.sta_report,
        view_filter=args.view or None,
        strict_views=bool(args.strict_views),
    )
    sta_paths = list(sr.paths) if args.no_worst_view else list(sta_parser.aggregate_worst_view(sr.paths).values())
    after_paths = None
    if args.after_lde_json:
        _am, after_paths = _load_lde_paths(json_path=args.after_lde_json)
    synth_map = None
    if args.synth_map:
        with open(args.synth_map, "r", encoding="utf-8") as fh:
            synth_map = _json_load_strict(fh)
    nl_levels = None
    if args.netlist_json:
        nl_levels = sta_parser.analyze_netlist_levels(
            args.netlist_json,
            top_module=args.netlist_top or None,
        )

    lde_py = os.path.join(os.path.dirname(os.path.abspath(__file__)), "lde.py")
    live_walked = 0
    if args.live:
        if not args.top:
            raise ValueError("--live requires --top")
        if not args.rtl_files:
            raise ValueError("--live requires --rtl-files")
        if int(args.live_max) < 1:
            raise ValueError(f"--live-max must be >= 1, got {args.live_max!r}")

    def _short_err(proc):
        err_s = (proc.stderr or "").strip()
        out_s = (proc.stdout or "").strip()
        combined = "\n".join(x for x in (err_s, out_s) if x)
        if not combined:
            return "(no output)"
        key_lines = [ln for ln in combined.splitlines() if "[ERROR]" in ln or "[featab]" in ln or "ERROR" in ln]
        if key_lines:
            return " | ".join(key_lines[-3:])[-400:]
        return (err_s or out_s)[-300:]

    with tempfile.TemporaryDirectory(prefix="lde_sta_live_") as td:
        if args.lde_json or args.lde_csv:
            _lm, lde_paths = _load_lde_paths(json_path=args.lde_json, csv_path=args.lde_csv)
        elif args.live:
            base_json = os.path.join(td, "base.json")
            base_cmd = (
                [sys.executable, "-B", lde_py]
                + list(args.lde_arg)
                + ["--top", args.top, "--terminal-only",
                   "--no-report", "--format", "json", "-o", base_json]
                + list(args.rtl_files)
            )
            bp = _run_lde_subprocess(base_cmd, "base")
            if bp.returncode != 0 or not os.path.isfile(base_json):
                raise ValueError(
                    f"live baseline LDE failed (rc={bp.returncode}): {_short_err(bp)}"
                )
            _lm, lde_paths = _load_lde_paths(json_path=base_json)
        else:
            raise ValueError("Provide --lde-json or --lde-csv (or --live with --top and --rtl-files)")

        aligned = sta_align.align_sta_to_lde(
            sta_paths,
            lde_paths,
            root_prefix=args.root_prefix,
            synth_map=synth_map,
            after_lde_paths=after_paths,
            netlist_levels=nl_levels,
            bus_dedup=bool(args.bus_dedup),
            max_per_group=int(args.max_per_group or 0),
        )

        if args.live:
            sp_trie = sta_align.EndpointPrefixTree([str(r.get("endpoint", "")) for r in lde_paths])
            for idx, row in enumerate(aligned["matched"][: int(args.live_max)]):
                ep_json = os.path.join(td, f"live_{idx}.json")
                cmd = [sys.executable, "-B", lde_py]
                cmd.extend(args.lde_arg)
                cmd.extend([
                    "--top", args.top,
                    "--to", row["lde_endpoint"],
                    "--no-report",
                    "--format", "json",
                    "-o", ep_json,
                ])
                from_used = ""
                if args.live_constrain_from:
                    raw_sp = (row.get("sta_startpoint") or "").strip()
                    if raw_sp:
                        sp_match = sp_trie.align_endpoint(raw_sp, root_prefix=args.root_prefix, synth_map=synth_map)
                        if sp_match["status"] == "matched":
                            from_used = sp_match["lde_endpoint"]
                            if from_used.endswith("_dpin"):
                                from_used = from_used[:-5]
                        elif sp_match["reason"] == "absent":
                            norm_segs, _ = sta_align.normalize_endpoint_segments(raw_sp, strip_pin_suffix=True)
                            norm_name = sta_align.bus_stem(".".join(norm_segs))
                            if "/" in raw_sp or "." in raw_sp:
                                from_used = norm_name
                            else:
                                from_used = f"{args.top}.{norm_name}" if norm_name else ""
                        else:
                            row["live_error"] = (
                                f"startpoint alignment failed ({sp_match['reason']}): {raw_sp}"
                            )
                            continue
                        if from_used:
                            cmd.extend(["--from", from_used])
                cmd.extend(args.rtl_files)
                lp = _run_lde_subprocess(cmd, row["lde_endpoint"])
                if lp.returncode == 0 and os.path.isfile(ep_json):
                    _em, epaths = _load_lde_paths(json_path=ep_json)
                    if epaths:
                        ep0 = epaths[0]
                        row["live_total_fo4"] = float(ep0.get("total_fo4", 0.0))
                        row["live_comb_fo4"] = float(ep0.get("comb_fo4", 0.0))
                        row["live_ff_overhead"] = float(ep0.get("ff_overhead", 0.0) or 0.0)
                        row["live_stages"] = ep0.get("stages") or []
                        if from_used:
                            row["live_from_used"] = from_used
                        live_walked += 1
                    else:
                        row["live_error"] = "live LDE returned zero paths"
                else:
                    row["live_error"] = _short_err(lp)

    payload = {
        "schema_version": UX_SCHEMA_VERSION,
        "command": "sta",
        "sta_report": sr.path,
        "views": list(sr.views),
        "skipped_checks": sr.skipped_checks,
        "alignment": aligned,
    }
    if args.live:
        payload["live_mode"] = True
        payload["live_walked"] = live_walked
    if nl_levels is not None:
        payload["netlist_summary"] = {
            "top_module": nl_levels["top_module"],
            "max_raw_levels": nl_levels["max_raw_levels"],
            "max_func_levels": nl_levels["max_func_levels"],
            "sdff_functional_se_count": nl_levels["sdff_functional_se_count"],
            "cycles_broken": nl_levels["cycles_broken"],
        }
    st = aligned["stats"]
    lines = [
        f"LDE sta: matched={aligned['matched_count']}/{aligned['total_sta_paths']} "
        f"(rate={aligned['match_rate']:.3f}) spearman={st['spearman']} mae={st['mae']}",
    ]
    if args.live:
        lines.append(f"  live_walked={live_walked}")
    if aligned["unmatched_reasons"]:
        lines.append(f"  unmatched_reasons: {aligned['unmatched_reasons']}")
    _emit_output(payload, "\n".join(lines), args.json, args.output)
    return 0


def dispatch(argv):
    """Dispatch an offline zero-pyslang subcommand and return process exit code."""
    if not argv:
        return 1
    cmd = argv[0]
    rest = argv[1:]
    try:
        if cmd == "doctor":
            return _cmd_doctor(rest)
        if cmd == "summary":
            return _cmd_summary(rest)
        if cmd == "explain":
            return _cmd_explain(rest)
        if cmd == "diff":
            return _cmd_diff(rest)
        if cmd == "sta":
            return _cmd_sta(rest)
    except (ValueError, OSError, sta_parser.STAParseError) as exc:
        sys.stderr.write(f"[{cmd}] ERROR: {exc}\n")
        return 1
    sys.stderr.write(f"Unknown offline subcommand: {cmd!r}\n")
    return 1


__all__ = [
    "UX_SCHEMA_VERSION",
    "SUBCOMMANDS",
    "_json_dumps_strict",
    "resolve_threshold",
    "validate_stage_sum_equation",
    "classify_confidence_and_risk",
    "dispatch",
]
