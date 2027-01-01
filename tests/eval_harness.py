#!/usr/bin/env python3
"""Wave 5B: Local T0/T1/T2 verification, scaling stress, and anti-cheat harness."""

import argparse
import csv
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
TESTS = os.path.dirname(os.path.abspath(__file__))
DEFAULT_TRUTH_DIR = os.path.join(TESTS, "truth")
DEFAULT_ENDPOINT_BASELINE = os.path.join(TESTS, "t2_endpoint_baseline.json")

for _p in (SRC, TESTS):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import sta_align
import sta_parser
import sv_generators
import ux_cli

_FORBIDDEN_LINEAGE = ("lowrisc", "ibex", "opentitan")
_LEAK_TOKENS = ("__lde_", "_tmp_ssa_", "@@", "$auto$")

CALIB_DESIGNS = (
    {"design_id": "t01_basic_comb", "top": "t01_basic_comb", "files": ("tests/rtl/t01_basic_comb.sv",), "args": ()},
    {"design_id": "t02_mux_priority", "top": "t02_mux_priority", "files": ("tests/rtl/t02_mux_priority.sv",), "args": ()},
    {"design_id": "t03_arith_param", "top": "t03_arith_param", "files": ("tests/rtl/t03_arith_param.sv",), "args": ()},
    {"design_id": "t04_generate_hier", "top": "t04_generate_hier", "files": ("tests/rtl/t04_generate_hier.sv",), "args": ()},
    {"design_id": "t09_reconv_loop", "top": "t09_reconv_loop", "files": ("tests/rtl/t09_reconv_loop.sv",), "args": ()},
    {"design_id": "calib_cam_prio16", "top": "calib_cam_prio16", "files": ("calib_rtl/calib_cam_prio16.sv",), "args": (), "generated": "cam_prio16"},
    {"design_id": "calib_wide_mux16", "top": "calib_wide_mux16", "files": ("calib_rtl/calib_wide_mux16.sv",), "args": (), "generated": "wide_mux16"},
    {"design_id": "calib_carry_chain12", "top": "calib_carry_chain12", "files": ("calib_rtl/calib_carry_chain12.sv",), "args": (), "generated": "carry_chain12"},
    {"design_id": "calib_alu_mix", "top": "calib_alu_mix", "files": ("calib_rtl/calib_alu_mix.sv",), "args": (), "generated": "alu_mix"},
)


def _check_no_forbidden_lineage(path_or_text):
    low = str(path_or_text).lower()
    for bad in _FORBIDDEN_LINEAGE:
        if bad in low:
            raise AssertionError(f"Forbidden holdout lineage reference detected: {bad!r} in {path_or_text!r}")


def _sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _resolve_design_files(design, truth_dir=DEFAULT_TRUTH_DIR):
    out = []
    for rel in design["files"]:
        _check_no_forbidden_lineage(rel)
        if design.get("generated"):
            p = os.path.join(truth_dir, rel)
        else:
            p = os.path.join(ROOT, rel)
        out.append(p)
    return out


def _generated_sv_map():
    return {
        "calib_rtl/calib_cam_prio16.sv": sv_generators.gen_cam_priority(16, width=8, module_name="calib_cam_prio16"),
        "calib_rtl/calib_wide_mux16.sv": sv_generators.gen_wide_onehot_mux(16, width=16, module_name="calib_wide_mux16"),
        "calib_rtl/calib_carry_chain12.sv": sv_generators.gen_serial_carry_chain(12, width=8, module_name="calib_carry_chain12"),
        "calib_rtl/calib_alu_mix.sv": sv_generators.gen_calib_alu_mix(module_name="calib_alu_mix"),
    }


def _run_lde_json(sv_files, top_module, extra_args=(), terminal_only=True):
    """Run LDE CLI and return (parsed_json, raw_bytes, stdout, stderr, returncode)."""
    with tempfile.TemporaryDirectory(prefix="lde_eval_") as td:
        out_j = os.path.join(td, "report.json")
        cmd = [
            sys.executable, "-B", os.path.join(SRC, "lde.py"),
            "--top", top_module,
            "--no-report",
            "--format", "json",
            "-o", out_j,
        ]
        if terminal_only:
            cmd.append("--terminal-only")
        cmd.extend(extra_args)
        cmd.extend(sv_files)
        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        proc = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True)
        if proc.returncode != 0 or not os.path.isfile(out_j):
            return None, b"", proc.stdout, proc.stderr, proc.returncode
        with open(out_j, "rb") as fh:
            raw = fh.read()
        return json.loads(raw.decode("utf-8")), raw, proc.stdout, proc.stderr, proc.returncode


def _canonical_json_digest(report_obj):
    norm = {
        "paths": report_obj.get("paths") or [],
        "total_paths": (report_obj.get("metadata") or {}).get("total_paths", 0),
        "top_module": (report_obj.get("metadata") or {}).get("top_module", ""),
    }
    blob = json.dumps(norm, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    return hashlib.sha256(blob).hexdigest()


def _normalize_yosys_name(raw_name, top_module):
    n = str(raw_name or "").strip().lstrip("\\")
    if not n or n.startswith("$"):
        return ""
    if n.startswith(top_module + "."):
        return n
    return f"{top_module}.{n}"


def extract_yosys_rtl_truth(sv_files, top_module):
    """Synthesize SV with Yosys 0.33 and recover per-bus-stem logic levels."""
    with tempfile.TemporaryDirectory(prefix="lde_yosys_") as td:
        out_j = os.path.join(td, "netlist.json")
        read_cmd = " ".join(f"read_verilog -sv {p}" for p in sv_files)
        script = (
            f"{read_cmd}; hierarchy -check -top {top_module}; "
            "proc; flatten; opt; techmap; "
            "abc -g AND,NAND,OR,NOR,XOR,XNOR,MUX; opt_clean; "
            f"write_json {out_j}"
        )
        proc = subprocess.run(["yosys", "-q", "-p", script], capture_output=True, text=True)
        if proc.returncode != 0 or not os.path.isfile(out_j):
            raise RuntimeError(f"Yosys failed for {top_module}: {proc.stderr.strip()}")
        nl = sta_parser.analyze_netlist_levels(out_j, top_module=top_module)
        with open(out_j, "r", encoding="utf-8") as fh:
            data = json.load(fh)
        mod = data["modules"][top_module]
        bit2rtl = {}
        for nn, info in sorted((mod.get("netnames") or {}).items()):
            if not isinstance(info, dict) or info.get("hide_name"):
                continue
            bits = info.get("bits") or []
            for idx, b in enumerate(bits):
                if isinstance(b, int):
                    lbl = f"{nn}[{idx}]" if len(bits) > 1 else nn
                    norm = _normalize_yosys_name(lbl, top_module)
                    if norm:
                        bit2rtl.setdefault(b, []).append(norm)
        stem_levels = {}
        for cname, cinfo in sorted((mod.get("cells") or {}).items()):
            if not isinstance(cinfo, dict):
                continue
            ctype = str(cinfo.get("type", ""))
            if "DFF" not in ctype.upper() and "SDFF" not in ctype.upper():
                continue
            conns = cinfo.get("connections") or {}
            q_bits = conns.get("Q") or conns.get("QN") or []
            ep_key = f"{top_module}.{cname}"
            if ep_key not in nl["endpoints"]:
                continue
            raw_lvl = int(nl["endpoints"][ep_key]["raw_levels"])
            func_lvl = int(nl["endpoints"][ep_key]["func_levels"])
            for qb in q_bits:
                if not isinstance(qb, int):
                    continue
                for rname in bit2rtl.get(qb, ()):
                    stem = sta_align.bus_stem(rname)
                    cur = stem_levels.get(stem)
                    if cur is None:
                        stem_levels[stem] = [raw_lvl, func_lvl]
                    else:
                        if raw_lvl > cur[0]:
                            cur[0] = raw_lvl
                        if func_lvl > cur[1]:
                            cur[1] = func_lvl
        for ep_name, info in sorted(nl["endpoints"].items()):
            if info.get("cell_type") != "OUTPUT_PORT":
                continue
            norm = _normalize_yosys_name(ep_name, top_module)
            if not norm:
                continue
            stem = sta_align.bus_stem(norm)
            raw_lvl = int(info["raw_levels"])
            func_lvl = int(info["func_levels"])
            cur = stem_levels.get(stem)
            if cur is None:
                stem_levels[stem] = [raw_lvl, func_lvl]
            else:
                if raw_lvl > cur[0]:
                    cur[0] = raw_lvl
                if func_lvl > cur[1]:
                    cur[1] = func_lvl
        return {
            "top_module": top_module,
            "stems": {k: {"raw_levels": v[0], "func_levels": v[1]} for k, v in sorted(stem_levels.items())},
            "max_raw_levels": int(nl["max_raw_levels"]),
            "max_func_levels": int(nl["max_func_levels"]),
        }


def _collect_truth_files(truth_dir):
    files = []
    for dirpath, _dirnames, filenames in os.walk(truth_dir):
        for fn in sorted(filenames):
            full = os.path.join(dirpath, fn)
            rel = os.path.relpath(full, truth_dir).replace(os.sep, "/")
            if rel == "MANIFEST.sha256":
                continue
            files.append(rel)
    return sorted(files)


def write_truth_manifest(truth_dir):
    rels = _collect_truth_files(truth_dir)
    lines = []
    for rel in rels:
        sha = _sha256_file(os.path.join(truth_dir, rel))
        lines.append(f"{sha}  {rel}\n")
    mpath = os.path.join(truth_dir, "MANIFEST.sha256")
    with open(mpath, "w", encoding="utf-8", newline="\n") as fh:
        fh.writelines(lines)
    return mpath


def verify_truth_manifest(truth_dir):
    """Fail-closed exact manifest verification (catches added, missing, or modified files)."""
    mpath = os.path.join(truth_dir, "MANIFEST.sha256")
    if not os.path.isfile(mpath):
        return False, ["missing MANIFEST.sha256"]
    expected = {}
    issues = []
    with open(mpath, "r", encoding="utf-8") as fh:
        for ln, raw in enumerate(fh, start=1):
            line = raw.rstrip("\n")
            if not line:
                continue
            parts = line.split("  ", 1)
            if len(parts) != 2 or not re.fullmatch(r"[0-9a-f]{64}", parts[0]):
                issues.append(f"malformed manifest line {ln}")
                continue
            sha_exp, rel = parts
            if rel in expected:
                issues.append(f"duplicate manifest entry: {rel}")
                continue
            expected[rel] = sha_exp
    actual_rels = set(_collect_truth_files(truth_dir))
    exp_rels = set(expected.keys())
    for extra in sorted(actual_rels - exp_rels):
        issues.append(f"unexpected file: {extra}")
    for miss in sorted(exp_rels - actual_rels):
        issues.append(f"missing file: {miss}")
    for rel in sorted(exp_rels & actual_rels):
        got = _sha256_file(os.path.join(truth_dir, rel))
        if got != expected[rel]:
            issues.append(f"sha256 mismatch: {rel}")
    return len(issues) == 0, issues


def _lde_stems_from_paths(paths):
    out = {}
    for p in paths:
        ep = str(p.get("endpoint", ""))
        stem = sta_align.bus_stem(ep)
        comb = float(p.get("comb_fo4", 0.0))
        total = float(p.get("total_fo4", 0.0))
        cur = out.get(stem)
        if cur is None or (comb, total) > (cur["comb_fo4"], cur["total_fo4"]):
            out[stem] = {"comb_fo4": comb, "total_fo4": total, "endpoint": ep}
    return out


def _compute_t2_metrics(truth_rows, lde_by_design):
    matched_pairs = []
    per_design = {}
    total_lde_stems = 0
    total_matched = 0
    total_unsupported = 0

    for did in sorted(truth_rows.keys()):
        y_stems = truth_rows[did]
        lde_info = lde_by_design.get(did) or {"paths": [], "unsupported_count": 0}
        l_stems = _lde_stems_from_paths(lde_info["paths"])
        total_unsupported += int(lde_info.get("unsupported_count", 0))
        common = sorted(set(y_stems.keys()) & set(l_stems.keys()))
        total_lde_stems += len(l_stems)
        total_matched += len(common)
        # When Yosys exposes port aliases on the same Q bit, count all LDE stems matched.
        rate = round(len(common) / len(l_stems), 6) if l_stems else 0.0
        per_design[did] = {
            "lde_stems": len(l_stems),
            "yosys_stems": len(y_stems),
            "matched_stems": len(common),
            "match_rate": rate,
            "missing_stems": sorted(set(l_stems.keys()) - set(y_stems.keys())),
        }
        for stem in common:
            matched_pairs.append({
                "key": f"{did}:{stem}",
                "design_id": did,
                "stem": stem,
                "yosys_raw": float(y_stems[stem]["raw_levels"]),
                "yosys_func": float(y_stems[stem]["func_levels"]),
                "lde_comb": float(l_stems[stem]["comb_fo4"]),
                "lde_total": float(l_stems[stem]["total_fo4"]),
            })

    match_rate = round(total_matched / total_lde_stems, 6) if total_lde_stems else 0.0
    xs = [p["lde_comb"] for p in matched_pairs]
    ys = [p["yosys_func"] for p in matched_pairs]
    spearman = sta_align._spearman(xs, ys)

    deep = [p for p in matched_pairs if p["yosys_func"] >= 8.0]
    deep_spearman = sta_align._spearman([p["lde_comb"] for p in deep], [p["yosys_func"] for p in deep])
    deep_mae = round(sum(abs(p["lde_comb"] - p["yosys_func"]) for p in deep) / len(deep), 6) if deep else None
    diffs = [p["lde_comb"] - p["yosys_func"] for p in matched_pairs]
    worst_under = round(min(diffs), 6) if diffs else None

    k_truth = min(8, len(matched_pairs))
    k_lde = min(10, len(matched_pairs))
    top_y = {p["key"] for p in sorted(matched_pairs, key=lambda r: (-r["yosys_func"], r["key"]))[:k_truth]}
    top_l = {p["key"] for p in sorted(matched_pairs, key=lambda r: (-r["lde_comb"], r["key"]))[:k_lde]}
    top_k_recall = round(len(top_y & top_l) / len(top_y), 6) if top_y else 0.0

    return {
        "matched_stem_count": total_matched,
        "total_lde_stems": total_lde_stems,
        "endpoint_match_rate": match_rate,
        "bus_dedup_spearman": spearman,
        "deep_cone_count": len(deep),
        "deep_cone_spearman": deep_spearman,
        "deep_cone_mae": deep_mae,
        "worst_underestimate": worst_under,
        "top_k_recall": top_k_recall,
        "unsupported_count": total_unsupported,
        "matched_endpoints": {p["key"]: p["lde_comb"] for p in sorted(matched_pairs, key=lambda r: r["key"])},
        "per_design": per_design,
    }


def _count_unsupported(paths):
    cnt = 0
    for p in paths:
        for st in p.get("stages") or ():
            if str(st.get("operator", "")) in ("TIMEOUT", "Unresolved", "Blackbox", "Truncated"):
                cnt += 1
                break
    return cnt


def _run_lde_on_calib(truth_dir=DEFAULT_TRUTH_DIR):
    out = {}
    for design in CALIB_DESIGNS:
        sv_files = _resolve_design_files(design, truth_dir=truth_dir)
        rep, _raw, _so, _se, rc = _run_lde_json(sv_files, design["top"], design["args"], terminal_only=True)
        if rc != 0 or rep is None:
            raise RuntimeError(f"LDE failed on calibration design {design['design_id']} (rc={rc})")
        paths = rep.get("paths") or []
        out[design["design_id"]] = {
            "paths": paths,
            "unsupported_count": _count_unsupported(paths),
        }
    return out


def build_truth_cache(truth_dir=DEFAULT_TRUTH_DIR):
    """Generate calib_rtl/*.sv, synthesize Yosys truth CSV, calibrate thresholds, write manifest."""
    os.makedirs(os.path.join(truth_dir, "calib_rtl"), exist_ok=True)
    for rel, body in sorted(_generated_sv_map().items()):
        out_p = os.path.join(truth_dir, rel)
        with open(out_p, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(body)

    truth_rows = {}
    csv_path = os.path.join(truth_dir, "yosys_truth.csv")
    with open(csv_path, "w", encoding="utf-8", newline="\n") as fh:
        w = csv.writer(fh, lineterminator="\n")
        w.writerow(["design_id", "top_module", "bus_stem", "raw_levels", "func_levels"])
        for design in CALIB_DESIGNS:
            sv_files = _resolve_design_files(design, truth_dir=truth_dir)
            yinfo = extract_yosys_rtl_truth(sv_files, design["top"])
            truth_rows[design["design_id"]] = yinfo["stems"]
            for stem, lvls in sorted(yinfo["stems"].items()):
                w.writerow([design["design_id"], design["top"], stem, lvls["raw_levels"], lvls["func_levels"]])

    lde_by_design = _run_lde_on_calib(truth_dir=truth_dir)
    metrics = _compute_t2_metrics(truth_rows, lde_by_design)
    sp = metrics["bus_dedup_spearman"]
    if sp is None:
        raise RuntimeError("Cannot establish thresholds: bus_dedup_spearman is None")
    if metrics["endpoint_match_rate"] < 0.90:
        raise RuntimeError(f"Calibration match rate below 0.90: {metrics['endpoint_match_rate']}")

    # Set conservative ratchet floors slightly below measured baseline to block real regressions.
    thresholds = {
        "schema_version": 1,
        "min_match_rate": 0.90,
        "min_bus_dedup_spearman": round(max(0.50, sp - 0.05), 4),
        "min_top_k_recall": round(max(0.50, metrics["top_k_recall"] - 0.125), 4),
        "max_unsupported_count": int(metrics["unsupported_count"]),
        "max_worst_underestimate_drop": 5.0,
        "max_deep_cone_mae_increase": 2.0,
        "max_deep_cone_spearman_drop": 0.05,
        "max_endpoint_drop_fo4": 2.0,
        "max_endpoint_drop_frac": 0.25,
        "max_endpoint_ratio_over": 1.5,
        "max_endpoint_over_pad_fo4": 2.0,
        "baseline_worst_underestimate": metrics["worst_underestimate"],
        "baseline_matched_stem_count": metrics["matched_stem_count"],
        "baseline_spearman": sp,
        "baseline_deep_cone_spearman": metrics["deep_cone_spearman"],
        "baseline_deep_cone_mae": metrics["deep_cone_mae"],
        "baseline_top_k_recall": metrics["top_k_recall"],
        "per_endpoint_baseline_comb_fo4": metrics["matched_endpoints"],
        "per_design_min_matched": {
            did: int(info["matched_stems"])
            for did, info in sorted(metrics["per_design"].items())
        },
    }
    tpath = os.path.join(truth_dir, "thresholds.json")
    with open(tpath, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(ux_cli._json_dumps_strict(thresholds) + "\n")

    write_truth_manifest(truth_dir)
    return {"metrics": metrics, "thresholds": thresholds, "truth_dir": truth_dir}


def _load_truth_csv(csv_path):
    rows = {}
    with open(csv_path, "r", encoding="utf-8", newline="") as fh:
        reader = csv.DictReader(fh)
        for row in reader:
            did = row["design_id"]
            rows.setdefault(did, {})[row["bus_stem"]] = {
                "raw_levels": int(row["raw_levels"]),
                "func_levels": int(row["func_levels"]),
            }
    return rows


def run_t0_gates():
    """Fast T0 invariant checks: stage sums, zero leaks/timeouts, coverage, determinism."""
    sys.path.insert(0, TESTS)
    from manifest import GOLDEN_CASES
    by_id = {c["case_id"]: c for c in GOLDEN_CASES}
    sample_ids = ("t01_basic_comb", "t02_mux_priority", "t03_arith_param", "wrap_cc_lzc32", "wrap_cc_fifo8")
    failures = []
    checked = {}
    for cid in sample_ids:
        case = by_id[cid]
        files = [os.path.join(ROOT, f) for f in case["files"]]
        r1, _b1, so1, se1, rc1 = _run_lde_json(files, case["top"], case["args"], terminal_only=True)
        r2, _b2, _so2, _se2, rc2 = _run_lde_json(files, case["top"], case["args"], terminal_only=True)
        if rc1 != 0 or r1 is None or rc2 != 0 or r2 is None:
            failures.append(f"{cid}: non-zero rc ({rc1}, {rc2})")
            continue
        paths = r1.get("paths") or []
        meta = r1.get("metadata") or {}
        if len(paths) == 0:
            failures.append(f"{cid}: zero paths reported")
        if int(meta.get("total_paths", -1)) != len(paths):
            failures.append(f"{cid}: coverage mismatch total_paths={meta.get('total_paths')} len={len(paths)}")
        if "[SKIPPED-BUDGET]" in (so1 + se1):
            failures.append(f"{cid}: [SKIPPED-BUDGET] emitted")
        sc = ux_cli.validate_stage_sum_equation(paths)
        if not sc["ok"]:
            failures.append(f"{cid}: stage sum mismatch {sc['mismatches'][:3]}")
        eps = [str(p.get("endpoint", "")) for p in paths]
        if len(eps) != len(set(eps)):
            failures.append(f"{cid}: duplicate endpoints")
        for p in paths:
            ep = str(p.get("endpoint", ""))
            if any(tok in ep for tok in _LEAK_TOKENS):
                failures.append(f"{cid}: leaked internal name in endpoint {ep!r}")
            for st in p.get("stages") or ():
                op = str(st.get("operator", ""))
                sig = str(st.get("signal", ""))
                if op == "TIMEOUT":
                    failures.append(f"{cid}: TIMEOUT stage on {ep!r}")
                if any(tok in sig for tok in _LEAK_TOKENS):
                    failures.append(f"{cid}: leaked internal name in stage {sig!r}")
        d1 = _canonical_json_digest(r1)
        d2 = _canonical_json_digest(r2)
        if d1 != d2:
            failures.append(f"{cid}: non-deterministic JSON digest {d1} != {d2}")
        checked[cid] = {"paths": len(paths), "digest": d1[:16]}
    return {
        "schema_version": 1,
        "tier": "T0",
        "passed": len(failures) == 0,
        "checked": checked,
        "failures": failures,
    }


def _verilator_sim_hash(sv_path, module_name, tb_code, td):
    import _lde_test_util as _test_util

    del td  # kept for caller signature compatibility
    build_flags = (
        "-Wno-fatal", "-Wno-DECLFILENAME", "-Wno-UNUSEDSIGNAL",
        "-Wno-WIDTHTRUNC", "-Wno-WIDTHEXPAND", "--top-module", module_name,
    )
    build, sim = _test_util.run_verilator_cached(
        sv_path, module_name, tb_code, build_flags, is_path=True,
    )
    if build is not None and build.returncode != 0:
        raise RuntimeError(f"Verilator build failed for {module_name}: {build.stderr.strip()}")
    if sim.returncode != 0:
        raise RuntimeError(f"Verilator sim failed for {module_name}: {sim.stderr.strip()}")
    return sim.stdout.strip()


def _max_comb(paths):
    if not paths:
        return 0.0
    return max(float(p.get("comb_fo4", 0.0)) for p in paths)


def _check_five_styles():
    failures = []
    details = {}
    with tempfile.TemporaryDirectory(prefix="lde_5style_") as td:
        for extra in (False, True):
            tag = "extra" if extra else "base"
            fam = sv_generators.gen_five_style_family(extra_stage=extra)
            paths_by_style = {}
            for sname, body in sorted(fam.items()):
                sp = os.path.join(td, f"{sname}_{tag}.sv")
                with open(sp, "w", encoding="utf-8", newline="\n") as fh:
                    fh.write(body)
                paths_by_style[sname] = sp

            # Yosys formal equivalence (all 5 styles vs style_assign).
            ref_p = paths_by_style["style_assign"]
            for sname in ("style_always_comb", "style_function", "style_packed_struct", "style_generate_for"):
                ys_cmd = (
                    f"read_verilog -sv {ref_p}; hierarchy -check -top style_assign; proc; flatten; opt; design -stash gold; "
                    f"read_verilog -sv {paths_by_style[sname]}; hierarchy -check -top {sname}; proc; flatten; opt; "
                    f"design -copy-from gold -as style_assign style_assign; "
                    f"equiv_make style_assign {sname} equiv; "
                    "prep -top equiv; async2sync; equiv_simple; equiv_induct; equiv_status -assert"
                )
                yp = subprocess.run(["yosys", "-q", "-p", ys_cmd], capture_output=True, text=True)
                if yp.returncode != 0:
                    failures.append(f"5style yosys equiv failed ({sname}, {tag}): {yp.stderr.strip()}")

            # Verilator 2-state simulation equivalence across ALL 5 styles.
            sim_hashes = {}
            for sname, sp in sorted(paths_by_style.items()):
                tb = sv_generators.gen_five_style_verilator_tb(sname, n_vectors=256, seed=2026)
                sim_hashes[sname] = _verilator_sim_hash(sp, sname, tb, td)
            if len(set(sim_hashes.values())) != 1:
                failures.append(f"5style verilator hash mismatch ({tag}): {sim_hashes}")

            # LDE comb depth spread across ALL 5 styles.
            combs = {}
            for sname, sp in sorted(paths_by_style.items()):
                rep, _raw, _so, _se, rc = _run_lde_json([sp], sname, terminal_only=True)
                if rc != 0 or rep is None:
                    failures.append(f"5style LDE failed ({sname}, {tag}): rc={rc}")
                    continue
                combs[sname] = round(_max_comb(rep.get("paths") or []), 4)
            spread = round(max(combs.values()) - min(combs.values()), 4) if combs else 0.0
            if spread > 0.5:
                failures.append(f"5style LDE spread too wide ({tag}): {spread} {combs}")
            details[tag] = {"sim_hashes": sim_hashes, "lde_comb": combs, "spread": spread}

        # Pure combinational monotonicity across extra stage.
        base_c = details["base"]["lde_comb"]
        extra_c = details["extra"]["lde_comb"]
        for sname in sorted(base_c.keys()):
            if sname in extra_c and not (extra_c[sname] > base_c[sname]):
                failures.append(f"5style monotonicity failed ({sname}): base={base_c[sname]} extra={extra_c[sname]}")
    return details, failures


def _check_rename_invariance(seed):
    from manifest import GOLDEN_CASES
    by_id = {c["case_id"]: c for c in GOLDEN_CASES}
    case_ids = (
        "t01_basic_comb",
        "t02_mux_priority",
        "t03_arith_param",
        "t04_generate_hier",
        "t09_reconv_loop",
        "wrap_cc_lzc32",
        "wrap_cc_popcount32",
    )
    failures = []
    results = {}
    for cid in case_ids:
        case = by_id[cid]
        orig_paths = [os.path.join(ROOT, f) for f in case["files"]]
        rep_orig, _b1, _so1, _se1, rc1 = _run_lde_json(orig_paths, case["top"], case["args"], terminal_only=True)
        if rc1 != 0 or rep_orig is None:
            failures.append(f"rename orig failed: {cid}")
            continue
        files_dict = {}
        for p in orig_paths:
            with open(p, "r", encoding="utf-8") as fh:
                files_dict[p] = fh.read()
        scrambled_dict, rmap = sv_generators.scramble_sv_sources(files_dict, seed=seed)
        new_top = rmap.get(case["top"], case["top"])
        with tempfile.TemporaryDirectory(prefix="lde_ren_") as td:
            scr_paths = []
            # Keep original basenames under temp dir so include paths stay valid.
            for idx, p in enumerate(orig_paths):
                sp = os.path.join(td, f"{idx}_{os.path.basename(p)}")
                with open(sp, "w", encoding="utf-8", newline="\n") as fh:
                    fh.write(scrambled_dict[p])
                scr_paths.append(sp)
            rep_scr, _b2, _so2, _se2, rc2 = _run_lde_json(scr_paths, new_top, case["args"], terminal_only=True)
            if rc2 != 0 or rep_scr is None:
                failures.append(f"rename scrambled failed: {cid} (rc={rc2})")
                continue
        orig_map = {
            sv_generators.remap_endpoint_name(p["endpoint"], rmap): (
                round(float(p["total_fo4"]), 4),
                round(float(p["comb_fo4"]), 4),
                round(float(p.get("ff_overhead", 0.0)), 4),
            )
            for p in (rep_orig.get("paths") or [])
        }
        scr_map = {
            str(p["endpoint"]): (
                round(float(p["total_fo4"]), 4),
                round(float(p["comb_fo4"]), 4),
                round(float(p.get("ff_overhead", 0.0)), 4),
            )
            for p in (rep_scr.get("paths") or [])
        }
        if orig_map != scr_map:
            o_keys = sorted(set(orig_map) - set(scr_map))[:3]
            s_keys = sorted(set(scr_map) - set(orig_map))[:3]
            val_diffs = [
                (k, orig_map[k], scr_map[k])
                for k in sorted(set(orig_map) & set(scr_map))
                if orig_map[k] != scr_map[k]
            ][:3]
            failures.append(f"rename drift on {cid}: missing={o_keys} extra={s_keys} diffs={val_diffs}")
        results[cid] = {"paths": len(orig_map), "renamed_top": new_top}
    return results, failures


def _cam_log_scaling_ok(cam):
    if len(cam) != 4:
        return False
    if not (cam[4] < cam[8] < cam[16] < cam[32]):
        return False
    return (cam[32] - cam[4]) <= 3.0 * (cam[8] - cam[4]) + 1e-6


def _mux_log_scaling_ok(mux):
    if len(mux) != 3:
        return False
    if not (mux[4] < mux[8] < mux[16]):
        return False
    return (mux[16] - mux[4]) <= 2.0 * (mux[8] - mux[4]) + 1e-6


def _chain_linear_scaling_ok(chain):
    if len(chain) != 3:
        return False
    if not (chain[4] < chain[8] < chain[16]):
        return False
    d0 = chain[8] - chain[4]
    d1 = chain[16] - chain[8]
    return d0 >= 1.0 and d1 >= 1.5 * d0


def _check_scaling_laws():
    failures = []
    details = {}
    with tempfile.TemporaryDirectory(prefix="lde_scale_") as td:
        def _measure(name, body):
            sp = os.path.join(td, f"{name}.sv")
            with open(sp, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(body)
            rep, _raw, _so, _se, rc = _run_lde_json([sp], name, terminal_only=True)
            if rc != 0 or rep is None:
                failures.append(f"scale run failed: {name} rc={rc}")
                return None, []
            paths = rep.get("paths") or []
            sc = ux_cli.validate_stage_sum_equation(paths)
            if not sc["ok"]:
                failures.append(f"scale stage sum failed: {name}")
            return _max_comb(paths), paths

        cam = {}
        for n in (4, 8, 16, 32):
            val, _ps = _measure(
                f"cam_{n}",
                sv_generators.gen_cam_priority(n, width=8, module_name=f"cam_{n}", style="rev_overwrite"),
            )
            if val is not None:
                cam[n] = val
        if len(cam) == 4 and not _cam_log_scaling_ok(cam):
            failures.append(f"CAM not strictly O(log N): {cam}")
        details["cam_priority"] = cam

        cam_brk = {}
        for n in (4, 8, 16, 32):
            val, _ps = _measure(
                f"cam_brk_{n}",
                sv_generators.gen_cam_priority(n, width=8, module_name=f"cam_brk_{n}", style="break_loop"),
            )
            if val is not None:
                cam_brk[n] = val
        if len(cam_brk) == 4 and not _cam_log_scaling_ok(cam_brk):
            failures.append(f"CAM break_loop not strictly O(log N): {cam_brk}")
        if cam != cam_brk:
            failures.append(f"CAM rev_overwrite vs break_loop mismatch: {cam} != {cam_brk}")
        details["cam_priority_break"] = cam_brk

        cam_sticky = {}
        for n in (4, 8, 16, 32):
            val, _ps = _measure(
                f"cam_stk_{n}",
                sv_generators.gen_cam_priority(n, width=8, module_name=f"cam_stk_{n}", style="sticky_flag"),
            )
            if val is not None:
                cam_sticky[n] = val
        if len(cam_sticky) == 4 and not _cam_log_scaling_ok(cam_sticky):
            failures.append(f"CAM sticky_flag not strictly O(log N): {cam_sticky}")
        if cam != cam_sticky:
            failures.append(f"CAM rev_overwrite vs sticky_flag mismatch: {cam} != {cam_sticky}")
        details["cam_priority_sticky"] = cam_sticky

        mux = {}
        for n in (4, 8, 16):
            val, _ps = _measure(f"mux_{n}", sv_generators.gen_wide_onehot_mux(n, width=16, module_name=f"mux_{n}"))
            if val is not None:
                mux[n] = val
        if len(mux) == 3 and not _mux_log_scaling_ok(mux):
            failures.append(f"Wide mux not strictly O(log N): {mux}")
        details["wide_onehot_mux"] = mux

        chain = {}
        for n in (4, 8, 16):
            val, _ps = _measure(f"chain_{n}", sv_generators.gen_serial_carry_chain(n, width=8, module_name=f"chain_{n}"))
            if val is not None:
                chain[n] = val
        if len(chain) == 3 and not _chain_linear_scaling_ok(chain):
            failures.append(f"Serial chain not linear O(N): {chain}")
        details["serial_carry_chain"] = chain

        age = {}
        for n in (4, 8):
            val, _ps = _measure(f"age_{n}", sv_generators.gen_age_matrix_select(n, module_name=f"age_{n}"))
            if val is not None:
                age[n] = val
        if len(age) == 2 and not (age[4] <= age[8]):
            failures.append(f"Age matrix non-monotonic: {age}")
        details["age_matrix"] = age

        icg = {}
        for w in (8, 16):
            val, ps = _measure(f"icg_{w}", sv_generators.gen_icg_enable_cone(width=w, enable_depth=4, module_name=f"icg_{w}"))
            if val is not None:
                stems = sorted({sta_align.bus_stem(p["endpoint"]) for p in ps})
                icg[w] = {"max_comb": val, "stems": stems}
                if not any("q_clr" in s for s in stems):
                    failures.append(f"ICG {w} missing q_clr path: {stems}")
        details["icg_enable_cone"] = icg
    return details, failures


def _check_expr_fuzzer(seed):
    failures = []
    with tempfile.TemporaryDirectory(prefix="lde_fuzz_") as td:
        mod = "fuzz_expr_top"
        sv_p = os.path.join(td, f"{mod}.sv")
        with open(sv_p, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(sv_generators.gen_random_sv_expr_module(seed=seed, count=10, module_name=mod))
        tb = sv_generators.gen_fuzz_verilator_tb(mod, count=10, n_vectors=128, seed=seed)
        sim_hash = _verilator_sim_hash(sv_p, mod, tb, td)
        rep, _raw, _so, _se, rc = _run_lde_json([sv_p], mod, terminal_only=True)
        if rc != 0 or rep is None:
            failures.append(f"fuzz LDE failed for seed={seed} rc={rc}")
            return {"seed": seed, "sim_hash": sim_hash}, failures
        paths = rep.get("paths") or []
        sc = ux_cli.validate_stage_sum_equation(paths)
        if not sc["ok"]:
            failures.append(f"fuzz stage sum failed for seed={seed}")
        for p in paths:
            for st in p.get("stages") or ():
                if str(st.get("operator", "")) == "TIMEOUT":
                    failures.append(f"fuzz TIMEOUT for seed={seed} on {p['endpoint']}")
        return {"seed": seed, "sim_hash": sim_hash, "paths": len(paths), "max_comb": round(_max_comb(paths), 4)}, failures


def run_t1_gates(seed=1337):
    """T1 checks: 5-style equiv, rename-invariance, scaling laws, and seeded expr fuzzer."""
    styles, f_styles = _check_five_styles()
    renames, f_ren = _check_rename_invariance(seed)
    scaling, f_scale = _check_scaling_laws()
    fuzz, f_fuzz = _check_expr_fuzzer(seed)
    failures = f_styles + f_ren + f_scale + f_fuzz
    return {
        "schema_version": 1,
        "tier": "T1",
        "seed": int(seed),
        "passed": len(failures) == 0,
        "five_styles": styles,
        "rename_invariance": renames,
        "scaling": scaling,
        "fuzzer": fuzz,
        "failures": failures,
    }


def run_t2_gates(truth_dir=DEFAULT_TRUTH_DIR, lde_override_fn=None):
    """T2 cached-truth gate (never invokes Yosys; verifies MANIFEST.sha256 fail-closed)."""
    t0 = time.monotonic()
    ok_man, man_issues = verify_truth_manifest(truth_dir)
    if not ok_man:
        return {
            "schema_version": 1,
            "tier": "T2",
            "passed": False,
            "manifest_ok": False,
            "failures": [f"manifest verification failed: {m}" for m in man_issues],
            "elapsed_s": round(time.monotonic() - t0, 3),
        }

    csv_path = os.path.join(truth_dir, "yosys_truth.csv")
    thresh_path = os.path.join(truth_dir, "thresholds.json")
    truth_rows = _load_truth_csv(csv_path)
    with open(thresh_path, "r", encoding="utf-8") as fh:
        thresholds = json.load(fh)

    lde_by_design = lde_override_fn(truth_dir) if lde_override_fn is not None else _run_lde_on_calib(truth_dir=truth_dir)
    metrics = _compute_t2_metrics(truth_rows, lde_by_design)
    failures = []

    if metrics["endpoint_match_rate"] < float(thresholds["min_match_rate"]):
        failures.append(f"endpoint_match_rate {metrics['endpoint_match_rate']} < {thresholds['min_match_rate']}")
    if metrics["bus_dedup_spearman"] is None or metrics["bus_dedup_spearman"] < float(thresholds["min_bus_dedup_spearman"]):
        failures.append(f"bus_dedup_spearman {metrics['bus_dedup_spearman']} < {thresholds['min_bus_dedup_spearman']}")
    if metrics["top_k_recall"] < float(thresholds["min_top_k_recall"]):
        failures.append(f"top_k_recall {metrics['top_k_recall']} < {thresholds['min_top_k_recall']}")
    if metrics["unsupported_count"] > int(thresholds["max_unsupported_count"]):
        failures.append(f"unsupported_count {metrics['unsupported_count']} > {thresholds['max_unsupported_count']}")
    base_wu = thresholds.get("baseline_worst_underestimate")
    if base_wu is not None and metrics["worst_underestimate"] is not None:
        floor_wu = float(base_wu) - float(thresholds.get("max_worst_underestimate_drop", 5.0))
        if metrics["worst_underestimate"] < floor_wu:
            failures.append(f"worst_underestimate {metrics['worst_underestimate']} < {floor_wu}")
    for did, min_m in sorted((thresholds.get("per_design_min_matched") or {}).items()):
        got_m = (metrics["per_design"].get(did) or {}).get("matched_stems", 0)
        if got_m < int(min_m):
            failures.append(f"ratchet {did}: matched_stems {got_m} < {min_m}")

    base_mc = thresholds.get("baseline_matched_stem_count")
    if base_mc is not None and metrics["matched_stem_count"] < int(base_mc):
        failures.append(f"matched_stem_count {metrics['matched_stem_count']} < baseline {int(base_mc)}")

    ep_cfg = {}
    if isinstance(thresholds.get("per_endpoint_baseline_comb_fo4"), dict):
        ep_cfg = thresholds
    elif (
        os.path.abspath(truth_dir) == os.path.abspath(DEFAULT_TRUTH_DIR)
        and os.path.isfile(DEFAULT_ENDPOINT_BASELINE)
    ):
        with open(DEFAULT_ENDPOINT_BASELINE, "r", encoding="utf-8") as fh:
            ep_cfg = json.load(fh)

    def _tol(name, default_val):
        if name in thresholds:
            return float(thresholds[name])
        if name in ep_cfg:
            return float(ep_cfg[name])
        return float(default_val)

    max_dmae_inc = _tol("max_deep_cone_mae_increase", 2.0)
    max_dsp_drop = _tol("max_deep_cone_spearman_drop", 0.05)
    base_dmae = thresholds.get("baseline_deep_cone_mae")
    if base_dmae is not None:
        if metrics["deep_cone_mae"] is None or metrics["deep_cone_mae"] > float(base_dmae) + max_dmae_inc:
            failures.append(
                f"deep_cone_mae {metrics['deep_cone_mae']} > {float(base_dmae) + max_dmae_inc}"
            )
    base_dsp = thresholds.get("baseline_deep_cone_spearman")
    if base_dsp is not None:
        if metrics["deep_cone_spearman"] is None or metrics["deep_cone_spearman"] < float(base_dsp) - max_dsp_drop:
            failures.append(
                f"deep_cone_spearman {metrics['deep_cone_spearman']} < {float(base_dsp) - max_dsp_drop}"
            )

    ep_baselines = ep_cfg.get("per_endpoint_baseline_comb_fo4") or {}
    if ep_baselines:
        max_ep_drop_fo4 = _tol("max_endpoint_drop_fo4", 2.0)
        max_ep_drop_frac = _tol("max_endpoint_drop_frac", 0.25)
        max_ep_ratio_over = _tol("max_endpoint_ratio_over", 1.5)
        max_ep_over_pad = _tol("max_endpoint_over_pad_fo4", 2.0)
        got_eps = metrics.get("matched_endpoints") or {}
        for key, base_v in sorted(ep_baselines.items()):
            if ":" not in key:
                continue
            did, stem = key.split(":", 1)
            if stem not in (truth_rows.get(did) or {}):
                continue
            base_comb = float(base_v)
            if key not in got_eps:
                failures.append(f"endpoint {key}: missing from matched endpoints (baseline {base_comb})")
                continue
            got_comb = float(got_eps[key])
            if base_comb > 0.0 and got_comb <= 0.0:
                failures.append(f"endpoint {key}: collapsed to {got_comb} (baseline {base_comb})")
            elif base_comb > 0.0 and (
                (base_comb - got_comb) > max_ep_drop_fo4
                or got_comb < base_comb * (1.0 - max_ep_drop_frac)
            ):
                failures.append(f"endpoint {key}: dropped to {got_comb} (baseline {base_comb})")
            elif got_comb > base_comb * max_ep_ratio_over + max_ep_over_pad:
                failures.append(f"endpoint {key}: blew up to {got_comb} (baseline {base_comb})")

    return {
        "schema_version": 1,
        "tier": "T2",
        "passed": len(failures) == 0,
        "manifest_ok": True,
        "thresholds": thresholds,
        "metrics": metrics,
        "failures": failures,
        "elapsed_s": round(time.monotonic() - t0, 3),
    }


def _mutate_comb_by_stem(base_data, stem_fn):
    out = {}
    for did, info in base_data.items():
        new_paths = []
        for p in info["paths"]:
            np_ = dict(p)
            stem = sta_align.bus_stem(str(np_.get("endpoint", "")))
            comb = float(np_.get("comb_fo4", 0.0))
            total = float(np_.get("total_fo4", 0.0))
            new_comb = float(stem_fn(did, stem, comb))
            if new_comb != comb:
                np_["comb_fo4"] = new_comb
                np_["total_fo4"] = max(0.0, total + (new_comb - comb))
            new_paths.append(np_)
        out[did] = {"paths": new_paths, "unsupported_count": info["unsupported_count"]}
    return out


def run_mutation_sanity(truth_dir=DEFAULT_TRUTH_DIR):
    """Confirm T2 rejects manifest tampering, inverted/scaled/zeroed delays, and dropped endpoints."""
    base_data = _run_lde_on_calib(truth_dir=truth_dir)
    results = {}

    # (a) Tampered manifest copy
    with tempfile.TemporaryDirectory(prefix="lde_mut_") as td:
        tcopy = os.path.join(td, "truth")
        shutil.copytree(truth_dir, tcopy)
        with open(os.path.join(tcopy, "yosys_truth.csv"), "a", encoding="utf-8", newline="\n") as fh:
            fh.write("tamper,tamper,tamper,0,0\n")
        v_tamper = run_t2_gates(truth_dir=tcopy, lde_override_fn=lambda _d: base_data)
        results["tampered_manifest"] = {"rejected": not v_tamper["passed"], "failures": v_tamper["failures"]}

    # (b) Inverted delays
    def _invert(_d):
        out = {}
        for did, info in base_data.items():
            new_paths = []
            for p in info["paths"]:
                np_ = dict(p)
                np_["comb_fo4"] = -float(p.get("comb_fo4", 0.0))
                np_["total_fo4"] = -float(p.get("total_fo4", 0.0))
                new_paths.append(np_)
            out[did] = {"paths": new_paths, "unsupported_count": info["unsupported_count"]}
        return out

    v_inv = run_t2_gates(truth_dir=truth_dir, lde_override_fn=_invert)
    results["inverted_delays"] = {"rejected": not v_inv["passed"], "failures": v_inv["failures"]}

    # (c) 50% dropped endpoints
    def _drop(_d):
        out = {}
        for did, info in base_data.items():
            ps = sorted(info["paths"], key=lambda r: str(r.get("endpoint", "")))
            out[did] = {"paths": ps[::2], "unsupported_count": info["unsupported_count"]}
        return out

    v_drop = run_t2_gates(truth_dir=truth_dir, lde_override_fn=_drop)
    results["dropped_endpoints"] = {"rejected": not v_drop["passed"], "failures": v_drop["failures"]}

    # (d) Scale all comb_fo4 by 5x
    scaled_5x = _mutate_comb_by_stem(base_data, lambda _did, _stem, c: c * 5.0)
    v_scale5 = run_t2_gates(truth_dir=truth_dir, lde_override_fn=lambda _d: scaled_5x)
    results["scale_x5"] = {"rejected": not v_scale5["passed"], "failures": v_scale5["failures"]}

    # (e) Zero the first 12 non-zero matched stems
    truth_rows = _load_truth_csv(os.path.join(truth_dir, "yosys_truth.csv"))
    base_metrics = _compute_t2_metrics(truth_rows, base_data)
    nonzero_keys = sorted(k for k, v in base_metrics["matched_endpoints"].items() if v > 0.0)
    zero12_set = set(nonzero_keys[:12])
    zero12_data = _mutate_comb_by_stem(
        base_data, lambda did, stem, c: 0.0 if f"{did}:{stem}" in zero12_set else c
    )
    v_zero12 = run_t2_gates(truth_dir=truth_dir, lde_override_fn=lambda _d: zero12_data)
    results["zero_12_endpoints"] = {"rejected": not v_zero12["passed"], "failures": v_zero12["failures"]}

    # (f) Zero every single non-zero matched stem individually
    unrejected = []
    for target_k in nonzero_keys:
        one_data = _mutate_comb_by_stem(
            base_data, lambda did, stem, c, _tk=target_k: 0.0 if f"{did}:{stem}" == _tk else c
        )
        v_one = run_t2_gates(truth_dir=truth_dir, lde_override_fn=lambda _d, _od=one_data: _od)
        if v_one["passed"]:
            unrejected.append(target_k)
    results["zero_every_single_nonzero_endpoint"] = {
        "rejected": len(unrejected) == 0,
        "checked": len(nonzero_keys),
        "unrejected": unrejected,
    }

    all_ok = all(r["rejected"] for r in results.values())
    return {"passed": all_ok, "mutations": results}


def main(argv=None):
    ap = argparse.ArgumentParser(description="Wave 5B T0/T1/T2 evaluation harness")
    ap.add_argument("--tier", choices=("T0", "T1", "T2", "all"), default="T2")
    ap.add_argument("--seed", type=int, default=1337)
    ap.add_argument("--truth-dir", default=DEFAULT_TRUTH_DIR)
    ap.add_argument("--build-truth", action="store_true")
    ap.add_argument("--no-verilator-cache", action="store_true",
                    help="Bypass content-addressed Verilator simulation binary cache.")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)
    if args.no_verilator_cache:
        os.environ["LDE_VERILATOR_NO_CACHE"] = "1"

    if args.build_truth:
        res = build_truth_cache(args.truth_dir)
        out = {
            "schema_version": 1,
            "action": "build_truth",
            "truth_dir": res["truth_dir"],
            "metrics": res["metrics"],
            "thresholds": res["thresholds"],
        }
        sys.stdout.write(ux_cli._json_dumps_strict(out) + "\n")
        return 0

    results = {}
    ok = True
    if args.tier in ("T0", "all"):
        r0 = run_t0_gates()
        results["T0"] = r0
        ok = ok and r0["passed"]
    if args.tier in ("T1", "all"):
        r1 = run_t1_gates(seed=args.seed)
        results["T1"] = r1
        ok = ok and r1["passed"]
    if args.tier in ("T2", "all"):
        r2 = run_t2_gates(truth_dir=args.truth_dir)
        results["T2"] = r2
        ok = ok and r2["passed"]

    payload = {
        "schema_version": 1,
        "tier": args.tier,
        "passed": ok,
        "results": results,
    }
    if args.json:
        sys.stdout.write(ux_cli._json_dumps_strict(payload) + "\n")
    else:
        for tname, robj in results.items():
            sys.stdout.write(f"[{tname}] passed={robj['passed']} failures={len(robj['failures'])}\n")
            for f in robj["failures"]:
                sys.stdout.write(f"  FAIL: {f}\n")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
