#!/usr/bin/env python3
"""Freeze pre-refactor golden JSON outputs and normalized .rpt body SHA-256 digests."""

import argparse
import glob
import hashlib
import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tests"))
from manifest import GOLDEN_CASES  # noqa: E402

LDE = os.path.join(ROOT, "src", "lde.py")
GOLDEN_DIR = os.path.join(ROOT, "tests", "golden")


def run_case(case, json_path, report_dir=None, extra_args=None, env=None):
    cmd = [sys.executable, "-B", LDE, "--top", case["top"]]
    if case.get("terminal_only", True):
        cmd.append("--terminal-only")
    cmd.extend(["--max-paths", "200", "--format", "json", "-o", json_path])
    if report_dir is None:
        cmd.append("--no-report")
    else:
        cmd.extend(["--report-dir", report_dir])
    cmd.extend(case.get("args", []))
    if extra_args:
        cmd.extend(extra_args)
    cmd.extend(case["files"])
    run_env = os.environ.copy()
    run_env["PYTHONDONTWRITEBYTECODE"] = "1"
    if env:
        run_env.update(env)
    return subprocess.run(cmd, cwd=ROOT, env=run_env, capture_output=True, text=True)


def run_rpt(case, report_dir):
    cmd = [sys.executable, "-B", LDE, "--top", case["top"]]
    if case.get("terminal_only", True):
        cmd.append("--terminal-only")
    cmd.extend(["--max-paths", "200", "--report-dir", report_dir])
    cmd.extend(case.get("args", []))
    cmd.extend(case["files"])
    run_env = os.environ.copy()
    run_env["PYTHONDONTWRITEBYTECODE"] = "1"
    return subprocess.run(cmd, cwd=ROOT, env=run_env, capture_output=True, text=True)


def rpt_body_sha256(report_dir):
    rpts = sorted(glob.glob(os.path.join(report_dir, "lde_*.rpt")))
    if len(rpts) != 1:
        raise RuntimeError(f"Expected 1 .rpt in {report_dir}, found {rpts}")
    with open(rpts[0], "r", encoding="utf-8") as fh:
        body = "".join(ln for ln in fh if not ln.startswith("# "))
    return hashlib.sha256(body.encode("utf-8")).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--freeze", action="store_true", help="Explicitly overwrite tests/golden/")
    args = parser.parse_args()
    if not args.freeze:
        print("Refusing to freeze without explicit --freeze flag.", file=sys.stderr)
        sys.exit(2)

    os.makedirs(GOLDEN_DIR, exist_ok=True)
    rpt_shas = {}
    for case in GOLDEN_CASES:
        cid = case["case_id"]
        out_json = os.path.join(GOLDEN_DIR, f"{cid}.json")
        proc = run_case(case, out_json, report_dir=None)
        if proc.returncode != 0:
            print(f"FAIL {cid} json (rc={proc.returncode}):", file=sys.stderr)
            print(proc.stdout[-2000:], file=sys.stderr)
            print(proc.stderr[-2000:], file=sys.stderr)
            sys.exit(1)
        payload = json.load(open(out_json, "r", encoding="utf-8"))
        paths = payload.get("paths") or []
        if not paths:
            raise RuntimeError(f"Golden {cid} produced 0 paths!")
        worst = max(p["total_fo4"] for p in paths)
        if worst <= 0.0:
            raise RuntimeError(f"Golden {cid} has non-positive worst delay: {worst}")
        with tempfile.TemporaryDirectory(prefix=f"lde_freeze_{cid}_") as tmpdir:
            rproc = run_rpt(case, tmpdir)
            if rproc.returncode != 0:
                print(f"FAIL {cid} rpt (rc={rproc.returncode}):", file=sys.stderr)
                print(rproc.stdout[-2000:], file=sys.stderr)
                print(rproc.stderr[-2000:], file=sys.stderr)
                sys.exit(1)
            rpt_shas[cid] = rpt_body_sha256(tmpdir)
        print(f"FROZEN {cid:26s} paths={len(paths):3d} worst={worst:6.2f} rpt_sha={rpt_shas[cid]}")

    sha_path = os.path.join(GOLDEN_DIR, "rpt_body_sha256.json")
    with open(sha_path, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(rpt_shas, fh, indent=2, sort_keys=True)
        fh.write("\n")
    print(f"Frozen {len(GOLDEN_CASES)} golden case(s) to {GOLDEN_DIR}")


if __name__ == "__main__":
    main()
