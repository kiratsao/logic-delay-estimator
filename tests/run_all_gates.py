#!/usr/bin/env python3
"""Run all Phase 1 + Wave 2A/2B/3A/3B/4A/4B/5A/5B/5C gates with strict ResourceWarning checking."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import os
import signal
import subprocess
import sys
import tempfile
import time
import unittest
import warnings

TESTS_DIR = os.path.dirname(os.path.abspath(__file__))
if TESTS_DIR not in sys.path:
    sys.path.insert(0, TESTS_DIR)

import _lde_test_util as util  # noqa: E402

MODULES = (
    "test_architecture_gates",
    "test_golden_equivalence",
    "test_determinism",
    "test_phase2a_frontend",
    "test_phase2b_frontend",
    "test_phase3a_comb",
    "test_phase3b_bool_arith",
    "test_phase4a_cache",
    "test_phase4b_parallel_live_sta",
    "test_phase5_sta_ux",
    "test_phase5b_eval_gates",
    "test_phase5c_modeling",
    "test_pr2_review_round1",
    "test_pr2_review_round2",
    "test_pr2_review_round3",
    "test_pr2_review_round4",
    "test_pr2_review_round5",
    "test_pr2_review_round6",
    "test_pr2_review_round7",
    "test_pr2_review_round8",
    "test_pr2_review_round9",
    "test_pr2_review_round10",
    "test_pr2_review_round11",
    "test_pr2_review_round12",
    "test_pr2_review_round13",
    "test_pr2_review_round14",
    "test_pr2_review_round15",
    "test_pr2_review_round16",
    "test_pr2_review_round17",
    "test_pr2_review_round18",
    "test_pr2_review_round19",
    "test_pr2_review_round20",
    "test_pr2_review_round21",
    "test_pr2_review_round22",
    "test_pr2_review_round23",
    "test_pr2_review_round24",
    "test_pr2_review_round25",
    "test_pr2_review_round26",
    "test_pr2_review_round27",
    "test_pr2_review_round28",
    "test_pr2_review_round29",
    "test_pr2_review_round30",
    "test_pr2_review_round31",
    "test_wave0_infra",
    "test_wave_a1b_gates",
    "test_wave_a1c_gates",
    "test_wave_a1e_gates",
)

PART1_MODULES = MODULES[:9]
PART2_MODULES = MODULES[9:16]
PART3_MODULES = MODULES[16:26]
PART4_MODULES = MODULES[26:36]
PART5_MODULES = MODULES[36:]

# Schedule empirically longest modules first (LPT, measured with zygote=off) to minimize straggler tail under --jobs > 1.
_PRIORITY_ORDER = (
    "test_pr2_review_round31",
    "test_pr2_review_round22",
    "test_pr2_review_round30",
    "test_pr2_review_round29",
    "test_pr2_review_round23",
    "test_pr2_review_round27",
    "test_pr2_review_round12",
    "test_pr2_review_round28",
    "test_pr2_review_round24",
    "test_pr2_review_round18",
    "test_pr2_review_round15",
    "test_pr2_review_round25",
    "test_pr2_review_round10",
    "test_phase5b_eval_gates",
    "test_pr2_review_round13",
    "test_pr2_review_round14",
    "test_pr2_review_round26",
    "test_pr2_review_round9",
    "test_pr2_review_round11",
    "test_pr2_review_round4",
    "test_phase4b_parallel_live_sta",
    "test_phase4a_cache",
    "test_pr2_review_round20",
    "test_pr2_review_round1",
    "test_golden_equivalence",
    "test_pr2_review_round21",
    "test_pr2_review_round17",
    "test_determinism",
    "test_pr2_review_round16",
    "test_phase5c_modeling",
    "test_phase3b_bool_arith",
    "test_architecture_gates",
)
_PRIORITY_RANK = {m: i for i, m in enumerate(_PRIORITY_ORDER)}


def _terminate_proc_group(proc, term_grace_s=5.0):
    if os.name == "posix":
        pgid = proc.pid

        def _pgrp_alive():
            try:
                os.killpg(pgid, 0)
            except ProcessLookupError:
                return False
            except PermissionError:
                return True
            except OSError:
                return False
            return True

        if proc.poll() is None or _pgrp_alive():
            try:
                os.killpg(pgid, signal.SIGTERM)
            except OSError:
                if proc.poll() is None:
                    proc.terminate()
            deadline = time.monotonic() + term_grace_s
            while time.monotonic() < deadline:
                if proc.poll() is not None and not _pgrp_alive():
                    return
                time.sleep(0.05)
            try:
                os.killpg(pgid, signal.SIGKILL)
            except OSError:
                if proc.poll() is None:
                    proc.kill()
            try:
                proc.wait(timeout=5.0)
            except subprocess.TimeoutExpired:
                pass
    else:
        if proc.poll() is None:
            proc.kill()
            try:
                proc.wait(timeout=5.0)
            except subprocess.TimeoutExpired:
                pass


def _run_one_module(mod_name, env, timeout_s):
    cmd = util.python_cmd(os.path.join(TESTS_DIR, "_lde_test_util.py"), "--run-module", mod_name)
    t0 = time.monotonic()
    kwargs = {
        "cwd": util.ROOT,
        "env": env,
        "stdin": subprocess.DEVNULL,
        "stdout": subprocess.PIPE,
        "stderr": subprocess.PIPE,
        "text": True,
    }
    if os.name == "posix":
        kwargs["start_new_session"] = True
    proc = subprocess.Popen(cmd, **kwargs)
    timed_out = False
    try:
        stdout, stderr = proc.communicate(timeout=timeout_s)
    except subprocess.TimeoutExpired:
        timed_out = True
        _terminate_proc_group(proc)
        try:
            stdout, stderr = proc.communicate(timeout=5.0)
        except subprocess.TimeoutExpired:
            for pipe in (proc.stdout, proc.stderr):
                if pipe is not None:
                    try:
                        pipe.close()
                    except OSError:
                        pass
            stdout, stderr = "", ""
    elapsed = time.monotonic() - t0
    if timed_out:
        return {
            "module": mod_name,
            "ran": 0,
            "failures": 0,
            "errors": 1,
            "skipped": 0,
            "elapsed": round(elapsed, 3),
            "ok": False,
            "timed_out": True,
            "stdout": stdout,
            "stderr": stderr,
            "returncode": proc.returncode,
        }
    parsed = util.parse_module_result(stdout)
    if parsed is None:
        return {
            "module": mod_name,
            "ran": 0,
            "failures": 0,
            "errors": 1,
            "skipped": 0,
            "elapsed": round(elapsed, 3),
            "ok": False,
            "timed_out": False,
            "stdout": stdout,
            "stderr": stderr,
            "returncode": proc.returncode,
        }
    parsed["elapsed"] = round(elapsed, 3)
    parsed["timed_out"] = False
    parsed["stdout"] = stdout
    parsed["stderr"] = stderr
    parsed["returncode"] = proc.returncode
    if proc.returncode != 0:
        parsed["ok"] = False
    return parsed


def _select_modules(part):
    if part == "1":
        return PART1_MODULES
    if part == "2":
        return PART2_MODULES
    if part == "3":
        return PART3_MODULES
    if part == "4":
        return PART4_MODULES
    if part == "5":
        return PART5_MODULES
    return MODULES


def main(argv=None):
    ap = argparse.ArgumentParser(description="Run LDE gate suites.")
    ap.add_argument("--part", choices=("1", "2", "3", "4", "5", "all"), default="all")
    ap.add_argument("--jobs", type=int, default=1,
                    help="Concurrent test-module workers (default: 1, single-process in-process mode).")
    ap.add_argument("--timeout", type=float, default=600.0,
                    help="Per-module wall-clock timeout in seconds (used when --jobs > 1).")
    ap.add_argument("--profile", choices=("fast", "full"), default="full",
                    help="fast skips slow Yosys/Verilator cross-checks; full runs everything.")
    ap.add_argument("--zygote", action="store_true", default=False,
                    help="Opt-in Linux fork-zygote for non-time-bounded calls (--profile fast only; off in default and --profile full).")
    args = ap.parse_args(argv)
    if args.jobs < 1:
        ap.error("--jobs must be >= 1")
    if args.timeout <= 0:
        ap.error("--timeout must be > 0")
    if args.zygote and args.profile != "fast":
        ap.error("--zygote is only allowed with --profile fast (must stay off in default and --profile full)")

    selected = _select_modules(args.part)
    t0 = time.monotonic()

    with tempfile.TemporaryDirectory(prefix="lde_pycache_") as pycache_dir:
        worker_env = util.base_python_env(
            extra_env={
                util.PROFILE_ENV: args.profile,
                util.GATE_JOBS_ENV: str(args.jobs),
            },
            pycache_prefix=pycache_dir,
        )
        worker_env.pop(util.ZYGOTE_SOCK_ENV, None)
        worker_env.pop(util.ZYGOTE_ENV_SIG_ENV, None)
        zygote = None
        zygote_active = False
        if args.zygote:
            worker_env.pop(util.NO_ZYGOTE_ENV, None)
            zygote = util.ZygoteServer(pycache_prefix=pycache_dir, base_env=worker_env)
        else:
            worker_env[util.NO_ZYGOTE_ENV] = "1"
        if args.jobs == 1:
            saved_env = os.environ.copy()
            saved_pycache_prefix = sys.pycache_prefix
            os.environ.clear()
            os.environ.update(worker_env)
            sys.pycache_prefix = pycache_dir
            try:
                if zygote is not None:
                    zygote_active = zygote.start()
                    if zygote_active:
                        os.environ[util.ZYGOTE_SOCK_ENV] = zygote.sock_path
                        os.environ[util.ZYGOTE_ENV_SIG_ENV] = zygote.env_sig
                    else:
                        os.environ[util.NO_ZYGOTE_ENV] = "1"
                warnings.simplefilter("error", ResourceWarning)
                loader = unittest.TestLoader()
                suite = unittest.TestSuite()
                for mod in selected:
                    suite.addTests(loader.loadTestsFromName(mod))
                runner = unittest.TextTestRunner(verbosity=2)
                result = runner.run(suite)
            finally:
                if zygote is not None:
                    zygote.close()
                sys.pycache_prefix = saved_pycache_prefix
                os.environ.clear()
                os.environ.update(saved_env)
            total_ran = result.testsRun
            total_fail = len(result.failures)
            total_err = len(result.errors)
            total_skip = len(result.skipped)
            ok = result.wasSuccessful()
        else:
            scheduled = sorted(
                selected,
                key=lambda m: (_PRIORITY_RANK.get(m, len(_PRIORITY_ORDER)), selected.index(m)),
            )
            results_by_mod = {}
            try:
                if zygote is not None:
                    zygote_active = zygote.start()
                    if zygote_active:
                        worker_env[util.ZYGOTE_SOCK_ENV] = zygote.sock_path
                        worker_env[util.ZYGOTE_ENV_SIG_ENV] = zygote.env_sig
                    else:
                        worker_env[util.NO_ZYGOTE_ENV] = "1"
                with ThreadPoolExecutor(max_workers=min(args.jobs, len(scheduled))) as pool:
                    futs = {
                        pool.submit(_run_one_module, mod, worker_env, args.timeout): mod
                        for mod in scheduled
                    }
                    for fut in as_completed(futs):
                        res = fut.result()
                        results_by_mod[res["module"]] = res
                        status = "TIMEOUT" if res["timed_out"] else ("PASS" if res["ok"] else "FAIL")
                        print(
                            f"[{status}] {res['module']:34s} ran={res['ran']:2d} "
                            f"fail={res['failures']} err={res['errors']} skip={res['skipped']} "
                            f"elapsed={res['elapsed']:.2f}s",
                            flush=True,
                        )
            finally:
                if zygote is not None:
                    zygote.close()

            total_ran = sum(results_by_mod[m]["ran"] for m in selected)
            total_fail = sum(results_by_mod[m]["failures"] for m in selected)
            total_err = sum(results_by_mod[m]["errors"] for m in selected)
            total_skip = sum(results_by_mod[m]["skipped"] for m in selected)
            ok = all(results_by_mod[m]["ok"] for m in selected) and total_fail == 0 and total_err == 0

            for mod in selected:
                res = results_by_mod[mod]
                if not res["ok"]:
                    print(f"\n=== OUTPUT FOR {mod} (rc={res['returncode']}) ===", file=sys.stderr)
                    if res["timed_out"]:
                        print(f"Timed out after {args.timeout:.1f}s", file=sys.stderr)
                    if res["stdout"]:
                        print(res["stdout"], file=sys.stderr)
                    if res["stderr"]:
                        print(res["stderr"], file=sys.stderr)

            slowest = sorted(results_by_mod.values(), key=lambda r: r["elapsed"], reverse=True)[:8]
            print(
                "Slowest modules: "
                + ", ".join(f"{r['module']}={r['elapsed']:.2f}s" for r in slowest),
                flush=True,
            )

    dt = time.monotonic() - t0
    tag = "ALL GATES" if args.part == "all" else f"PART {args.part} GATES"
    print(
        f"{tag} {'PASS' if ok else 'FAIL'}: "
        f"profile={args.profile} jobs={args.jobs} zygote={'on' if zygote_active else 'off'} "
        f"modules={len(selected)} ran={total_ran} failures={total_fail} "
        f"errors={total_err} skipped={total_skip} elapsed={dt:.2f}s"
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
