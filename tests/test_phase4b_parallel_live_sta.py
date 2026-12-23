#!/usr/bin/env python3
"""Wave 4B gates: Linux CoW fork parallel (--workers), live STA (--live), and NaN rejection."""

import ast
import json
import os
import re
import socket
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
TESTS = os.path.dirname(os.path.abspath(__file__))
if SRC not in sys.path:
    sys.path.insert(0, SRC)
if TESTS not in sys.path:
    sys.path.insert(0, TESTS)

import knobs  # noqa: E402
import parallel_fork  # noqa: E402
from manifest import GOLDEN_CASES  # noqa: E402


def _case_by_id(case_id):
    for c in GOLDEN_CASES:
        if c["case_id"] == case_id:
            return c
    raise KeyError(f"Unknown golden case: {case_id}")


def _run_lde(args_list, extra_env=None):
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    if extra_env:
        env.update(extra_env)
    cmd = [sys.executable, "-B", os.path.join(SRC, "lde.py")] + list(args_list)
    return subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True)


def _run_case_fmt(case, workers, fmt, out_path, extra_env=None):
    args = [
        "--top",
        case["top"],
        "--no-report",
        "--workers",
        str(workers),
        "--format",
        fmt,
        "-o",
        out_path,
    ]
    if case.get("terminal_only"):
        args.append("--terminal-only")
    args.extend(case.get("args", []))
    args.extend(case["files"])
    return _run_lde(args, extra_env=extra_env)


def _list_fork_dirs(base_tmp=None):
    tmp_root = base_tmp or tempfile.gettempdir()
    raw = socket.gethostname() or "host"
    host = re.sub(r"[^A-Za-z0-9_-]", "_", raw)[:32] or "host"
    prefix = f"lde_fork_{host}_{os.getpid()}_"
    return [n for n in os.listdir(tmp_root) if n.startswith(prefix)]


def _count_zombie_children():
    # Reap-free check via /proc: any zombie owned by current process.
    my_pid = str(os.getpid())
    zombies = []
    try:
        entries = os.listdir("/proc")
    except OSError:
        return []
    for ent in entries:
        if not ent.isdigit():
            continue
        try:
            with open(f"/proc/{ent}/status", "r", encoding="ascii", errors="replace") as fh:
                state = ""
                ppid = ""
                for ln in fh:
                    if ln.startswith("State:"):
                        state = ln.split()[1] if len(ln.split()) >= 2 else ""
                    elif ln.startswith("PPid:"):
                        ppid = ln.split()[1] if len(ln.split()) >= 2 else ""
                if ppid == my_pid and state == "Z":
                    zombies.append(int(ent))
        except OSError:
            continue
    return zombies


class Phase4BParallelLiveSTATest(unittest.TestCase):
    def test_01_fork_safety_cluster_and_stale_cleanup(self):
        ok, why = parallel_fork.is_fork_safe()
        if sys.platform.startswith("linux"):
            self.assertTrue(ok, f"Expected fork-safe single-threaded Linux test process, got {why!r}")
        else:
            self.assertFalse(ok)

        roots = [
            "top.u_a.bus[0]_dpin",
            "top.u_a.bus[1]_dpin",
            "top.u_a.bus[2]_dpin",
            "top.u_a.ctrl_dpin",
            "top.u_b.out0_dpin",
            "top.u_b.out1_dpin",
            "top.u_c.x_dpin",
            "top.u_d.y_dpin",
        ]
        sig_map = {
            "top.u_c.x_dpin": {"kind": "And", "operands": ["shared_sig", "in_c"]},
            "top.u_d.y_dpin": {"kind": "And", "operands": ["shared_sig", "in_d"]},
        }
        s1 = parallel_fork.cluster_and_schedule(roots, signal_map=sig_map, n_workers=2, max_chunk_size=4)
        s2 = parallel_fork.cluster_and_schedule(roots, signal_map=sig_map, n_workers=2, max_chunk_size=4)
        self.assertEqual(s1, s2, "cluster_and_schedule must be deterministic")

        flat = [r for ch in s1["chunks"] for r in ch]
        self.assertEqual(sorted(flat), sorted(roots))
        self.assertEqual(len(flat), len(roots))
        self.assertEqual(len(s1["queues"]), 2)
        assigned = sorted(cid for q in s1["queues"] for cid in q)
        self.assertEqual(assigned, list(range(len(s1["chunks"]))))

        # Verify bus stems and shared shallow refs cluster together.
        ch_of = {r: cid for cid, ch in enumerate(s1["chunks"]) for r in ch}
        self.assertEqual(ch_of["top.u_a.bus[0]_dpin"], ch_of["top.u_a.bus[1]_dpin"])
        self.assertEqual(ch_of["top.u_a.bus[1]_dpin"], ch_of["top.u_a.bus[2]_dpin"])
        self.assertEqual(ch_of["top.u_c.x_dpin"], ch_of["top.u_d.y_dpin"])

        # Verify stale run-dir cleanup removes dead PID dirs only.
        raw = socket.gethostname() or "host"
        host = re.sub(r"[^A-Za-z0-9_-]", "_", raw)[:32] or "host"
        with tempfile.TemporaryDirectory(prefix="lde_p4b_clean_") as td:
            dead_dir = os.path.join(td, f"lde_fork_{host}_99999999_1")
            live_dir = os.path.join(td, f"lde_fork_{host}_{os.getpid()}_2")
            other_dir = os.path.join(td, "unrelated_dir")
            for p in (dead_dir, live_dir, other_dir):
                os.mkdir(p)
            removed = parallel_fork.cleanup_stale_run_dirs(base_tmp=td)
            self.assertEqual(removed, 1)
            self.assertFalse(os.path.exists(dead_dir))
            self.assertTrue(os.path.exists(live_dir))
            self.assertTrue(os.path.exists(other_dir))

    def test_02_o_excl_steal_crash_reap_and_timeout(self):
        if not sys.platform.startswith("linux"):
            self.skipTest("Linux fork-only test")

        # 1. Disjoint completion + tail work-stealing invoking on_steal_reset_fn.
        roots = [f"top.m{i}.r_dpin" for i in range(12)]
        with tempfile.TemporaryDirectory(prefix="lde_p4b_steal_") as td:
            steal_log = os.path.join(td, "steals.txt")

            def _on_steal():
                with open(steal_log, "a", encoding="ascii") as fh:
                    fh.write(f"{os.getpid()}\n")

            def _walk_skew(chunk):
                if "top.m0.r_dpin" in chunk:
                    time.sleep(0.25)
                else:
                    time.sleep(0.01)
                return {"vals": {r: len(r) for r in chunk}, "pid": os.getpid()}

            res = parallel_fork.run_fork_workers(
                roots,
                n_workers=3,
                walk_chunk_fn=_walk_skew,
                max_chunk_size=1,
                timeout_s=10.0,
                on_steal_reset_fn=_on_steal,
            )
            seen = []
            for ch, pl in res:
                self.assertEqual(set(ch), set(pl["vals"].keys()))
                seen.extend(ch)
            self.assertEqual(sorted(seen), sorted(roots))
            self.assertTrue(os.path.isfile(steal_log), "Expected tail work-stealing reset hook to fire")
            self.assertEqual(_list_fork_dirs(), [])
            self.assertEqual(_count_zombie_children(), [])

        # 2. Worker crash kills siblings, reaps zombies, and cleans run_dir.
        def _walk_crash(chunk):
            if "top.m0.r_dpin" in chunk:
                raise RuntimeError("injected boom")
            time.sleep(3.0)
            return {"ok": True}

        with self.assertRaises(parallel_fork.ParallelWorkerError) as cm:
            parallel_fork.run_fork_workers(
                roots[:6],
                n_workers=3,
                walk_chunk_fn=_walk_crash,
                max_chunk_size=1,
                timeout_s=10.0,
            )
        self.assertIn("injected boom", str(cm.exception))
        time.sleep(0.05)
        self.assertEqual(_list_fork_dirs(), [])
        self.assertEqual(_count_zombie_children(), [])

        # 3. Global timeout kills siblings, reaps zombies, raises ParallelTimeoutError.
        def _walk_hang(chunk):
            time.sleep(5.0)
            return {"ok": True}

        t0 = time.monotonic()
        with self.assertRaises(parallel_fork.ParallelTimeoutError):
            parallel_fork.run_fork_workers(
                roots[:4],
                n_workers=2,
                walk_chunk_fn=_walk_hang,
                max_chunk_size=1,
                timeout_s=0.3,
            )
        dt = time.monotonic() - t0
        self.assertLess(dt, 3.0)
        self.assertEqual(_list_fork_dirs(), [])
        self.assertEqual(_count_zombie_children(), [])

    def test_03_workers_1_2_4_byte_identical_json_and_csv(self):
        if not sys.platform.startswith("linux"):
            self.skipTest("Linux fork-only test")
        case_ids = ("t03_arith_param", "t09_reconv_loop", "wrap_cc_fifo8", "wrap_cc_rr_arb8")
        for cid in case_ids:
            case = _case_by_id(cid)
            with tempfile.TemporaryDirectory(prefix=f"lde_p4b_{cid}_") as td:
                for fmt in ("json", "csv"):
                    outs = {}
                    for w in (1, 2, 4):
                        out_p = os.path.join(td, f"{cid}_w{w}.{fmt}")
                        proc = _run_case_fmt(case, w, fmt, out_p)
                        self.assertEqual(
                            proc.returncode,
                            0,
                            f"{cid} fmt={fmt} w={w} failed:\n{proc.stdout}\n{proc.stderr}",
                        )
                        if w > 1:
                            combined = proc.stdout + "\n" + proc.stderr
                            self.assertIn("[WORKERS] launching", combined, f"{cid} w={w} did not launch fork")
                            self.assertIn("[WORKERS] merged", combined, f"{cid} w={w} did not merge fork")
                        with open(out_p, "rb") as fh:
                            outs[w] = fh.read()
                    self.assertEqual(outs[1], outs[2], f"{cid} {fmt}: workers 1 != 2")
                    self.assertEqual(outs[1], outs[4], f"{cid} {fmt}: workers 1 != 4")

    def test_04_workers_validation_and_runtime_knob(self):
        self.assertIn("LDE_WORKERS", knobs.KNOB_REGISTRY)
        self.assertEqual(knobs.KNOB_REGISTRY["LDE_WORKERS"].kind, knobs.KnobKind.RUNTIME)
        self.assertEqual(
            knobs.semantic_fingerprint(env={"LDE_WORKERS": "1"}),
            knobs.semantic_fingerprint(env={"LDE_WORKERS": "8"}),
        )

        sv_p = os.path.join(TESTS, "rtl", "t01_basic_comb.sv")
        base = ["--top", "t01_basic_comb", "--terminal-only", "--no-report"]
        for bad_w in ("0", "-1"):
            p = _run_lde(base + ["--workers", bad_w, sv_p])
            self.assertNotEqual(p.returncode, 0, f"--workers {bad_w} must fail")
            self.assertIn("[WORKERS]", p.stdout + p.stderr)

        incompat = [
            ["--shard", "1/2"],
            ["--shard-out", "/tmp/lde_unused_shard.json"],
            ["--shard-merge", "/tmp/lde_unused_merge.json"],
            ["--terminal-budget-adapt", "2.0"],
            ["--max-skipped", "1"],
            ["--max-skipped-frac", "0.5"],
            ["--to", "t01_basic_comb.y"],
            ["--from", "t01_basic_comb.a"],
            ["--profile", "1"],
            ["--hotspot", "1.0"],
        ]
        for extra in incompat:
            p = _run_lde(base + ["--workers", "2"] + extra + [sv_p])
            self.assertNotEqual(p.returncode, 0, f"--workers 2 with {extra} must fail")
            self.assertIn("[WORKERS]", p.stdout + p.stderr)

    def test_05_ux_sta_live_zero_pyslang_parent(self):
        rtl_txt = (
            "module live_top(\n"
            "  input  logic       clk,\n"
            "  input  logic       rst_n,\n"
            "  input  logic [7:0] a,\n"
            "  input  logic [7:0] b,\n"
            "  output logic [7:0] q_out\n"
            ");\n"
            "  logic [7:0] r_a, r_b, sum_w;\n"
            "  always_ff @(posedge clk or negedge rst_n) begin\n"
            "    if (!rst_n) begin\n"
            "      r_a <= 8'd0;\n"
            "      r_b <= 8'd0;\n"
            "      q_out <= 8'd0;\n"
            "    end else begin\n"
            "      r_a <= a;\n"
            "      r_b <= b;\n"
            "      q_out <= sum_w;\n"
            "    end\n"
            "  end\n"
            "  assign sum_w = r_a + r_b;\n"
            "endmodule\n"
        )
        sta_txt = (
            "Startpoint: r_a_reg[0] (rising edge-triggered flip-flop clocked by clk)\n"
            "Endpoint: q_out_reg[7] (rising edge-triggered flip-flop clocked by clk)\n"
            "Path Group: reg2reg\n"
            "Path Type: max\n"
            "Point                                    Incr       Path\n"
            "-----------------------------------------------------------\n"
            "clock clk (rise edge)                    0.00       0.00\n"
            "r_a_reg[0]/Q (DFF_X1)                    0.08       0.08 r\n"
            "U1/Z (AND2_X1)                           0.12       0.20 r\n"
            "q_out_reg[7]/D (DFF_X1)                  0.00       0.20 r\n"
            "data arrival time                                   0.20\n"
            "data required time                                  1.00\n"
            "slack (MET)                                         0.80\n"
        )
        with tempfile.TemporaryDirectory(prefix="lde_p4b_live_") as td:
            rtl_p = os.path.join(td, "live_top.sv")
            sta_p = os.path.join(td, "timing.rpt")
            with open(rtl_p, "w", encoding="ascii", newline="\n") as fh:
                fh.write(rtl_txt)
            with open(sta_p, "w", encoding="ascii", newline="\n") as fh:
                fh.write(sta_txt)

            for constrain in (False, True):
                argv = [
                    "sta",
                    "--sta-report",
                    sta_p,
                    "--live",
                    "--top",
                    "live_top",
                    "--rtl-files",
                    rtl_p,
                    "--live-max",
                    "2",
                    "--json",
                ]
                if constrain:
                    argv.append("--live-constrain-from")
                probe = (
                    f"import sys; sys.path.insert(0, {SRC!r}); "
                    f"sys.argv = ['lde.py'] + {argv!r}; "
                    "import lde\n"
                    "rc = 0\n"
                    "try:\n"
                    "  lde.main()\n"
                    "except SystemExit as e:\n"
                    "  rc = e.code if isinstance(e.code, int) else 0\n"
                    "sys.stderr.write(f'__PYSLANG__={\"pyslang\" in sys.modules}\\n')\n"
                    "sys.exit(rc)\n"
                )
                env = os.environ.copy()
                env["PYTHONDONTWRITEBYTECODE"] = "1"
                p = subprocess.run(
                    [sys.executable, "-B", "-c", probe],
                    cwd=ROOT,
                    env=env,
                    capture_output=True,
                    text=True,
                )
                self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
                self.assertIn("__PYSLANG__=False", p.stderr, "ux_cli sta --live imported pyslang in parent!")
                payload = json.loads(p.stdout)
                self.assertEqual(payload["schema_version"], 1)
                self.assertTrue(payload["live_mode"])
                self.assertGreaterEqual(payload["live_walked"], 1)
                matched = payload["alignment"]["matched"]
                self.assertGreaterEqual(len(matched), 1)
                row0 = matched[0]
                self.assertIn("live_total_fo4", row0)
                self.assertGreater(row0["live_total_fo4"], 0.0)
                if constrain:
                    self.assertIn("live_from_used", row0)
                    self.assertEqual(row0["live_from_used"], "live_top.r_a")

    def test_06_cli_all_json_dumps_reject_nan(self):
        cli_path = os.path.join(SRC, "cli.py")
        with open(cli_path, "r", encoding="ascii") as fh:
            tree = ast.parse(fh.read(), filename=cli_path)
        bad = []
        count = 0
        for node in ast.walk(tree):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                if (
                    isinstance(node.func.value, ast.Name)
                    and node.func.value.id == "json"
                    and node.func.attr in ("dump", "dumps")
                ):
                    count += 1
                    nan_kws = [kw for kw in node.keywords if kw.arg == "allow_nan"]
                    if (
                        len(nan_kws) != 1
                        or not isinstance(nan_kws[0].value, ast.Constant)
                        or nan_kws[0].value.value is not False
                    ):
                        bad.append(f"cli.py:{node.lineno}: json.{node.func.attr} missing allow_nan=False")
        self.assertGreaterEqual(count, 10)
        self.assertEqual(bad, [], "\n".join(bad))

        # Verify parallel_fork.py contains zero pickle imports and zero mutable module globals.
        pf_path = os.path.join(SRC, "parallel_fork.py")
        with open(pf_path, "r", encoding="ascii") as fh:
            pf_tree = ast.parse(fh.read(), filename=pf_path)
        for node in ast.walk(pf_tree):
            if isinstance(node, ast.Import):
                for al in node.names:
                    self.assertNotEqual(al.name.split(".")[0], "pickle")
            elif isinstance(node, ast.ImportFrom) and node.module:
                self.assertNotEqual(node.module.split(".")[0], "pickle")
        for n in dir(parallel_fork):
            if not n.startswith("__"):
                self.assertNotIsInstance(getattr(parallel_fork, n), (dict, list, set))

    def test_07_workers_multi_seed_hashseed_determinism(self):
        if not sys.platform.startswith("linux"):
            self.skipTest("Linux fork-only test")
        for cid in ("t03_arith_param", "wrap_cc_rr_arb8"):
            case = _case_by_id(cid)
            with tempfile.TemporaryDirectory(prefix=f"lde_p4b_hs_{cid}_") as td:
                ref_p = os.path.join(td, "ref_w1.json")
                pr = _run_case_fmt(case, 1, "json", ref_p, extra_env={"PYTHONHASHSEED": "0"})
                self.assertEqual(pr.returncode, 0, pr.stdout + pr.stderr)
                with open(ref_p, "rb") as fh:
                    ref_bytes = fh.read()
                for seed in ("1", "42"):
                    out_p = os.path.join(td, f"w2_s{seed}.json")
                    p = _run_case_fmt(case, 2, "json", out_p, extra_env={"PYTHONHASHSEED": seed})
                    self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
                    combined = p.stdout + "\n" + p.stderr
                    self.assertIn("[WORKERS] launching", combined, f"{cid} w=2 seed={seed} did not launch fork")
                    self.assertIn("[WORKERS] merged", combined, f"{cid} w=2 seed={seed} did not merge fork")
                    with open(out_p, "rb") as fh:
                        got = fh.read()
                    self.assertEqual(got, ref_bytes, f"{cid} w=2 PYTHONHASHSEED={seed} drifted from w=1")

    def test_08_verifier_round1_keep_regressions(self):
        import sta_align

        # KEEP-1: gen_leaf_stem and gen_leaf_stem_wild match cleanly and stay fail-closed.
        trie1 = sta_align.EndpointPrefixTree([
            "top.gen_blk.u_a.q_out_dpin",
            "top.g_0.u_b.q_out_dpin",
            "top.gen_blk.u_c[0].q_out_dpin",
            "top.u_d.q_out_dpin",
        ])
        self.assertEqual(trie1.align_endpoint("top.u_a.q_out_reg[7]")["lde_endpoint"], "top.gen_blk.u_a.q_out_dpin")
        self.assertEqual(trie1.align_endpoint("top.u_b.q_out_reg[7]")["lde_endpoint"], "top.g_0.u_b.q_out_dpin")
        self.assertEqual(trie1.align_endpoint("top.u_c[0].q_out_reg[7]")["lde_endpoint"], "top.gen_blk.u_c[0].q_out_dpin")
        self.assertEqual(trie1.align_endpoint("top.u_c[5].q_out_reg[7]")["lde_endpoint"], "top.gen_blk.u_c[0].q_out_dpin")
        # Extra gen_blk in STA absent from RTL endpoint fails closed (matching gen_exact).
        self.assertEqual(trie1.align_endpoint("top.gen_blk.u_d.q_out_reg[7]")["reason"], "prefix_mismatch")
        self.assertEqual(trie1.align_endpoint("top.gen_blk.u_d.q_out_dpin")["reason"], "prefix_mismatch")
        self.assertEqual(
            trie1.align_endpoint("top.u_a.q_out_reg[7]", root_prefix="top.u_d")["reason"],
            "out_of_target_root",
        )
        self.assertEqual(
            trie1.align_endpoint("wrong_top.u_a.q_out_reg[7]")["reason"],
            "prefix_mismatch",
        )
        trie_amb = sta_align.EndpointPrefixTree([
            "top.u_x.q_out_dpin",
            "top.u_y.q_out_dpin",
        ])
        self.assertEqual(trie_amb.align_endpoint("q_out_reg[7]")["reason"], "ambiguous_many_to_one")

        # KEEP-3: run_fork_workers must never reap unrelated child processes.
        if sys.platform.startswith("linux"):
            unrelated_pid = os.fork()
            if unrelated_pid == 0:
                os._exit(42)
            time.sleep(0.05)
            try:
                res = parallel_fork.run_fork_workers(
                    ["top.a_dpin", "top.b_dpin"],
                    n_workers=2,
                    walk_chunk_fn=lambda ch: {"ok": ch},
                    max_chunk_size=1,
                    timeout_s=5.0,
                )
                self.assertEqual(len(res), 2)
                wpid, status = os.waitpid(unrelated_pid, os.WNOHANG)
                self.assertEqual(wpid, unrelated_pid, "run_fork_workers stole unrelated child PID")
                self.assertTrue(os.WIFEXITED(status) and os.WEXITSTATUS(status) == 42)
            finally:
                try:
                    os.waitpid(unrelated_pid, 0)
                except ChildProcessError:
                    pass

        # NOTE-1: _extract_shallow_refs understands real LDE dict keys.
        refs = parallel_fork._extract_shallow_refs({
            "kind": "Mux",
            "selects": ["sel_sig"],
            "branches": [{"left": "a_sig", "right": "b_sig"}],
        })
        self.assertIn("sel_sig", refs)
        self.assertIn("a_sig", refs)
        self.assertIn("b_sig", refs)

        # KEEP-2 and KEEP-4: --no-worst-view duplicate endpoints keep distinct startpoints,
        # non-absent startpoint failures fail closed, and error tails are not truncated away.
        rtl_txt = (
            "module live_top2(\n"
            "  input  logic       clk,\n"
            "  input  logic       rst_n,\n"
            "  input  logic [7:0] a,\n"
            "  input  logic [7:0] b,\n"
            "  output logic [7:0] q_out\n"
            ");\n"
            "  logic [7:0] r_a, r_b, sum_w;\n"
            "  always_ff @(posedge clk or negedge rst_n) begin\n"
            "    if (!rst_n) begin\n"
            "      r_a <= 8'd0;\n"
            "      r_b <= 8'd0;\n"
            "      q_out <= 8'd0;\n"
            "    end else begin\n"
            "      r_a <= a;\n"
            "      r_b <= b;\n"
            "      q_out <= sum_w;\n"
            "    end\n"
            "  end\n"
            "  assign sum_w = r_a + r_b;\n"
            "endmodule\n"
        )
        sta_dup = (
            "Startpoint: r_a_reg[0] (rising edge-triggered flip-flop clocked by clk)\n"
            "Endpoint: q_out_reg[7] (rising edge-triggered flip-flop clocked by clk)\n"
            "Path Group: reg2reg\n"
            "Path Type: max\n"
            "Point                                    Incr       Path\n"
            "-----------------------------------------------------------\n"
            "clock clk (rise edge)                    0.00       0.00\n"
            "r_a_reg[0]/Q (DFF_X1)                    0.08       0.08 r\n"
            "q_out_reg[7]/D (DFF_X1)                  0.12       0.20 r\n"
            "data arrival time                                   0.20\n"
            "data required time                                  1.00\n"
            "slack (MET)                                         0.80\n"
            "\n"
            "Startpoint: r_b_reg[0] (rising edge-triggered flip-flop clocked by clk)\n"
            "Endpoint: q_out_reg[7] (rising edge-triggered flip-flop clocked by clk)\n"
            "Path Group: reg2reg\n"
            "Path Type: max\n"
            "Point                                    Incr       Path\n"
            "-----------------------------------------------------------\n"
            "clock clk (rise edge)                    0.00       0.00\n"
            "r_b_reg[0]/Q (DFF_X1)                    0.07       0.07 r\n"
            "q_out_reg[7]/D (DFF_X1)                  0.08       0.15 r\n"
            "data arrival time                                   0.15\n"
            "data required time                                  1.00\n"
            "slack (MET)                                         0.85\n"
        )
        with tempfile.TemporaryDirectory(prefix="lde_p4b_r1_") as td:
            rtl_p = os.path.join(td, "live_top2.sv")
            sta_p = os.path.join(td, "dup.rpt")
            with open(rtl_p, "w", encoding="ascii", newline="\n") as fh:
                fh.write(rtl_txt)
            with open(sta_p, "w", encoding="ascii", newline="\n") as fh:
                fh.write(sta_dup)
            p_dup = _run_lde([
                "sta", "--sta-report", sta_p, "--no-worst-view",
                "--live", "--live-constrain-from", "--top", "live_top2",
                "--rtl-files", rtl_p, "--live-max", "4", "--json",
            ])
            self.assertEqual(p_dup.returncode, 0, p_dup.stdout + p_dup.stderr)
            pl = json.loads(p_dup.stdout)
            self.assertEqual(pl["live_walked"], 2)
            froms = [r.get("live_from_used") for r in pl["alignment"]["matched"]]
            self.assertEqual(froms, ["live_top2.r_a", "live_top2.r_b"])

            # Ambiguous startpoint fails closed without guessing --from.
            lde_amb_p = os.path.join(td, "amb.json")
            with open(lde_amb_p, "w", encoding="ascii", newline="\n") as fh:
                json.dump({
                    "schema_version": 1,
                    "paths": [
                        {"endpoint": "live_top2.u_a.r_x_dpin", "total_fo4": 5.0, "comb_fo4": 3.0},
                        {"endpoint": "live_top2.u_b.r_x_dpin", "total_fo4": 5.0, "comb_fo4": 3.0},
                        {"endpoint": "live_top2.q_out_dpin", "total_fo4": 8.0, "comb_fo4": 6.0},
                    ],
                }, fh)
            sta_amb_p = os.path.join(td, "amb.rpt")
            with open(sta_amb_p, "w", encoding="ascii", newline="\n") as fh:
                fh.write(sta_dup.replace("r_a_reg[0]", "r_x_reg[0]").replace("r_b_reg[0]", "nope_reg[0]"))
            p_amb = _run_lde([
                "sta", "--sta-report", sta_amb_p, "--no-worst-view",
                "--lde-json", lde_amb_p,
                "--live", "--live-constrain-from", "--top", "live_top2",
                "--rtl-files", rtl_p, "--live-max", "4", "--json",
            ])
            self.assertEqual(p_amb.returncode, 0, p_amb.stdout + p_amb.stderr)
            pl_amb = json.loads(p_amb.stdout)
            m0, m1 = pl_amb["alignment"]["matched"][0], pl_amb["alignment"]["matched"][1]
            self.assertIn("ambiguous_many_to_one", m0.get("live_error", ""))
            self.assertNotIn("live_total_fo4", m0)
            self.assertIn("[featab]", m1.get("live_error", ""))

            # --workers 2 with -f filelist works and matches --workers 1, and -j 4 falls back cleanly.
            fl_p = os.path.join(td, "rtl.f")
            with open(fl_p, "w", encoding="ascii", newline="\n") as fh:
                fh.write(rtl_p + "\n")
            j_w1 = os.path.join(td, "fl_w1.json")
            j_w2 = os.path.join(td, "fl_w2.json")
            p1 = _run_lde(["--top", "live_top2", "--terminal-only", "--no-report", "--workers", "1", "--format", "json", "-o", j_w1, "-f", fl_p])
            p2 = _run_lde(["--top", "live_top2", "--terminal-only", "--no-report", "--workers", "2", "--format", "json", "-o", j_w2, "-f", fl_p])
            self.assertEqual(p1.returncode, 0, p1.stdout + p1.stderr)
            self.assertEqual(p2.returncode, 0, p2.stdout + p2.stderr)
            self.assertIn("[WORKERS] launching", p2.stdout + p2.stderr)
            with open(j_w1, "rb") as f1, open(j_w2, "rb") as f2:
                self.assertEqual(f1.read(), f2.read())
            pj4 = _run_lde(["--top", "live_top2", "--terminal-only", "--no-report", "--workers", "2", "-j", "4", rtl_p])
            self.assertEqual(pj4.returncode, 0, pj4.stdout + pj4.stderr)
            self.assertIn("fork unsafe", pj4.stdout + pj4.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
