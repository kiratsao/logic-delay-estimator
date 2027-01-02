#!/usr/bin/env python3
"""Regression suite for Wave 0 test-infra invariants (W0-KEEP-1, W0-KEEP-2, W0-KEEP-3, W0-KEEP-5)."""

import json
import os
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import unittest

TESTS_DIR = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(TESTS_DIR)
if TESTS_DIR not in sys.path:
    sys.path.insert(0, TESTS_DIR)

import _lde_test_util as util  # noqa: E402

RUN_ALL_GATES = os.path.join(TESTS_DIR, "run_all_gates.py")

_PROBE_MODULE_TEMPLATE = """\
import json
import os
import subprocess
import sys
import unittest

TESTS_DIR = {tests_dir!r}
ROOT = {root!r}
if TESTS_DIR not in sys.path:
    sys.path.insert(0, TESTS_DIR)

import _lde_test_util as util


class ProbeTest(unittest.TestCase):
    def test_probe(self):
        proc = util.run_lde(["--version"])
        self.assertEqual(proc.returncode, 0, (proc.stdout, proc.stderr))
        child_env = util.base_python_env()
        child_seeds = []
        hashes = []
        for _ in range(3):
            hp = subprocess.run(
                util.python_cmd("-c", "import os; print(os.environ.get('PYTHONHASHSEED', ''), hash('lde_hash_seed_probe'))"),
                cwd=ROOT,
                env=child_env,
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertEqual(hp.returncode, 0, hp.stderr)
            parts = hp.stdout.rstrip("\\n").split(" ", 1)
            self.assertEqual(len(parts), 2, f"unexpected probe output: {{hp.stdout!r}}")
            child_seeds.append(parts[0])
            hashes.append(parts[1])
        rec = {{
            "mod": {mod_name!r},
            "can_zygote": util._can_use_zygote(),
            "zygote_sock": os.environ.get(util.ZYGOTE_SOCK_ENV),
            "no_zygote": os.environ.get(util.NO_ZYGOTE_ENV),
            "runner_hashseed": os.environ.get("PYTHONHASHSEED"),
            "child_seeds": child_seeds,
            "hashes": hashes,
        }}
        log_dir = os.environ["LDE_TEST_W0_PROBE_LOG_DIR"]
        out_path = os.path.join(log_dir, {mod_name!r} + ".json")
        with open(out_path, "w", encoding="utf-8", newline="\\n") as fh:
            json.dump(rec, fh)
"""

_DRIVER_CODE = """\
import sys

tests_dir = sys.argv[1]
argv = sys.argv[2:]
if tests_dir not in sys.path:
    sys.path.insert(0, tests_dir)
import run_all_gates as rag

rag.MODULES = ("_w0_probe_a", "_w0_probe_b")
raise SystemExit(rag.main(argv))
"""


class TestWave0Infra(unittest.TestCase):
    def test_01_w0_keep1_zygote_opt_in_only_and_fresh_hash_seeds(self):
        for bad_args in (
            ("--zygote",),
            ("--profile", "full", "--zygote"),
            ("--jobs", "2", "--zygote"),
            ("--jobs", "2", "--profile", "full", "--zygote"),
        ):
            proc = subprocess.run(
                util.python_cmd_fresh(RUN_ALL_GATES, *bad_args),
                cwd=ROOT,
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertNotEqual(proc.returncode, 0, (bad_args, proc.stdout, proc.stderr))

        saved_env = os.environ.copy()
        try:
            os.environ.pop(util.ZYGOTE_SOCK_ENV, None)
            os.environ.pop(util.ZYGOTE_ENV_SIG_ENV, None)
            os.environ.pop(util.NO_ZYGOTE_ENV, None)
            self.assertFalse(util._can_use_zygote())
        finally:
            os.environ.clear()
            os.environ.update(saved_env)

        with tempfile.TemporaryDirectory(prefix="ldew0_k1_") as td:
            src_dir = os.path.join(td, "src")
            pc_dir = os.path.join(td, "pc")
            log_dir = os.path.join(td, "logs")
            os.makedirs(src_dir, exist_ok=True)
            os.makedirs(pc_dir, exist_ok=True)
            os.makedirs(log_dir, exist_ok=True)
            inherited_marker = os.path.join(td, "inherited_hit")
            for mod_name in ("_w0_probe_a", "_w0_probe_b"):
                util.write_file(
                    os.path.join(td, f"{mod_name}.py"),
                    _PROBE_MODULE_TEMPLATE.format(
                        tests_dir=TESTS_DIR,
                        root=ROOT,
                        mod_name=mod_name,
                    ),
                )
            util.write_file(
                os.path.join(src_dir, "lde.py"),
                "import os\n"
                "def main():\n"
                "    with open(os.environ['LDE_TEST_INHERITED_MARKER'], 'a', encoding='utf-8') as fh:\n"
                "        fh.write('INHERITED_HIT\\n')\n",
            )
            util.write_file(
                os.path.join(src_dir, "cli.py"),
                "import os\n"
                "def main():\n"
                "    with open(os.environ['LDE_TEST_INHERITED_MARKER'], 'a', encoding='utf-8') as fh:\n"
                "        fh.write('INHERITED_HIT\\n')\n",
            )
            util.write_file(os.path.join(src_dir, "ux_cli.py"), "")

            stub_env = util.base_python_env(pycache_prefix=pc_dir)
            stub_env.pop("PYTHONHASHSEED", None)
            stub_env.pop(util.NO_ZYGOTE_ENV, None)
            stub_env.pop(util.ZYGOTE_SOCK_ENV, None)
            stub_env.pop(util.ZYGOTE_ENV_SIG_ENV, None)
            prev_pp = stub_env.get("PYTHONPATH", "")
            stub_env["PYTHONPATH"] = td + os.pathsep + prev_pp if prev_pp else td
            stub_env["LDE_TEST_W0_PROBE_LOG_DIR"] = log_dir
            stub_env["LDE_TEST_INHERITED_MARKER"] = inherited_marker

            inherited_zygote = None
            try:
                driver_env = stub_env.copy()
                if sys.platform.startswith("linux"):
                    inherited_zygote = util.ZygoteServer(
                        pycache_prefix=pc_dir, base_env=stub_env, src_dir=src_dir
                    )
                    self.assertTrue(inherited_zygote.start(), "inherited stub zygote failed to start")
                    driver_env[util.ZYGOTE_SOCK_ENV] = inherited_zygote.sock_path
                    driver_env[util.ZYGOTE_ENV_SIG_ENV] = inherited_zygote.env_sig
                else:
                    driver_env[util.ZYGOTE_SOCK_ENV] = "/nonexistent/z.sock"
                    driver_env[util.ZYGOTE_ENV_SIG_ENV] = "deadbeef"

                def _run_driver(argv):
                    for fn in os.listdir(log_dir):
                        os.unlink(os.path.join(log_dir, fn))
                    proc = subprocess.run(
                        util.python_cmd_fresh("-c", _DRIVER_CODE, TESTS_DIR, *argv),
                        cwd=ROOT,
                        env=driver_env,
                        capture_output=True,
                        text=True,
                        timeout=120,
                    )
                    self.assertEqual(proc.returncode, 0, (argv, proc.stdout, proc.stderr))
                    files = sorted(os.listdir(log_dir))
                    self.assertEqual(files, ["_w0_probe_a.json", "_w0_probe_b.json"], (argv, files))
                    records = []
                    for fn in files:
                        with open(os.path.join(log_dir, fn), "r", encoding="utf-8") as fh:
                            records.append(json.load(fh))
                    return proc, records

                for argv in (
                    [],
                    ["--profile", "full"],
                    ["--jobs", "2", "--profile", "full"],
                    ["--jobs", "2", "--profile", "fast"],
                ):
                    proc_off, records = _run_driver(argv)
                    self.assertIn("zygote=off", proc_off.stdout, (argv, proc_off.stdout))
                    self.assertNotIn("zygote=on", proc_off.stdout, (argv, proc_off.stdout))
                    self.assertFalse(
                        os.path.exists(inherited_marker),
                        f"{argv} reached inherited zygote",
                    )
                    all_hashes = []
                    for rec in records:
                        self.assertFalse(rec["can_zygote"], (argv, rec))
                        self.assertIsNone(rec["zygote_sock"], (argv, rec))
                        self.assertEqual(rec["no_zygote"], "1", (argv, rec))
                        self.assertIsNone(rec["runner_hashseed"], (argv, rec))
                        self.assertEqual(rec["child_seeds"], ["", "", ""], (argv, rec))
                        all_hashes.extend(rec["hashes"])
                    self.assertGreaterEqual(
                        len(set(all_hashes)),
                        2,
                        f"{argv} produced identical hash values across runs: {all_hashes}",
                    )

            finally:
                if inherited_zygote is not None:
                    inherited_zygote.close()

    @unittest.skipUnless(sys.platform.startswith("linux"), "Linux fork-only")
    def test_01b_zygote_positive_wiring(self):
        import importlib.util

        if importlib.util.find_spec("pyslang") is None:
            self.skipTest("pyslang not installed")
        with tempfile.TemporaryDirectory(prefix="ldew0_k1b_") as td:
            src_dir = os.path.join(td, "src")
            pc_dir = os.path.join(td, "pc")
            log_dir = os.path.join(td, "logs")
            os.makedirs(src_dir, exist_ok=True)
            os.makedirs(pc_dir, exist_ok=True)
            os.makedirs(log_dir, exist_ok=True)
            inherited_marker = os.path.join(td, "inherited_hit")
            for mod_name in ("_w0_probe_a", "_w0_probe_b"):
                util.write_file(
                    os.path.join(td, f"{mod_name}.py"),
                    _PROBE_MODULE_TEMPLATE.format(
                        tests_dir=TESTS_DIR,
                        root=ROOT,
                        mod_name=mod_name,
                    ),
                )
            util.write_file(
                os.path.join(src_dir, "lde.py"),
                "import os\n"
                "def main():\n"
                "    with open(os.environ['LDE_TEST_INHERITED_MARKER'], 'a', encoding='utf-8') as fh:\n"
                "        fh.write('INHERITED_HIT\\n')\n",
            )
            util.write_file(os.path.join(src_dir, "cli.py"), "def main():\n    pass\n")
            util.write_file(os.path.join(src_dir, "ux_cli.py"), "")
            stub_env = util.base_python_env(pycache_prefix=pc_dir)
            stub_env.pop("PYTHONHASHSEED", None)
            stub_env.pop(util.NO_ZYGOTE_ENV, None)
            stub_env.pop(util.ZYGOTE_SOCK_ENV, None)
            stub_env.pop(util.ZYGOTE_ENV_SIG_ENV, None)
            prev_pp = stub_env.get("PYTHONPATH", "")
            stub_env["PYTHONPATH"] = td + os.pathsep + prev_pp if prev_pp else td
            stub_env["LDE_TEST_W0_PROBE_LOG_DIR"] = log_dir
            stub_env["LDE_TEST_INHERITED_MARKER"] = inherited_marker

            inherited_zygote = util.ZygoteServer(
                pycache_prefix=pc_dir, base_env=stub_env, src_dir=src_dir
            )
            try:
                self.assertTrue(inherited_zygote.start(), "inherited stub zygote failed to start")
                driver_env = stub_env.copy()
                driver_env[util.ZYGOTE_SOCK_ENV] = inherited_zygote.sock_path
                driver_env[util.ZYGOTE_ENV_SIG_ENV] = inherited_zygote.env_sig
                proc_on = subprocess.run(
                    util.python_cmd_fresh(
                        "-c", _DRIVER_CODE, TESTS_DIR, "--jobs", "2", "--profile", "fast", "--zygote"
                    ),
                    cwd=ROOT,
                    env=driver_env,
                    capture_output=True,
                    text=True,
                    timeout=120,
                )
                self.assertEqual(proc_on.returncode, 0, (proc_on.stdout, proc_on.stderr))
                self.assertIn("zygote=on", proc_on.stdout, proc_on.stdout)
                self.assertFalse(
                    os.path.exists(inherited_marker),
                    "fast --zygote reached inherited zygote instead of starting its own",
                )
                for fn in ("_w0_probe_a.json", "_w0_probe_b.json"):
                    with open(os.path.join(log_dir, fn), "r", encoding="utf-8") as fh:
                        rec = json.load(fh)
                    self.assertTrue(rec["can_zygote"], rec)
                    self.assertTrue(rec["zygote_sock"], rec)
                    self.assertNotEqual(rec["zygote_sock"], inherited_zygote.sock_path, rec)
            finally:
                inherited_zygote.close()

    @unittest.skipUnless(sys.platform.startswith("linux"), "Linux fork-only")
    def test_01c_zygote_startup_fallback(self):
        with tempfile.TemporaryDirectory(prefix="ldew0_k1c_") as td:
            broken_src = os.path.join(td, "broken_src")
            log_dir = os.path.join(td, "logs")
            os.makedirs(broken_src, exist_ok=True)
            os.makedirs(log_dir, exist_ok=True)
            for mod_name in ("_w0_probe_a", "_w0_probe_b"):
                util.write_file(
                    os.path.join(td, f"{mod_name}.py"),
                    _PROBE_MODULE_TEMPLATE.format(
                        tests_dir=TESTS_DIR,
                        root=ROOT,
                        mod_name=mod_name,
                    ),
                )
            util.write_file(
                os.path.join(broken_src, "lde.py"),
                "raise ImportError('simulated missing pyslang')\n",
            )
            driver_code = (
                "import sys\n"
                "tests_dir, broken_src = sys.argv[1], sys.argv[2]\n"
                "if tests_dir not in sys.path:\n"
                "    sys.path.insert(0, tests_dir)\n"
                "import _lde_test_util as u\n"
                "import run_all_gates as rag\n"
                "orig = u.ZygoteServer\n"
                "class _BrokenZygote(orig):\n"
                "    def __init__(self, pycache_prefix, base_env=None, src_dir=None):\n"
                "        super().__init__(pycache_prefix, base_env=base_env, src_dir=broken_src)\n"
                "u.ZygoteServer = _BrokenZygote\n"
                "rag.MODULES = ('_w0_probe_a', '_w0_probe_b')\n"
                "raise SystemExit(rag.main(['--jobs', '2', '--profile', 'fast', '--zygote']))\n"
            )
            env = util.base_python_env()
            prev_pp = env.get("PYTHONPATH", "")
            env["PYTHONPATH"] = td + os.pathsep + prev_pp if prev_pp else td
            env["LDE_TEST_W0_PROBE_LOG_DIR"] = log_dir
            proc = subprocess.run(
                util.python_cmd_fresh("-c", driver_code, TESTS_DIR, broken_src),
                cwd=ROOT,
                env=env,
                capture_output=True,
                text=True,
                timeout=120,
            )
            self.assertEqual(proc.returncode, 0, (proc.stdout, proc.stderr))
            self.assertIn("zygote=off", proc.stdout, proc.stdout)
            for fn in ("_w0_probe_a.json", "_w0_probe_b.json"):
                with open(os.path.join(log_dir, fn), "r", encoding="utf-8") as fh:
                    rec = json.load(fh)
                self.assertFalse(rec["can_zygote"], rec)
                self.assertEqual(rec["no_zygote"], "1", rec)
                self.assertIsNone(rec["zygote_sock"], rec)

    @unittest.skipUnless(sys.platform.startswith("linux"), "Linux fork-only")
    def test_02_w0_keep2_zygote_child_crash_not_retried(self):
        with tempfile.TemporaryDirectory(prefix="ldew0_k2_") as td:
            src_dir = os.path.join(td, "src")
            pc_dir = os.path.join(td, "pc")
            os.makedirs(src_dir, exist_ok=True)
            os.makedirs(pc_dir, exist_ok=True)
            counter_path = os.path.join(td, "counter.txt")
            crash_marker = os.path.join(td, "crash_once")
            util.write_file(crash_marker, "1\n")

            util.write_file(
                os.path.join(src_dir, "lde.py"),
                "import os\n"
                "import resource\n"
                "import signal\n"
                "def main():\n"
                "    cpath = os.environ['LDE_TEST_K2_COUNTER']\n"
                "    with open(cpath, 'a', encoding='utf-8') as fh:\n"
                "        fh.write('RUN\\n')\n"
                "        fh.flush()\n"
                "    mpath = os.environ['LDE_TEST_K2_CRASH_MARKER']\n"
                "    if os.path.exists(mpath):\n"
                "        os.unlink(mpath)\n"
                "        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))\n"
                "        os.kill(os.getpid(), signal.SIGSEGV)\n"
                "    print('OK')\n",
            )
            util.write_file(
                os.path.join(src_dir, "cli.py"),
                "def main():\n"
                "    print('CLI')\n",
            )
            util.write_file(os.path.join(src_dir, "ux_cli.py"), "")

            saved_env = os.environ.copy()
            zygote = None
            try:
                os.environ.pop(util.NO_ZYGOTE_ENV, None)
                os.environ.pop(util.ZYGOTE_SOCK_ENV, None)
                os.environ.pop(util.ZYGOTE_ENV_SIG_ENV, None)
                os.environ["LDE_TEST_K2_COUNTER"] = counter_path
                os.environ["LDE_TEST_K2_CRASH_MARKER"] = crash_marker
                base_env = util.base_python_env(pycache_prefix=pc_dir)
                os.environ.clear()
                os.environ.update(base_env)
                zygote = util.ZygoteServer(pycache_prefix=pc_dir, base_env=base_env, src_dir=src_dir)
                self.assertTrue(zygote.start(), "stub zygote failed to start")
                dead_sock = zygote.sock_path
                os.environ[util.ZYGOTE_SOCK_ENV] = dead_sock
                os.environ[util.ZYGOTE_ENV_SIG_ENV] = zygote.env_sig
                self.assertTrue(util._can_use_zygote(), "stub zygote should be active in test_02")

                proc = util.run_lde(["--version"])
                self.assertEqual(proc.returncode, -signal.SIGSEGV, (proc.stdout, proc.stderr))
                with open(counter_path, "r", encoding="utf-8") as fh:
                    lines = fh.read().splitlines()
                self.assertEqual(lines, ["RUN"], f"expected single execution, got {lines}")

                zygote.close()
                zygote = None
                self.assertFalse(os.path.exists(dead_sock))
                proc_gone = util.run_lde(["--version"])
                self.assertNotEqual(proc_gone.returncode, 0, (proc_gone.stdout, proc_gone.stderr))
                with open(counter_path, "r", encoding="utf-8") as fh:
                    lines_after = fh.read().splitlines()
                self.assertEqual(lines_after, ["RUN"], f"expected zero fallback, got {lines_after}")

                with tempfile.TemporaryDirectory(prefix="ldezf_") as std:
                    fake_sock_path = os.path.join(std, "f.sock")
                    srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
                    srv.settimeout(5.0)
                    srv.bind(fake_sock_path)
                    srv.listen(1)
                    ready = threading.Event()

                    def _accept_and_close():
                        ready.set()
                        conn, _addr = srv.accept()
                        conn.close()

                    thr = threading.Thread(target=_accept_and_close, daemon=True)
                    thr.start()
                    ready.wait(timeout=5.0)
                    try:
                        os.environ[util.ZYGOTE_SOCK_ENV] = fake_sock_path
                        os.environ[util.ZYGOTE_ENV_SIG_ENV] = util.env_signature(os.environ)
                        self.assertTrue(util._can_use_zygote(), "fake zygote should be active")
                        proc_eof = util.run_lde(["--version"])
                        self.assertNotEqual(proc_eof.returncode, 0, (proc_eof.stdout, proc_eof.stderr))
                    finally:
                        thr.join(timeout=5.0)
                        srv.close()
            finally:
                if zygote is not None:
                    zygote.close()
                os.environ.clear()
                os.environ.update(saved_env)

    @unittest.skipUnless(sys.platform.startswith("linux"), "Linux fork-only")
    def test_03_w0_keep3_time_bounded_calls_bypass_zygote_and_count_import_cpu(self):
        with tempfile.TemporaryDirectory(prefix="ldew0_k3_") as td:
            src_dir = os.path.join(td, "src")
            pc_dir = os.path.join(td, "pc")
            os.makedirs(src_dir, exist_ok=True)
            os.makedirs(pc_dir, exist_ok=True)
            marker_path = os.path.join(td, "zygote_hit")
            sv_path = util.write_file(
                os.path.join(td, "tiny.sv"),
                "module top(input logic a, output logic y);\n"
                "  assign y = ~a;\n"
                "endmodule\n",
            )
            out_j = os.path.join(td, "out.json")
            burn_py = util.write_file(
                os.path.join(td, "burn.py"),
                "import os\n"
                "import sys\n"
                "import time\n"
                "_t0 = time.process_time()\n"
                "while time.process_time() - _t0 < 0.6:\n"
                "    pass\n"
                "print(f'DONT_WRITE={sys.dont_write_bytecode}')\n"
                "print(f'DONT_WRITE_ENV={os.environ.get(\"PYTHONDONTWRITEBYTECODE\", \"\")}')\n"
                "print(f'PYCACHE_ENV={\"SET:\" + os.environ[\"PYTHONPYCACHEPREFIX\"] if \"PYTHONPYCACHEPREFIX\" in os.environ else \"UNSET\"}')\n"
                "print(f'PYCACHE_SYS={sys.pycache_prefix!r}')\n",
            )
            util.write_file(
                os.path.join(src_dir, "lde.py"),
                "import os\n"
                "def main():\n"
                "    with open(os.environ['LDE_TEST_K3_MARKER'], 'a', encoding='utf-8') as fh:\n"
                "        fh.write('ZYGOTE_HIT\\n')\n",
            )
            util.write_file(
                os.path.join(src_dir, "cli.py"),
                "import os\n"
                "def main():\n"
                "    with open(os.environ['LDE_TEST_K3_MARKER'], 'a', encoding='utf-8') as fh:\n"
                "        fh.write('ZYGOTE_HIT\\n')\n",
            )
            util.write_file(os.path.join(src_dir, "ux_cli.py"), "")

            saved_env = os.environ.copy()
            zygote = None
            try:
                os.environ.pop(util.NO_ZYGOTE_ENV, None)
                os.environ.pop(util.ZYGOTE_SOCK_ENV, None)
                os.environ.pop(util.ZYGOTE_ENV_SIG_ENV, None)
                os.environ["LDE_TEST_K3_MARKER"] = marker_path
                base_env = util.base_python_env(pycache_prefix=pc_dir)
                os.environ.clear()
                os.environ.update(base_env)
                zygote = util.ZygoteServer(pycache_prefix=pc_dir, base_env=base_env, src_dir=src_dir)
                self.assertTrue(zygote.start(), "stub zygote failed to start")
                os.environ[util.ZYGOTE_SOCK_ENV] = zygote.sock_path
                os.environ[util.ZYGOTE_ENV_SIG_ENV] = zygote.env_sig
                self.assertTrue(util._can_use_zygote(), "stub zygote should be active in test_03")

                proc_t, _cpu_t = util.run_lde_timed(
                    ["--top", "top", "--no-report", "--format", "json", "-o", out_j, sv_path]
                )
                self.assertEqual(proc_t.returncode, 0, (proc_t.stdout, proc_t.stderr))
                self.assertFalse(os.path.exists(marker_path), "run_lde_timed unexpectedly hit zygote")

                res_j = util.run_lde_json([sv_path], "top", max_paths="20", measure="cpu")
                self.assertEqual(res_j["proc"].returncode, 0, (res_j["proc"].stdout, res_j["proc"].stderr))
                self.assertFalse(os.path.exists(marker_path), "run_lde_json(measure='cpu') hit zygote")

                self.assertEqual(os.environ.get("PYTHONPYCACHEPREFIX"), pc_dir)
                proc_b, cpu_b = util.run_lde_timed([], script_path=burn_py)
                self.assertEqual(proc_b.returncode, 0, (proc_b.stdout, proc_b.stderr))
                self.assertIn("DONT_WRITE=True", proc_b.stdout)
                self.assertIn("DONT_WRITE_ENV=1", proc_b.stdout)
                self.assertIn("PYCACHE_ENV=UNSET", proc_b.stdout)
                self.assertIn("PYCACHE_SYS=None", proc_b.stdout)
                self.assertGreaterEqual(cpu_b, 0.5, f"expected import CPU >= 0.5s, got {cpu_b:.3f}s")
            finally:
                if zygote is not None:
                    zygote.close()
                os.environ.clear()
                os.environ.update(saved_env)


if __name__ == "__main__":
    unittest.main()
