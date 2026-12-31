#!/usr/bin/env python3
"""Standalone regression suite for Wave 0 test-infra fixes (W0-KEEP-1, W0-KEEP-2, W0-KEEP-3)."""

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


class TestWave0Infra(unittest.TestCase):
    def test_01_w0_keep1_zygote_opt_in_only_and_fresh_hash_seeds(self):
        for bad_args in (("--zygote",), ("--profile", "full", "--zygote")):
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

        bogus_env = os.environ.copy()
        bogus_env.pop(util.NO_ZYGOTE_ENV, None)
        bogus_env[util.ZYGOTE_SOCK_ENV] = "/nonexistent/z.sock"
        bogus_env[util.ZYGOTE_ENV_SIG_ENV] = "deadbeef"
        proc_off = subprocess.run(
            util.python_cmd_fresh(
                RUN_ALL_GATES, "--part", "1", "--jobs", "4", "--profile", "fast"
            ),
            cwd=ROOT,
            env=bogus_env,
            capture_output=True,
            text=True,
            timeout=180,
        )
        self.assertEqual(proc_off.returncode, 0, (proc_off.stdout, proc_off.stderr))
        self.assertIn("zygote=off", proc_off.stdout)

        seed_env = util.base_python_env()
        hashes = set()
        for _ in range(6):
            hp = subprocess.run(
                util.python_cmd("-c", "print(hash('lde_hash_seed_probe'))"),
                cwd=ROOT,
                env=seed_env,
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertEqual(hp.returncode, 0, hp.stderr)
            hashes.add(hp.stdout.strip())
        self.assertGreaterEqual(len(hashes), 2, f"expected distinct hash seeds, got {hashes}")

        if sys.platform.startswith("linux"):
            proc_on = subprocess.run(
                util.python_cmd_fresh(
                    RUN_ALL_GATES, "--part", "1", "--jobs", "4", "--profile", "fast", "--zygote"
                ),
                cwd=ROOT,
                capture_output=True,
                text=True,
                timeout=180,
            )
            self.assertEqual(proc_on.returncode, 0, (proc_on.stdout, proc_on.stderr))
            self.assertIn("zygote=on", proc_on.stdout)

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
                "import signal\n"
                "def main():\n"
                "    cpath = os.environ['LDE_TEST_K2_COUNTER']\n"
                "    with open(cpath, 'a', encoding='utf-8') as fh:\n"
                "        fh.write('RUN\\n')\n"
                "        fh.flush()\n"
                "    mpath = os.environ['LDE_TEST_K2_CRASH_MARKER']\n"
                "    if os.path.exists(mpath):\n"
                "        os.unlink(mpath)\n"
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
                "import sys\n"
                "import time\n"
                "_t0 = time.process_time()\n"
                "while time.process_time() - _t0 < 0.6:\n"
                "    pass\n"
                "print(f'DONT_WRITE={sys.dont_write_bytecode}')\n",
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

                proc_b, cpu_b = util.run_lde_timed([], script_path=burn_py)
                self.assertEqual(proc_b.returncode, 0, (proc_b.stdout, proc_b.stderr))
                self.assertIn("DONT_WRITE=True", proc_b.stdout)
                self.assertGreaterEqual(cpu_b, 0.5, f"expected import CPU >= 0.5s, got {cpu_b:.3f}s")
            finally:
                if zygote is not None:
                    zygote.close()
                os.environ.clear()
                os.environ.update(saved_env)


if __name__ == "__main__":
    unittest.main()
