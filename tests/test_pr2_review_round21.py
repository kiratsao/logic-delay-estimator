#!/usr/bin/env python3
"""PR #2 Round 21 review regression suite (KEEP-68 CPU/lazy-psig/nonparam-leaf, KEEP-64 break/continue)."""

import json
import os
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")


def _run_lde_json(sv_files, top, extra_args=(), env_extra=None, timeout_s=60):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r21_") as td:
        out_j = os.path.join(td, "out.json")
        cmd = [
            sys.executable, "-B", os.path.join(SRC, "lde.py"),
            "--top", top, "--no-report", "--max-paths", "100000",
            "--format", "json", "-o", out_j,
        ]
        cmd.extend(extra_args)
        cmd.extend(sv_files)
        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        if env_extra:
            env.update(env_extra)
        t0 = time.monotonic()
        proc = subprocess.run(
            cmd, cwd=ROOT, env=env, capture_output=True, text=True, timeout=timeout_s
        )
        dt = time.monotonic() - t0
        data = None
        if os.path.isfile(out_j):
            with open(out_j, "r", encoding="utf-8") as fh:
                data = json.load(fh)
        return proc, data, dt


def _ep_delays(data):
    return {p["endpoint"]: p["comb_fo4"] for p in (data or {}).get("paths") or []}


def _write_file(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    return path


def _gen_multi_slot_sv(nslots, nsigs):
    lines = [
        "module lf #(parameter int W=4, parameter int ID=0)"
        "(input logic [31:0] a, b, output logic [31:0] y);"
    ]
    for i in range(nsigs):
        prev = "a[W-1:0]" if i == 0 else f"s{i-1}"
        lines.append(f"  logic [W-1:0] s{i}; assign s{i}=a[W-1:0]+(b[W-1:0]^{prev});")
    lines.append(f"  assign y=32'(s{nsigs-1})^32'(ID);")
    lines.append("endmodule")
    lines.append(
        f"module top(input logic [31:0] a, b, output logic [31:0] y [{nslots}]);"
    )
    lines.append(
        f"  for (genvar g=0; g<{nslots}; g++) begin : F "
        "lf #(.W(g%31+1), .ID(g)) u(.a, .b, .y(y[g])); end"
    )
    lines.append("endmodule\n")
    return "\n".join(lines)


class PR2ReviewRound21Test(unittest.TestCase):
    def test_01_keep68_multislot_width_and_lazy_psig_match_eager(self):
        with tempfile.TemporaryDirectory(prefix="lde_r21_k68_") as td:
            sv = _write_file(os.path.join(td, "k68_128x25.sv"), _gen_multi_slot_sv(128, 25))
            proc_lazy, data_lazy, dt_lazy = _run_lde_json([sv], "top")
            self.assertEqual(proc_lazy.returncode, 0, proc_lazy.stderr)
            eps_lazy = _ep_delays(data_lazy)
            self.assertIn("top.y[g]", eps_lazy)
            self.assertAlmostEqual(eps_lazy["top.y[g]"], 291.6, places=1)
            self.assertLess(dt_lazy, 20.0, f"unexpected slow 128x25 run: {dt_lazy:.2f}s")
            # Force eager per-psig via LDE_SURVEY_DUMP and check identical output.
            dump_path = os.path.join(td, "survey.json")
            proc_eager, data_eager, _ = _run_lde_json(
                [sv], "top", env_extra={"LDE_SURVEY_DUMP": dump_path}
            )
            self.assertEqual(proc_eager.returncode, 0, proc_eager.stderr)
            self.assertEqual(eps_lazy, _ep_delays(data_eager))

    def test_02_keep68_on_demand_psig_materialization_and_plain_leaf_guard(self):
        with tempfile.TemporaryDirectory(prefix="lde_r21_k68b_") as td:
            # 12 distinct instances (>8 threshold) with conditional generate arm in leaf.
            # Ensures _np_plain_leaf_defs does NOT skip later slots and _ensure_psig_built
            # materializes non-site-folded psigs identically to eager mode.
            lines = [
                "module gleaf #(parameter int W=4, parameter int ID=0)",
                "  (input logic [15:0] a, b, output logic [15:0] y);",
                "  if (ID == 5) begin : G_SPEC",
                "    logic [15:0] special_sig;",
                "    assign special_sig = a ^ b;",
                "    assign y = special_sig + a;",
                "  end else begin : G_NORM",
                "    logic [W-1:0] tmp;",
                "    assign tmp = a[W-1:0] ^ b[W-1:0];",
                "    assign y = 16'(tmp);",
                "  end",
                "endmodule",
                "module top(input logic [15:0] a, b, output logic [15:0] y [12]);",
            ]
            for idx in range(12):
                lines.append(
                    f"  gleaf #(.W({(idx % 7) + 2}), .ID({idx})) u{idx}(.a(a), .b(b), .y(y[{idx}]));"
                )
            lines.append("endmodule\n")
            sv = _write_file(os.path.join(td, "gleaf.sv"), "\n".join(lines))
            proc_lazy, data_lazy, _ = _run_lde_json([sv], "top")
            self.assertEqual(proc_lazy.returncode, 0, proc_lazy.stderr)
            eps_lazy = _ep_delays(data_lazy)
            self.assertIn("top.y[5]", eps_lazy)
            self.assertGreater(eps_lazy["top.y[5]"], eps_lazy["top.y[0]"])

            dump_path = os.path.join(td, "survey_g.json")
            proc_eager, data_eager, _ = _run_lde_json(
                [sv], "top", env_extra={"LDE_SURVEY_DUMP": dump_path}
            )
            self.assertEqual(proc_eager.returncode, 0, proc_eager.stderr)
            self.assertEqual(eps_lazy, _ep_delays(data_eager))

            # Verify special_sig is collected in _NONPARAM_LEAF_NAMES and caches clear on reset.
            code = (
                "import sys; sys.path.insert(0, 'src'); "
                "import cli, fo4_state; "
                f"sys.argv = ['cli.py', {sv!r}, '--top', 'top', '--no-report']; "
                "cli.main(); "
                "assert 'special_sig' in fo4_state._NONPARAM_LEAF_NAMES, 'special_sig missing'; "
                "assert 'gleaf' in fo4_state._PSIG_LAZY_RECIPES, 'lazy recipe missing'; "
                "fo4_state.reset_global_state(); "
                "assert not fo4_state._PSIG_LAZY_RECIPES; "
                "assert not fo4_state._ALL_WIDTH_BODIES_CACHE; "
                "assert not fo4_state._INST_ALL_PARAMS_CACHE; "
                "print('OK')"
            )
            chk = subprocess.run([sys.executable, "-B", "-c", code], cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(chk.returncode, 0, chk.stdout + chk.stderr)
            self.assertIn("OK", chk.stdout)

    def test_03_keep68_determinism_workers2_and_scancache_off(self):
        with tempfile.TemporaryDirectory(prefix="lde_r21_det_") as td:
            sv = _write_file(os.path.join(td, "det.sv"), _gen_multi_slot_sv(64, 25))
            p1, d1, _ = _run_lde_json([sv], "top")
            p2, d2, _ = _run_lde_json([sv], "top", extra_args=("--workers", "2"))
            p3, d3, _ = _run_lde_json([sv], "top", env_extra={"LDE_SCANCACHE_OFF": "1"})
            self.assertEqual(p1.returncode, 0, p1.stderr)
            self.assertEqual(p2.returncode, 0, p2.stderr)
            self.assertEqual(p3.returncode, 0, p3.stderr)
            self.assertEqual(_ep_delays(d1), _ep_delays(d2))
            self.assertEqual(_ep_delays(d1), _ep_delays(d3))

    def test_04_keep64_for_const_bound_break_and_continue_variants(self):
        cases = {
            "repro_eq": (
                "module top(input [7:0] a, b, c, input [15:0][7:0] d, "
                "input [2:0] n, m, p, input [7:0] s, output logic [7:0] y, z);\n"
                "  function automatic logic [7:0] f(input logic [7:0] x, input logic [2:0] k);\n"
                "    logic [7:0] r; r = x;\n"
                "    for (int j = 0; j < 8; j++) begin if (j == k) break; r = r + d[j]; end\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(a, n); assign z = f(a, n) ^ f(a, m);\n"
                "endmodule\n",
                True,
            ),
            "same_with_y_cancels": (
                "module top(input [7:0] a, input [15:0][7:0] d, "
                "input [2:0] n, output logic [7:0] y, z);\n"
                "  function automatic logic [7:0] f(input logic [7:0] x, input logic [2:0] k);\n"
                "    logic [7:0] r; r = x;\n"
                "    for (int j = 0; j < 8; j++) begin if (j == k) break; r = r + d[j]; end\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(a, n); assign z = f(a, n) ^ f(a, n);\n"
                "endmodule\n",
                False,
            ),
            "repro_ge": (
                "module top(input [7:0] a, input [15:0][7:0] d, "
                "input [2:0] n, m, output logic [7:0] y, z);\n"
                "  function automatic logic [7:0] f(input logic [7:0] x, input logic [2:0] k);\n"
                "    logic [7:0] r; r = x;\n"
                "    for (int j = 0; j < 8; j++) begin if (j >= k) break; r = r + d[j]; end\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(a, n); assign z = f(a, n) ^ f(a, m);\n"
                "endmodule\n",
                True,
            ),
            "break_after_update": (
                "module top(input [7:0] a, input [15:0][7:0] d, "
                "input [2:0] n, m, output logic [7:0] y, z);\n"
                "  function automatic logic [7:0] f(input logic [7:0] x, input logic [2:0] k);\n"
                "    logic [7:0] r; r = x;\n"
                "    for (int j = 0; j < 8; j++) begin r = r + d[j]; if (j == k) break; end\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(a, n); assign z = f(a, n) ^ f(a, m);\n"
                "endmodule\n",
                True,
            ),
            "data_compare": (
                "module top(input [7:0] a, b, c, input [15:0][7:0] d, output logic [7:0] y, z);\n"
                "  function automatic logic [7:0] f(input logic [7:0] x, input logic [7:0] k);\n"
                "    logic [7:0] r; r = x;\n"
                "    for (int j = 0; j < 8; j++) begin if (d[j] == k) break; r = r + d[j]; end\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(a, b); assign z = f(a, b) ^ f(a, c);\n"
                "endmodule\n",
                True,
            ),
            "via_second_fn": (
                "module top(input [7:0] a, input [15:0][7:0] d, "
                "input [2:0] n, m, output logic [7:0] y, z);\n"
                "  function automatic logic [7:0] f(input logic [7:0] x, input logic [2:0] k);\n"
                "    logic [7:0] r; r = x;\n"
                "    for (int j = 0; j < 8; j++) begin if (j == k) break; r = r + d[j]; end\n"
                "    return r;\n"
                "  endfunction\n"
                "  function automatic logic [7:0] g(input logic [7:0] x, input logic [2:0] k);\n"
                "    return f(x, k);\n"
                "  endfunction\n"
                "  assign y = g(a, n); assign z = g(a, n) ^ g(a, m);\n"
                "endmodule\n",
                True,
            ),
            "nested_calls": (
                "module top(input [7:0] a, input [15:0][7:0] d, "
                "input [2:0] n, m, p, output logic [7:0] y, z);\n"
                "  function automatic logic [7:0] f(input logic [7:0] x, input logic [2:0] k);\n"
                "    logic [7:0] r; r = x;\n"
                "    for (int j = 0; j < 8; j++) begin if (j == k) break; r = r + d[j]; end\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(f(a, n), p); assign z = f(f(a, n), p) ^ f(f(a, m), p);\n"
                "endmodule\n",
                True,
            ),
            "continue_var": (
                "module top(input [7:0] a, input [15:0][7:0] d, "
                "input [2:0] n, m, output logic [7:0] y, z);\n"
                "  function automatic logic [7:0] f(input logic [7:0] x, input logic [2:0] k);\n"
                "    logic [7:0] r; r = x;\n"
                "    for (int j = 0; j < 8; j++) begin if (j == k) continue; r = r + d[j]; end\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(a, n); assign z = f(a, n) ^ f(a, m);\n"
                "endmodule\n",
                True,
            ),
            "uncond_brk_after_cont": (
                "module top(input [7:0] a, input [15:0][7:0] d, "
                "input [2:0] n, m, output logic [7:0] y, z);\n"
                "  function automatic logic [7:0] f(input logic [7:0] x, input logic [2:0] k);\n"
                "    logic [7:0] r; r = x;\n"
                "    for (int j = 0; j < 8; j++) begin\n"
                "      if (j != k) continue; r = r + d[j]; break;\n"
                "    end\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(a, n); assign z = f(a, n) ^ f(a, m);\n"
                "endmodule\n",
                True,
            ),
            "repeat_break": (
                "module top(input [7:0] a, input [15:0][7:0] d, "
                "input [2:0] n, m, output logic [7:0] y, z);\n"
                "  function automatic logic [7:0] f(input logic [7:0] x, input logic [2:0] k);\n"
                "    logic [7:0] r; logic [2:0] j; r = x; j = 0;\n"
                "    repeat (8) begin if (j == k) break; r = r + d[j]; j = j + 1; end\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(a, n); assign z = f(a, n) ^ f(a, m);\n"
                "endmodule\n",
                True,
            ),
            "ext_j_returned": (
                "module top(input [7:0] a, input [15:0][7:0] d, "
                "input [2:0] n, m, output logic [7:0] y, z);\n"
                "  function automatic logic [7:0] f(input logic [7:0] x, input logic [2:0] k);\n"
                "    int j; logic [7:0] r; r = x;\n"
                "    for (j = 0; j < 8; j++) begin if (j == k) break; r = r + d[j]; end\n"
                "    return r + j[7:0];\n"
                "  endfunction\n"
                "  assign y = f(a, n); assign z = f(a, n) ^ f(a, m);\n"
                "endmodule\n",
                True,
            ),
        }
        with tempfile.TemporaryDirectory(prefix="lde_r21_k64_") as td:
            for name, (src_txt, expect_z) in cases.items():
                with self.subTest(case=name):
                    sv = _write_file(os.path.join(td, f"{name}.sv"), src_txt)
                    proc, data, _ = _run_lde_json([sv], "top")
                    self.assertEqual(proc.returncode, 0, proc.stderr)
                    eps = _ep_delays(data)
                    if expect_z:
                        self.assertIn("top.z", eps, f"{name}: top.z missing (eps={eps})")
                        self.assertGreaterEqual(eps["top.z"], 7.6, f"{name}: {eps}")
                    else:
                        self.assertNotIn("top.z", eps, f"{name}: expected cancellation (eps={eps})")


if __name__ == "__main__":
    unittest.main()
