#!/usr/bin/env python3
"""PR #2 Round 23 review regression suite (KEEP-70, KEEP-69 residual, KEEP-71, KEEP-72)."""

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
    with tempfile.TemporaryDirectory(prefix="lde_pr2r23_") as td:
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


def _run_lde_cache(sv_file, top="top", timeout_s=60):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r23c_") as td:
        out1 = os.path.join(td, "out1.json")
        out2 = os.path.join(td, "out2.json")
        cdir = os.path.join(td, "cache")
        base = [
            sys.executable, "-B", os.path.join(SRC, "lde.py"),
            "--top", top, "--no-report", "--max-paths", "100000",
            "--format", "json", "--cache", cdir,
        ]
        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        p1 = subprocess.run(base + ["-o", out1, sv_file], cwd=ROOT, env=env,
                            capture_output=True, text=True, timeout=timeout_s)
        p2 = subprocess.run(base + ["-o", out2, sv_file], cwd=ROOT, env=env,
                            capture_output=True, text=True, timeout=timeout_s)
        d1 = None
        if os.path.isfile(out1):
            with open(out1, "r", encoding="utf-8") as fh:
                d1 = json.load(fh)
        d2 = None
        if os.path.isfile(out2):
            with open(out2, "r", encoding="utf-8") as fh:
                d2 = json.load(fh)
        return (p1, d1), (p2, d2)


def _ep_delays(data):
    return {p["endpoint"]: p["comb_fo4"] for p in (data or {}).get("paths") or []}


def _write_file(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    return path


def _gen_k70_a(n):
    return (
        "module top(input logic [31:0] a, b, input logic [3:0] idx, output logic [31:0] y);\n"
        "  always_comb begin\n"
        "    y = a;\n"
        f"    for (int i = 0; i < {n}; i++)\n"
        "      if (b[i]) y[i +: 4] = y[idx +: 4] + a[i +: 4];\n"
        "  end\n"
        "endmodule\n"
    )


def _gen_k70_c(n):
    return (
        "module top(input logic [7:0] q [0:7], input logic [7:0] a, input logic [2:0] idx, output logic [7:0] y);\n"
        "  logic [7:0] m [0:7];\n"
        "  always_comb begin\n"
        "    for (int k = 0; k < 8; k++) m[k] = q[k];\n"
        f"    for (int i = 0; i < {n}; i++) begin\n"
        "      m[i][3:0] = m[i+1][4:1] + a[3:0];\n"
        "      m[i+1][5:2] = m[i][3:0] ^ a[7:4];\n"
        "    end\n"
        "  end\n"
        "  assign y = m[idx];\n"
        "endmodule\n"
    )


def _gen_k69_res(n, width=32):
    return (
        f"module top(input logic [{width - 1}:0] a, b, d, e, output logic [{width - 1}:0] y, z);\n"
        "  always_comb begin\n"
        "    y = a; z = d;\n"
        f"    for (int i = 0; i < {n}; i++) begin\n"
        "      if (b[i]) y[i +: 4] = z[i +: 4] + y[(i+1) +: 4];\n"
        "      if (e[i]) z[i +: 4] = y[i +: 4] ^ z[(i+1) +: 4];\n"
        "    end\n"
        "  end\n"
        "endmodule\n"
    )


SV_K70_B_PS = """\
module top(input logic [7:0] q [0:3], input logic [7:0] a, b, input logic [1:0] idx, jdx, output logic [7:0] y);
  logic [7:0] m [0:3];
  always_comb begin
    for (int k = 0; k < 4; k++) m[k] = q[k];
    for (int i = 0; i < 4; i++)
      for (int j = 0; j < 2; j++)
        if (b[i*2+j]) m[i][j*4 +: 4] = m[idx][j*4 +: 4] + a[j*4 +: 4];
  end
  assign y = m[jdx];
endmodule
"""

SV_K70_B_COLON = """\
module top(input logic [7:0] q [0:3], input logic [7:0] a, b, input logic [1:0] idx, jdx, output logic [7:0] y);
  logic [7:0] m [0:3];
  always_comb begin
    for (int k = 0; k < 4; k++) m[k] = q[k];
    for (int i = 0; i < 4; i++) begin
      if (b[i*2])   m[i][3:0] = m[idx][3:0] + a[3:0];
      if (b[i*2+1]) m[i][7:4] = m[idx][7:4] + a[7:4];
    end
  end
  assign y = m[jdx];
endmodule
"""

SV_K70_B_N3 = """\
module top(input logic [7:0] q [0:2], input logic [7:0] a, b, input logic [1:0] idx, jdx, output logic [7:0] y);
  logic [7:0] m [0:2];
  always_comb begin
    for (int k = 0; k < 3; k++) m[k] = q[k];
    for (int i = 0; i < 3; i++)
      for (int j = 0; j < 2; j++)
        if (b[i*2+j]) m[i][j*4 +: 4] = m[idx][j*4 +: 4] + a[j*4 +: 4];
  end
  assign y = m[jdx];
endmodule
"""

SV_AGE48 = """\
module top #(parameter int N = 48)
 (input logic clk, rst, use_v, input logic [5:0] use_i, input logic [N-1:0] cand, output logic [N-1:0] old, output logic any);
  logic [N-1:0] age_q [N], age_d [N];
  always_comb begin
    age_d = age_q;
    for (int i = 0; i < N; i++) begin
      for (int j = 0; j < N; j++) begin
        if (use_v & (use_i == i[5:0])) age_d[i][j] = 1'b1;
        if (use_v & (use_i == j[5:0])) age_d[i][j] = 1'b0;
      end
      age_d[i][i] = 1'b0;
    end
  end
  always_ff @(posedge clk) for (int i = 0; i < N; i++) if (rst) age_q[i] <= '0; else age_q[i] <= age_d[i];
  always_comb for (int i = 0; i < N; i++) old[i] = cand[i] & ~|(age_q[i] & cand);
  assign any = |old;
endmodule
"""

SV_SB1024 = """\
module top #(parameter int N = 1024) (
  input logic clk, rst,
  input logic set_v, clr_v, kill_v,
  input logic [9:0] set_i, clr_i, kill_i,
  output logic [N-1:0] busy_q,
  output logic any_busy
);
  logic [N-1:0] busy_d;
  always_comb begin
    busy_d = busy_q;
    for (int i = 0; i < N; i++) begin
      if (set_v && set_i == i[9:0]) busy_d[i] = 1'b1;
      if (clr_v && clr_i == i[9:0]) busy_d[i] = 1'b0;
      if (kill_v && kill_i == i[9:0]) busy_d[i] = 1'b0;
    end
  end
  always_ff @(posedge clk) begin
    if (rst) busy_q <= '0;
    else busy_q <= busy_d;
  end
  assign any_busy = |busy_q;
endmodule
"""

SV_SYMW = """\
module top(input logic [7:0] q [0:3], input logic [7:0] a, b, input logic [1:0] idx, jdx, output logic [7:0] y);
  logic [7:0] m [0:3];
  always_comb begin
    for (int k = 0; k < 4; k++) m[k] = q[k];
    for (int i = 0; i < 4; i++)
      if (b[i]) m[i][idx +: 4] = m[i][3:0] + a[3:0];
  end
  assign y = m[jdx];
endmodule
"""

SV_SYMW_LATE_IDX = """\
module top(input logic [7:0] q [0:3], input logic [7:0] a, b, input logic [1:0] s0, s1, s2, jdx, output logic [7:0] y);
  logic [7:0] m [0:3];
  logic [1:0] idx;
  assign idx = (((s0 + s1) + s2) + (s0 ^ s1)) + (s1 & s2);
  always_comb begin
    for (int k = 0; k < 4; k++) m[k] = q[k];
    for (int i = 0; i < 4; i++)
      if (b[i]) m[i][idx +: 4] = m[i][3:0] + a[3:0];
  end
  assign y = m[jdx];
endmodule
"""

SV_SYMW_SUB = """\
module sub(input logic [7:0] q [0:3], input logic [7:0] a, b, input logic [1:0] idx, jdx, output logic [7:0] y);
  logic [7:0] m [0:3];
  always_comb begin
    for (int k = 0; k < 4; k++) m[k] = q[k];
    for (int i = 0; i < 4; i++)
      if (b[i]) m[i][idx +: 4] = m[i][3:0] + a[3:0];
  end
  assign y = m[jdx];
endmodule

module top(input logic [7:0] q [0:3], input logic [7:0] a, b, input logic [1:0] idx, jdx, output logic [7:0] y);
  sub u0(.q(q), .a(a), .b(b), .idx(idx), .jdx(jdx), .y(y));
endmodule
"""

SV_SYMW_BOTH_DYN = """\
module top(input logic [7:0] q [0:3], input logic [7:0] a, input logic b,
           input logic [1:0] idx, jdx, kdx, output logic [7:0] y);
  logic [7:0] m [0:3];
  always_comb begin
    for (int k = 0; k < 4; k++) m[k] = q[k];
    if (b) m[idx][jdx +: 4] = m[idx][3:0] + a[3:0];
  end
  assign y = m[kdx];
endmodule
"""

SV_K_ONE = """\
module top(input logic [15:0] q [0:3], input logic [15:0] a, b, input logic [1:0] jdx, output logic [15:0] y);
  logic [15:0] m [0:3];
  always_comb begin
    for (int k = 0; k < 4; k++) m[k] = q[k];
    for (int i = 0; i < 9; i++)
      if (b[i]) m[0][i +: 4] = m[0][i +: 4] + a[i +: 4];
  end
  assign y = m[jdx];
endmodule
"""

SV_K_ONE_DISJOINT_CTL = """\
module top(input logic [7:0] q [0:3], input logic [7:0] a, b, input logic [1:0] jdx, output logic [7:0] y);
  logic [7:0] m [0:3];
  always_comb begin
    for (int k = 0; k < 4; k++) m[k] = q[k];
    if (b[0]) m[0][3:0] = m[0][3:0] + a[3:0];
    if (b[1]) m[0][7:4] = m[0][7:4] + a[7:4];
  end
  assign y = m[jdx];
endmodule
"""

SV_NOTE151 = """\
module top(input logic [31:0] a, b, output logic [3:0] z0, output logic [31:0] y);
  always_comb begin
    y = a;
    for (int i = 0; i < 10; i++)
      if (b[i]) y[i +: 4] = y[0 +: 4] + a[i +: 4];
  end
  assign z0 = y[0 +: 4];
endmodule
"""


class PR2ReviewRound23Test(unittest.TestCase):
    def test_01_keep70_multi_hop_and_keep69_residual(self):
        with tempfile.TemporaryDirectory(prefix="lde_r23_s1_") as td:
            for n, exp in ((6, 97.7), (7, 111.9), (10, 154.5), (16, 239.7)):
                sv = _write_file(os.path.join(td, f"k70_a_{n}.sv"), _gen_k70_a(n))
                p, d, dt = _run_lde_json([sv], "top", timeout_s=20)
                self.assertEqual(p.returncode, 0, (n, p.stderr))
                self.assertAlmostEqual(_ep_delays(d)["top.y"], exp, places=2, msg=f"k70_a_{n}")
                self.assertLess(dt, 5.0, f"k70_a_{n} took {dt:.2f}s")

            for label, sv_txt in (("ps", SV_K70_B_PS), ("colon", SV_K70_B_COLON)):
                sv = _write_file(os.path.join(td, f"k70_b_{label}.sv"), sv_txt)
                p, d, dt = _run_lde_json([sv], "top", timeout_s=20)
                self.assertEqual(p.returncode, 0, (label, p.stderr))
                self.assertAlmostEqual(_ep_delays(d)["top.y"], 47.3, places=2, msg=f"k70_b_{label}")
                self.assertLess(dt, 5.0, f"k70_b_{label} took {dt:.2f}s")

            for n, exp in ((5, 24.9), (7, 32.9)):
                sv = _write_file(os.path.join(td, f"k70_c_{n}.sv"), _gen_k70_c(n))
                p, d, dt = _run_lde_json([sv], "top", timeout_s=20)
                self.assertEqual(p.returncode, 0, (n, p.stderr))
                self.assertAlmostEqual(_ep_delays(d)["top.y"], exp, places=2, msg=f"k70_c_{n}")
                self.assertLess(dt, 5.0, f"k70_c_{n} took {dt:.2f}s")

            sv8 = _write_file(os.path.join(td, "k69_res_8.sv"), _gen_k69_res(8, width=32))
            p8, d8, dt8 = _run_lde_json([sv8], "top", timeout_s=20)
            self.assertEqual(p8.returncode, 0, p8.stderr)
            eps8 = _ep_delays(d8)
            self.assertAlmostEqual(eps8["top.y"], 77.6, places=2)
            self.assertAlmostEqual(eps8["top.z"], 77.6, places=2)
            self.assertLess(dt8, 5.0, f"k69_res_8 took {dt8:.2f}s")

            sv16 = _write_file(os.path.join(td, "k69_res_16.sv"), _gen_k69_res(16, width=64))
            p16, d16, dt16 = _run_lde_json([sv16], "top", timeout_s=20)
            self.assertEqual(p16.returncode, 0, p16.stderr)
            self.assertGreater(_ep_delays(d16)["top.y"], eps8["top.y"])
            self.assertLess(dt16, 5.0, f"k69_res_16 took {dt16:.2f}s")

            sv_n151 = _write_file(os.path.join(td, "note151.sv"), SV_NOTE151)
            pn, dn, dtn = _run_lde_json([sv_n151], "top", timeout_s=20)
            self.assertEqual(pn.returncode, 0, pn.stderr)
            self.assertGreaterEqual(_ep_delays(dn)["top.z0"], 20.0)
            self.assertLess(dtn, 5.0, f"note151 took {dtn:.2f}s")

    def test_02_keep71_age48_keep72_and_note152(self):
        with tempfile.TemporaryDirectory(prefix="lde_r23_s2_") as td:
            sv_age = _write_file(os.path.join(td, "age48.sv"), SV_AGE48)
            pa, da, dta = _run_lde_json([sv_age], "top", timeout_s=45)
            self.assertEqual(pa.returncode, 0, pa.stderr)
            epa = _ep_delays(da)
            self.assertAlmostEqual(epa["top.any"], 20.0, places=2)
            self.assertAlmostEqual(epa["top.old[0]"], 11.0, places=2)
            self.assertLess(dta, 25.0, f"age48 took {dta:.2f}s")

            (pc1, dc1), (pc2, dc2) = _run_lde_cache(sv_age, timeout_s=45)
            self.assertEqual(pc1.returncode, 0, pc1.stderr)
            self.assertEqual(pc2.returncode, 0, pc2.stderr)
            self.assertEqual(_ep_delays(dc1), epa)
            self.assertEqual(_ep_delays(dc2), epa)

            sv_sb = _write_file(os.path.join(td, "sb1024.sv"), SV_SB1024)
            psb, dsb, dtsb = _run_lde_json([sv_sb], "top", timeout_s=30)
            self.assertEqual(psb.returncode, 0, psb.stderr)
            self.assertAlmostEqual(_ep_delays(dsb)["top.any_busy"], 15.0, places=2)
            self.assertLess(dtsb, 15.0, f"sb1024 took {dtsb:.2f}s")

            for label, sv_txt, exp in (
                ("symw", SV_SYMW, 12.5),
                ("symw_late_idx", SV_SYMW_LATE_IDX, 16.5),
                ("symw_sub", SV_SYMW_SUB, 12.5),
            ):
                sv = _write_file(os.path.join(td, f"{label}.sv"), sv_txt)
                p, d, dt = _run_lde_json([sv], "top", timeout_s=20)
                self.assertEqual(p.returncode, 0, (label, p.stderr))
                self.assertAlmostEqual(_ep_delays(d)["top.y"], exp, places=2, msg=label)
                self.assertLess(dt, 5.0, f"{label} took {dt:.2f}s")

            sv_bd = _write_file(os.path.join(td, "symw_both_dyn.sv"), SV_SYMW_BOTH_DYN)
            pbd, dbd, _ = _run_lde_json([sv_bd], "top", timeout_s=20)
            self.assertEqual(pbd.returncode, 0, pbd.stderr)
            self.assertAlmostEqual(_ep_delays(dbd)["top.y"], 12.5, places=2)

            sv_kone = _write_file(os.path.join(td, "k_one.sv"), SV_K_ONE)
            pk, dk, dtk = _run_lde_json([sv_kone], "top", timeout_s=20)
            self.assertEqual(pk.returncode, 0, pk.stderr)
            self.assertAlmostEqual(_ep_delays(dk)["top.y"], 25.0, places=2)
            self.assertLess(dtk, 5.0, f"k_one took {dtk:.2f}s")

            sv_dj = _write_file(os.path.join(td, "k_one_disjoint.sv"), SV_K_ONE_DISJOINT_CTL)
            pdj, ddj, _ = _run_lde_json([sv_dj], "top", timeout_s=20)
            self.assertEqual(pdj.returncode, 0, pdj.stderr)
            self.assertAlmostEqual(_ep_delays(ddj)["top.y"], 5.7, places=2)

    def test_03_determinism_m3_shadow_and_bucket_unit_parity(self):
        with tempfile.TemporaryDirectory(prefix="lde_r23_s3_") as td:
            cases = (
                ("k70_a_7", _gen_k70_a(7), True),
                ("k70_b_ps", SV_K70_B_PS, False),
                ("k70_b_n3", SV_K70_B_N3, True),
                ("k70_c_5", _gen_k70_c(5), True),
                ("k69_res_8", _gen_k69_res(8, width=32), True),
                ("symw", SV_SYMW, True),
                ("symw_sub", SV_SYMW_SUB, True),
                ("k_one", SV_K_ONE, True),
            )
            for label, sv_txt, check_o1_0 in cases:
                sv = _write_file(os.path.join(td, f"{label}.sv"), sv_txt)
                pb, db, _ = _run_lde_json([sv], "top", timeout_s=30)
                self.assertEqual(pb.returncode, 0, (label, pb.stderr))
                base_ep = _ep_delays(db)
                if check_o1_0:
                    p0, d0, _ = _run_lde_json([sv], "top", env_extra={"LDE_O1_MEMO": "0"}, timeout_s=30)
                    self.assertEqual(p0.returncode, 0, (label, "o1_0", p0.stderr))
                    self.assertEqual(_ep_delays(d0), base_ep, (label, "o1_0"))
                pw27, dw27, _ = _run_lde_json([sv], "top", env_extra={"LDE_W27_AGREE": "1"}, timeout_s=30)
                self.assertEqual(pw27.returncode, 0, (label, "w27", pw27.stderr))
                self.assertEqual(_ep_delays(dw27), base_ep, (label, "w27"))
                pm3, dm3, _ = _run_lde_json(
                    [sv], "top",
                    env_extra={"LDE_W27_AGREE": "1", "LDE_M3_SHADOW": "1"},
                    timeout_s=45,
                )
                self.assertEqual(pm3.returncode, 0, (label, "m3", pm3.stderr))
                self.assertEqual(_ep_delays(dm3), base_ep, (label, "m3"))
                m3_lines = ((pm3.stdout or "") + "\n" + (pm3.stderr or "")).splitlines()
                m3_ok = [
                    ln for ln in m3_lines
                    if "M3-SHADOW" in ln and "reconcile=OK" in ln and "sound=yes" in ln
                ]
                m3_bad = [
                    ln for ln in m3_lines
                    if ("reconcile=" in ln and "reconcile=OK" not in ln)
                    or ("sound=" in ln and "sound=yes" not in ln)
                ]
                self.assertGreater(len(m3_ok), 0, (label, "no M3-SHADOW lines"))
                self.assertEqual(m3_bad, [], (label, m3_bad[:5]))
                pwk, dwk, _ = _run_lde_json([sv], "top", extra_args=("--workers", "2"), timeout_s=30)
                self.assertEqual(pwk.returncode, 0, (label, "wk2", pwk.stderr))
                self.assertEqual(_ep_delays(dwk), base_ep, (label, "wk2"))
                (pc1, dc1), (pc2, dc2) = _run_lde_cache(sv, timeout_s=30)
                self.assertEqual(pc1.returncode, 0, (label, "cache1", pc1.stderr))
                self.assertEqual(pc2.returncode, 0, (label, "cache2", pc2.stderr))
                self.assertEqual(_ep_delays(dc1), base_ep, (label, "cache1"))
                self.assertEqual(_ep_delays(dc2), base_ep, (label, "cache2"))
                ph1, dh1, _ = _run_lde_json([sv], "top", env_extra={"PYTHONHASHSEED": "1"}, timeout_s=30)
                ph2, dh2, _ = _run_lde_json([sv], "top", env_extra={"PYTHONHASHSEED": "2"}, timeout_s=30)
                self.assertEqual(ph1.returncode, 0, (label, "hs1", ph1.stderr))
                self.assertEqual(ph2.returncode, 0, (label, "hs2", ph2.stderr))
                self.assertEqual(_ep_delays(dh1), base_ep, (label, "hs1"))
                self.assertEqual(_ep_delays(dh2), base_ep, (label, "hs2"))

        if SRC not in sys.path:
            sys.path.insert(0, SRC)
        import fo4_state

        pfx = "top.m["
        cands = [
            f"top.m[{i}][{j}]" for i in range(4) for j in range(4)
        ] + [
            "top.m[0][0+:4]", "top.m[0][3:0]", "top.m[1][7-:4]",
            "top.m[2]", "top.m[idx][3:0]", "top.m[0][idx+:4]",
            "top.m[0][0].f", "top.m[0][1].f",
        ]
        pbucket, _, _ = fo4_state.build_opt_bucket_info(pfx, cands)
        for q in cands + ["top.m[0][1+:4]", "top.m[1][4:1]", "top.m[jdx][0+:4]"]:
            got = sorted(fo4_state.opt_overlapping_siblings_bucket(q, pbucket))
            exp = sorted(fo4_state.opt_overlapping_siblings(q, cands))
            self.assertEqual(got, exp, f"bucket parity mismatch for {q}")

        dmap = fo4_state.build_deeper_brk_map(pfx, cands)
        self.assertEqual(
            sorted(dmap.get("top.m[0][", ())),
            sorted(c for c in cands if c.startswith("top.m[0][")),
        )
        self.assertEqual(
            sorted(dmap.get("top.m[2][", ())),
            ["top.m[2][0]", "top.m[2][1]", "top.m[2][2]", "top.m[2][3]"],
        )
        self.assertEqual(
            sorted(dmap.get("top.m[9][", ())),
            [],
        )
        self.assertTrue(fo4_state.sym_key_may_alias("top.m[0][0+:4]", "top.m[0][3:0]"))
        self.assertFalse(fo4_state.sym_key_may_alias("top.m[0][0+:4]", "top.m[0][4+:4]"))
        self.assertTrue(fo4_state.sym_key_may_alias("top.m[0][7-:4]", "top.m[0][5:2]"))

    def test_04_verifier_r1_regressions(self):
        # 1. Blocker #1: packed-struct .f key must not hit pure-dim fast path.
        if SRC not in sys.path:
            sys.path.insert(0, SRC)
        import fo4_state
        import delay_calc

        pfx = "top.m["
        small_pure = ["top.m[2][0]", "top.m[2][1]"]
        pb_small, _, _ = fo4_state.build_opt_bucket_info(pfx, small_pure)
        self.assertEqual(
            sorted(fo4_state.opt_overlapping_siblings_bucket("top.m[2].f", pb_small)),
            sorted(fo4_state.opt_overlapping_siblings("top.m[2].f", small_pure)),
        )
        self.assertEqual(
            sorted(fo4_state.opt_overlapping_siblings_bucket("top.m[2].f", pb_small)),
            ["top.m[2][0]", "top.m[2][1]"],
        )
        self.assertEqual(fo4_state.opt_overlapping_siblings_bucket("top.m[2][0]", pb_small), ())

        mixed48 = [f"top.m[{i}][{j}]" for i in range(12) for j in range(4)] + ["top.m[2].f", "top.m[0][0+:4]"]
        pb_mix, _, _ = fo4_state.build_opt_bucket_info(pfx, mixed48)
        for q in ("top.m[2].f", "top.m[2][0]", "top.m[0][1]", "top.m[0][2+:2]"):
            self.assertEqual(
                sorted(fo4_state.opt_overlapping_siblings_bucket(q, pb_mix)),
                sorted(fo4_state.opt_overlapping_siblings(q, mixed48)),
                f"mixed48 bucket mismatch for {q}",
            )

        # Helper for a ~36 FO4 heavy combinational chain.
        def _heavy_sv():
            lines = ["  logic [7:0] h0; assign h0 = a;"]
            for i in range(1, 13):
                lines.append(f"  logic [7:0] h{i}; assign h{i} = h{i-1} + q[{i % 4}];")
            return "\n".join(lines), "h12"

        def _gen_nonmono_scc(order, cyclic=False):
            lines = [
                "module top(input logic [7:0] q [0:15], input logic [7:0] a, input logic [3:0] idx, jdx,",
                "           input logic [15:0] b, output logic [7:0] y);",
                "  logic [7:0] m [0:15];",
                "  logic [7:0] h0; assign h0 = a;",
            ]
            for i in range(1, 10):
                lines.append(f"  logic [7:0] h{i}; assign h{i} = h{i-1} + q[{i}];")
            lines += [
                "  always_comb begin",
                "    for (int k = 0; k < 16; k++) m[k] = q[k];",
                "    for (int i = 0; i < 16; i++)",
                "      if (b[i]) m[i][3:0] = m[idx][3:0] ^ a[3:0];",
            ]
            if cyclic:
                n = len(order)
                mid = order[n // 2]
                lines.append(f"    if (b[0]) m[{mid}][3:0] = h9[3:0];")
                for k in range(n):
                    if order[k] == mid:
                        continue
                    prev = order[(k - 1) % n]
                    lines.append(f"    if (b[{k}]) m[{order[k]}][3:0] = m[{prev}][3:0] + a[3:0];")
            else:
                for k in range(len(order) - 1):
                    lines.append(f"    if (b[{k}]) m[{order[k + 1]}][3:0] = m[{order[k]}][3:0] + a[3:0];")
            lines += [
                "  end",
                "  assign y = m[jdx];",
                "endmodule",
            ]
            return "\n".join(lines) + "\n"

        with tempfile.TemporaryDirectory(prefix="lde_r23_s4_") as td:
            # 2. Blocker #2: non-monotonic 16-node dense SCCs (zigzag, 3-stripe, cyclic heavy seed).
            ord_mono = list(range(16))
            ord_zig = [0, 8, 1, 9, 2, 10, 3, 11, 4, 12, 5, 13, 6, 14, 7, 15]
            ord_3s = [0, 5, 10, 15, 1, 6, 11, 2, 7, 12, 3, 8, 13, 4, 9, 14]
            vals = {}
            for label, ord_l, cyc in (
                ("mono", ord_mono, False),
                ("zig", ord_zig, False),
                ("stripe3", ord_3s, False),
                ("ring_mid", ord_zig, True),
            ):
                sv = _write_file(os.path.join(td, f"scc16_{label}.sv"), _gen_nonmono_scc(ord_l, cyclic=cyc))
                p, d, dt = _run_lde_json([sv], "top", timeout_s=25)
                self.assertEqual(p.returncode, 0, (label, p.stderr))
                vals[label] = _ep_delays(d)["top.y"]
                self.assertLess(dt, 5.0, f"scc16_{label} took {dt:.2f}s")
            self.assertAlmostEqual(vals["zig"], vals["mono"], places=2)
            self.assertAlmostEqual(vals["stripe3"], vals["mono"], places=2)
            self.assertGreater(vals["ring_mid"], vals["mono"], "mid-ring heavy seed must propagate around cycle")

            sv_zig = os.path.join(td, "scc16_zig.sv")
            pm3, dm3, _ = _run_lde_json(
                [sv_zig], "top", env_extra={"LDE_W27_AGREE": "1", "LDE_M3_SHADOW": "1"}, timeout_s=45
            )
            self.assertEqual(pm3.returncode, 0, pm3.stderr)
            self.assertAlmostEqual(_ep_delays(dm3)["top.y"], vals["mono"], places=2)
            m3_lines = ((pm3.stdout or "") + "\n" + (pm3.stderr or "")).splitlines()
            m3_bad = [
                ln for ln in m3_lines
                if ("reconcile=" in ln and "reconcile=OK" not in ln)
                or ("sound=" in ln and "sound=yes" not in ln)
            ]
            self.assertEqual(m3_bad, [], m3_bad[:5])

            # 3. Blocker #3: 3D packed SV with m[0][0] = heavy overlapping dense SCC.
            h_decl, h_name = _heavy_sv()
            sv_3d = _write_file(
                os.path.join(td, "b3_3d_packed.sv"),
                "module top(input logic [7:0] q [0:3], input logic [7:0] a, input logic [7:0] b,\n"
                "           input logic [2:0] idx, jdx, output logic [7:0] y);\n"
                "  logic [3:0][7:0] m [0:7];\n"
                f"{h_decl}\n"
                "  always_comb begin\n"
                "    for (int k = 0; k < 8; k++) m[k] = '0;\n"
                f"    m[0][0] = {h_name};\n"
                "    for (int i = 0; i < 8; i++)\n"
                "      if (b[i]) m[i][0 +: 4] = m[idx][0 +: 4] + a[3:0];\n"
                "  end\n"
                "  assign y = m[jdx][0 +: 4];\n"
                "endmodule\n",
            )
            p3d, d3d, dt3d = _run_lde_json([sv_3d], "top", timeout_s=25)
            self.assertEqual(p3d.returncode, 0, p3d.stderr)
            self.assertGreaterEqual(_ep_delays(d3d)["top.y"], 36.0)
            self.assertLess(dt3d, 5.0, f"b3_3d_packed took {dt3d:.2f}s")

            # 4. Blocker #4: unconditional [3:0] + conditional overlapping 2D range writes.
            sv_b4 = _write_file(
                os.path.join(td, "b4_uncond_cond.sv"),
                "module top(input logic [7:0] q [0:3], input logic [7:0] a, b, input logic sel,\n"
                "           output logic [7:0] y);\n"
                "  logic [7:0] m [0:3];\n"
                f"{h_decl}\n"
                "  always_comb begin\n"
                f"    m[0][3:0] = {h_name}[3:0];\n"
                "    if (sel) m[0][5:2] = a[3:0];\n"
                "    if (sel) m[0][6:3] = b[3:0];\n"
                "  end\n"
                "  assign y = m[0];\n"
                "endmodule\n",
            )
            pb4, db4, _ = _run_lde_json([sv_b4], "top", timeout_s=20)
            self.assertEqual(pb4.returncode, 0, pb4.stderr)
            self.assertGreaterEqual(_ep_delays(db4)["top.y"], 36.0)

            sv_b4_post = _write_file(
                os.path.join(td, "b4_post_flip.sv"),
                "module top(input logic [7:0] q [0:3], input logic [7:0] a, b, input logic sel,\n"
                "           output logic [7:0] y);\n"
                "  logic [7:0] m [0:3];\n"
                f"{h_decl}\n"
                "  always_comb begin\n"
                "    m[0][3:0] = a[3:0];\n"
                "    if (sel) m[0][5:2] = b[3:0];\n"
                f"    m[0][7:6] = {h_name}[1:0];\n"
                "  end\n"
                "  assign y = m[0];\n"
                "endmodule\n",
            )
            pb4p, db4p, _ = _run_lde_json([sv_b4_post], "top", timeout_s=20)
            self.assertEqual(pb4p.returncode, 0, pb4p.stderr)
            self.assertGreaterEqual(_ep_delays(db4p)["top.y"], 36.0)

        # 5. Blocker #5: dense-SCC depth_trunc refusal and scc_span propagation/rejection.
        fo4_state.reset_global_state()
        saved_max = fo4_state._DELAY_MAX_DEPTH
        saved_taint = fo4_state._TAINT_STACK[:]
        saved_svcs = (
            delay_calc._is_parameter_name,
            delay_calc.get_bit_width_from_elaborator,
            delay_calc._lazy_splice_for,
            delay_calc._inst_params_svc,
            delay_calc._inst_all_params_svc,
        )
        delay_calc.set_elab_services(lambda *a, **k: False, lambda *a, **k: 8, lambda *a, **k: None)
        try:
            gmap = {}
            opt_keys = set()
            for i in range(8):
                k = f"top.y[{i}+:4]"
                gmap[k] = {
                    "kind": "BinaryExpression",
                    "op": "+",
                    "left": {"kind": "IdentifierName", "identifier": {"text": f"top.y[{(i + 1) % 8}+:4]"}},
                    "right": {"kind": "IdentifierName", "identifier": {"text": f"top.a[{i}]"}},
                }
                opt_keys.add(k)
            # Add extra depth chain on top.a[0] so depth_trunc triggers cleanly at tight cap.
            for j in range(6):
                gmap[f"top.ch{j}"] = {
                    "kind": "BinaryExpression",
                    "op": "^",
                    "left": {"kind": "IdentifierName", "identifier": {"text": f"top.ch{j+1}" if j < 5 else "top.in0"}},
                    "right": {"kind": "IdentifierName", "identifier": {"text": "top.in1"}},
                }
            gmap["top.a[0]"] = {"kind": "IdentifierName", "identifier": {"text": "top.ch0"}}
            fo4_state._OPTIONAL_WRITE_KEYS.update(opt_keys)
            fo4_state._ARRAY_BASE_INDEX["top.y["] = sorted(opt_keys)
            fo4_state._O1_MEMO_ON[0] = True
            fo4_state._W22["o1_depth_span_rejects"] = 0

            # (a) Truncated SCC solve must set frame[2]=True and NOT cache into opt_scc_vals.
            fo4_state._DELAY_MAX_DEPTH = 4
            ctx_t = delay_calc.RunCtx(gmap, {}, delay_calc.DepSet(), set(), {}, wmemo={})
            fo4_state._TAINT_STACK[:] = [[set(), set(), False, 0]]
            res_t = delay_calc._w4_scc_dispatch("top.y[0+:4]", gmap["top.y[0+:4]"], ctx_t, 1)
            self.assertIsNotNone(res_t)
            self.assertTrue(fo4_state._TAINT_STACK[-1][2], "depth_trunc must propagate from _solve_dense_scc")
            self.assertEqual(ctx_t.opt_scc_vals, {}, "truncated SCC solve must not be cached")

            # (b) Untruncated SCC solve stores scc_span, updates frame[3], and rejects too-deep reuse.
            fo4_state._DELAY_MAX_DEPTH = 25
            ctx_u = delay_calc.RunCtx(gmap, {}, delay_calc.DepSet(), set(), {}, wmemo={})
            fo4_state._TAINT_STACK[:] = [[set(), set(), False, 0]]
            res_u = delay_calc._w4_scc_dispatch("top.y[0+:4]", gmap["top.y[0+:4]"], ctx_u, 1)
            self.assertIsNotNone(res_u)
            self.assertFalse(fo4_state._TAINT_STACK[-1][2])
            self.assertGreater(fo4_state._TAINT_STACK[-1][3], 5)
            cached_tag = next(k for k in ctx_u.opt_scc_vals if k.startswith(delay_calc._OPT_FB_SCC))
            span_u = ctx_u.opt_scc_vals[cached_tag][0][2][6]
            self.assertGreater(span_u, 0)
            rej_before = fo4_state._W22["o1_depth_span_rejects"]
            fo4_state._TAINT_STACK[:] = [[set(), set(), False, 0]]
            deep_d = fo4_state._DELAY_MAX_DEPTH - span_u + 1
            delay_calc._w4_scc_dispatch("top.y[0+:4]", gmap["top.y[0+:4]"], ctx_u, deep_d)
            self.assertGreater(fo4_state._W22["o1_depth_span_rejects"], rej_before)
            self.assertTrue(fo4_state._TAINT_STACK[-1][2], "re-solved deeper SCC hit cap and must mark trunc")
        finally:
            delay_calc.set_elab_services(*saved_svcs)
            fo4_state._DELAY_MAX_DEPTH = saved_max
            fo4_state._TAINT_STACK[:] = saved_taint
            fo4_state.reset_global_state()


if __name__ == "__main__":
    unittest.main()
