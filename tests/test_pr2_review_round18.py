#!/usr/bin/env python3
"""PR #2 Round 18 review regression suite (KEEP-59, NOTE-127, KEEP-60, KEEP-57/49 residuals, KEEP-61)."""

import json
import os
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")


def _run_lde_json(sv_files, top, extra_args=(), extra_env=None, max_paths="100000", timeout_s=45):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r18_") as td:
        out_j = os.path.join(td, "out.json")
        cmd = [
            sys.executable, "-B", os.path.join(SRC, "lde.py"),
            "--top", top, "--no-report", "--max-paths", str(max_paths),
            "--format", "json", "-o", out_j,
        ]
        cmd.extend(extra_args)
        cmd.extend(sv_files)
        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        if extra_env:
            env.update(extra_env)
        t0 = time.perf_counter()
        proc = subprocess.run(
            cmd, cwd=ROOT, env=env, capture_output=True, text=True, timeout=timeout_s
        )
        elapsed = time.perf_counter() - t0
        raw = None
        data = None
        if os.path.isfile(out_j):
            with open(out_j, "rb") as fh:
                raw = fh.read()
            data = json.loads(raw.decode("utf-8"))
        return proc, data, raw, elapsed


def _ep_delays(data):
    out = {}
    for p in (data or {}).get("paths") or []:
        ep = p.get("endpoint")
        val = p.get("comb_fo4")
        if ep is None or val is None:
            continue
        if ep not in out or val > out[ep]:
            out[ep] = val
    return out


def _write_file(path, text):
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(text)


class TestPR2ReviewRound18(unittest.TestCase):
    def test_01_keep59_and_note127_gen_block_inst_collision(self):
        with tempfile.TemporaryDirectory(prefix="lde_r18_k59_") as td:
            # Base repro: same instance name `u` in distinct named generate blocks.
            sv_base = os.path.join(td, "k59_base.sv")
            _write_file(
                sv_base,
                "module leaf #(parameter int P=20)(input logic [31:0] a,b, output logic [31:0] y);\n"
                "  assign y = a[P-1:0]*b[P-1:0];\n"
                "endmodule\n"
                "module top(input logic [31:0] a,b, output logic [31:0] y0,y1);\n"
                "  if (1) begin:g leaf #(.P(7)) u(.a(a),.b(b),.y(y0)); end\n"
                "  if (1) begin:h leaf          u(.a(a),.b(b),.y(y1)); end\n"
                "endmodule\n",
            )
            p, d, _, _ = _run_lde_json([sv_base], "top")
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            ep = _ep_delays(d)
            self.assertAlmostEqual(ep["top.y0"], 12.0, places=2)
            self.assertAlmostEqual(ep["top.y1"], 20.0, places=2)

            # Deeper wrapper level.
            sv_wrap = os.path.join(td, "k59_wrap.sv")
            _write_file(
                sv_wrap,
                "module leaf #(parameter int P=20)(input logic [31:0] a,b, output logic [31:0] y);\n"
                "  assign y = a[P-1:0]*b[P-1:0];\n"
                "endmodule\n"
                "module mid #(parameter int P=20)(input logic [31:0] a,b, output logic [31:0] y);\n"
                "  leaf #(.P(P)) u(.a(a),.b(b),.y(y));\n"
                "endmodule\n"
                "module top(input logic [31:0] a,b, output logic [31:0] y0,y1);\n"
                "  if (1) begin:g mid #(.P(7)) u(.a(a),.b(b),.y(y0)); end\n"
                "  if (1) begin:h mid          u(.a(a),.b(b),.y(y1)); end\n"
                "endmodule\n",
            )
            pw, dw, _, _ = _run_lde_json([sv_wrap], "top")
            self.assertEqual(pw.returncode, 0, pw.stdout + pw.stderr)
            epw = _ep_delays(dw)
            self.assertAlmostEqual(epw["top.y0"], 12.0, places=2)
            self.assertAlmostEqual(epw["top.y1"], 20.0, places=2)

            # Package override + colliding localparam in another module.
            sv_pkg = os.path.join(td, "k59_pkg.sv")
            _write_file(
                sv_pkg,
                "package pk; parameter int P = 7; endpackage\n"
                "module other(input logic [31:0] a, output logic [31:0] z);\n"
                "  localparam int P = 4;\n"
                "  assign z = a[P-1:0];\n"
                "endmodule\n"
                "module leaf #(parameter int P=20)(input logic [31:0] a,b, output logic [31:0] y);\n"
                "  assign y = a[P-1:0]*b[P-1:0];\n"
                "endmodule\n"
                "module top(input logic [31:0] a,b, output logic [31:0] y0,y1,z);\n"
                "  other uo(.a(a),.z(z));\n"
                "  if (1) begin:g leaf #(.P(pk::P)) u(.a(a),.b(b),.y(y0)); end\n"
                "  if (1) begin:h leaf              u(.a(a),.b(b),.y(y1)); end\n"
                "endmodule\n",
            )
            pp, dp, _, _ = _run_lde_json([sv_pkg], "top")
            self.assertEqual(pp.returncode, 0, pp.stdout + pp.stderr)
            epp = _ep_delays(dp)
            self.assertAlmostEqual(epp["top.y0"], 12.0, places=2)
            self.assertAlmostEqual(epp["top.y1"], 20.0, places=2)

            # Unnamed generate blocks.
            sv_anon = os.path.join(td, "k59_anon.sv")
            _write_file(
                sv_anon,
                "module leaf #(parameter int P=20)(input logic [31:0] a,b, output logic [31:0] y);\n"
                "  assign y = a[P-1:0]*b[P-1:0];\n"
                "endmodule\n"
                "module top(input logic [31:0] a,b, output logic [31:0] y0,y1);\n"
                "  if (1) begin leaf #(.P(7)) u(.a(a),.b(b),.y(y0)); end\n"
                "  if (1) begin leaf          u(.a(a),.b(b),.y(y1)); end\n"
                "endmodule\n",
            )
            pa, da, _, _ = _run_lde_json([sv_anon], "top")
            self.assertEqual(pa.returncode, 0, pa.stdout + pa.stderr)
            epa = _ep_delays(da)
            self.assertAlmostEqual(epa["top.y0"], 12.0, places=2)
            self.assertAlmostEqual(epa["top.y1"], 20.0, places=2)

            # CaseGenerate blocks with same child instance name.
            sv_case = os.path.join(td, "k59_case.sv")
            _write_file(
                sv_case,
                "module leaf #(parameter int P=20)(input logic [31:0] a,b, output logic [31:0] y);\n"
                "  assign y = a[P-1:0]*b[P-1:0];\n"
                "endmodule\n"
                "module top #(parameter int S=1)(input logic [31:0] a,b, output logic [31:0] y0,y1);\n"
                "  case (S) 1: begin:g leaf #(.P(7)) u(.a(a),.b(b),.y(y0)); end default: begin:d assign y0 = a; end endcase\n"
                "  case (S) 1: begin:h leaf          u(.a(a),.b(b),.y(y1)); end default: begin:e assign y1 = b; end endcase\n"
                "endmodule\n",
            )
            pc, dc, _, _ = _run_lde_json([sv_case], "top")
            self.assertEqual(pc.returncode, 0, pc.stdout + pc.stderr)
            epc = _ep_delays(dc)
            self.assertAlmostEqual(epc["top.y0"], 12.0, places=2)
            self.assertAlmostEqual(epc["top.y1"], 20.0, places=2)

            # NOTE-127: different modules with same instance name in distinct generate blocks.
            sv_diff = os.path.join(td, "n127_diffmod.sv")
            _write_file(
                sv_diff,
                "module m_add(input logic [31:0] a,b, output logic [31:0] y);\n"
                "  assign y = a[3:0] + b[3:0];\n"
                "endmodule\n"
                "module m_mul(input logic [31:0] a,b, output logic [31:0] y);\n"
                "  assign y = a[19:0] * b[19:0];\n"
                "endmodule\n"
                "module top(input logic [31:0] a,b, output logic [31:0] y0,y1);\n"
                "  if (1) begin:g m_add u(.a(a),.b(b),.y(y0)); end\n"
                "  if (1) begin:h m_mul u(.a(a),.b(b),.y(y1)); end\n"
                "endmodule\n",
            )
            pd, dd, _, _ = _run_lde_json([sv_diff], "top")
            self.assertEqual(pd.returncode, 0, pd.stdout + pd.stderr)
            epd = _ep_delays(dd)
            self.assertAlmostEqual(epd["top.y0"], 4.0, places=2)
            self.assertAlmostEqual(epd["top.y1"], 20.0, places=2)

            # Bare nested generate constructs (IEEE 1800-2017 sec 27.5/27.6).
            nested_cases = {
                "for_if": (
                    "  for (genvar i=0;i<1;i++) if (1) leaf #(.P(7)) u(.a(a),.b(b),.y(y0));\n"
                    "  for (genvar j=0;j<1;j++) if (1) leaf          u(.a(a),.b(b),.y(y1));\n"
                ),
                "if_if": (
                    "  if (1) if (1) leaf #(.P(7)) u(.a(a),.b(b),.y(y0));\n"
                    "  if (1) if (1) leaf          u(.a(a),.b(b),.y(y1));\n"
                ),
                "case_if": (
                    "  case (1) 1: if (1) leaf #(.P(7)) u(.a(a),.b(b),.y(y0)); endcase\n"
                    "  case (1) 1: if (1) leaf          u(.a(a),.b(b),.y(y1)); endcase\n"
                ),
                "if_for": (
                    "  if (1) for (genvar i=0;i<1;i++) leaf #(.P(7)) u(.a(a),.b(b),.y(y0));\n"
                    "  if (1) for (genvar j=0;j<1;j++) leaf          u(.a(a),.b(b),.y(y1));\n"
                ),
            }
            for cname, cbody in nested_cases.items():
                sv_nc = os.path.join(td, f"k59_{cname}.sv")
                _write_file(
                    sv_nc,
                    "module leaf #(parameter int P=20)(input logic [31:0] a,b, output logic [31:0] y);\n"
                    "  assign y = a[P-1:0]*b[P-1:0];\n"
                    "endmodule\n"
                    "module top(input logic [31:0] a,b, output logic [31:0] y0,y1);\n"
                    f"{cbody}"
                    "endmodule\n",
                )
                pnc, dnc, _, _ = _run_lde_json([sv_nc], "top")
                self.assertEqual(pnc.returncode, 0, pnc.stdout + pnc.stderr)
                epnc = _ep_delays(dnc)
                self.assertAlmostEqual(epnc["top.y0"], 12.0, places=2, msg=cname)
                self.assertAlmostEqual(epnc["top.y1"], 20.0, places=2, msg=cname)

    def test_02_keep60_static_while_jumps_exact_ssa(self):
        with tempfile.TemporaryDirectory(prefix="lde_r18_k60_") as td:
            sv_cont = os.path.join(td, "k60_cont.sv")
            _write_file(
                sv_cont,
                "module top(input logic clk, input logic [127:0] a, b, input logic [7:0] d, e,\n"
                "           input logic [3:0] n, output logic [7:0] y, y2);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c, c2; int i, j, k;\n"
                "  always_comb begin\n"
                "    c = d; c2 = e; i = 0; j = 0; k = 0;\n"
                "    while (i < 8) begin i = i + 1; if (m[100+i]) continue; c = c * m[(i-1)*8+:8]; end\n"
                "  end\n"
                "  assign y = c; assign y2 = c2;\n"
                "endmodule\n",
            )
            pa, da, _, _ = _run_lde_json([sv_cont], "top")
            self.assertEqual(pa.returncode, 0, pa.stdout + pa.stderr)
            self.assertAlmostEqual(_ep_delays(da)["top.y"], 137.6, places=2)

            sv_brk = os.path.join(td, "k60_brk.sv")
            _write_file(
                sv_brk,
                "module top(input logic clk, input logic [127:0] a, b, input logic [7:0] d, e,\n"
                "           input logic [3:0] n, output logic [7:0] y, y2);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c, c2; int i, j, k;\n"
                "  always_comb begin\n"
                "    c = d; c2 = e; i = 0; j = 0; k = 0;\n"
                "    while (i < 8) begin if (c == e) break; if (m[i*8+:8] > c) c = m[i*8+:8]; i = i + 1; end\n"
                "  end\n"
                "  assign y = c; assign y2 = c2;\n"
                "endmodule\n",
            )
            pb, db, _, _ = _run_lde_json([sv_brk], "top")
            self.assertEqual(pb.returncode, 0, pb.stdout + pb.stderr)
            self.assertAlmostEqual(_ep_delays(db)["top.y"], 103.2, places=2)

            # do-while with continue.
            sv_dw = os.path.join(td, "k60_dw.sv")
            _write_file(
                sv_dw,
                "module top(input logic clk, input logic [127:0] a, b, input logic [7:0] d, e,\n"
                "           output logic [7:0] y);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    do begin i = i + 1; if (m[100+i]) continue; c = c * m[(i-1)*8+:8]; end while (i < 8);\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            pdw, ddw, _, _ = _run_lde_json([sv_dw], "top")
            self.assertEqual(pdw.returncode, 0, pdw.stdout + pdw.stderr)
            self.assertAlmostEqual(_ep_delays(ddw)["top.y"], 137.6, places=2)

            # End-of-body break and nested-if break.
            sv_end = os.path.join(td, "k60_end.sv")
            _write_file(
                sv_end,
                "module top(input logic [127:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    while (i < 8) begin if (m[i*8+:8] > c) c = m[i*8+:8]; if (c == e) break; i = i + 1; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            pe, de, _, _ = _run_lde_json([sv_end], "top")
            self.assertEqual(pe.returncode, 0, pe.stdout + pe.stderr)
            self.assertAlmostEqual(_ep_delays(de)["top.y"], 101.5, places=2)

            sv_nif = os.path.join(td, "k60_nif.sv")
            _write_file(
                sv_nif,
                "module top(input logic [127:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    while (i < 8) begin if (m[i*8]) begin if (c == e) break; end c = c + m[i*8+:8]; i = i + 1; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            pn, dn, _, _ = _run_lde_json([sv_nif], "top")
            self.assertEqual(pn.returncode, 0, pn.stdout + pn.stderr)
            self.assertAlmostEqual(_ep_delays(dn)["top.y"], 61.2, places=2)

            # do-while with data-dependent break and for with continue.
            sv_dwb = os.path.join(td, "k60_dwb.sv")
            _write_file(
                sv_dwb,
                "module top(input logic [127:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    do begin if (c == e) break; if (m[i*8+:8] > c) c = m[i*8+:8]; i = i + 1; end while (i < 8);\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            pdwb, ddwb, _, _ = _run_lde_json([sv_dwb], "top")
            self.assertEqual(pdwb.returncode, 0, pdwb.stdout + pdwb.stderr)
            self.assertAlmostEqual(_ep_delays(ddwb)["top.y"], 103.2, places=2)

            sv_fc = os.path.join(td, "k60_fc.sv")
            _write_file(
                sv_fc,
                "module top(input logic [127:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d;\n"
                "    for (i = 0; i < 8; i = i + 1) begin if (m[100+i]) continue; c = c * m[i*8+:8]; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            pfc, dfc, _, _ = _run_lde_json([sv_fc], "top")
            self.assertEqual(pfc.returncode, 0, pfc.stdout + pfc.stderr)
            self.assertAlmostEqual(_ep_delays(dfc)["top.y"], 64.0, places=2)

            # CaseStatement jump CLI smoke (no default, stopped arms).
            sv_cn = os.path.join(td, "k60_cn.sv")
            _write_file(
                sv_cn,
                "module top(input logic [127:0] a, b, input logic [7:0] d, input logic [1:0] s, output logic [7:0] y);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    while (i < 4) begin\n"
                "      case (s) 2'd0: begin c = m[7:0]; break; end 2'd1: begin c = m[15:8]; break; end endcase\n"
                "      i = i + 1;\n"
                "    end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            pcn, dcn, _, _ = _run_lde_json([sv_cn], "top")
            self.assertEqual(pcn.returncode, 0, pcn.stdout + pcn.stderr)
            self.assertAlmostEqual(_ep_delays(dcn)["top.y"], 41.6, places=2)

            # CaseStatement CLI: all arms + default break (must skip trailing mul).
            sv_ca = os.path.join(td, "k60_case_allbrk.sv")
            _write_file(
                sv_ca,
                "module top(input logic [127:0] a, b, input logic [7:0] d, input logic [1:0] s, output logic [7:0] y);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    while (i < 4) begin\n"
                "      case (s)\n"
                "        2'd0: begin c = m[7:0]; break; end\n"
                "        2'd1: begin c = m[15:8]; break; end\n"
                "        default: begin c = m[23:16]; break; end\n"
                "      endcase\n"
                "      c = c * m[31:24];\n"
                "      i = i + 1;\n"
                "    end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            pca, dca, _, _ = _run_lde_json([sv_ca], "top")
            self.assertEqual(pca.returncode, 0, pca.stdout + pca.stderr)
            self.assertAlmostEqual(_ep_delays(dca)["top.y"], 33.1, places=2)

            # CaseStatement CLI: mixed break/continue arms.
            sv_cm = os.path.join(td, "k60_case_mix.sv")
            _write_file(
                sv_cm,
                "module top(input logic [127:0] a, b, input logic [7:0] d, input logic [1:0] s, output logic [7:0] y);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    while (i < 4) begin\n"
                "      case (s)\n"
                "        2'd0: begin c = c + m[7:0]; break; end\n"
                "        default: begin c = c + m[15:8]; continue; end\n"
                "      endcase\n"
                "      c = c * m[31:24];\n"
                "      i = i + 1;\n"
                "    end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            pcm, dcm, _, _ = _run_lde_json([sv_cm], "top")
            self.assertEqual(pcm.returncode, 0, pcm.stdout + pcm.stderr)
            self.assertAlmostEqual(_ep_delays(dcm)["top.y"], 65.6, places=2)

            # KEEP-60 sibling (_walk_const_for_item): breaking while must not fold i to 8.
            sv_cf = os.path.join(td, "k60_constfor_brk.sv")
            _write_file(
                sv_cf,
                "module top(input logic [127:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d;\n"
                "    for (int k = 0; k < 2; k++) begin\n"
                "      i = 0;\n"
                "      while (i < 8) begin if (c == e) break; if (m[i*8+:8] > c) c = m[i*8+:8]; i = i + 1; end\n"
                "      if (i == 8) y = d; else y = c;\n"
                "    end\n"
                "  end\n"
                "endmodule\n",
            )
            pcf, dcf, _, _ = _run_lde_json([sv_cf], "top")
            self.assertEqual(pcf.returncode, 0, pcf.stdout + pcf.stderr)
            self.assertAlmostEqual(_ep_delays(dcf)["top.y"], 183.5, places=2)

            # Mux and xor bodies with continue.
            for bname, bstmt, exact_fo4 in [
                ("mux", "c = m[i*8] ? (c + m[i*8+:8]) : (c ^ m[i*8+:8]);", 103.2),
                ("xor", "c = c ^ m[i*8+:8];", 54.4),
            ]:
                sv_b = os.path.join(td, f"k60_{bname}.sv")
                _write_file(
                    sv_b,
                    "module top(input logic [127:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                    "  logic [127:0] m; assign m = a * b;\n"
                    "  logic [7:0] c; int i;\n"
                    "  always_comb begin\n"
                    "    c = d; i = 0;\n"
                    f"    while (i < 8) begin i = i + 1; if (m[100+i]) continue; {bstmt} end\n"
                    "  end\n"
                    "  assign y = c;\n"
                    "endmodule\n",
                )
                px, dx, _, _ = _run_lde_json([sv_b], "top")
                self.assertEqual(px.returncode, 0, px.stdout + px.stderr)
                self.assertAlmostEqual(_ep_delays(dx)["top.y"], exact_fo4, places=2, msg=bname)

        # Unit checks for Verifier R1 KEEP-60 #1 (continue-before-break priority)
        # and KEEP-60 #2 (CaseStatement stopped-arm/mixed/double-emit handling).
        if SRC not in sys.path:
            sys.path.insert(0, SRC)
        import ast_extract
        import fo4_state

        def _fmt(n):
            if not isinstance(n, dict):
                return repr(n)
            k = n.get("kind", "")
            if k == "IdentifierName":
                return n["identifier"]["text"]
            if k in ("IntegerLiteralExpression", "IntegerVectorExpression"):
                return n.get("literal", {}).get("text") or n.get("value", {}).get("text") or "?"
            if k == "UnaryLogicalNotExpression":
                return f"!({_fmt(n['operand'])})"
            if k == "BinaryExpression":
                return f"({_fmt(n['left'])} {n['operatorToken']['text']} {_fmt(n['right'])})"
            if k == "EqualityExpression":
                return f"({_fmt(n['left'])} == {_fmt(n['right'])})"
            return k

        def _id(nm):
            return {"kind": "IdentifierName", "identifier": {"kind": "IdentifierToken", "text": nm}}

        def _lit(v):
            return {"kind": "IntegerVectorExpression", "value": {"text": v}}

        def _asgn(lhs, rhs):
            return {"kind": "ExpressionStatement", "expr": {"kind": "AssignmentExpression", "left": _id(lhs), "right": rhs}}

        def _if(pred, then_s, else_s=None):
            d = {"kind": "ConditionalStatement", "predicate": {"kind": "ConditionalPredicate", "conditions": [{"kind": "ConditionalPattern", "expr": pred}]}, "statement": then_s}
            if else_s is not None:
                d["elseClause"] = {"kind": "ElseClause", "clause": else_s}
            return d

        def _seq(*items):
            return {"kind": "SequentialBlockStatement", "items": list(items)}

        def _jmp(txt):
            return {"kind": "JumpStatement", "breakOrContinue": {"text": txt}}

        def _run_psi(stmt):
            fo4_state.reset_global_state()
            lv = {"c": _id("d")}
            jc = {"cont": [], "brk": [], "stopped": None}
            ast_extract._process_stmt_inline(
                stmt, lv, {}, depth=1, scope=[{}, {}, None],
                size_memo={}, nonfold_ids={}, no_inv_ids={}, nonconst_memo={},
                dag_budget=ast_extract._make_dag_budget(), ssa_bindings=[], jump_ctx=jc,
            )
            return lv, jc

        _, jc_nest = _run_psi(_if(_id("p"), _seq(_if(_id("q"), _seq(_asgn("c", _lit("8'h11")), _jmp("continue"))), _asgn("c", _lit("8'h22")), _jmp("break"))))
        self.assertEqual([(_fmt(g), _fmt(v["c"])) for g, v in jc_nest["cont"]], [("(p && q)", "8'h11")])
        self.assertEqual([(_fmt(g), _fmt(v["c"])) for g, v in jc_nest["brk"]], [("(p && !(q))", "8'h22")])

        _, jc_seq = _run_psi(_seq(_if(_id("c1"), _seq(_asgn("c", _lit("8'h11")), _jmp("continue"))), _if(_id("c2"), _seq(_asgn("c", _lit("8'h22")), _jmp("break")))))
        self.assertEqual([(_fmt(g), _fmt(v["c"])) for g, v in jc_seq["cont"]], [("c1", "8'h11")])
        self.assertEqual([(_fmt(g), _fmt(v["c"])) for g, v in jc_seq["brk"]], [("(!(c1) && c2)", "8'h22")])

        lv_cn, jc_cn = _run_psi({"kind": "CaseStatement", "expr": _id("s"), "items": [
            {"kind": "StandardCaseItem", "expressions": [_lit("2'd0")], "clause": _seq(_asgn("c", _lit("8'hAA")), _jmp("break"))},
            {"kind": "StandardCaseItem", "expressions": [_lit("2'd1")], "clause": _seq(_asgn("c", _lit("8'hBB")), _jmp("break"))},
        ]})
        self.assertEqual(_fmt(lv_cn["c"]), "d")
        self.assertIsNone(jc_cn["stopped"])
        self.assertEqual(len(jc_cn["brk"]), 2)

        _, jc_cm = _run_psi(_if(_id("p"), {"kind": "CaseStatement", "expr": _id("s"), "items": [
            {"kind": "StandardCaseItem", "expressions": [_lit("2'd0")], "clause": _seq(_asgn("c", _lit("8'hAA")), _jmp("break"))},
            {"kind": "DefaultCaseItem", "clause": _seq(_asgn("c", _lit("8'hBB")), _jmp("continue"))},
        ]}))
        self.assertEqual([_fmt(v["c"]) for _, v in jc_cm["brk"]], ["8'hAA"])
        self.assertEqual([_fmt(v["c"]) for _, v in jc_cm["cont"]], ["8'hBB"])

        _, jc_cs = _run_psi(_if(_id("p"), {"kind": "CaseStatement", "expr": _id("s"), "items": [
            {"kind": "StandardCaseItem", "expressions": [_lit("1'b1")], "clause": _seq(_asgn("c", _lit("8'hAA")), _jmp("break"))},
            {"kind": "DefaultCaseItem", "clause": _seq(_asgn("c", _lit("8'hBB")), _jmp("break"))},
        ]}))
        self.assertEqual(len(jc_cs["brk"]), 2)
        self.assertEqual(len(jc_cs["cont"]), 0)

        # NOTE-4a: _stmt_must_step_var unwraps ElseClause around pure break.
        self.assertTrue(ast_extract._stmt_must_step_var(_if(_id("e"), _asgn("i", _id("i")), _jmp("break")), "i"))

    def test_03_keep57_residual_proc_locals(self):
        with tempfile.TemporaryDirectory(prefix="lde_r18_k57_") as td:
            sv_gen = os.path.join(td, "k57_gen.sv")
            _write_file(
                sv_gen,
                "module top(input logic [31:0] a,b, output logic [31:0] y0,y1,y2);\n"
                "  logic [31:0] r[2];\n"
                "  localparam int W=16;\n"
                "  for(genvar i=0;i<2;i++) begin:g\n"
                "    localparam int W=8+8*i;\n"
                "    always_comb begin logic [W-1:0] t; logic [W-1:0] u; t=a; u=b; r[i]=t*u; end\n"
                "  end\n"
                "  assign y0=r[0]; assign y1=r[1];\n"
                "  assign y2=a;\n"
                "endmodule\n",
            )
            pg, dg, raw_g_on, _ = _run_lde_json([sv_gen], "top")
            self.assertEqual(pg.returncode, 0, pg.stdout + pg.stderr)
            epg = _ep_delays(dg)
            self.assertAlmostEqual(epg["top.y0"], 16.0, places=2)
            self.assertAlmostEqual(epg["top.y1"], 16.0, places=2)
            self.assertNotIn("top.y2", epg)
            pgo, _, raw_g_off, _ = _run_lde_json([sv_gen], "top", extra_env={"LDE_SCANCACHE_OFF": "1"})
            self.assertEqual(pgo.returncode, 0, pgo.stdout + pgo.stderr)
            self.assertEqual(raw_g_on, raw_g_off)

            # NOTE-3: reordered packed struct fields in sibling procedural blocks poison to _PROC_CONFLICT.
            if SRC not in sys.path:
                sys.path.insert(0, SRC)
            import hierarchy
            import pyslang
            tr_s = pyslang.syntax.SyntaxTree.fromText(
                "module m;\n"
                "  typedef struct packed { logic [3:0] hi; logic [7:0] lo; } s1_t;\n"
                "  typedef struct packed { logic [7:0] lo; logic [3:0] hi; } s2_t;\n"
                "  always_comb begin s1_t x; x = 0; end\n"
                "  always_comb begin s2_t x; x = 0; end\n"
                "endmodule\n"
            )
            cp_s = pyslang.ast.Compilation()
            cp_s.addSyntaxTree(tr_s)
            mb = cp_s.getRoot().topInstances[0].body
            idx = hierarchy._build_elab_symbol_index(mb)
            self.assertNotIn("x", idx[2])

            variants = {
                "bits": (
                    "module top(input logic [19:0] sig, input logic [31:0] a, b, output logic [31:0] y);\n"
                    "  localparam int N = 4;\n"
                    "  always_comb begin localparam int N = $bits(sig); logic [N-1:0] t, u; t = a; u = b; y = t * u; end\n"
                    "endmodule\n"
                ),
                "size": (
                    "module top(input logic [19:0] sig, input logic [31:0] a, b, output logic [31:0] y);\n"
                    "  localparam int N = 4;\n"
                    "  always_comb begin localparam int N = $size(sig); logic [N-1:0] t, u; t = a; u = b; y = t * u; end\n"
                    "endmodule\n"
                ),
                "constfn": (
                    "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                    "  function automatic int get_w(int x); return x + 12; endfunction\n"
                    "  localparam int N = 4;\n"
                    "  always_comb begin localparam int N = get_w(8); logic [N-1:0] t, u; t = a; u = b; y = t * u; end\n"
                    "endmodule\n"
                ),
                "structp": (
                    "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                    "  typedef struct packed { int w; } cfg_t;\n"
                    "  parameter cfg_t CFG = '{w: 20};\n"
                    "  localparam int N = 4;\n"
                    "  always_comb begin localparam int N = CFG.w; logic [N-1:0] t, u; t = a; u = b; y = t * u; end\n"
                    "endmodule\n"
                ),
                "arrp": (
                    "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                    "  parameter int WS[2] = '{4, 20};\n"
                    "  localparam int N = 4;\n"
                    "  always_comb begin localparam int N = WS[1]; logic [N-1:0] t, u; t = a; u = b; y = t * u; end\n"
                    "endmodule\n"
                ),
            }
            for vname, vsrc in variants.items():
                sv_v = os.path.join(td, f"k57_{vname}.sv")
                _write_file(sv_v, vsrc)
                pv, dv, _, _ = _run_lde_json([sv_v], "top")
                self.assertEqual(pv.returncode, 0, pv.stdout + pv.stderr)
                self.assertAlmostEqual(_ep_delays(dv)["top.y"], 20.0, places=2, msg=vname)

    def test_04_keep49_residual_loops(self):
        def _wrap(loop_code):
            return (
                "module top(input logic clk, input logic [127:0] a, b, input logic [7:0] d, e,\n"
                "           input logic [3:0] n, output logic [7:0] y);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i, j;\n"
                "  always_comb begin\n"
                "    c = d; i = 0; j = 0;\n"
                f"    {loop_code}\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n"
            )

        checks = [
            ("i_cont", "while (i < n) begin i = i + 1; if ((m[127:120] * m[119:112]) == e) continue; c = c + m[(i-1)*8+:8]; end", 61.3, None),
            ("ii_nested_cmp", "while (i < n) begin j = 0; while (j < 2) begin if (m[(i*2+j)*8+:8] > c) c = m[(i*2+j)*8+:8]; j = j + 1; end i = i + 1; end", 81.3, None),
            ("iii_for_inf", "for (;;) begin if (i >= 8) break; c = c * m[i*8+:8]; i = i + 1; end", 124.0, 124.0),
            ("iii_for_init", "for (i = 0; ; ) begin if (i >= 8) break; c = c * m[i*8+:8]; i = i + 1; end", 124.0, 124.0),
            ("iv_for_mul", "for (i = 0; i < n; i = i + 1) c = c * m[i*8+:8];", 59.0, None),
            ("iv_for_add", "for (i = 0; i < n; i = i + 1) c = c + m[i*8+:8];", 53.0, None),
            ("iv_for_cmp", "for (i = 0; i < n; i = i + 1) if (m[i*8+:8] > c) c = m[i*8+:8];", 53.0, None),
            ("iv_for_mux", "for (i = 0; i < n; i = i + 1) c = m[i*8] ? (c + m[i*8+:8]) : (c ^ m[i*8+:8]);", 54.7, None),
            ("iv_for_xor", "for (i = 0; i < n; i = i + 1) c = c ^ m[i*8+:8];", 48.6, None),
            ("iv_forpp_xor", "for (i = 0; i < n; i++) c = c ^ m[i*8+:8];", 43.2, None),
            ("iv_forpp_cont", "for (i = 0; i < n; i++) begin if ((m[127:120] * m[119:112]) == e) continue; c = c + m[i*8+:8]; end", 47.6, None),
            ("iv_rep_mul", "repeat (n) begin c = c * m[i*8+:8]; i = i + 1; end", 57.3, None),
            ("iv_rep_add", "repeat (n) begin c = c + m[i*8+:8]; i = i + 1; end", 51.3, None),
            ("iv_rep_cmp", "repeat (n) begin if (m[i*8+:8] > c) c = m[i*8+:8]; i = i + 1; end", 51.3, None),
            ("iv_rep_mux", "repeat (n) begin c = m[i*8] ? (c + m[i*8+:8]) : (c ^ m[i*8+:8]); i = i + 1; end", 53.0, None),
            ("iv_rep_xor", "repeat (n) begin c = c ^ m[i*8+:8]; i = i + 1; end", 46.9, None),
            ("iv_ifstep_same", "while (i < 8) begin if (e[0]) begin c = c * m[i*8+:8]; i = i + 1; end else begin c = c * m[i*8+:8]; i = i + 1; end end", 77.0, None),
            ("iv_ifstep_diff", "while (i < 8) begin c = c * m[i*8+:8]; if (e[0]) i = i + 1; else i = i + 2; end", 77.0, None),
            ("iv_for_trail_brk", "for (;;) begin c = c * m[i*8+:8]; i = i + 1; if (i >= 8) break; end", 69.0, 69.0),
            ("iv_neg_step_bail", "while (i < 8) begin c = c * m[i*8+:8]; if (e[0]) i = i + 1; else i = i - 1; end", 67.3, 67.3),
        ]
        with tempfile.TemporaryDirectory(prefix="lde_r18_k49_") as td:
            for name, code, min_val, exact_val in checks:
                sv_f = os.path.join(td, f"k49_{name}.sv")
                _write_file(sv_f, _wrap(code))
                p, d, _, _ = _run_lde_json([sv_f], "top")
                self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
                got = _ep_delays(d)["top.y"]
                if exact_val is not None:
                    self.assertAlmostEqual(got, exact_val, places=2, msg=name)
                else:
                    self.assertGreaterEqual(got, min_val, msg=f"{name}: got {got} < {min_val}")

            # Verifier R1 KEEP-49 #3 + Verifier R2 NOTE-B: multi-initializer for loop matches pre-init.
            sv_mi_hdr = os.path.join(td, "k49_multi_init_hdr.sv")
            _write_file(
                sv_mi_hdr,
                "module top(input logic [7:0] d, e, input logic [3:0] n, output logic [7:0] y);\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin for (i = 0, c = d; i < n; i = i + 1) c = c + e; end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            sv_mi_pre = os.path.join(td, "k49_multi_init_pre.sv")
            _write_file(
                sv_mi_pre,
                "module top(input logic [7:0] d, e, input logic [3:0] n, output logic [7:0] y);\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin c = d; for (i = 0; i < n; i = i + 1) c = c + e; end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            pmh, dmh, _, _ = _run_lde_json([sv_mi_hdr], "top")
            pmp, dmp, _, _ = _run_lde_json([sv_mi_pre], "top")
            self.assertEqual(pmh.returncode, 0, pmh.stdout + pmh.stderr)
            self.assertEqual(pmp.returncode, 0, pmp.stdout + pmp.stderr)
            self.assertAlmostEqual(_ep_delays(dmh)["top.y"], _ep_delays(dmp)["top.y"], places=2)
            self.assertAlmostEqual(_ep_delays(dmh)["top.y"], 25.1, places=2)

            # Verifier R2 KEEP-49 #3: header-stepped non-counter accumulators match body-stepped controls.
            for nm, op_expr, min_y1, min_y2 in [
                ("mul", "c = c * m[i*8+:8]", 135.0, 120.0),
                ("add", "c = c + m[i*8+:8]", 57.0, 57.0),
            ]:
                sv_h = os.path.join(td, f"k49_hdrstep_{nm}.sv")
                sv_b = os.path.join(td, f"k49_bodystep_{nm}.sv")
                _write_file(
                    sv_h,
                    "module top(input logic [127:0] a, b, input logic [7:0] d, input logic [3:0] n, output logic [7:0] y1, y2);\n"
                    "  logic [127:0] m; assign m = a * b;\n"
                    "  logic [7:0] c, out; int i;\n"
                    "  always_comb begin\n"
                    "    out = 0;\n"
                    f"    for (i = 0, c = d; i < n; i = i + 1, {op_expr}) out = c;\n"
                    "  end\n"
                    "  assign y1 = c; assign y2 = out;\n"
                    "endmodule\n",
                )
                _write_file(
                    sv_b,
                    "module top(input logic [127:0] a, b, input logic [7:0] d, input logic [3:0] n, output logic [7:0] y1, y2);\n"
                    "  logic [127:0] m; assign m = a * b;\n"
                    "  logic [7:0] c, out; int i;\n"
                    "  always_comb begin\n"
                    "    out = 0; c = d;\n"
                    f"    for (i = 0; i < n; i = i + 1) begin out = c; {op_expr}; end\n"
                    "  end\n"
                    "  assign y1 = c; assign y2 = out;\n"
                    "endmodule\n",
                )
                ph, dh, _, _ = _run_lde_json([sv_h], "top")
                pb, db, _, _ = _run_lde_json([sv_b], "top")
                self.assertEqual(ph.returncode, 0, ph.stdout + ph.stderr)
                self.assertEqual(pb.returncode, 0, pb.stdout + pb.stderr)
                eph, epb = _ep_delays(dh), _ep_delays(db)
                self.assertAlmostEqual(eph["top.y1"], epb["top.y1"], places=2, msg=nm)
                self.assertAlmostEqual(eph["top.y2"], epb["top.y2"], places=2, msg=nm)
                self.assertGreaterEqual(eph["top.y1"], min_y1, msg=nm)
                self.assertGreaterEqual(eph["top.y2"], min_y2, msg=nm)

            # Outer static loop fast path (KEEP-61-b) with empty body and header-stepped accumulator.
            sv_fh = os.path.join(td, "k49_fast_hdr.sv")
            sv_fb = os.path.join(td, "k49_fast_body.sv")
            _write_file(
                sv_fh,
                "module top(input logic [127:0] a, input logic [7:0] d, input logic [3:0] n, output logic [7:0] y);\n"
                "  logic [7:0] c; int i, j;\n"
                "  always_comb begin\n"
                "    c = d;\n"
                "    for (j = 0; j < 2; j++)\n"
                "      for (i = 0; i < n; i = i + 1, c = c + a[i*8+:8]) ;\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            _write_file(
                sv_fb,
                "module top(input logic [127:0] a, input logic [7:0] d, input logic [3:0] n, output logic [7:0] y);\n"
                "  logic [7:0] c; int i, j;\n"
                "  always_comb begin\n"
                "    c = d;\n"
                "    for (j = 0; j < 2; j++)\n"
                "      for (i = 0; i < n; i = i + 1) c = c + a[i*8+:8];\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            pfh, dfh, _, _ = _run_lde_json([sv_fh], "top")
            pfb, dfb, _, _ = _run_lde_json([sv_fb], "top")
            self.assertEqual(pfh.returncode, 0, pfh.stdout + pfh.stderr)
            self.assertEqual(pfb.returncode, 0, pfb.stdout + pfb.stderr)
            self.assertAlmostEqual(_ep_delays(dfh)["top.y"], _ep_delays(dfb)["top.y"], places=2)
            self.assertAlmostEqual(_ep_delays(dfh)["top.y"], 31.3, places=2)

    def test_05_keep61_perf_and_determinism(self):
        with tempfile.TemporaryDirectory(prefix="lde_r18_k61_") as td:
            sv_128 = os.path.join(td, "k61a_128.sv")
            _write_file(
                sv_128,
                "module lane #(parameter int W=8)(input logic [31:0] a,b, input logic [6:0] s, output logic [31:0] y);\n"
                "  logic [31:0] r[128];\n"
                "  for(genvar i=0;i<128;i++) begin:g\n"
                "    logic [W-1:0] t,u;\n"
                "    assign t=a[W-1:0]; assign u=b[W-1:0]^i; assign r[i]=t+u;\n"
                "  end\n"
                "  assign y=r[s];\n"
                "endmodule\n"
                "module top(input logic [31:0] a,b, input logic [6:0] s, output logic [31:0] y[1]);\n"
                "  lane #(.W(4)) u0(a,b,s,y[0]);\n"
                "endmodule\n",
            )
            p128, d128, raw_on, dt128 = _run_lde_json([sv_128], "top", timeout_s=30)
            self.assertEqual(p128.returncode, 0, p128.stdout + p128.stderr)
            self.assertLess(dt128, 5.0, f"128-iter gen-for too slow: {dt128:.2f}s")
            self.assertAlmostEqual(_ep_delays(d128)["top.y[0]"], 5.3, places=2)

            # LDE_SCANCACHE_OFF=1 byte-identical parity on 128-iter gen-for.
            poff, _, raw_off, _ = _run_lde_json(
                [sv_128], "top", extra_env={"LDE_SCANCACHE_OFF": "1"}, timeout_s=30
            )
            self.assertEqual(poff.returncode, 0, poff.stdout + poff.stderr)
            self.assertEqual(raw_on, raw_off)

            # 64x24 separate instances.
            insts = "\n".join(f"  lane #(.W(4)) u{k}(a,b,s,y[{k}]);" for k in range(24))
            sv_64x24 = os.path.join(td, "k61a_64x24.sv")
            _write_file(
                sv_64x24,
                "module lane #(parameter int W=8)(input logic [31:0] a,b, input logic [5:0] s, output logic [31:0] y);\n"
                "  logic [31:0] r[64];\n"
                "  for(genvar i=0;i<64;i++) begin:g\n"
                "    logic [W-1:0] t,u;\n"
                "    assign t=a[W-1:0]; assign u=b[W-1:0]^i; assign r[i]=t+u;\n"
                "  end\n"
                "  assign y=r[s];\n"
                "endmodule\n"
                "module top(input logic [31:0] a,b, input logic [5:0] s, output logic [31:0] y[24]);\n"
                f"{insts}\n"
                "endmodule\n",
            )
            p64, d64, _, dt64 = _run_lde_json([sv_64x24], "top", timeout_s=30)
            self.assertEqual(p64.returncode, 0, p64.stdout + p64.stderr)
            self.assertLess(dt64, 12.0, f"64x24 separate instances too slow: {dt64:.2f}s")
            ep64 = _ep_delays(d64)
            self.assertAlmostEqual(ep64["top.y[0]"], 5.3, places=2)
            self.assertAlmostEqual(ep64["top.y[23]"], 5.3, places=2)

            # Fast multi-instance LDE_SCANCACHE_OFF=1 byte-identical parity check.
            insts8 = "\n".join(f"  lane #(.W(4)) u{k}(a,b,s,y[{k}]);" for k in range(6))
            sv_8x6 = os.path.join(td, "k61a_8x6.sv")
            _write_file(
                sv_8x6,
                "module lane #(parameter int W=8)(input logic [31:0] a,b, input logic [2:0] s, output logic [31:0] y);\n"
                "  logic [31:0] r[8];\n"
                "  for(genvar i=0;i<8;i++) begin:g\n"
                "    logic [W-1:0] t,u;\n"
                "    assign t=a[W-1:0]; assign u=b[W-1:0]^i; assign r[i]=t+u;\n"
                "  end\n"
                "  assign y=r[s];\n"
                "endmodule\n"
                "module top(input logic [31:0] a,b, input logic [2:0] s, output logic [31:0] y[6]);\n"
                f"{insts8}\n"
                "endmodule\n",
            )
            p8_on, d8_on, raw8_on, _ = _run_lde_json([sv_8x6], "top", timeout_s=30)
            p8_off, _, raw8_off, _ = _run_lde_json(
                [sv_8x6], "top", extra_env={"LDE_SCANCACHE_OFF": "1"}, timeout_s=30
            )
            self.assertEqual(p8_on.returncode, 0, p8_on.stdout + p8_on.stderr)
            self.assertEqual(p8_off.returncode, 0, p8_off.stdout + p8_off.stderr)
            self.assertAlmostEqual(_ep_delays(d8_on)["top.y[0]"], 5.3, places=2)
            self.assertEqual(raw8_on, raw8_off)

            # KEEP-61-b: static outer 16 around unresolved inner while.
            sv_k61b = os.path.join(td, "k61b.sv")
            _write_file(
                sv_k61b,
                "module top(input logic clk, input logic [255:0] a, input logic [7:0] d,\n"
                "           input logic [3:0] n, output logic [7:0] y);\n"
                "  logic [7:0] c; int i, j;\n"
                "  always_comb begin c = d; i = 0; j = 0;\n"
                "    while (i < 16) begin j = 0; while (j < n) begin if (a[i*16+j]) c = c + 8'd1; j++; end i++; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            pb, db, raw_b1, dtb = _run_lde_json([sv_k61b], "top", timeout_s=30)
            self.assertEqual(pb.returncode, 0, pb.stdout + pb.stderr)
            self.assertLess(dtb, 3.0, f"KEEP-61-b too slow: {dtb:.2f}s")
            self.assertGreaterEqual(_ep_delays(db)["top.y"], 15.3)

            # Determinism: --workers 2 and cold/warm --cache parity on mixed design.
            sv_det = os.path.join(td, "k18_det.sv")
            _write_file(
                sv_det,
                "module leaf #(parameter int P=20)(input logic [31:0] a,b, output logic [31:0] y);\n"
                "  assign y = a[P-1:0]*b[P-1:0];\n"
                "endmodule\n"
                "module top(input logic [31:0] a,b, input logic [127:0] x, input logic [7:0] d,\n"
                "           input logic [3:0] n, output logic [31:0] y0, y1, output logic [7:0] yc);\n"
                "  if (1) begin:g leaf #(.P(7)) u(.a(a),.b(b),.y(y0)); end\n"
                "  if (1) begin:h leaf          u(.a(a),.b(b),.y(y1)); end\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d;\n"
                "    for (i = 0; i < n; i++) c = c ^ x[i*8+:8];\n"
                "  end\n"
                "  assign yc = c;\n"
                "endmodule\n",
            )
            cache_f = os.path.join(td, "r18.cache")
            pd1, _, raw_w1, _ = _run_lde_json([sv_det], "top", extra_args=["--workers", "1"])
            pd2, _, raw_w2, _ = _run_lde_json([sv_det], "top", extra_args=["--workers", "2"])
            pdc, _, raw_c1, _ = _run_lde_json([sv_det], "top", extra_args=["--cache", cache_f])
            pdw, _, raw_c2, _ = _run_lde_json([sv_det], "top", extra_args=["--cache", cache_f])
            pdo, _, raw_so, _ = _run_lde_json([sv_det], "top", extra_env={"LDE_SCANCACHE_OFF": "1"})
            self.assertEqual(pd1.returncode, 0, pd1.stdout + pd1.stderr)
            self.assertEqual(pd2.returncode, 0, pd2.stdout + pd2.stderr)
            self.assertEqual(pdc.returncode, 0, pdc.stdout + pdc.stderr)
            self.assertEqual(pdw.returncode, 0, pdw.stdout + pdw.stderr)
            self.assertEqual(pdo.returncode, 0, pdo.stdout + pdo.stderr)
            self.assertEqual(raw_w1, raw_w2)
            self.assertEqual(raw_w1, raw_c1)
            self.assertEqual(raw_c1, raw_c2)
            self.assertEqual(raw_w1, raw_so)
            self.assertTrue(raw_b1)


if __name__ == "__main__":
    unittest.main()
