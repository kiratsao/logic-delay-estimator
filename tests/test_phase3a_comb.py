#!/usr/bin/env python3
"""Wave 3A combinational modeling, self-hold/sync-clear, Yosys equiv, and Verilator checks."""

import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
LDE = os.path.join(SRC, "lde.py")
TESTS = os.path.join(ROOT, "tests")
if SRC not in sys.path:
    sys.path.insert(0, SRC)
if TESTS not in sys.path:
    sys.path.insert(0, TESTS)

import comb_models  # noqa: E402
import pyslang  # noqa: E402
import type_algebra  # noqa: E402
from freeze_goldens import run_case  # noqa: E402
from manifest import GOLDEN_CASES  # noqa: E402

CASE_MAP = {c["case_id"]: c for c in GOLDEN_CASES}


def _sv_expr_json(expr_text):
    """Parse a single SV expression via pyslang and return its AST JSON dict."""
    src = f"module _p; localparam int V = ({expr_text}); endmodule\n"
    tree = pyslang.syntax.SyntaxTree.fromText(src)
    doc = json.loads(tree.root.to_json())

    def _find_lp_expr(node):
        if isinstance(node, dict):
            if node.get("kind") == "ParameterDeclaration":
                decls = node.get("declarators") or []
                if decls:
                    init = decls[0].get("initializer") or {}
                    if init.get("kind") == "EqualsValueClause":
                        return init.get("expr")
            for v in node.values():
                hit = _find_lp_expr(v)
                if hit is not None:
                    return hit
        elif isinstance(node, list):
            for it in node:
                hit = _find_lp_expr(it)
                if hit is not None:
                    return hit
        return None

    expr = _find_lp_expr(doc)
    assert expr is not None, f"Could not extract expr JSON for {expr_text!r}"
    if expr.get("kind") == "ParenthesizedExpression":
        expr = expr.get("expression") or expr.get("expr") or expr
    return expr


def _run_lde(sv_text, top, extra_args=()):
    """Write sv_text to temp dir, run lde.py --format json, return (proc, json_dict)."""
    with tempfile.TemporaryDirectory(prefix=f"lde_p3a_{top}_") as tmpdir:
        sv_path = os.path.join(tmpdir, f"{top}.sv")
        out_json = os.path.join(tmpdir, f"{top}.json")
        with open(sv_path, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(sv_text)
        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        cmd = [
            sys.executable,
            "-B",
            LDE,
            "--top",
            top,
            "--terminal-only",
            "--no-report",
            "--format",
            "json",
            "-o",
            out_json,
            *extra_args,
            sv_path,
        ]
        proc = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True)
        payload = None
        if proc.returncode == 0 and os.path.isfile(out_json):
            with open(out_json, "r", encoding="utf-8") as fh:
                payload = json.load(fh)
        return proc, payload


def _path_by_ep(payload, substr):
    for p in payload.get("paths") or []:
        if substr in p["endpoint"]:
            return p
    raise AssertionError(
        f"Endpoint matching {substr!r} not found in {[p['endpoint'] for p in payload.get('paths') or []]}"
    )


def _ast_eq_json(a, b):
    def _strip(n):
        if isinstance(n, dict):
            k = n.get("kind", "")
            if k == "ParenthesizedExpression":
                return _strip(n.get("expression") or n.get("expr"))
            if k == "IdentifierName":
                ident = n.get("identifier") or {}
                return ("id", (ident.get("text") or "").strip())
            return (
                k,
                tuple((kk, _strip(vv)) for kk, vv in sorted(n.items()) if kk not in ("kind", "trivia")),
            )
        if isinstance(n, list):
            return tuple(_strip(x) for x in n)
        return n

    return _strip(a) == _strip(b)


def _run_verilator_tb(sv_text, top, cpp_tb):
    """Compile and run sv_text with Verilator 5.020 -Wall 2-state simulation."""
    verilator = shutil.which("verilator")
    if not verilator:
        raise unittest.SkipTest("verilator not available")
    with tempfile.TemporaryDirectory(prefix=f"lde_veril_{top}_") as td:
        sv_path = os.path.join(td, f"{top}.sv")
        cpp_path = os.path.join(td, "tb.cpp")
        with open(sv_path, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(sv_text)
        with open(cpp_path, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(cpp_tb)
        obj_dir = os.path.join(td, "obj")
        build = subprocess.run(
            [
                verilator,
                "--cc",
                "--exe",
                "--build",
                "-Wall",
                "-Wno-DECLFILENAME",
                "-Wno-UNUSEDSIGNAL",
                "--top-module",
                top,
                "--Mdir",
                obj_dir,
                sv_path,
                cpp_path,
            ],
            capture_output=True,
            text=True,
        )
        assert build.returncode == 0, f"Verilator build failed:\n{build.stdout}\n{build.stderr}"
        exe = os.path.join(obj_dir, f"V{top}")
        run = subprocess.run([exe], capture_output=True, text=True)
        assert run.returncode == 0, f"Verilator sim failed:\n{run.stdout}\n{run.stderr}"
        return run.stdout


class Phase3ACombModelsTest(unittest.TestCase):
    def test_01_monotonicity_fuzz_priority_dadda_barrel(self):
        rng = random.Random(20261223)

        # 500+ randomized non-decreasing perturbations across all 3 models.
        for _ in range(200):
            n = rng.randint(2, 12)
            s_arr = [round(rng.uniform(0.0, 20.0), 3) for _ in range(n - 1)]
            d_arr = [round(rng.uniform(0.0, 20.0), 3) for _ in range(n)]
            base_mux, _, _, _ = comb_models.priority_mux_envelope(s_arr, d_arr)
            s_up = list(s_arr)
            d_up = list(d_arr)
            if rng.random() < 0.5:
                idx = rng.randrange(len(s_up))
                s_up[idx] += rng.uniform(0.0, 10.0)
            else:
                idx = rng.randrange(len(d_up))
                d_up[idx] += rng.uniform(0.0, 10.0)
            pert_mux, _, _, _ = comb_models.priority_mux_envelope(s_up, d_up)
            self.assertGreaterEqual(pert_mux + 1e-12, base_mux)

        for _ in range(200):
            n = rng.randint(1, 20)
            arrs = [round(rng.uniform(0.0, 20.0), 3) for _ in range(n)]
            w = rng.choice((1, 4, 8, 16, 32))
            cpa = rng.choice((2.0, 4.0, 6.0, 8.0, 10.0))
            base_d, _, _ = comb_models.dadda_csa_cpa_delay(arrs, w, cpa)
            arrs_up = list(arrs)
            arrs_up[rng.randrange(n)] += rng.uniform(0.0, 10.0)
            pert_d, _, _ = comb_models.dadda_csa_cpa_delay(arrs_up, w, cpa)
            self.assertGreaterEqual(pert_d + 1e-12, base_d)

        for _ in range(200):
            op = rng.choice(("<<", ">>", "<<<", ">>>"))
            dw = rng.choice((1, 4, 8, 16, 32))
            sw = rng.choice((None, 1, 3, 4, 5, 6))
            ld = round(rng.uniform(0.0, 20.0), 3)
            rd = round(rng.uniform(0.0, 20.0), 3)
            sgn = rng.choice((type_algebra.Signedness.UNSIGNED, type_algebra.Signedness.SIGNED, type_algebra.Signedness.UNKNOWN))
            b_res = comb_models.barrel_shift_delay(op, dw, sw, ld, rd, sgn)
            p_res = comb_models.barrel_shift_delay(
                op, dw, sw, ld + rng.uniform(0.0, 5.0), rd + rng.uniform(0.0, 5.0), sgn
            )
            self.assertIsNotNone(b_res)
            self.assertIsNotNone(p_res)
            self.assertGreaterEqual(p_res[0] + 1e-12, b_res[0])

        # Late deep arm keeps its priority-depth floor: 20.0 + 5*1.7 = 28.5.
        env_d, env_mode, env_idx, env_is_sel = comb_models.priority_mux_envelope(
            [0.0] * 5, [0.0, 0.0, 0.0, 0.0, 0.0, 20.0], mux_delay=1.7, gate_delay=1.0
        )
        self.assertEqual(env_mode, "priority")
        self.assertEqual((env_idx, env_is_sel), (5, False))
        self.assertAlmostEqual(env_d, 28.5, places=6)

        # Const-leaf ternary chain must report a non-const select startpoint.
        sv = """
module m_const_prio (
  input  logic       clk,
  input  logic       rst_n,
  input  logic [2:0] req,
  output logic [3:0] enc_q
);
  logic [3:0] enc_d;
  assign enc_d = req[0] ? 4'd1 : (req[1] ? 4'd2 : (req[2] ? 4'd3 : 4'd0));
  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) enc_q <= 4'd0;
    else        enc_q <= enc_d;
  end
endmodule
"""
        proc, payload = _run_lde(sv, "m_const_prio")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        p = _path_by_ep(payload, "enc_q_dpin")
        self.assertTrue(p["startpoint"].startswith("m_const_prio.req"), p)
        self.assertNotEqual(p["stages"][0]["operator"], "Const/Param", p)

    def test_02_mutually_exclusive_mux_and_yosys_4style(self):
        # Rule 1: distinct constants.
        w4 = lambda _n: 4
        u_sgn = lambda _n: type_algebra.Signedness.UNSIGNED
        self.assertTrue(
            comb_models.prove_mutually_exclusive_predicates(
                [_sv_expr_json("sel == 2'd0"), _sv_expr_json("sel == 2'd1"), _sv_expr_json("sel == 2'd2")],
                _ast_eq_json,
                width_fn=w4,
                signed_fn=u_sgn,
            )
        )
        # Rule 1 negative: duplicate constant.
        self.assertFalse(
            comb_models.prove_mutually_exclusive_predicates(
                [_sv_expr_json("sel == 2'd1"), _sv_expr_json("sel == 2'd1")],
                _ast_eq_json,
                width_fn=w4,
                signed_fn=u_sgn,
            )
        )
        # Rule 2: 1-bit orthogonal conjunction cubes.
        w1 = lambda _n: 1
        self.assertTrue(
            comb_models.prove_mutually_exclusive_predicates(
                [_sv_expr_json("a && b"), _sv_expr_json("!a && c"), _sv_expr_json("a && !b")],
                _ast_eq_json,
                width_fn=w1,
            )
        )
        # Rule 2 negative: unknown/defaulted width fails closed for ~a.
        self.assertFalse(
            comb_models.prove_mutually_exclusive_predicates(
                [_sv_expr_json("a"), _sv_expr_json("~a")],
                _ast_eq_json,
                width_fn=lambda _n: None,
            )
        )
        # Rule 2 negative: non-disjoint predicates.
        self.assertFalse(
            comb_models.prove_mutually_exclusive_predicates(
                [_sv_expr_json("a && b"), _sv_expr_json("b && c")],
                _ast_eq_json,
                width_fn=w1,
            )
        )
        # Rule 3: disjoint closed integer intervals.
        self.assertTrue(
            comb_models.prove_mutually_exclusive_predicates(
                [_sv_expr_json("x < 4"), _sv_expr_json("x >= 4 && x <= 7"), _sv_expr_json("x > 7")],
                _ast_eq_json,
                width_fn=w4,
                signed_fn=u_sgn,
            )
        )
        # Rule 3 negative: overlapping intervals.
        self.assertFalse(
            comb_models.prove_mutually_exclusive_predicates(
                [_sv_expr_json("x <= 4"), _sv_expr_json("x >= 4")],
                _ast_eq_json,
                width_fn=w4,
                signed_fn=u_sgn,
            )
        )

        # 4-style mutually-exclusive mux RTL equivalence (Yosys 0.33 + LDE spread <= 1.5).
        sv_4 = """
module m_mux_4style (
  input  logic       clk,
  input  logic       rst_n,
  input  logic [1:0] sel,
  input  logic [7:0] d0,
  input  logic [7:0] d1,
  input  logic [7:0] d2,
  input  logic [7:0] d3,
  output logic [7:0] q_tern,
  output logic [7:0] q_if,
  output logic [7:0] q_case,
  output logic [7:0] q_func
);
  function automatic logic [7:0] f_sel(
    input logic [1:0] s,
    input logic [7:0] a0, a1, a2, a3
  );
    case (s)
      2'd0: f_sel = a0;
      2'd1: f_sel = a1;
      2'd2: f_sel = a2;
      default: f_sel = a3;
    endcase
  endfunction

  logic [7:0] y_tern, y_if, y_case, y_func;
  assign y_tern = (sel == 2'd0) ? d0 :
                  (sel == 2'd1) ? d1 :
                  (sel == 2'd2) ? d2 : d3;

  always_comb begin
    if (sel == 2'd0)      y_if = d0;
    else if (sel == 2'd1) y_if = d1;
    else if (sel == 2'd2) y_if = d2;
    else                  y_if = d3;
  end

  always_comb begin
    case (sel)
      2'd0:    y_case = d0;
      2'd1:    y_case = d1;
      2'd2:    y_case = d2;
      default: y_case = d3;
    endcase
  end

  assign y_func = f_sel(sel, d0, d1, d2, d3);

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      q_tern <= '0;
      q_if   <= '0;
      q_case <= '0;
      q_func <= '0;
    end else begin
      q_tern <= y_tern;
      q_if   <= y_if;
      q_case <= y_case;
      q_func <= y_func;
    end
  end
endmodule
"""
        proc, payload = _run_lde(sv_4, "m_mux_4style")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        vals = [
            _path_by_ep(payload, ep)["comb_fo4"]
            for ep in ("q_tern_dpin", "q_if_dpin", "q_case_dpin", "q_func_dpin")
        ]
        # All three explicit-predicate styles match identically; Case Mux omits 2b Eq (2.6 FO4).
        self.assertEqual(vals[0], vals[1], vals)
        self.assertEqual(vals[0], vals[3], vals)
        self.assertLessEqual(max(vals) - min(vals), 2.6 + 1e-9, f"4-style spread too wide: {vals}")

        yosys = shutil.which("yosys")
        if yosys:
            s_gold = """
module ref_m (input [1:0] sel, input [7:0] d0, d1, d2, d3, output [7:0] y);
  assign y = (sel == 2'd0) ? d0 : (sel == 2'd1) ? d1 : (sel == 2'd2) ? d2 : d3;
endmodule
"""
            s_gate = """
module alt_m (input [1:0] sel, input [7:0] d0, d1, d2, d3, output reg [7:0] y);
  always @* begin
    if (sel == 2'd0)      y = d0;
    else if (sel == 2'd1) y = d1;
    else if (sel == 2'd2) y = d2;
    else                  y = d3;
  end
endmodule
"""
            with tempfile.TemporaryDirectory(prefix="lde_yosys_p3a_") as td:
                fg = os.path.join(td, "g.v")
                fa = os.path.join(td, "a.v")
                with open(fg, "w", encoding="utf-8", newline="\n") as fh:
                    fh.write(s_gold)
                with open(fa, "w", encoding="utf-8", newline="\n") as fh:
                    fh.write(s_gate)
                script = (
                    f"read_verilog {fg}; prep -top ref_m; design -stash gold; "
                    f"read_verilog {fa}; prep -top alt_m; design -stash gate; "
                    "design -copy-from gold -as gold ref_m; "
                    "design -copy-from gate -as gate alt_m; "
                    "equiv_make gold gate equiv; prep -top equiv; "
                    "equiv_simple; equiv_status -assert"
                )
                yp = subprocess.run([yosys, "-p", script], capture_output=True, text=True)
                self.assertEqual(yp.returncode, 0, f"Yosys equiv failed:\n{yp.stdout}\n{yp.stderr}")

    def test_03_dadda_csa_cpa_and_popcount32(self):
        expected = {
            0: 0, 1: 0, 2: 0, 3: 1, 4: 2, 6: 3,
            9: 4, 13: 5, 19: 6, 28: 7, 32: 8, 42: 8,
        }
        for n, lv in expected.items():
            self.assertEqual(comb_models.dadda_levels(n), lv, f"n={n}")

        # Verify wrap_cc_popcount32 lands at 25.2 LDE, 6b, CSA(8)+CPA 32-op, truncation=0.
        with tempfile.TemporaryDirectory(prefix="lde_p3a_pop32_") as td:
            out_j = os.path.join(td, "pop32.json")
            proc = run_case(CASE_MAP["wrap_cc_popcount32"], out_j, report_dir=None)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertIn("truncation=0", proc.stdout + proc.stderr)
            with open(out_j, "r", encoding="utf-8") as fh:
                payload = json.load(fh)
        p = _path_by_ep(payload, "popcount_q_dpin")
        self.assertEqual(p["total_fo4"], 25.2)
        self.assertEqual(p["worst_operator"], "Popcount CSA(8)+CPA 32-op")
        pop_stage = [s for s in p["stages"] if s["operator"].startswith("Popcount CSA")][0]
        self.assertEqual(pop_stage["bit_width"], 6)

        # 4-op and 8-op adders use CSA+CPA; oversized 16b popcount container narrows to 6b.
        sv = """
module m_csa_cap (
  input  logic        clk,
  input  logic        rst_n,
  input  logic [7:0]  a0, a1, a2, a3, a4, a5, a6, a7,
  input  logic [31:0] bits,
  output logic [10:0] add4_q,
  output logic [11:0] add8_q,
  output logic [15:0] pop16_q
);
  logic [10:0] add4_d;
  logic [11:0] add8_d;
  logic [15:0] pop16_d;
  assign add4_d = a0 + a1 + a2 + a3;
  assign add8_d = a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7;
  always_comb begin
    pop16_d = 16'd0;
    for (int i = 0; i < 32; i++) begin
      pop16_d = pop16_d + bits[i];
    end
  end
  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      add4_q  <= '0;
      add8_q  <= '0;
      pop16_q <= '0;
    end else begin
      add4_q  <= add4_d;
      add8_q  <= add8_d;
      pop16_q <= pop16_d;
    end
  end
endmodule
"""
        proc, payload = _run_lde(sv, "m_csa_cap")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        p4 = _path_by_ep(payload, "add4_q_dpin")
        p8 = _path_by_ep(payload, "add8_q_dpin")
        pp = _path_by_ep(payload, "pop16_q_dpin")
        self.assertTrue(any("CSA(" in s["operator"] for s in p4["stages"]), p4)
        self.assertTrue(any("CSA(" in s["operator"] for s in p8["stages"]), p8)
        self.assertLess(p4["total_fo4"], p8["total_fo4"])
        pop_s = [s for s in pp["stages"] if "Popcount" in s["operator"]][0]
        self.assertEqual(pop_s["bit_width"], 6, pop_s)

    def test_04_barrel_shift_fill_and_verilator(self):
        sv = """
module m_barrel (
  input  logic               clk,
  input  logic               rst_n,
  input  logic [7:0]         u8,
  input  logic signed [7:0]  s8,
  input  logic [2:0]         sh3,
  input  logic [3:0]         sh4,
  input  logic               u1,
  input  logic signed        s1,
  output logic [7:0]         q_shl3,
  output logic [7:0]         q_shl4,
  output logic signed [7:0]  q_sra4,
  output logic signed [7:0]  q_psra4,
  output logic               q_u1sh,
  output logic signed        q_s1sra
);
  always_ff @(posedge clk) begin
    q_shl3  <= u8 << sh3;
    q_shl4  <= u8 << sh4;
    q_sra4  <= s8 >>> sh4;
    q_psra4 <= (s8) >>> sh4;
    q_u1sh  <= u1 << sh4;
    q_s1sra <= ~(s1 >>> sh4);
  end
endmodule
"""
        proc, payload = _run_lde(sv, "m_barrel")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        d_shl3 = _path_by_ep(payload, "q_shl3_dpin")["comb_fo4"]
        d_shl4 = _path_by_ep(payload, "q_shl4_dpin")["comb_fo4"]
        d_sra4 = _path_by_ep(payload, "q_sra4_dpin")["comb_fo4"]
        d_psra4 = _path_by_ep(payload, "q_psra4_dpin")["comb_fo4"]
        d_u1sh = _path_by_ep(payload, "q_u1sh_dpin")
        d_s1sra = _path_by_ep(payload, "q_s1sra_dpin")
        self.assertLess(d_shl3, d_shl4)
        self.assertLess(d_shl4, d_sra4)
        self.assertEqual(d_psra4, d_sra4)
        self.assertTrue(any("wire" in s["operator"] and s["delay"] == 0.0 for s in d_s1sra["stages"]), d_s1sra)
        self.assertTrue(any("gate" in s["operator"] for s in d_u1sh["stages"]), d_u1sh)
        self.assertLess(d_s1sra["comb_fo4"], d_u1sh["comb_fo4"])

        # Verilator 5.020 2-state simulation for oversized shifts.
        sim_sv = """
module tb_shift (
  input  logic [7:0]        u8,
  input  logic signed [7:0] s8,
  input  logic [3:0]        sh4,
  output logic [7:0]        o_shl,
  output logic signed [7:0] o_sra
);
  assign o_shl = u8 << sh4;
  assign o_sra = s8 >>> sh4;
endmodule
"""
        cpp_tb = """
#include <cassert>
#include <cstdint>
#include <cstdio>
#include "Vtb_shift.h"
#include "verilated.h"
int main(int argc, char** argv) {
  VerilatedContext ctx;
  ctx.commandArgs(argc, argv);
  Vtb_shift dut(&ctx);
  dut.u8 = 0xFF;
  dut.s8 = static_cast<uint8_t>(int8_t(-128));
  dut.sh4 = 8;
  dut.eval();
  assert(dut.o_shl == 0x00);
  assert(dut.o_sra == 0xFF);
  std::printf("SHIFT_OK\\n");
  return 0;
}
"""
        out = _run_verilator_tb(sim_sv, "tb_shift", cpp_tb)
        self.assertIn("SHIFT_OK", out)

    def test_05_const_mul_div_and_verilator(self):
        sv = """
module m_muldiv (
  input  logic              clk,
  input  logic [7:0]        u8,
  input  logic signed [7:0] s8,
  input  logic              u1,
  input  logic signed       s1,
  output logic [7:0]        q_mul0,
  output logic [7:0]        q_mul8,
  output logic [7:0]        q_mul_u1,
  output logic [7:0]        q_mul_s1,
  output logic [7:0]        q_u1_c5,
  output logic [7:0]        q_mul5,
  output logic [7:0]        q_udiv8,
  output logic [7:0]        q_umod8,
  output logic signed [7:0] q_sdiv8
);
  always_ff @(posedge clk) begin
    q_mul0   <= u8 * 8'd0;
    q_mul8   <= ~(u8 * 8'd8);
    q_mul_u1 <= u1 * u8;
    q_mul_s1 <= 8'(s1 * s8);
    q_u1_c5  <= u1 * 8'd5;
    q_mul5   <= u8 * 8'd5;
    q_udiv8  <= ~(u8 / 8);
    q_umod8  <= ~(u8 % 8);
    q_sdiv8  <= s8 / 8;
  end
endmodule
"""
        proc, payload = _run_lde(sv, "m_muldiv")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        eps = {p["endpoint"] for p in payload.get("paths") or []}
        self.assertNotIn("m_muldiv.q_mul0_dpin", eps)
        p_m8 = _path_by_ep(payload, "q_mul8_dpin")
        p_u1 = _path_by_ep(payload, "q_mul_u1_dpin")
        p_s1 = _path_by_ep(payload, "q_mul_s1_dpin")
        p_u1c5 = _path_by_ep(payload, "q_u1_c5_dpin")
        p_m5 = _path_by_ep(payload, "q_mul5_dpin")
        p_ud8 = _path_by_ep(payload, "q_udiv8_dpin")
        p_um8 = _path_by_ep(payload, "q_umod8_dpin")
        p_sd8 = _path_by_ep(payload, "q_sdiv8_dpin")

        self.assertTrue(any(s["operator"] == "MulPow2 (const)" and s["delay"] == 0.0 for s in p_m8["stages"]), p_m8)
        self.assertTrue(any(s["operator"] == "Mul1bAnd" and s["delay"] == 1.0 for s in p_u1["stages"]), p_u1)
        self.assertFalse(any(s["operator"] == "Mul1bAnd" for s in p_s1["stages"]), p_s1)
        self.assertGreater(p_s1["comb_fo4"], p_u1["comb_fo4"])
        self.assertTrue(any(s["operator"] == "Mul1bAnd" and s["delay"] == 1.0 for s in p_u1c5["stages"]), p_u1c5)
        self.assertTrue(any(s["operator"] == "MulConst NAF-2" for s in p_m5["stages"]), p_m5)
        self.assertTrue(any(s["operator"] == "DivPow2 (const)" and s["delay"] == 0.0 for s in p_ud8["stages"]), p_ud8)
        self.assertTrue(any(s["operator"] == "ModPow2 (const)" and s["delay"] == 0.0 for s in p_um8["stages"]), p_um8)
        self.assertFalse(any("Pow2" in s["operator"] for s in p_sd8["stages"]), p_sd8)
        self.assertGreater(p_sd8["comb_fo4"], p_ud8["comb_fo4"])

        # Verilator 5.020 check: signed 1-bit 1'sb1 == -1, and -7 / 8 == 0 vs (-7) >>> 3 == -1.
        sim_sv = """
module tb_md (
  input  logic signed       s1,
  input  logic signed [7:0] s8,
  output logic signed [7:0] o_smul,
  output logic signed [7:0] o_sdiv,
  output logic signed [7:0] o_sra
);
  assign o_smul = s1 * s8;
  assign o_sdiv = s8 / 8'sd8;
  assign o_sra  = s8 >>> 3;
endmodule
"""
        cpp_tb = """
#include <cassert>
#include <cstdint>
#include <cstdio>
#include "Vtb_md.h"
#include "verilated.h"
int main(int argc, char** argv) {
  VerilatedContext ctx;
  ctx.commandArgs(argc, argv);
  Vtb_md dut(&ctx);
  dut.s1 = 1;
  dut.s8 = static_cast<uint8_t>(int8_t(-7));
  dut.eval();
  assert(static_cast<int8_t>(dut.o_smul) == 7);
  assert(static_cast<int8_t>(dut.o_sdiv) == 0);
  assert(static_cast<int8_t>(dut.o_sra) == -1);
  std::printf("MD_OK\\n");
  return 0;
}
"""
        out = _run_verilator_tb(sim_sv, "tb_md", cpp_tb)
        self.assertIn("MD_OK", out)

    def test_06_masked_eq_const0_pruning_and_ecc(self):
        # Unit checks on simplify_masked_eq including (P & ~M) != 0 prior check.
        self.assertEqual(
            comb_models.simplify_masked_eq("==", _sv_expr_json("x & 8'h0F"), _sv_expr_json("8'h10")),
            ("const", 0, None, 0),
        )
        self.assertEqual(
            comb_models.simplify_masked_eq("!=", _sv_expr_json("x & 8'h0F"), _sv_expr_json("8'h10")),
            ("const", 1, None, 0),
        )
        res_2b = comb_models.simplify_masked_eq("==", _sv_expr_json("x & 8'h03"), _sv_expr_json("8'h02"))
        self.assertEqual((res_2b[0], res_2b[3]), ("eq", 2))
        res_1b = comb_models.simplify_masked_eq("==", _sv_expr_json("x & 8'h04"), _sv_expr_json("8'h04"))
        self.assertEqual((res_1b[0], res_1b[1], res_1b[3]), ("bit", 0.0, 1))

        # RTL check: masked eq, const-0 &, |, ^, and overriding slice safety.
        sv = """
module m_mask_c0 (
  input  logic       clk,
  input  logic [7:0] x,
  input  logic       a,
  output logic       q_imp,
  output logic       q_m2,
  output logic       q_and0,
  output logic       q_or0,
  output logic       q_xor0,
  output logic       q_ovr
);
  logic [3:0] data;
  always_comb begin
    data = '0;
    data[3:0] = 4'hF;
  end
  always_ff @(posedge clk) begin
    q_imp  <= ((x & 8'h0F) == 8'h10);
    q_m2   <= ((x & 8'h03) == 8'h02);
    q_and0 <= (a & 1'b0);
    q_or0  <= ~(a | 1'b0);
    q_xor0 <= ~(a ^ 1'b0);
    q_ovr  <= (data[0] ^ a);
  end
endmodule
"""
        proc, payload = _run_lde(sv, "m_mask_c0")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        eps = {p["endpoint"] for p in payload.get("paths") or []}
        self.assertNotIn("m_mask_c0.q_imp_dpin", eps)
        self.assertNotIn("m_mask_c0.q_and0_dpin", eps)
        self.assertTrue(any(s["operator"] == "Eq (masked)" and s.get("bit_width") == 2 for s in _path_by_ep(payload, "q_m2_dpin")["stages"]))
        self.assertTrue(all(s["operator"] != "Or" for s in _path_by_ep(payload, "q_or0_dpin")["stages"]))
        self.assertTrue(any(s["operator"] == "Xor (const-0)" and s["delay"] == 0.0 for s in _path_by_ep(payload, "q_xor0_dpin")["stages"]))
        # Overriding slice data[3:0] = 4'hF must NOT prune data[0].
        p_ovr = _path_by_ep(payload, "q_ovr_dpin")
        self.assertFalse(any(s["operator"] == "Xor (const-0)" for s in p_ovr["stages"]), p_ovr)

        # wrap_cc_ecc_enc32 must start at data_i and prune 6 const-0 parity slots (19 -> 18).
        with tempfile.TemporaryDirectory(prefix="lde_p3a_ecc32_") as td:
            out_j = os.path.join(td, "ecc32.json")
            eproc = run_case(CASE_MAP["wrap_cc_ecc_enc32"], out_j, report_dir=None)
            self.assertEqual(eproc.returncode, 0, eproc.stderr)
            with open(out_j, "r", encoding="utf-8") as fh:
                ep = json.load(fh)
        pe = _path_by_ep(ep, "data_q_dpin")
        self.assertEqual(pe["startpoint"], "wrap_cc_ecc_enc32.data_i")
        self.assertTrue(any(s["operator"] == "Tree Xor 18-op" for s in pe["stages"]), pe)

        # Verilator check for masked eq impossible pattern.
        sim_sv = """
module tb_meq (input logic [7:0] x, output logic y);
  assign y = ((x & 8'h0F) == 8'h10);
endmodule
"""
        cpp_tb = """
#include <cassert>
#include <cstdio>
#include "Vtb_meq.h"
#include "verilated.h"
int main(int argc, char** argv) {
  VerilatedContext ctx;
  ctx.commandArgs(argc, argv);
  Vtb_meq dut(&ctx);
  for (int v = 0; v < 256; ++v) {
    dut.x = v;
    dut.eval();
    assert(dut.y == 0);
  }
  std::printf("MEQ_OK\\n");
  return 0;
}
"""
        self.assertIn("MEQ_OK", _run_verilator_tb(sim_sv, "tb_meq", cpp_tb))

    def test_07_root_self_hold_sync_clear_and_new_pulp_cores(self):
        # Root self-hold and sync-clear-wrapping-hold (EN = clr || en).
        sv = """
module m_selfhold (
  input  logic       clk,
  input  logic       en,
  input  logic       clr,
  input  logic [7:0] a,
  input  logic [7:0] b,
  output logic [7:0] q_hold,
  output logic [7:0] q_sclr,
  output logic [7:0] q_late_en,
  output logic [7:0] q_late_clr
);
  logic [7:0] d_fast, d_slow;
  logic       en_slow, clr_slow;
  assign d_fast   = a;
  assign d_slow   = (a + b) + (a ^ b);
  assign en_slow  = ((a == b) && ((a + b) > 8'd7));
  assign clr_slow = ((a == b) && ((a + b) > 8'd7));

  always_ff @(posedge clk) begin
    q_hold     <= en ? (~d_fast) : q_hold;
    q_sclr     <= clr ? 8'd0 : (en ? d_slow : q_sclr);
    q_late_en  <= clr ? 8'd0 : (en_slow ? d_fast : q_late_en);
    q_late_clr <= clr_slow ? 8'd0 : (en ? d_fast : q_late_clr);
  end
endmodule
"""
        proc, payload = _run_lde(sv, "m_selfhold")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        p_hold = _path_by_ep(payload, "q_hold_dpin")
        p_sclr = _path_by_ep(payload, "q_sclr_dpin")
        p_len = _path_by_ep(payload, "q_late_en_dpin")
        p_lclr = _path_by_ep(payload, "q_late_clr_dpin")
        self.assertTrue(any(s["operator"] == "Mux2:1 (en-pin)" and s["delay"] == 0.0 for s in p_hold["stages"]), p_hold)
        self.assertTrue(any(s["operator"] == "Mux2:1 (sync-clr)" for s in p_sclr["stages"]), p_sclr)
        self.assertTrue(any(s["operator"] == "Or (icg-en)" for s in p_len["stages"]), p_len)
        self.assertTrue(any(s["operator"] == "Mux2:1 (sync-clr)" for s in p_lclr["stages"]), p_lclr)
        self.assertGreater(p_lclr["comb_fo4"], p_hold["comb_fo4"])

        # Verilator check: clr=1, en=0 must clear q to 0.
        sim_sv = """
module tb_sclr (
  input  logic       clk,
  input  logic       clr,
  input  logic       en,
  input  logic [7:0] d,
  output logic [7:0] q
);
  always_ff @(posedge clk) begin
    q <= clr ? 8'd0 : (en ? d : q);
  end
endmodule
"""
        cpp_tb = """
#include <cassert>
#include <cstdio>
#include "Vtb_sclr.h"
#include "verilated.h"
int main(int argc, char** argv) {
  VerilatedContext ctx;
  ctx.commandArgs(argc, argv);
  Vtb_sclr dut(&ctx);
  dut.clk = 0; dut.clr = 0; dut.en = 1; dut.d = 0xA5; dut.eval();
  dut.clk = 1; dut.eval();
  assert(dut.q == 0xA5);
  dut.clk = 0; dut.clr = 1; dut.en = 0; dut.d = 0x5A; dut.eval();
  dut.clk = 1; dut.eval();
  assert(dut.q == 0x00);
  std::printf("SCLR_OK\\n");
  return 0;
}
"""
        self.assertIn("SCLR_OK", _run_verilator_tb(sim_sv, "tb_sclr", cpp_tb))

        # 3 new PULP common_cells cores: truncation=0, zero [GEN-NOBLOCK], real depths.
        for cid, min_total in (
            ("wrap_cc_counter16", 10.0),
            ("wrap_cc_fifo8", 10.0),
            ("wrap_cc_gray2bin16", 5.0),
        ):
            with tempfile.TemporaryDirectory(prefix=f"lde_p3a_{cid}_") as td:
                out_j = os.path.join(td, f"{cid}.json")
                cproc = run_case(CASE_MAP[cid], out_j, report_dir=None)
                self.assertEqual(cproc.returncode, 0, cproc.stderr)
                log = cproc.stdout + "\n" + cproc.stderr
                self.assertIn("truncation=0", log, f"{cid} had truncation:\n{log[-1000:]}")
                self.assertNotIn("GEN-NOBLOCK", log, f"{cid} hit GEN-NOBLOCK")
                with open(out_j, "r", encoding="utf-8") as fh:
                    cp = json.load(fh)
                self.assertGreater(max(p["total_fo4"] for p in cp["paths"]), min_total, cid)

    def test_08_verifier_round1_keep_regressions(self):
        # K1: Rule 1/3 signed & negative literals, Rule 2 bitwise ~ inside &, matchesClause.
        self.assertFalse(
            comb_models.prove_mutually_exclusive_predicates(
                [_sv_expr_json("sel == 2'sb11"), _sv_expr_json("sel == 2'd3")],
                _ast_eq_json,
            )
        )
        self.assertFalse(
            comb_models.prove_mutually_exclusive_predicates(
                [_sv_expr_json("s32 == -1"), _sv_expr_json("s32 == 32'hFFFFFFFF")],
                _ast_eq_json,
            )
        )
        self.assertFalse(
            comb_models.prove_mutually_exclusive_predicates(
                [_sv_expr_json("sel < 2'sb11"), _sv_expr_json("sel >= 2'd0")],
                _ast_eq_json,
            )
        )
        self.assertFalse(
            comb_models.prove_mutually_exclusive_predicates(
                [_sv_expr_json("sel > 2'd1 && sel < 2'sb11"), _sv_expr_json("sel == 2'd2")],
                _ast_eq_json,
            )
        )
        self.assertFalse(
            comb_models.prove_mutually_exclusive_predicates(
                [_sv_expr_json("((~a) & 2'b10) && c"), _sv_expr_json("a && c"), _sv_expr_json("a && !c")],
                _ast_eq_json,
                width_fn=lambda _n: 1,
            )
        )
        # matchesClause ConditionalPattern must fail closed.
        pat_sv = "module _pm; logic [3:0] x; always_comb if (x matches 4'd1) ; endmodule\n"
        ptree = pyslang.syntax.SyntaxTree.fromText(pat_sv)
        pdoc = json.loads(ptree.root.to_json())

        def _find_cond_pred(n):
            if isinstance(n, dict):
                if n.get("kind") == "ConditionalPredicate":
                    return n
                for v in n.values():
                    h = _find_cond_pred(v)
                    if h is not None:
                        return h
            elif isinstance(n, list):
                for it in n:
                    h = _find_cond_pred(it)
                    if h is not None:
                        return h
            return None

        cp_node = _find_cond_pred(pdoc)
        self.assertIsNotNone(cp_node)
        self.assertFalse(
            comb_models.prove_mutually_exclusive_predicates(
                [cp_node, _sv_expr_json("x == 4'd2")],
                _ast_eq_json,
            )
        )

        # K1 E2E: Rule 2 (~ inside bitwise &) must NOT decode as Mux 4:1 (decoded).
        sv_k1 = """
module m_k1_r2 (
  input  logic       clk,
  input  logic [3:0] x, y,
  input  logic       c,
  input  logic [7:0] d0, d1, d2, d3,
  output logic [7:0] q_r2
);
  always_ff @(posedge clk) begin
    q_r2 <= (((~(x == y)) & 2'b10) && c) ? d0 :
            (((x == y) && c) ? d1 :
            (((x == y) && !c) ? d2 : d3));
  end
endmodule
"""
        p, d = _run_lde(sv_k1, "m_k1_r2")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_r2 = _path_by_ep(d, "q_r2_dpin")
        self.assertFalse(any("decoded" in s["operator"] for s in p_r2["stages"]), p_r2)

        # K2: _is_proven_const_zero must NOT fall through on overridden element / 2D / range.
        sv_k2 = """
module m_k2_cz (
  input  logic            clk,
  input  logic            a,
  output logic            q_and,
  output logic            q_rng,
  output logic            q_or,
  output logic            q_xor,
  output logic            q_2d
);
  logic [3:0] data;
  logic [1:0][3:0] d2;
  always_comb begin
    data = '0;
    data[0] = 1'b1;
    d2 = '0;
    d2[0] = 4'hF;
  end
  always_ff @(posedge clk) begin
    q_and <= data[0] & a;
    q_rng <= (|data[3:0]) & a;
    q_or  <= ~(data[0] | a);
    q_xor <= ~(data[0] ^ a);
    q_2d  <= d2[0][1] & a;
  end
endmodule
"""
        p, d = _run_lde(sv_k2, "m_k2_cz")
        self.assertEqual(p.returncode, 0, p.stderr)
        for ep in ("q_and_dpin", "q_rng_dpin", "q_or_dpin", "q_xor_dpin", "q_2d_dpin"):
            pe = _path_by_ep(d, ep)
            self.assertFalse(any(s["operator"] == "Xor (const-0)" for s in pe["stages"]), pe)
            if ep == "q_or_dpin":
                self.assertTrue(any(s["operator"] == "Or" for s in pe["stages"]), pe)

        # K3: unsized fill '1 must NOT be treated as 1 in masked-eq, *, /, or %.
        self.assertIsNone(
            comb_models.simplify_masked_eq("==", _sv_expr_json("x & '1"), _sv_expr_json("8'h10"))
        )
        self.assertIsNone(
            comb_models.simplify_masked_eq("==", _sv_expr_json("x & 8'h0F"), _sv_expr_json("'1"))
        )
        sv_k3 = """
module m_k3_fill1 (
  input  logic       clk,
  input  logic [7:0] x,
  output logic       q_meq,
  output logic [7:0] q_mul,
  output logic [7:0] q_div,
  output logic [7:0] q_mod
);
  always_ff @(posedge clk) begin
    q_meq <= ((x & '1) == 8'h10);
    q_mul <= ~(x * '1);
    q_div <= ~(x / '1);
    q_mod <= ~(x % '1);
  end
endmodule
"""
        p, d = _run_lde(sv_k3, "m_k3_fill1")
        self.assertEqual(p.returncode, 0, p.stderr)
        _path_by_ep(d, "q_meq_dpin")
        for ep, bad_op in (
            ("q_mul_dpin", "MulPow2 (const)"),
            ("q_div_dpin", "DivPow2 (const)"),
            ("q_mod_dpin", "ModPow2 (const)"),
        ):
            pe = _path_by_ep(d, ep)
            self.assertFalse(any(s["operator"] == bad_op for s in pe["stages"]), pe)

        # K4: non-root sync_clear_hold must stay Mux2:1; inverted inner en adds +0.5 & "!en".
        sv_k4 = """
module m_k4_sh (
  input  logic       clk,
  input  logic [1:0] a, b,
  input  logic       fast_cond,
  input  logic       d_in,
  output logic       q_nonroot,
  output logic       q_inv_en,
  output logic       q_inv_clr
);
  logic slow_cond;
  assign slow_cond = ((a + b) == 2'd3) && (a[0] ^ b[1]);
  always_ff @(posedge clk) begin
    q_nonroot <= a[1] ? (fast_cond ? 1'b0 : (slow_cond ? d_in : q_nonroot)) : b[0];
    q_inv_en  <= fast_cond ? 1'b0 : (slow_cond ? q_inv_en : d_in);
    q_inv_clr <= fast_cond ? (slow_cond ? d_in : q_inv_clr) : 1'b0;
  end
endmodule
"""
        p, d = _run_lde(sv_k4, "m_k4_sh")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_nr = _path_by_ep(d, "q_nonroot_dpin")
        p_ie = _path_by_ep(d, "q_inv_en_dpin")
        p_ic = _path_by_ep(d, "q_inv_clr_dpin")
        self.assertFalse(any(s["operator"] == "Or (icg-en)" for s in p_nr["stages"]), p_nr)
        ie_ops = [(s["operator"], s["delay"]) for s in p_ie["stages"]]
        self.assertIn(("Unary LogNot", 0.5), ie_ops, p_ie)
        self.assertTrue(any(s["operator"] == "Unary LogNot" and s["signal"] == "!en" and s["delay"] == 0.5 for s in p_ie["stages"]), p_ie)
        self.assertTrue(any(s["operator"] == "Or (icg-en)" for s in p_ie["stages"]), p_ie)
        self.assertTrue(any(s["operator"] == "Or (icg-en)" for s in p_ic["stages"]), p_ic)
        # Direct metadata check on clear_on_true / enable_inverted labels.
        _sh_ie = comb_models.analyze_root_self_hold(
            _sv_expr_json("clr ? 1'b0 : (en ? q : d)"),
            lambda n: isinstance(n, dict) and n.get("kind") == "IdentifierName" and (n.get("identifier") or {}).get("text") == "q",
        )
        _sh_ic = comb_models.analyze_root_self_hold(
            _sv_expr_json("clr ? (en ? d : q) : 1'b0"),
            lambda n: isinstance(n, dict) and n.get("kind") == "IdentifierName" and (n.get("identifier") or {}).get("text") == "q",
        )
        self.assertEqual((_sh_ie["clear_on_true"], _sh_ie["enable_inverted"]), (True, True))
        self.assertEqual((_sh_ic["clear_on_true"], _sh_ic["enable_inverted"]), (False, False))

        # K5: late data arm (a + b) at tail of 5-select priority chain keeps 5 mux levels (6.0 + 8.5 = 14.5).
        sv_k5 = """
module m_k5_penv (
  input  logic       clk,
  input  logic [4:0] req,
  input  logic [7:0] a, b,
  output logic [7:0] q_penv,
  output logic [7:0] q_const
);
  always_ff @(posedge clk) begin
    q_penv <= req[0] ? 8'd1 :
              req[1] ? 8'd2 :
              req[2] ? 8'd3 :
              req[3] ? 8'd4 :
              req[4] ? 8'd5 : (a + b);
    q_const <= req[0] ? 8'd1 :
               req[1] ? 8'd2 :
               req[2] ? 8'd3 :
               req[3] ? 8'd4 :
               req[4] ? 8'd5 : 8'd6;
  end
endmodule
"""
        p, d = _run_lde(sv_k5, "m_k5_penv")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_env = _path_by_ep(d, "q_penv_dpin")
        self.assertTrue(p_env["startpoint"].startswith(("m_k5_penv.a", "m_k5_penv.b")), p_env)
        self.assertAlmostEqual(p_env["comb_fo4"], 14.5, places=5)
        p_con = _path_by_ep(d, "q_const_dpin")
        self.assertTrue(p_con["startpoint"].startswith("m_k5_penv.req"), p_con)
        self.assertAlmostEqual(p_con["comb_fo4"], 8.5, places=5)

        # K6: collided flat localparam K=0 vs K=5 must NOT prune m_b's multiply to [mul-0].
        sv_k6 = """
module m_a (input logic clk, input logic [7:0] x, z, output logic [7:0] y);
  localparam int K = 0;
  always_ff @(posedge clk) y <= (x * K) + z;
endmodule
module m_b (input logic clk, input logic [7:0] x, z, output logic [7:0] y);
  localparam int K = 5;
  always_ff @(posedge clk) y <= (x * K) + z;
endmodule
module m_k6_top (
  input  logic       clk,
  input  logic [7:0] x, z,
  output logic [7:0] ya, yb
);
  m_a ua(.clk(clk), .x(x), .z(z), .y(ya));
  m_b ub(.clk(clk), .x(x), .z(z), .y(yb));
endmodule
"""
        p, d = _run_lde(sv_k6, "m_k6_top")
        self.assertEqual(p.returncode, 0, p.stderr)
        pb = _path_by_ep(d, "ub.y_dpin")
        self.assertFalse(any(s["signal"] == "[mul-0]" for s in pb["stages"]), pb)
        self.assertTrue(any("Mul" in s["operator"] for s in pb["stages"]), pb)

    def test_09_verifier_round2_keep_regressions(self):
        # K2: dynamic subscript override d_dyn[idx] must NOT fold d_dyn[0] to const-0.
        sv_k2_dyn = """
module m_dyn_drop (
  input  logic       clk,
  input  logic [1:0] idx,
  input  logic       a,
  output logic       q_drop,
  output logic       q_xor
);
  logic [3:0] d_dyn;
  always_comb begin
    d_dyn = '0;
    d_dyn[idx] = 1'b1;
  end
  always_ff @(posedge clk) begin
    q_drop <= d_dyn[0] & a;
    q_xor  <= ~(d_dyn[0] ^ a);
  end
endmodule
"""
        p, d = _run_lde(sv_k2_dyn, "m_dyn_drop")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_drop = _path_by_ep(d, "q_drop_dpin")
        p_xor = _path_by_ep(d, "q_xor_dpin")
        self.assertGreater(p_drop["comb_fo4"], 0.0, p_drop)
        self.assertFalse(any(s["operator"] == "Xor (const-0)" for s in p_xor["stages"]), p_xor)

        # K3: localparam P_FILL = '1 must NOT be stored as integer 1.
        sv_k3_pf = """
module m_pfill (
  input  logic       clk,
  input  logic [7:0] x,
  input  logic [3:0] d_sl,
  output logic [7:0] q_mul,
  output logic [7:0] q_div,
  output logic [7:0] q_mod,
  output logic       q_meq
);
  localparam logic [7:0] P_FILL = '1;
  always_ff @(posedge clk) begin
    q_mul <= ~(x * P_FILL);
    q_div <= ~({4'b0, d_sl} / P_FILL);
    q_mod <= ~({4'b0, d_sl} % P_FILL);
    q_meq <= ((d_sl & P_FILL) == 8'h10);
  end
endmodule
"""
        p, d = _run_lde(sv_k3_pf, "m_pfill")
        self.assertEqual(p.returncode, 0, p.stderr)
        for ep, bad_op in (
            ("q_mul_dpin", "MulPow2 (const)"),
            ("q_div_dpin", "DivPow2 (const)"),
            ("q_mod_dpin", "ModPow2 (const)"),
        ):
            pe = _path_by_ep(d, ep)
            self.assertFalse(any(s["operator"] == bad_op for s in pe["stages"]), pe)
        _path_by_ep(d, "q_meq_dpin")

        # K6a: unresolved-first localparam ordering must taint K against later K=0.
        sv_k6a = """
package p_k6a;
  typedef struct packed { logic [3:0] a; logic [3:0] b; } s_t;
endpackage
module m_k6a_a (input logic clk, input logic [7:0] x, z, output logic [7:0] y);
  localparam int K = $bits(p_k6a::s_t);
  always_ff @(posedge clk) y <= (x * K) + z;
endmodule
module m_k6a_b (input logic clk, input logic [7:0] x, z, output logic [7:0] y);
  localparam int K = 0;
  always_ff @(posedge clk) y <= (x * K) + z;
endmodule
module m_k6a_top (
  input  logic       clk,
  input  logic [7:0] x, z,
  output logic [7:0] ya, yb
);
  m_k6a_a ua(.clk(clk), .x(x), .z(z), .y(ya));
  m_k6a_b ub(.clk(clk), .x(x), .z(z), .y(yb));
endmodule
"""
        p, d = _run_lde(sv_k6a, "m_k6a_top")
        self.assertEqual(p.returncode, 0, p.stderr)
        pa = _path_by_ep(d, "ua.y_dpin")
        self.assertFalse(any(s["signal"] == "[mul-0]" for s in pa["stages"]), pa)
        self.assertTrue(any("Mul" in s["operator"] for s in pa["stages"]), pa)

        # K6b: enum member with explicit unresolvable initializer must NOT fabricate _auto.
        sv_k6b = """
package p_k6b;
  typedef struct packed { logic [3:0] a; logic [3:0] b; } s_t;
endpackage
module m_k6b (
  input  logic       clk,
  input  logic [7:0] x, z,
  output logic [7:0] y1,
  output logic [7:0] y2
);
  typedef enum logic [7:0] { E0 = 8'd0, E1 = $bits(p_k6b::s_t), E2 } e_t;
  always_ff @(posedge clk) begin
    y1 <= (x * E1) + z;
    y2 <= (x * E2) + z;
  end
endmodule
"""
        p, d = _run_lde(sv_k6b, "m_k6b")
        self.assertEqual(p.returncode, 0, p.stderr)
        for ep in ("y1_dpin", "y2_dpin"):
            pe = _path_by_ep(d, ep)
            self.assertFalse(any("Pow2" in s["operator"] for s in pe["stages"]), pe)
            self.assertTrue(any("Mul" in s["operator"] for s in pe["stages"]), pe)

        # K6c: reverse parameter override (default K=0 overridden to #(.K(5)) / #(5) / derived L=K).
        sv_k6c = """
module m_p0_5 #(parameter int K = 0) (
  input  logic       clk,
  input  logic [7:0] x, z,
  output logic [7:0] y,
  output logic [7:0] yd
);
  localparam int L = K;
  always_ff @(posedge clk) begin
    y  <= (x * K) + z;
    yd <= (x * L) + z;
  end
endmodule
module m_k6c_top (
  input  logic       clk,
  input  logic [7:0] x, z,
  output logic [7:0] ya, yad, yb, ybd, yc, ycd
);
  m_p0_5 ua(.clk(clk), .x(x), .z(z), .y(ya), .yd(yad));
  m_p0_5 #(.K(5)) ub(.clk(clk), .x(x), .z(z), .y(yb), .yd(ybd));
  m_p0_5 #(5) uc(.clk(clk), .x(x), .z(z), .y(yc), .yd(ycd));
endmodule
"""
        p, d = _run_lde(sv_k6c, "m_k6c_top")
        self.assertEqual(p.returncode, 0, p.stderr)
        for ep in ("ub.y_dpin", "ub.yd_dpin", "uc.y_dpin", "uc.yd_dpin"):
            pe = _path_by_ep(d, ep)
            self.assertFalse(any(s["signal"] == "[mul-0]" for s in pe["stages"]), pe)
            self.assertTrue(any("Mul" in s["operator"] for s in pe["stages"]), pe)

    def test_10_verifier_round3_keep_regressions(self):
        # K2: packed-union field aliasing must NOT be pruned to const-0.
        sv_uv = """
module m_uv (
  input  logic clk,
  input  logic a,
  output logic q_u_vec_b,
  output logic q_u_xor,
  output logic q_u_or,
  output logic q_su_b
);
  typedef union packed { logic [1:0] va; logic [1:0] vb; } uv_t;
  typedef struct packed { uv_t u; logic tag; } su_t;
  uv_t [1:0] my_uv;
  su_t [1:0] my_s;
  always_comb begin
    my_uv = '0;
    my_uv[0].va = 2'b11;
    my_s = '0;
    my_s[0].u.va = 2'b11;
  end
  always_ff @(posedge clk) begin
    q_u_vec_b <= my_uv[0].vb[0] & a;
    q_u_xor   <= ~(my_uv[0].vb[0] ^ a);
    q_u_or    <= ~(my_uv[0].vb[0] | a);
    q_su_b    <= my_s[0].u.vb[0] & a;
  end
endmodule
"""
        p, d = _run_lde(sv_uv, "m_uv")
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertGreater(_path_by_ep(d, "q_u_vec_b_dpin")["comb_fo4"], 0.0)
        self.assertGreater(_path_by_ep(d, "q_su_b_dpin")["comb_fo4"], 0.0)
        self.assertFalse(any(s["operator"] == "Xor (const-0)" for s in _path_by_ep(d, "q_u_xor_dpin")["stages"]))
        self.assertTrue(any(s["operator"] == "Or" for s in _path_by_ep(d, "q_u_or_dpin")["stages"]))

        # K6c + K6b cascade: omitted `parameter` keyword in ParameterPortList (TokenKind.Unknown).
        sv_kw = """
module m_kw_int #(int K = 0) (
  input  logic       clk,
  input  logic [7:0] x, z,
  output logic [7:0] y,
  output logic [7:0] yl,
  output logic       q_and
);
  localparam int L = K + 1;
  always_ff @(posedge clk) begin
    y     <= (x * K) + z;
    yl    <= (x * L) + z;
    q_and <= x[0] & K[0];
  end
endmodule
module m_kw_mix #(parameter type T = logic, int K = 0) (
  input  logic       clk,
  input  logic [7:0] x, z,
  output logic [7:0] y
);
  always_ff @(posedge clk) y <= (x * K) + z;
endmodule
module m_kw_enum #(int P = 0) (
  input  logic       clk,
  input  logic [7:0] x, z,
  output logic [7:0] y1,
  output logic [7:0] y2
);
  typedef enum logic [7:0] { E0 = 8'd0, E1 = P, E2 } e_t;
  always_ff @(posedge clk) begin
    y1 <= (x * E1) + z;
    y2 <= (x * E2) + z;
  end
endmodule
module m_kw_meq #(int K = 8'h10) (
  input  logic       clk,
  input  logic [7:0] x,
  output logic       q_meq
);
  always_ff @(posedge clk) q_meq <= ((x & 8'h0F) == K);
endmodule
module m_kw_top (
  input  logic       clk,
  input  logic [7:0] x, z,
  output logic [7:0] y1, yl1, y2, y3, ye1, ye2,
  output logic       qa1, qm1
);
  m_kw_int  #(.K(5))             u1(.clk(clk), .x(x), .z(z), .y(y1), .yl(yl1), .q_and(qa1));
  m_kw_int  #(5)                 u2(.clk(clk), .x(x), .z(z), .y(y2), .yl(), .q_and());
  m_kw_mix  #(.T(logic), .K(5))  u3(.clk(clk), .x(x), .z(z), .y(y3));
  m_kw_enum #(.P(5))             u4(.clk(clk), .x(x), .z(z), .y1(ye1), .y2(ye2));
  m_kw_meq  #(.K(8'h00))         u5(.clk(clk), .x(x), .q_meq(qm1));
endmodule
"""
        p, d = _run_lde(sv_kw, "m_kw_top")
        self.assertEqual(p.returncode, 0, p.stderr)
        for ep in ("u1.y_dpin", "u1.yl_dpin", "u2.y_dpin", "u3.y_dpin", "u4.y1_dpin", "u4.y2_dpin"):
            pe = _path_by_ep(d, ep)
            self.assertFalse(any(s["signal"] == "[mul-0]" for s in pe["stages"]), pe)
            self.assertFalse(any("Pow2" in s["operator"] for s in pe["stages"]), pe)
            self.assertTrue(any("Mul" in s["operator"] for s in pe["stages"]), pe)
        self.assertGreater(_path_by_ep(d, "u1.q_and_dpin")["comb_fo4"], 0.0)
        self.assertGreater(_path_by_ep(d, "u5.q_meq_dpin")["comb_fo4"], 0.0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
