#!/usr/bin/env python3
"""Wave 3B Boolean simplification, one-hot decode OR, overflow-safe arithmetic, and D1/D4/D9 gates."""

import os
import random
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
TESTS = os.path.join(ROOT, "tests")
if SRC not in sys.path:
    sys.path.insert(0, SRC)
if TESTS not in sys.path:
    sys.path.insert(0, TESTS)

import bool_opt  # noqa: E402
import comb_models  # noqa: E402
import type_algebra  # noqa: E402
from test_phase3a_comb import (  # noqa: E402
    _ast_eq_json,
    _path_by_ep,
    _run_lde,
    _run_verilator_tb,
    _sv_expr_json,
)


def _run_yosys_equiv(gold_v, alt_v, gold_top="ref_m", alt_top="alt_m"):
    yosys = shutil.which("yosys")
    if not yosys:
        return
    with tempfile.TemporaryDirectory(prefix="lde_yosys_p3b_") as td:
        fg = os.path.join(td, "g.v")
        fa = os.path.join(td, "a.v")
        with open(fg, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(gold_v)
        with open(fa, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(alt_v)
        script = (
            f"read_verilog {fg}; prep -top {gold_top}; design -stash gold; "
            f"read_verilog {fa}; prep -top {alt_top}; design -stash gate; "
            f"design -copy-from gold -as gold {gold_top}; "
            f"design -copy-from gate -as gate {alt_top}; "
            "equiv_make gold gate equiv; prep -top equiv; "
            "equiv_simple; equiv_status -assert"
        )
        proc = subprocess.run([yosys, "-p", script], capture_output=True, text=True)
        assert proc.returncode == 0, f"Yosys equiv failed:\n{proc.stdout}\n{proc.stderr}"


class Phase3BBoolArithTest(unittest.TestCase):
    def test_01_monotonicity_fuzz_wave3b(self):
        rng = random.Random(20261224)
        # huffman_xor_tree_delay monotonicity across 120 random arrival vectors.
        for _ in range(120):
            n = rng.randint(1, 16)
            arrs = [rng.uniform(0.0, 20.0) for _ in range(n)]
            base = bool_opt.huffman_xor_tree_delay(arrs, xor_delay=1.6)
            idx = rng.randrange(n)
            bumped = list(arrs)
            bumped[idx] += rng.uniform(0.01, 5.0)
            after = bool_opt.huffman_xor_tree_delay(bumped, xor_delay=1.6)
            self.assertGreaterEqual(after + 1e-9, base, (arrs, bumped))

        # qm_sop_delay monotonicity in (n_imp, max_lit, has_inv).
        for n_imp in (1, 2, 3, 4, 8):
            for max_lit in (1, 2, 3, 6):
                d0 = bool_opt.qm_sop_delay(n_imp, max_lit, False)
                d1 = bool_opt.qm_sop_delay(n_imp, max_lit, True)
                self.assertGreaterEqual(d1 + 1e-9, d0)
                if max_lit < 6:
                    d2 = bool_opt.qm_sop_delay(n_imp, max_lit + 1, False)
                    self.assertGreaterEqual(d2 + 1e-9, d0)
                if n_imp < 8:
                    d3 = bool_opt.qm_sop_delay(n_imp + 1, max_lit, False)
                    self.assertGreaterEqual(d3 + 1e-9, d0)

        # One-hot decode OR arrival monotonicity (late en_p or addr_p never decreases delay).
        for _ in range(120):
            p = rng.randint(2, 6)
            en_arrs = [rng.uniform(0.0, 10.0) for _ in range(p)]
            ad_arrs = [rng.uniform(0.0, 10.0) for _ in range(p)]
            cmp_d = 4.6
            ports = [max(e, a + cmp_d) + 1.0 for e, a in zip(en_arrs, ad_arrs)]
            base = bool_opt.huffman_xor_tree_delay(ports, xor_delay=1.0)
            idx = rng.randrange(p)
            en_b = list(en_arrs)
            en_b[idx] += rng.uniform(0.05, 4.0)
            ports_b = [max(e, a + cmp_d) + 1.0 for e, a in zip(en_b, ad_arrs)]
            after = bool_opt.huffman_xor_tree_delay(ports_b, xor_delay=1.0)
            self.assertGreaterEqual(after + 1e-9, base)

    def test_02_gf2_xor_cancellation_and_budget(self):
        r_cancel = bool_opt.flatten_gf2_xor(_sv_expr_json("a ^ b ^ a ^ c"))
        self.assertIsNotNone(r_cancel)
        self.assertTrue(r_cancel["had_cancellation"])
        self.assertEqual(len(r_cancel["surviving"]), 2)

        r_zero = bool_opt.flatten_gf2_xor(_sv_expr_json("a ^ a"))
        self.assertEqual(r_zero["surviving"], [])

        r_not_pair = bool_opt.flatten_gf2_xor(_sv_expr_json("(~a) ^ (~a)"))
        self.assertEqual(r_not_pair["surviving"], [])

        # Do NOT expand ~a into a ^ 1.
        r_not_noexp = bool_opt.flatten_gf2_xor(_sv_expr_json("(~a) ^ b"))
        self.assertFalse(r_not_noexp["had_cancellation"])
        self.assertEqual(len(r_not_noexp["surviving"]), 2)

        # Hard budget overflow returns None (never silent truncation).
        self.assertIsNone(bool_opt.flatten_gf2_xor(_sv_expr_json("a ^ b ^ c ^ d ^ e"), max_nodes=4))

        # E2E RTL checks.
        sv = """
module m_gf2 (
  input  logic clk,
  input  logic a, b, c, d,
  output logic q_zero,
  output logic q_one,
  output logic q_two,
  output logic q_not_pair,
  output logic q_crc
);
  always_ff @(posedge clk) begin
    q_zero     <= a ^ a;
    q_one      <= ~(a ^ b ^ a);
    q_two      <= a ^ b ^ a ^ c;
    q_not_pair <= (~a) ^ (~a);
    q_crc      <= (a ^ b ^ c ^ d) ^ (a ^ c);
  end
endmodule
"""
        proc, payload = _run_lde(sv, "m_gf2")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        eps = {p["endpoint"] for p in payload.get("paths") or []}
        self.assertNotIn("m_gf2.q_zero_dpin", eps)
        self.assertNotIn("m_gf2.q_not_pair_dpin", eps)
        p_one = _path_by_ep(payload, "q_one_dpin")
        self.assertTrue(any(s["operator"] == "GF2-Xor (cancel)" and s["delay"] == 0.0 for s in p_one["stages"]), p_one)
        p_two = _path_by_ep(payload, "q_two_dpin")
        self.assertEqual(p_two["comb_fo4"], 1.6, p_two)
        p_crc = _path_by_ep(payload, "q_crc_dpin")
        self.assertEqual(p_crc["comb_fo4"], 1.6, p_crc)

        # Yosys formal equivalence for GF(2) cancellation.
        _run_yosys_equiv(
            "module ref_m(input a, b, c, d, output y); assign y = (a ^ b ^ c ^ d) ^ (a ^ c); endmodule\n",
            "module alt_m(input a, b, c, d, output y); assign y = b ^ d; endmodule\n",
        )

    def test_03_qm_sop_and_absorption_with_yosys(self):
        # Exact QM unit tests.
        self.assertEqual(bool_opt.quine_mccluskey_min_sop(3, [0, 1, 2, 3]), [(0, 4)])
        self.assertEqual(bool_opt.quine_mccluskey_min_sop(2, [0, 1, 2, 3]), [(0, 0)])
        self.assertEqual(bool_opt.quine_mccluskey_min_sop(3, []), [])
        self.assertIsNone(bool_opt.quine_mccluskey_min_sop(7, [0, 1]))

        # Unsized '1 and signed literals fail closed in simplify_const_eq_disjunction.
        su = lambda _n: type_algebra.Signedness.UNSIGNED
        w3 = lambda _n: 3
        self.assertIsNone(
            bool_opt.simplify_const_eq_disjunction(
                [_sv_expr_json("x == 3'd0"), _sv_expr_json("x == '1")],
                _ast_eq_json,
                signed_fn=su,
                width_fn=w3,
            )
        )
        self.assertIsNone(
            bool_opt.simplify_const_eq_disjunction(
                [_sv_expr_json("x == 3'sd0"), _sv_expr_json("x == 3'sd1")],
                _ast_eq_json,
                signed_fn=su,
                width_fn=w3,
            )
        )
        self.assertIsNone(
            bool_opt.simplify_const_eq_disjunction(
                [_sv_expr_json("x == 3'd0"), _sv_expr_json("x == 3'd1")],
                _ast_eq_json,
                signed_fn=lambda _n: type_algebra.Signedness.SIGNED,
                width_fn=w3,
            )
        )

        # Boolean absorption unit check: exact dual pairs only.
        self.assertEqual(
            bool_opt.find_absorbed_indices("&", [_sv_expr_json("a"), _sv_expr_json("a | b")], _ast_eq_json),
            {1},
        )
        self.assertEqual(
            bool_opt.find_absorbed_indices("|", [_sv_expr_json("a"), _sv_expr_json("a & b")], _ast_eq_json),
            {1},
        )
        self.assertEqual(
            bool_opt.find_absorbed_indices("&", [_sv_expr_json("a"), _sv_expr_json("a || b")], _ast_eq_json),
            set(),
        )

        # E2E RTL checks.
        sv = """
module m_qm_abs (
  input  logic       clk,
  input  logic [2:0] x3,
  input  logic [1:0] x2,
  input  logic [7:0] a8, b8,
  input  logic       a1, b1,
  output logic       q_qm,
  output logic       q_full,
  output logic [7:0] q_abs_and,
  output logic [7:0] q_abs_or,
  output logic       q_mix
);
  always_ff @(posedge clk) begin
    q_qm      <= (x3 == 3'd0) || (x3 == 3'd1) || (x3 == 3'd2) || (x3 == 3'd3);
    q_full    <= (x2 == 2'd0) || (x2 == 2'd1) || (x2 == 2'd2) || (x2 == 2'd3);
    q_abs_and <= ~(a8 & (a8 | b8));
    q_abs_or  <= ~(a8 | (a8 & b8));
    q_mix     <= (a8 & (a8 || b8)) != 8'd0;
  end
endmodule
"""
        proc, payload = _run_lde(sv, "m_qm_abs")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        eps = {p["endpoint"] for p in payload.get("paths") or []}
        self.assertNotIn("m_qm_abs.q_full_dpin", eps)
        p_qm = _path_by_ep(payload, "q_qm_dpin")
        self.assertTrue(any("QM-SOP" in s["operator"] for s in p_qm["stages"]), p_qm)
        self.assertLessEqual(p_qm["comb_fo4"], 1.0, p_qm)
        p_aa = _path_by_ep(payload, "q_abs_and_dpin")
        p_ao = _path_by_ep(payload, "q_abs_or_dpin")
        self.assertEqual(p_aa["comb_fo4"], 0.5, p_aa)
        self.assertEqual(p_ao["comb_fo4"], 0.5, p_ao)
        p_mix = _path_by_ep(payload, "q_mix_dpin")
        self.assertTrue(any(s["operator"] == "And" for s in p_mix["stages"]), p_mix)

        # Yosys formal equivalence + Verilator exhaustive check for QM SOP.
        _run_yosys_equiv(
            "module ref_m(input [2:0] x, output y); assign y = (x==0)||(x==1)||(x==2)||(x==3); endmodule\n",
            "module alt_m(input [2:0] x, output y); assign y = ~x[2]; endmodule\n",
        )
        _run_yosys_equiv(
            "module ref_m(input [7:0] a, b, output [7:0] y); assign y = a & (a | b); endmodule\n",
            "module alt_m(input [7:0] a, b, output [7:0] y); assign y = a; endmodule\n",
        )
        sim_sv = """
module tb_qm (input logic [2:0] x, output logic y);
  assign y = (x == 3'd0) || (x == 3'd1) || (x == 3'd2) || (x == 3'd3);
endmodule
"""
        cpp_tb = """
#include <cassert>
#include <cstdio>
#include "Vtb_qm.h"
#include "verilated.h"
int main(int argc, char** argv) {
  VerilatedContext ctx;
  ctx.commandArgs(argc, argv);
  Vtb_qm dut(&ctx);
  for (int v = 0; v < 8; ++v) {
    dut.x = v;
    dut.eval();
    assert(dut.y == (v <= 3 ? 1 : 0));
  }
  std::printf("QM_OK\\n");
  return 0;
}
"""
        self.assertIn("QM_OK", _run_verilator_tb(sim_sv, "tb_qm", cpp_tb))

    def test_04_onehot_decode_or_and_en_counterexample(self):
        sv = """
module m_oh_or (
  input  logic       clk,
  input  logic       en0, en1, en2, en3,
  input  logic [3:0] a0, a1, a2, a3,
  input  logic [7:0] x, y,
  input  logic signed [3:0] s_addr,
  input  logic       d_in,
  output logic       q_fast,
  output logic       q_late_en,
  output logic       q_icg,
  output logic       q_signed_fail
);
  logic late_en;
  logic [15:0] dec0, dec1, dec2, dec3, dec_late, dec_s;
  assign late_en = ((x + y) == 8'hAA) && (x[0] ^ y[1]);
  assign dec0 = en0 ? (16'd1 << a0) : 16'd0;
  assign dec1 = en1 ? (16'd1 << a1) : 16'd0;
  assign dec2 = en2 ? (16'd1 << a2) : 16'd0;
  assign dec3 = en3 ? (16'd1 << a3) : 16'd0;
  assign dec_late = late_en ? (16'd1 << a0) : 16'd0;
  assign dec_s = en0 ? (16'd1 << s_addr) : 16'd0;

  always_ff @(posedge clk) begin
    q_fast        <= dec0[3] | dec1[3] | dec2[3] | dec3[3];
    q_late_en     <= dec_late[3] | dec1[3] | dec2[3] | dec3[3];
    q_icg         <= (dec0[3] | dec1[3] | dec2[3] | dec3[3]) ? d_in : q_icg;
    q_signed_fail <= dec_s[3] | dec1[3];
  end
endmodule
"""
        proc, payload = _run_lde(sv, "m_oh_or")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        p_fast = _path_by_ep(payload, "q_fast_dpin")
        p_late = _path_by_ep(payload, "q_late_en_dpin")
        p_icg = _path_by_ep(payload, "q_icg_dpin")
        p_sgn = _path_by_ep(payload, "q_signed_fail_dpin")
        self.assertTrue(any("OneHotDecOr 4-p" in s["operator"] for s in p_fast["stages"]), p_fast)
        # Mandatory en_p: late_en MUST dominate delay!
        self.assertGreater(p_late["comb_fo4"], p_fast["comb_fo4"], (p_fast, p_late))
        # ICG enable cone MUST NOT apply one-hot decode OR materialization.
        self.assertFalse(any("OneHotDecOr" in s["operator"] for s in p_icg["stages"]), p_icg)
        # Signed address MUST fail closed.
        self.assertFalse(any("OneHotDecOr" in s["operator"] for s in p_sgn["stages"]), p_sgn)

        # Determinism check: memo_off == memo_on when dec0[3]|...|dec3[3] is shared between data & ICG.
        env_off = {"LDE_O1_MEMO": "0"}
        p_off, d_off = _run_lde_with_env(sv, "m_oh_or", env_off)
        self.assertEqual(p_off.returncode, 0, p_off.stderr)
        self.assertEqual(
            _path_by_ep(d_off, "q_fast_dpin")["comb_fo4"],
            p_fast["comb_fo4"],
        )
        self.assertEqual(
            _path_by_ep(d_off, "q_icg_dpin")["comb_fo4"],
            p_icg["comb_fo4"],
        )

        # Verilator counterexample: all en_p == 0 with addr_p == 3 MUST yield 0!
        sim_sv = """
module tb_oh (
  input  logic       en0, en1,
  input  logic [3:0] a0, a1,
  output logic       y
);
  logic [15:0] dec0, dec1;
  assign dec0 = en0 ? (16'd1 << a0) : 16'd0;
  assign dec1 = en1 ? (16'd1 << a1) : 16'd0;
  assign y = dec0[3] | dec1[3];
endmodule
"""
        cpp_tb = """
#include <cassert>
#include <cstdio>
#include "Vtb_oh.h"
#include "verilated.h"
int main(int argc, char** argv) {
  VerilatedContext ctx;
  ctx.commandArgs(argc, argv);
  Vtb_oh dut(&ctx);
  dut.en0 = 0; dut.en1 = 0; dut.a0 = 3; dut.a1 = 3;
  dut.eval();
  assert(dut.y == 0);
  dut.en0 = 1; dut.en1 = 0; dut.a0 = 3; dut.a1 = 0;
  dut.eval();
  assert(dut.y == 1);
  dut.en0 = 1; dut.en1 = 0; dut.a0 = 2; dut.a1 = 3;
  dut.eval();
  assert(dut.y == 0);
  std::printf("OH_OK\\n");
  return 0;
}
"""
        self.assertIn("OH_OK", _run_verilator_tb(sim_sv, "tb_oh", cpp_tb))

    def test_05_overflow_safe_arith_and_verilator(self):
        sv = """
module m_arith_id (
  input  logic              clk,
  input  logic [2:0]        y3,
  input  logic [1:0]        y2,
  input  logic [3:0]        x4,
  input  logic [7:0]        a8, b8, base8,
  input  logic signed [7:0] sa8, sb8,
  input  logic              sel,
  output logic              q_nowrap_false,
  output logic              q_nowrap_cmp,
  output logic              q_wrap_keep,
  output logic [3:0]        q_div_lt2c,
  output logic [3:0]        q_mod_lt2c,
  output logic [3:0]        q_div_raw,
  output logic [3:0]        q_hislice_0,
  output logic [3:0]        q_asc_keep,
  output logic [7:0]        q_factored,
  output logic [7:0]        q_abs_u,
  output logic [7:0]        q_abs_s
);
  logic [7:0] z_hi, late_base;
  logic [0:7] za_asc;
  assign z_hi      = {4'd0, x4};
  assign za_asc    = {4'd0, x4};
  assign late_base = base8 + 8'd1;

  always_ff @(posedge clk) begin
    q_nowrap_false <= ({1'b0, y3} + 4'd3) < 4'd2;
    q_nowrap_cmp   <= ({1'b0, y3} + 4'd3) < 4'd5;
    q_wrap_keep    <= (x4 + 4'd3) < 4'd2;
    q_div_lt2c     <= {2'b00, y2} / 4'd3;
    q_mod_lt2c     <= {2'b00, y2} % 4'd3;
    q_div_raw      <= x4 / 4'd3;
    q_hislice_0    <= z_hi[7:4] & x4;
    q_asc_keep     <= za_asc[4:7] & x4;
    q_factored     <= sel ? (late_base + a8) : (late_base + b8);
    q_abs_u        <= (a8 >= b8) ? (a8 - b8) : (b8 - a8);
    q_abs_s        <= (sa8 >= sb8) ? (sa8 - sb8) : (sb8 - sa8);
  end
endmodule
"""
        proc, payload = _run_lde(sv, "m_arith_id")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        eps = {p["endpoint"] for p in payload.get("paths") or []}
        self.assertNotIn("m_arith_id.q_nowrap_false_dpin", eps)
        self.assertNotIn("m_arith_id.q_hislice_0_dpin", eps)
        # Verify high-slice-0 prunes &, factored add-mux beats raw when base is late,
        # and unsigned abs-diff is parallel (7.7, not serial 13.7).
        self.assertIn("m_arith_id.q_wrap_keep_dpin", eps)
        self.assertIn("m_arith_id.q_asc_keep_dpin", eps)
        p_cmp = _path_by_ep(payload, "q_nowrap_cmp_dpin")
        self.assertTrue(any("(add-cmp)" in s["operator"] for s in p_cmp["stages"]), p_cmp)
        p_d2c = _path_by_ep(payload, "q_div_lt2c_dpin")
        p_m2c = _path_by_ep(payload, "q_mod_lt2c_dpin")
        p_draw = _path_by_ep(payload, "q_div_raw_dpin")
        self.assertTrue(any(s["operator"] == "Div (cmp<2C)" for s in p_d2c["stages"]), p_d2c)
        self.assertTrue(any(s["operator"] == "Mod (sub<2C)" for s in p_m2c["stages"]), p_m2c)
        self.assertFalse(any("cmp<2C" in s["operator"] for s in p_draw["stages"]), p_draw)
        p_fac = _path_by_ep(payload, "q_factored_dpin")
        self.assertTrue(any("AddMuxFactor" in s["operator"] for s in p_fac["stages"]), p_fac)
        self.assertEqual(p_fac["comb_fo4"], 12.0, p_fac)
        p_au = _path_by_ep(payload, "q_abs_u_dpin")
        p_as = _path_by_ep(payload, "q_abs_s_dpin")
        self.assertEqual(p_au["comb_fo4"], 7.7, p_au)
        self.assertFalse(any("AbsDiff" in s["operator"] for s in p_as["stages"]), p_as)

        # Direct unit checks on match_unsigned_abs_diff and non-commutative match_factored_add_mux.
        su = lambda _n: type_algebra.Signedness.UNSIGNED
        ss = lambda _n: type_algebra.Signedness.SIGNED
        self.assertIsNotNone(
            comb_models.match_unsigned_abs_diff(_sv_expr_json("(a >= b) ? (a - b) : (b - a)"), _ast_eq_json, signed_fn=su)
        )
        self.assertIsNotNone(
            comb_models.match_unsigned_abs_diff(_sv_expr_json("(a < b) ? (b - a) : (a - b)"), _ast_eq_json, signed_fn=su)
        )
        self.assertIsNone(
            comb_models.match_unsigned_abs_diff(_sv_expr_json("(a >= b) ? (a - b) : (b - a)"), _ast_eq_json, signed_fn=ss)
        )
        self.assertIsNone(
            comb_models.match_unsigned_abs_diff(_sv_expr_json("(a >= b) ? (b - a) : (a - b)"), _ast_eq_json, signed_fn=su)
        )
        self.assertIsNone(
            comb_models.match_factored_add_mux(_sv_expr_json("sel ? (a - base) : (base - b)"), _ast_eq_json)
        )
        self.assertIsNotNone(
            comb_models.match_factored_add_mux(_sv_expr_json("sel ? (base - a) : (base - b)"), _ast_eq_json)
        )

        # Verilator wraparound counterexample: W=4, x4=14, C1=3, C2=2 -> (14+3)%16=1 < 2 is TRUE (1)!
        sim_sv = """
module tb_arith (
  input  logic [2:0] y3,
  input  logic [1:0] y2,
  input  logic [3:0] x4,
  input  logic [7:0] a8, b8,
  output logic       o_nw,
  output logic       o_wr,
  output logic [3:0] o_q,
  output logic [3:0] o_r,
  output logic [7:0] o_abs
);
  assign o_nw  = ({1'b0, y3} + 4'd3) < 4'd2;
  assign o_wr  = (x4 + 4'd3) < 4'd2;
  assign o_q   = {2'b00, y2} / 4'd3;
  assign o_r   = {2'b00, y2} % 4'd3;
  assign o_abs = (a8 >= b8) ? (a8 - b8) : (b8 - a8);
endmodule
"""
        cpp_tb = """
#include <cassert>
#include <cstdio>
#include "Vtb_arith.h"
#include "verilated.h"
int main(int argc, char** argv) {
  VerilatedContext ctx;
  ctx.commandArgs(argc, argv);
  Vtb_arith dut(&ctx);
  for (int v = 0; v < 8; ++v) {
    dut.y3 = v; dut.y2 = v & 3; dut.x4 = 14; dut.a8 = 10; dut.b8 = 25;
    dut.eval();
    assert(dut.o_nw == 0);
    assert(dut.o_wr == 1);
    assert(dut.o_q == ((v & 3) >= 3 ? 1 : 0));
    assert(dut.o_r == ((v & 3) >= 3 ? (v & 3) - 3 : (v & 3)));
    assert(dut.o_abs == 15);
  }
  std::printf("ARITH_OK\\n");
  return 0;
}
"""
        self.assertIn("ARITH_OK", _run_verilator_tb(sim_sv, "tb_arith", cpp_tb))

    def test_06_wave3a_deferrals_d1_d4_d9(self):
        # D1: declared 1-bit wires `logic a, b;` now satisfy Rule 2 mutual exclusion (~a vs a && b).
        sv_d1 = """
module m_d1 (
  input  logic       clk,
  input  logic       a, b,
  input  logic [7:0] d0, d1, d2,
  output logic [7:0] q_dec
);
  always_ff @(posedge clk) begin
    q_dec <= (~a) ? d0 : ((a && b) ? d1 : d2);
  end
endmodule
"""
        p, d = _run_lde(sv_d1, "m_d1")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_dec = _path_by_ep(d, "q_dec_dpin")
        self.assertTrue(any(s["operator"] == "Mux 3:1 (decoded)" for s in p_dec["stages"]), p_dec)

        # D4: signed 1-bit popcount must NOT narrow oversized container to n.bit_length().
        sv_d4 = """
module m_d4 (
  input  logic              clk,
  input  logic signed [3:0] sb,
  output logic [15:0]       q_spop
);
  logic [15:0] acc;
  always_comb begin
    acc = 16'd0;
    for (int i = 0; i < 4; i++) begin
      acc = acc + $signed(sb[i]);
    end
  end
  always_ff @(posedge clk) q_spop <= acc;
endmodule
"""
        p, d = _run_lde(sv_d4, "m_d4")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_sp = _path_by_ep(d, "q_spop_dpin")
        pop_stages = [s for s in p_sp["stages"] if "Popcount" in s["operator"]]
        if pop_stages:
            self.assertGreater(pop_stages[0]["bit_width"], 3, pop_stages)

        # D9: ConditionalExpression decoded check guards against LoopBreak/incomplete stops.
        sv_d9 = """
module m_d9 (
  input  logic       clk,
  input  logic [1:0] sel,
  input  logic [7:0] d0, d1,
  output logic [7:0] q_cyc
);
  logic [7:0] loop_w;
  assign loop_w = loop_w ^ d0;
  always_ff @(posedge clk) begin
    q_cyc <= (sel == 2'd0) ? loop_w : ((sel == 2'd1) ? d0 : d1);
  end
endmodule
"""
        p, d = _run_lde(sv_d9, "m_d9")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_cyc = _path_by_ep(d, "q_cyc_dpin")
        self.assertFalse(any("decoded" in s["operator"] for s in p_cyc["stages"]), p_cyc)

    def test_07_verifier_round1_keep_regressions(self):
        # KEEP #1: nested '1 inside ConcatenationExpression must fail closed in eval_interval.
        su = lambda _n: type_algebra.Signedness.UNSIGNED
        self.assertIsNone(
            type_algebra.eval_interval(
                _sv_expr_json("{('1 == 2'd3), x4}"),
                width_lookup=lambda _n: 4,
                signed_lookup=su,
            )
        )
        sv_f1 = """
module m_fill1_concat (
  input  logic       clk,
  input  logic [3:0] x4,
  input  logic [1:0] y2,
  input  logic       y1,
  output logic       q_hi,
  output logic [2:0] q_div_fill1
);
  logic [4:0] z5;
  assign z5 = {('1 == 2'd3), x4};
  always_ff @(posedge clk) begin
    q_hi        <= z5[4] & y1;
    q_div_fill1 <= {('1 == 2'd3), y2} / 4'd3;
  end
endmodule
"""
        p, d = _run_lde(sv_f1, "m_fill1_concat")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_hi = _path_by_ep(d, "q_hi_dpin")
        self.assertGreater(p_hi["comb_fo4"], 0.0, p_hi)
        self.assertFalse(any(s["signal"] == "[high-slice-0]" for s in p_hi["stages"]), p_hi)
        p_div = _path_by_ep(d, "q_div_fill1_dpin")
        self.assertFalse(any("cmp<2C" in s["operator"] for s in p_div["stages"]), p_div)

        # KEEP #2: _is_bool_or_1b_en must not trust stale _LAST_NODE_WIDTH_DEFAULTED on cache hit.
        import delay_calc
        import fo4_state
        n_unknown = {"kind": "IdentifierName", "identifier": {"text": "mystery_w"}}
        orig_cache = dict(fo4_state._NODE_WIDTH_CACHE)
        orig_flag = fo4_state._LAST_NODE_WIDTH_DEFAULTED[0]
        orig_gbw = delay_calc.get_bit_width_from_elaborator
        try:
            delay_calc.get_bit_width_from_elaborator = lambda _emap, _nm: (
                fo4_state._LAST_WIDTH_DEFAULTED.__setitem__(0, True) or 1
            )
            fo4_state._NODE_WIDTH_CACHE[id(n_unknown)] = 1
            fo4_state._LAST_NODE_WIDTH_DEFAULTED[0] = False
            self.assertFalse(delay_calc._is_bool_or_1b_en(n_unknown, {}, {}))
        finally:
            delay_calc.get_bit_width_from_elaborator = orig_gbw
            fo4_state._NODE_WIDTH_CACHE.clear()
            fo4_state._NODE_WIDTH_CACHE.update(orig_cache)
            fo4_state._LAST_NODE_WIDTH_DEFAULTED[0] = orig_flag

        # R2 KEEP #1: CastExpression.left containing '1 or bool const_map must fail closed.
        self.assertIsNone(
            type_algebra.eval_interval(
                _sv_expr_json("(2 + ('1 == 2'd3))'(x4)"),
                width_lookup=lambda _n: 4,
                signed_lookup=su,
            )
        )
        self.assertIsNone(
            type_algebra.eval_interval(
                _sv_expr_json("S'(x4)"),
                width_lookup=lambda _n: 4,
                signed_lookup=su,
                const_map={"S": True},
            )
        )
        self.assertIsNone(
            type_algebra.eval_interval(
                _sv_expr_json("{S, x4}"),
                width_lookup=lambda _n: 4,
                signed_lookup=su,
                const_map={"S": False},
            )
        )
        sv_cast_f1 = """
module m_cast_f1 (
  input  logic       clk,
  input  logic [3:0] x4,
  input  logic       y1,
  output logic       q_hi,
  output logic       q_hi_ref
);
  logic [2:0] z3, z3_ref;
  assign z3     = (2 + ('1 == 2'd3))'(x4);
  assign z3_ref = 3'(x4);
  always_ff @(posedge clk) begin
    q_hi     <= z3[2] & y1;
    q_hi_ref <= z3_ref[2] & y1;
  end
endmodule
"""
        p, d = _run_lde(sv_cast_f1, "m_cast_f1")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_ch = _path_by_ep(d, "q_hi_dpin")
        p_cr = _path_by_ep(d, "q_hi_ref_dpin")
        self.assertEqual(p_ch["comb_fo4"], p_cr["comb_fo4"], (p_ch, p_cr))
        self.assertFalse(any(s["signal"] == "[high-slice-0]" for s in p_ch["stages"]), p_ch)

        # R3/R4 Option A: fail closed on CastExpression in eval_interval / safe const evaluators.
        import const_eval
        for bad_expr, cmap in (
            ("(4'd8 - 2'(4'd7))'(x4)", None),
            ("(2 + 2'(3'(4'd7)))'(x4)", None),
            ("(5 - 2'(4'sd3))'(x4)", None),
            ("(2 + 2'(S))'(x4)", {"S": 7}),
            ("{2'(4'd5) - 4'd5, x4}", None),
            ("{4'(2'(3'(4'd7)) + 1), x4}", None),
            ("{4'(2'(4'sd3) - 3), x4}", None),
            ("{4'(2'(S) + 1), x4}", {"S": 7}),
            ("(S + 0)'(x4)", {"S": True}),
            ("{(S + 0), x4}", {"S": False}),
            ("{S, x4}", {"S": 0.0}),
        ):
            self.assertIsNone(
                type_algebra.eval_interval(
                    _sv_expr_json(bad_expr),
                    width_lookup=lambda _n: 4,
                    signed_lookup=su,
                    const_map=cmap,
                ),
                bad_expr,
            )
        self.assertIsNone(
            comb_models.simplify_masked_eq("==", _sv_expr_json("x & 8'h0F"), _sv_expr_json("2'(8'h10)"))
        )
        # Positive controls stay intact.
        self.assertEqual(
            type_algebra.eval_interval(_sv_expr_json("3'(x4)"), width_lookup=lambda _n: 4, signed_lookup=su),
            type_algebra.Interval(0, 7, type_algebra.Signedness.UNSIGNED),
        )
        self.assertEqual(
            type_algebra.eval_interval(_sv_expr_json("(2 + 1)'(x4)"), width_lookup=lambda _n: 4, signed_lookup=su),
            type_algebra.Interval(0, 7, type_algebra.Signedness.UNSIGNED),
        )
        self.assertEqual(
            type_algebra.eval_interval(_sv_expr_json("{2'b00, x4}"), width_lookup=lambda _n: 4, signed_lookup=su),
            type_algebra.Interval(0, 15, type_algebra.Signedness.UNSIGNED),
        )
        self.assertEqual(
            type_algebra.eval_interval(
                _sv_expr_json("{S, x4}"), width_lookup=lambda _n: 4, signed_lookup=su, const_map={"S": 0}
            ),
            type_algebra.Interval(0, 15, type_algebra.Signedness.UNSIGNED),
        )
        # Cyclic synthetic dict must terminate cleanly without hanging.
        cyc = {"kind": "ConcatenationExpression", "expressions": []}
        cyc["expressions"].append(cyc)
        self.assertFalse(const_eval.contains_unsized_fill_one(cyc))
        self.assertFalse(const_eval.contains_cast_expression(cyc))
        self.assertIsNone(type_algebra.eval_interval(cyc, width_lookup=lambda _n: 4, signed_lookup=su))

        sv_nc = """
module m_narrow_cast (
  input  logic       clk,
  input  logic [3:0] x4,
  input  logic       y1,
  output logic       q_cast_bad,
  output logic       q_cast_ref,
  output logic       q_concat_bad,
  output logic       q_concat_ref,
  output logic       q_zd,
  output logic       q_ze,
  output logic       q_zf,
  output logic       q_zh,
  output logic       q_zg,
  output logic       q_zp
);
  localparam logic [3:0] S = 4'd7;
  logic [4:0] zc, zc_ref, zd, zf;
  logic [5:0] ze;
  logic [7:0] zk, zk_ref, zh, zg, zp;
  assign zc     = (4'd8 - 2'(4'd7))'(x4);
  assign zc_ref = 5'(x4);
  assign zk     = {2'(4'd5) - 4'd5, x4};
  assign zk_ref = {4'd12, x4};
  assign zd     = (2 + 2'(3'(4'd7)))'(x4);
  assign ze     = (5 - 2'(4'sd3))'(x4);
  assign zf     = (2 + 2'(S))'(x4);
  assign zh     = {4'(2'(3'(4'd7)) + 1), x4};
  assign zg     = {4'(2'(4'sd3) - 3), x4};
  assign zp     = {4'(2'(S) + 1), x4};
  always_ff @(posedge clk) begin
    q_cast_bad   <= zc[2] & y1;
    q_cast_ref   <= zc_ref[2] & y1;
    q_concat_bad <= zk[6] & y1;
    q_concat_ref <= zk_ref[6] & y1;
    q_zd         <= zd[2] & y1;
    q_ze         <= ze[2] & y1;
    q_zf         <= zf[2] & y1;
    q_zh         <= zh[6] & y1;
    q_zg         <= zg[6] & y1;
    q_zp         <= zp[6] & y1;
  end
endmodule
"""
        p, d = _run_lde(sv_nc, "m_narrow_cast")
        self.assertEqual(p.returncode, 0, p.stderr)
        for ep in (
            "q_cast_bad_dpin", "q_cast_ref_dpin", "q_concat_bad_dpin", "q_concat_ref_dpin",
            "q_zd_dpin", "q_ze_dpin", "q_zf_dpin", "q_zh_dpin", "q_zg_dpin", "q_zp_dpin",
        ):
            pe = _path_by_ep(d, ep)
            self.assertEqual(pe["comb_fo4"], 1.0, (ep, pe))
            self.assertFalse(any(s["signal"] == "[high-slice-0]" for s in pe["stages"]), (ep, pe))

    def test_08_verifier_round5_keep_regressions(self):
        su = lambda _n: type_algebra.Signedness.UNSIGNED

        # KEEP #1: QM-SOP must fail closed on compound target whose comparison
        # context width can exceed its self-determined width (a2 + b2 vs 3'd*).
        self.assertIsNone(
            bool_opt.simplify_const_eq_disjunction(
                [_sv_expr_json(f"(a2 + b2) == 3'd{i}") for i in range(4)],
                _ast_eq_json,
                signed_fn=su,
                width_fn=lambda _n: 2,
            )
        )
        sv_qm_ctx = """
module m_qm_ctx (
  input  logic       clk,
  input  logic [1:0] a2, b2,
  output logic       q_qm_ctx,
  output logic       q_qm_sop
);
  always_ff @(posedge clk) begin
    q_qm_ctx <= ((a2 + b2) == 3'd0) || ((a2 + b2) == 3'd1) || ((a2 + b2) == 3'd2) || ((a2 + b2) == 3'd3);
    q_qm_sop <= ((a2 + b2) == 3'd0) || ((a2 + b2) == 3'd1);
  end
endmodule
"""
        p, d = _run_lde(sv_qm_ctx, "m_qm_ctx")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_ctx = _path_by_ep(d, "q_qm_ctx_dpin")
        self.assertGreater(p_ctx["comb_fo4"], 0.0, p_ctx)
        self.assertFalse(any("qm-sop" in s["signal"] for s in p_ctx["stages"]), p_ctx)
        p_sop = _path_by_ep(d, "q_qm_sop_dpin")
        self.assertFalse(any("QM-SOP" in s["operator"] for s in p_sop["stages"]), p_sop)

        # KEEP #2: bool_opt._is_clean_zero must reject CastExpression, bools, and cyclic dicts.
        self.assertFalse(bool_opt._is_clean_zero(_sv_expr_json("2'(4'd4) - 4'd4"), None))
        self.assertFalse(bool_opt._is_clean_zero(_sv_expr_json("2'(4'sd3) - 3"), None))
        self.assertFalse(bool_opt._is_clean_zero(_sv_expr_json("Z"), {"Z": False}))
        self.assertTrue(bool_opt._is_clean_zero(_sv_expr_json("Z"), {"Z": 0}))
        cyc = {"kind": "ConcatenationExpression", "expressions": []}
        cyc["expressions"].append(cyc)
        self.assertFalse(bool_opt._is_clean_zero(cyc, None))
        for gf_expr in ("(a ^ b) ^ (2'(4'd4) - 4'd4)", "(a ^ b) ^ (2'(4'sd3) - 3)"):
            gf = bool_opt.flatten_gf2_xor(_sv_expr_json(gf_expr))
            self.assertIsNotNone(gf, gf_expr)
            self.assertFalse(gf["had_cancellation"], (gf_expr, gf))
            self.assertEqual(len(gf["surviving"]), 3, (gf_expr, gf))
        sv_gf2_cast2 = """
module m_gf2_cast2 (
  input  logic       clk,
  input  logic [3:0] a, b,
  output logic [3:0] q_c1,
  output logic [3:0] q_c2,
  output logic [3:0] q_ref
);
  always_ff @(posedge clk) begin
    q_c1  <= (a ^ b) ^ (2'(4'd4) - 4'd4);
    q_c2  <= (a ^ b) ^ (2'(4'sd3) - 3);
    q_ref <= (a ^ b) ^ 4'd12;
  end
endmodule
"""
        p, d = _run_lde(sv_gf2_cast2, "m_gf2_cast2")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_ref = _path_by_ep(d, "q_ref_dpin")
        for ep in ("q_c1_dpin", "q_c2_dpin"):
            pe = _path_by_ep(d, ep)
            self.assertEqual(pe["comb_fo4"], p_ref["comb_fo4"], (ep, pe, p_ref))
            self.assertFalse(any("GF2-Xor" in s["operator"] for s in pe["stages"]), (ep, pe))

        # KEEP #3: _eval_strict_cast_width must not resolve IdentifierName from flat
        # const_map without a scope-aware type_lookup proving ("size", None).
        self.assertIsNone(
            type_algebra.eval_interval(
                _sv_expr_json("T'(x4)"),
                width_lookup=lambda _n: 4,
                signed_lookup=su,
                const_map={"T": 2},
            )
        )
        self.assertIsNone(
            type_algebra.eval_interval(
                _sv_expr_json("T'(x4)"),
                width_lookup=lambda _n: 4,
                signed_lookup=su,
                const_map={"T": 2},
                type_lookup=lambda _nm: ("type", type_algebra.Signedness.UNSIGNED),
            )
        )
        self.assertEqual(
            type_algebra.eval_interval(
                _sv_expr_json("W'(x4)"),
                width_lookup=lambda _n: 4,
                signed_lookup=su,
                const_map={"W": 2},
                type_lookup=lambda _nm: ("size", None),
            ),
            type_algebra.Interval(0, 3, type_algebra.Signedness.UNSIGNED),
        )
        sv_td = """
module m_other;
  localparam int T = 2;
endmodule

module m_td (
  input  logic       clk,
  input  logic [3:0] x4,
  input  logic       y1,
  output logic       q_hi,
  output logic       q_ref
);
  m_other u_o();
  typedef logic [3:0] T;
  logic [3:0] z, z_ref;
  assign z     = T'(x4);
  assign z_ref = 4'(x4);
  always_ff @(posedge clk) begin
    q_hi  <= z[2] & y1;
    q_ref <= z_ref[2] & y1;
  end
endmodule
"""
        p, d = _run_lde(sv_td, "m_td")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_hi = _path_by_ep(d, "q_hi_dpin")
        p_tr = _path_by_ep(d, "q_ref_dpin")
        self.assertEqual(p_hi["comb_fo4"], 1.0, (p_hi, p_tr))
        self.assertEqual(p_hi["comb_fo4"], p_tr["comb_fo4"], (p_hi, p_tr))
        self.assertFalse(any(s["signal"] == "[high-slice-0]" for s in p_hi["stages"]), p_hi)

    def test_09_verifier_round6_keep_regressions(self):
        su = lambda _n: type_algebra.Signedness.UNSIGNED

        # KEEP #1: _is_clean_zero must reject signed literals and SignedCastExpression.
        for expr in ("4'sb1111 + 4'sd1", "4'sd15 + 4'sd1", "signed'(4'b1111) + 4'sd1", "signed'(4'b1111) + 1"):
            self.assertFalse(bool_opt._is_clean_zero(_sv_expr_json(expr), None), expr)
        gf_sb = bool_opt.flatten_gf2_xor(_sv_expr_json("a8 ^ (4'sb1111 + 4'sd1) ^ c8"))
        self.assertIsNotNone(gf_sb)
        self.assertFalse(gf_sb["had_cancellation"], gf_sb)
        self.assertEqual(len(gf_sb["surviving"]), 3, gf_sb)
        # Cyclic dict guards terminate cleanly.
        cyc_c = {"kind": "ConcatenationExpression", "expressions": []}
        cyc_c["expressions"].append(cyc_c)
        self.assertIsNone(bool_opt._eval_safe_unsigned_const(cyc_c, None))
        cyc_b = {"kind": "AddExpression"}
        cyc_b["left"] = cyc_b
        cyc_b["right"] = cyc_b
        self.assertFalse(bool_opt._is_clean_zero(cyc_b, None))

        sv_gf2_sb = """
module m_gf2_sb (
  input  logic       clk,
  input  logic [7:0] a8, b8,
  output logic [7:0] q_sb_mid,
  output logic [7:0] q_scast_mid,
  output logic [7:0] q_ref_mid
);
  always_ff @(posedge clk) begin
    q_sb_mid    <= a8 ^ (4'sb1111 + 4'sd1) ^ b8;
    q_scast_mid <= a8 ^ (signed'(4'b1111) + 4'sd1) ^ b8;
    q_ref_mid   <= a8 ^ 8'h10 ^ b8;
  end
endmodule
"""
        p, d = _run_lde(sv_gf2_sb, "m_gf2_sb")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_ref = _path_by_ep(d, "q_ref_mid_dpin")
        for ep in ("q_sb_mid_dpin", "q_scast_mid_dpin"):
            pe = _path_by_ep(d, ep)
            self.assertEqual(pe["comb_fo4"], p_ref["comb_fo4"], (ep, pe, p_ref))
            self.assertFalse(any("GF2-Xor" in s["operator"] for s in pe["stages"]), (ep, pe))

        # KEEP #2: reject compound expressions referencing untyped const_map localparams.
        self.assertIsNone(bool_opt._eval_safe_unsigned_const(_sv_expr_json("A + B"), {"A": -1, "B": 1}))
        self.assertFalse(bool_opt._is_clean_zero(_sv_expr_json("P_NEG + 1"), {"P_NEG": -1}))
        self.assertIsNone(
            bool_opt.simplify_const_eq_disjunction(
                [_sv_expr_json("x5 == (SP + SP2)"), _sv_expr_json("x5 == 5'd1")],
                _ast_eq_json,
                const_map={"SP": -1, "SP2": 1},
                signed_fn=su,
                width_fn=lambda _n: 5,
            )
        )
        sv_3b_const1 = """
module m_3b_const1 (
  input  logic       clk,
  input  logic [2:0] x3,
  output logic       q_bad_const1
);
  localparam logic signed [1:0] A = -2'sd1, B = 2'sd1;
  always_ff @(posedge clk) begin
    q_bad_const1 <= (x3 == (A + B)) || (x3 == 3'd1) || (x3 == 3'd2) || (x3 == 3'd3)
                 || (x3 == 3'd4)    || (x3 == 3'd5) || (x3 == 3'd6) || (x3 == 3'd7);
  end
endmodule
"""
        p, d = _run_lde(sv_3b_const1, "m_3b_const1")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_c1 = _path_by_ep(d, "q_bad_const1_dpin")
        self.assertGreater(p_c1["comb_fo4"], 0.0, p_c1)
        self.assertFalse(any("qm-sop" in s["signal"] for s in p_c1["stages"]), p_c1)

        sv_sp_cmp = """
module m_sp_cmp (
  input  logic        clk,
  input  logic [4:0]  x5, a5, b5,
  input  logic [63:0] a64, b64,
  output logic        q_qm_sp,
  output logic        q_qm_ref,
  output logic [4:0]  q_gf2_sp,
  output logic [4:0]  q_gf2_ref,
  output logic [63:0] q_pneg
);
  localparam logic signed [3:0] SP = -4'sd1, SP2 = 4'sd1;
  localparam int P_NEG = -1;
  always_ff @(posedge clk) begin
    q_qm_sp   <= (x5 == (SP + SP2)) || (x5 == 5'd1);
    q_qm_ref  <= (x5 == 5'd16) || (x5 == 5'd1);
    q_gf2_sp  <= a5 ^ (SP + SP2) ^ b5;
    q_gf2_ref <= a5 ^ 5'd16 ^ b5;
    q_pneg    <= a64 ^ (P_NEG + 1) ^ b64;
  end
endmodule
"""
        p, d = _run_lde(sv_sp_cmp, "m_sp_cmp")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_qms = _path_by_ep(d, "q_qm_sp_dpin")
        self.assertFalse(any("QM-SOP" in s["operator"] for s in p_qms["stages"]), p_qms)
        p_gref = _path_by_ep(d, "q_gf2_ref_dpin")
        p_gsp = _path_by_ep(d, "q_gf2_sp_dpin")
        self.assertEqual(p_gsp["comb_fo4"], p_gref["comb_fo4"], (p_gsp, p_gref))
        self.assertFalse(any("GF2-Xor" in s["operator"] for s in p_gsp["stages"]), p_gsp)
        p_pneg = _path_by_ep(d, "q_pneg_dpin")
        self.assertEqual(p_pneg["comb_fo4"], p_gref["comb_fo4"], (p_pneg, p_gref))
        self.assertFalse(any("GF2-Xor" in s["operator"] for s in p_pneg["stages"]), p_pneg)

        # Signal/localparam name shadowing across modules must not fold live signals.
        sv_shadow = """
module m_other;
  localparam int sig_x = 0;
endmodule
module m_top (
  input  logic       clk,
  input  logic [3:0] a, b,
  output logic [3:0] q_xor,
  output logic [3:0] q_mul,
  output logic [3:0] q_ref
);
  m_other u();
  logic [3:0] sig_x;
  assign sig_x = a + b;
  always_ff @(posedge clk) begin
    q_xor <= a ^ sig_x ^ b;
    q_mul <= a * sig_x;
    q_ref <= a ^ (a + b) ^ b;
  end
endmodule
"""
        p, d = _run_lde(sv_shadow, "m_top")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_sx = _path_by_ep(d, "q_xor_dpin")
        p_sr = _path_by_ep(d, "q_ref_dpin")
        self.assertEqual(p_sx["comb_fo4"], p_sr["comb_fo4"], (p_sx, p_sr))
        p_sm = _path_by_ep(d, "q_mul_dpin")
        self.assertFalse(any(s["signal"] == "[mul-0]" for s in p_sm["stages"]), p_sm)

        # Typed/cast/signed localparam initializers must fail closed in _safe_param_map.
        sv_lp = """
module m_p (
  input  logic       clk,
  input  logic [3:0] a,
  output logic [3:0] q_trunc,
  output logic [3:0] q_bad,
  output logic [3:0] q_cast,
  output logic [3:0] q_ref
);
  localparam logic [1:0] P_TRUNC = 4'd4;
  localparam logic [4:0] P_BAD   = 4'sb1111 + 4'd1;
  localparam logic [3:0] P_CAST0 = 2'(4'd4) - 4'd4;
  always_ff @(posedge clk) begin
    q_trunc <= ~(a * P_TRUNC);
    q_bad   <= a ^ P_BAD[3:0];
    q_cast  <= ~(a ^ P_CAST0);
    q_ref   <= ~(a ^ 4'd12);
  end
endmodule
"""
        p, d = _run_lde(sv_lp, "m_p")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_tr = _path_by_ep(d, "q_trunc_dpin")
        self.assertFalse(any("MulPow2" in s["operator"] for s in p_tr["stages"]), p_tr)
        p_ca = _path_by_ep(d, "q_cast_dpin")
        self.assertFalse(any(s["operator"] == "Xor (const-0)" for s in p_ca["stages"]), p_ca)
        self.assertEqual(p_ca["comb_fo4"], _path_by_ep(d, "q_ref_dpin")["comb_fo4"], p_ca)
        p_ba = _path_by_ep(d, "q_bad_dpin")
        self.assertGreater(p_ba["comb_fo4"], 0.0, p_ba)

        # comb_models signed/compound masked_eq fail closed and cycle-safe alias.
        self.assertIsNone(
            comb_models.simplify_masked_eq("==", _sv_expr_json("x & (4'sb1111 + 4'sd1)"), _sv_expr_json("8'h10"))
        )
        self.assertIsNone(
            comb_models.simplify_masked_eq(
                "==", _sv_expr_json("x & (SP + SP2)"), _sv_expr_json("5'd16"), const_map={"SP": -1, "SP2": 1}
            )
        )
        self.assertFalse(comb_models._contains_unsized_fill_one(cyc_c))

        # Round 6 NOTE #2: fold_unsigned_add_cmp rejects bool c1/c2/width.
        iv_u4 = type_algebra.Interval(0, 3, type_algebra.Signedness.UNSIGNED)
        self.assertIsNone(type_algebra.fold_unsigned_add_cmp(iv_u4, True, 2, 4, "<"))
        self.assertIsNone(type_algebra.fold_unsigned_add_cmp(iv_u4, 1, False, 4, "<"))
        self.assertIsNone(type_algebra.fold_unsigned_add_cmp(iv_u4, 1, 2, True, "<"))

    def test_10_verifier_round7_keep_regressions(self):
        # KEEP #1: localparam signed ImplicitType must fail closed (-2 != +2, -1 != +1).
        sv_lp_signed = """
module m_lp_signed (
  input  logic       clk,
  input  logic [2:0] x3,
  input  logic [3:0] a, b,
  output logic       q_qm_c1,
  output logic       q_qm_ref,
  output logic [3:0] q_mul,
  output logic [3:0] q_xor,
  output logic [3:0] q_xor_ref
);
  localparam signed P_M2 = 2'd2;
  localparam signed P_Z  = 2'd0;
  always_ff @(posedge clk) begin
    q_qm_c1   <= (x3 == P_M2) || (x3 == 3'd3) || (x3 == 3'd0) || (x3 == 3'd1);
    q_qm_ref  <= (x3 == 3'd6) || (x3 == 3'd3) || (x3 == 3'd0) || (x3 == 3'd1);
    q_mul     <= ~(a * P_M2);
    q_xor     <= a ^ P_Z ^ b;
    q_xor_ref <= a ^ 4'sb0000 ^ b;
  end
endmodule
"""
        p, d = _run_lde(sv_lp_signed, "m_lp_signed")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_qm = _path_by_ep(d, "q_qm_c1_dpin")
        p_qr = _path_by_ep(d, "q_qm_ref_dpin")
        self.assertGreaterEqual(p_qm["comb_fo4"], p_qr["comb_fo4"], (p_qm, p_qr))
        self.assertFalse(any("QM-SOP (1pi/3b)" in s["operator"] for s in p_qm["stages"]), p_qm)
        p_mul = _path_by_ep(d, "q_mul_dpin")
        self.assertFalse(any("MulPow2" in s["operator"] for s in p_mul["stages"]), p_mul)
        p_xor = _path_by_ep(d, "q_xor_dpin")
        p_xr = _path_by_ep(d, "q_xor_ref_dpin")
        self.assertEqual(p_xor["comb_fo4"], p_xr["comb_fo4"], (p_xor, p_xr))
        self.assertFalse(any("GF2-Xor" in s["operator"] for s in p_xor["stages"]), p_xor)

        sv_lp_signed2 = """
module m_lp_signed2 (
  input  logic       clk,
  input  logic [2:0] x3,
  input  logic       y1,
  output logic       q_const1,
  output logic       q_const1_ref
);
  localparam signed P_M1 = 1'b1;
  localparam signed P_M2 = 2'd2;
  always_ff @(posedge clk) begin
    q_const1     <= ((x3 == P_M1) || (x3 == P_M2) || (x3 == 3'd0) || (x3 == 3'd3)
                     || (x3 == 3'd4) || (x3 == 3'd5) || (x3 == 3'd6) || (x3 == 3'd7)) & y1;
    q_const1_ref <= ((x3 == 3'd7) || (x3 == 3'd6) || (x3 == 3'd0) || (x3 == 3'd3)
                     || (x3 == 3'd4) || (x3 == 3'd5) || (x3 == 3'd6) || (x3 == 3'd7)) & y1;
  end
endmodule
"""
        p, d = _run_lde(sv_lp_signed2, "m_lp_signed2")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_c1 = _path_by_ep(d, "q_const1_dpin")
        p_c1r = _path_by_ep(d, "q_const1_ref_dpin")
        self.assertGreaterEqual(p_c1["comb_fo4"], p_c1r["comb_fo4"], (p_c1, p_c1r))
        self.assertFalse(any("qm-sop -> 1" in s["signal"] for s in p_c1["stages"]), p_c1)

        # KEEP #2: enum baseType signing token with block/line comments must be treated as signed.
        sv_enum_trivia = """
module m_et (
  input  logic       clk,
  input  logic [2:0] x3,
  input  logic [3:0] a, b,
  output logic       q_qm_c1,
  output logic       q_qm_ref,
  output logic [3:0] q_mul,
  output logic [3:0] q_xor,
  output logic [3:0] q_xor_ref,
  output logic [3:0] q_mul_lc
);
  typedef enum logic /*c*/ signed [1:0] {
    E_Z = 2'd0, E_P1 = 2'd1, E_M2 = 2'd2, E_M1 = 2'd3
  } se_t;
  typedef enum bit // line comment
    signed [1:0] {
    EL_M2 = 2'd2
  } se_lc_t;
  always_ff @(posedge clk) begin
    q_qm_c1   <= (x3 == E_M2) || (x3 == 3'd3) || (x3 == 3'd0) || (x3 == 3'd1);
    q_qm_ref  <= (x3 == 3'd6) || (x3 == 3'd3) || (x3 == 3'd0) || (x3 == 3'd1);
    q_mul     <= ~(a * E_M2);
    q_xor     <= a ^ E_Z ^ b;
    q_xor_ref <= a ^ 4'sb0000 ^ b;
    q_mul_lc  <= ~(a * EL_M2);
  end
endmodule
"""
        p, d = _run_lde(sv_enum_trivia, "m_et")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_qm = _path_by_ep(d, "q_qm_c1_dpin")
        p_qr = _path_by_ep(d, "q_qm_ref_dpin")
        self.assertGreaterEqual(p_qm["comb_fo4"], p_qr["comb_fo4"], (p_qm, p_qr))
        self.assertFalse(any("QM-SOP (1pi/3b)" in s["operator"] for s in p_qm["stages"]), p_qm)
        for ep in ("q_mul_dpin", "q_mul_lc_dpin"):
            pe = _path_by_ep(d, ep)
            self.assertFalse(any("MulPow2" in s["operator"] for s in pe["stages"]), (ep, pe))
        p_xor = _path_by_ep(d, "q_xor_dpin")
        p_xr = _path_by_ep(d, "q_xor_ref_dpin")
        self.assertEqual(p_xor["comb_fo4"], p_xr["comb_fo4"], (p_xor, p_xr))
        self.assertFalse(any("GF2-Xor" in s["operator"] for s in p_xor["stages"]), p_xor)

        # KEEP #3: always_ff registers, generate-nested child signals, block-locals,
        # and undriven wires must not be folded to another module's localparam.
        sv_ff_shadow = """
module m_other;
  localparam int sig_x = 0;
  localparam int blk_v = 0;
  localparam int undrv_v = 0;
endmodule
module m_child (
  input  logic       clk,
  input  logic [3:0] a, b,
  output logic [3:0] q_xor,
  output logic [3:0] q_mul,
  output logic [3:0] q_ref_xor,
  output logic [3:0] q_ref_mul
);
  logic [3:0] sig_x;
  assign sig_x = a + b;
  always_ff @(posedge clk) begin
    q_xor     <= a ^ sig_x ^ b;
    q_mul     <= (a * sig_x) ^ b;
    q_ref_xor <= a ^ (a + b) ^ b;
    q_ref_mul <= (a * (a + b)) ^ b;
  end
endmodule
module m_gen_top2 #(parameter int EN = 1) (
  input  logic       clk,
  input  logic [3:0] a, b,
  output logic [3:0] q_ff_xor,
  output logic [3:0] q_ff_mul,
  output logic [3:0] q_ref_mul,
  output logic [3:0] q_blk_mul,
  output logic [3:0] q_undrv_mul,
  output logic [3:0] q_c_xor,
  output logic [3:0] q_c_mul,
  output logic [3:0] q_c_ref_xor,
  output logic [3:0] q_c_ref_mul
);
  m_other u_o();
  logic [3:0] sig_x, undrv_v;
  always_ff @(posedge clk) begin
    sig_x       <= a + b;
    q_ff_xor    <= a ^ sig_x ^ b;
    q_ff_mul    <= (a * sig_x) ^ b;
    q_ref_mul   <= (a * b) ^ b;
    q_undrv_mul <= (a * undrv_v) ^ b;
  end
  always_comb begin
    logic [3:0] blk_v;
    blk_v = a + b;
    q_blk_mul = (a * blk_v) ^ b;
  end
  generate
    if (EN == 1) begin : g_blk
      m_child u_c(
        .clk(clk), .a(a), .b(b),
        .q_xor(q_c_xor), .q_mul(q_c_mul),
        .q_ref_xor(q_c_ref_xor), .q_ref_mul(q_c_ref_mul)
      );
    end
  endgenerate
endmodule
"""
        p, d = _run_lde(sv_ff_shadow, "m_gen_top2")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_ffm = _path_by_ep(d, "m_gen_top2.q_ff_mul_dpin")
        p_rm = _path_by_ep(d, "m_gen_top2.q_ref_mul_dpin")
        self.assertFalse(any(s["signal"] == "[mul-0]" for s in p_ffm["stages"]), p_ffm)
        self.assertEqual(p_ffm["comb_fo4"], p_rm["comb_fo4"], (p_ffm, p_rm))
        p_ffx = _path_by_ep(d, "m_gen_top2.q_ff_xor_dpin")
        self.assertFalse(any("GF2-Xor" in s["operator"] for s in p_ffx["stages"]), p_ffx)
        p_bm = _path_by_ep(d, "m_gen_top2.q_blk_mul")
        self.assertFalse(any(s["signal"] == "[mul-0]" for s in p_bm["stages"]), p_bm)
        p_um = _path_by_ep(d, "m_gen_top2.q_undrv_mul_dpin")
        self.assertFalse(any(s["signal"] == "[mul-0]" for s in p_um["stages"]), p_um)
        p_cx = _path_by_ep(d, "u_c.q_xor_dpin")
        p_crx = _path_by_ep(d, "u_c.q_ref_xor_dpin")
        self.assertEqual(p_cx["comb_fo4"], p_crx["comb_fo4"], (p_cx, p_crx))
        p_cm = _path_by_ep(d, "u_c.q_mul_dpin")
        p_crm = _path_by_ep(d, "u_c.q_ref_mul_dpin")
        self.assertFalse(any(s["signal"] == "[mul-0]" for s in p_cm["stages"]), p_cm)
        self.assertEqual(p_cm["comb_fo4"], p_crm["comb_fo4"], (p_cm, p_crm))

    def test_11_verifier_round8_keep_regressions(self):
        # KEEP #1: undriven vars inside generate if/case, InstanceArray, and
        # deep for->case->if child bodies (_PSIG_WIDTH_BODIES) must not fold.
        sv_psig = """
module m_other;
  localparam int gi_und = 0;
  localparam int gc_und = 0;
  localparam int ia_und = 0;
  localparam int dg_und = 0;
endmodule
module m_sub_gi(input logic clk, input logic [3:0] a, b, output logic [3:0] q_und);
  logic [3:0] gi_und;
  always_ff @(posedge clk) q_und <= (a * gi_und) ^ b;
endmodule
module m_sub_gc(input logic clk, input logic [3:0] a, b, output logic [3:0] q_und);
  logic [3:0] gc_und;
  always_ff @(posedge clk) q_und <= (a * gc_und) ^ b;
endmodule
module m_sub_ia(input logic clk, input logic [3:0] a, b, output logic [3:0] q_und);
  logic [3:0] ia_und;
  always_ff @(posedge clk) q_und <= (a * ia_und) ^ b;
endmodule
module m_sub_dg(input logic clk, input logic [3:0] a, b, output logic [3:0] q_und);
  logic [3:0] dg_und;
  always_ff @(posedge clk) q_und <= (a * dg_und) ^ b;
endmodule
module m_r8_psig #(parameter int EN = 1, parameter int SEL = 1) (
  input  logic       clk,
  input  logic [3:0] a, b,
  output logic [3:0] q_gi, q_gc, q_dg,
  output logic [1:0][3:0] q_ia
);
  m_other u_o();
  m_sub_ia u_ia [2] (.clk(clk), .a(a), .b(b), .q_und(q_ia));
  generate
    if (EN == 1) begin : g_i
      m_sub_gi u_gi(.clk(clk), .a(a), .b(b), .q_und(q_gi));
    end
    case (SEL)
      1: begin : g_c
        m_sub_gc u_gc(.clk(clk), .a(a), .b(b), .q_und(q_gc));
      end
      default: ;
    endcase
    for (genvar g = 0; g < 1; g++) begin : gf
      case (SEL)
        1: begin : gc
          if (EN == 1) begin : gi
            m_sub_dg u_dg(.clk(clk), .a(a), .b(b), .q_und(q_dg));
          end
        end
        default: ;
      endcase
    end
  endgenerate
endmodule
"""
        p, d = _run_lde(sv_psig, "m_r8_psig")
        self.assertEqual(p.returncode, 0, p.stderr)
        for ep in (
            "m_r8_psig.u_gi.q_und_dpin",
            "m_r8_psig.u_gc.q_und_dpin",
            "m_r8_psig.u_ia.q_und_dpin",
            "m_r8_psig.u_dg.q_und_dpin",
        ):
            pe = _path_by_ep(d, ep)
            self.assertEqual(pe["comb_fo4"], 9.6, (ep, pe))
            self.assertFalse(any(s["signal"] == "[mul-0]" for s in pe["stages"]), (ep, pe))

        # KEEP #2: ForeachLoop Iterator variables must not fold to unrelated localparams.
        sv_fe = """
module m_other;
  localparam int fe_x = 0;
  localparam int fe_y = 0;
endmodule
module m_r8_fe (
  input  logic       clk,
  input  logic [3:0] a, b,
  output logic [3:0] q_fe0, q_fe1, q_fe_xor, q_fe_if_m1
);
  m_other u_o();
  logic [3:0] arr [2];
  assign arr[0] = a;
  assign arr[1] = b;
  always_comb begin
    q_fe0 = 4'd0;
    q_fe1 = 4'd0;
    q_fe_xor = 4'd0;
    foreach (arr[fe_x]) begin
      if (fe_x == 0) q_fe0 = (a * fe_x) ^ b;
      else           q_fe1 = (a * fe_x) ^ b;
      q_fe_xor = a ^ fe_x ^ b;
    end
  end
  always_comb begin
    q_fe_if_m1 = 4'd0;
    foreach (arr[fe_y]) q_fe_if_m1 = (a * fe_y) ^ b;
  end
endmodule
"""
        p, d = _run_lde(sv_fe, "m_r8_fe")
        self.assertEqual(p.returncode, 0, p.stderr)
        for ep in ("m_r8_fe.q_fe0", "m_r8_fe.q_fe1", "m_r8_fe.q_fe_if_m1"):
            pe = _path_by_ep(d, ep)
            self.assertFalse(any(s["signal"] == "[mul-0]" for s in pe["stages"]), (ep, pe))
            self.assertGreaterEqual(pe["comb_fo4"], 9.6, (ep, pe))
        p_fx = _path_by_ep(d, "m_r8_fe.q_fe_xor")
        self.assertEqual(p_fx["comb_fo4"], 3.2, p_fx)
        self.assertFalse(any("GF2-Xor" in s["operator"] for s in p_fx["stages"]), p_fx)

    def test_12_verifier_round9_keep_regressions(self):
        # KEEP #1 + #2: PatternVar inside unnamed StatementBlocks (case/if matches)
        # and ContinuousAssign matches must not fold to unrelated localparams.
        sv_pv = """
module m_other;
  localparam int pv_hi = 0;
  localparam int pv_if = 0;
  localparam int pv_ca = 0;
endmodule
module m_r9_pv (
  input  logic [3:0] a, b,
  input  struct packed { logic [1:0] hi; logic [1:0] lo; } pv_in,
  output logic [3:0] q_pv_case,
  output logic [3:0] q_pv_if,
  output logic [3:0] q_pv_xor,
  output logic [3:0] q_pv_ca
);
  m_other u_o();
  always_comb begin
    q_pv_case = 4'd0;
    q_pv_xor  = 4'd0;
    case (pv_in) matches
      '{hi: .pv_hi, lo: 2'd1}: begin
        q_pv_case = (a * pv_hi) ^ b;
        q_pv_xor  = a ^ pv_hi ^ b;
      end
      default: begin
        q_pv_case = b;
        q_pv_xor  = b;
      end
    endcase
  end
  always_comb begin
    if (pv_in matches '{hi: .pv_if, lo: 2'd2})
      q_pv_if = (a * pv_if) ^ b;
    else
      q_pv_if = b;
  end
  assign q_pv_ca = pv_in matches '{hi: .pv_ca, lo: 2'd1} ? (a * pv_ca) ^ b : b;
endmodule
"""
        p, d = _run_lde(sv_pv, "m_r9_pv")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_case = _path_by_ep(d, "m_r9_pv.q_pv_case")
        p_if = _path_by_ep(d, "m_r9_pv.q_pv_if")
        p_xor = _path_by_ep(d, "m_r9_pv.q_pv_xor")
        p_ca = _path_by_ep(d, "m_r9_pv.q_pv_ca")
        self.assertEqual(p_case["comb_fo4"], 11.3, p_case)
        self.assertEqual(p_if["comb_fo4"], 11.3, p_if)
        self.assertEqual(p_ca["comb_fo4"], 11.3, p_ca)
        self.assertEqual(p_xor["comb_fo4"], 4.9, p_xor)
        for ep, pe in (("q_pv_case", p_case), ("q_pv_if", p_if), ("q_pv_ca", p_ca)):
            self.assertFalse(any(s["signal"] == "[mul-0]" for s in pe["stages"]), (ep, pe))
        self.assertFalse(any("GF2-Xor" in s["operator"] for s in p_xor["stages"]), p_xor)

    def test_13_verifier_round10_keep_regressions(self):
        # KEEP #1: PortConnection matches PatternVar under default_nettype none
        # must not leak into _safe_param_map() across Instance, InstanceArray, XOR, or FF sink.
        sv_pc = """
`default_nettype none
module m_other;
  localparam int pv_pc = 0;
  localparam int pv_pc_ia = 0;
  localparam int pv_pc_xor = 0;
  localparam int pv_pc_ff = 0;
endmodule
module m_sink(input wire [3:0] d, output wire [3:0] q);
  assign q = d;
endmodule
module m_ff_sink(input wire clk, input wire [3:0] d, output logic [3:0] q);
  always_ff @(posedge clk) q <= d;
endmodule
module m_r10_pc(
  input  wire clk,
  input  wire [3:0] a, b,
  input  wire struct packed { logic [3:0] hi; logic [3:0] lo; } pv_in,
  output wire [3:0] q_pc, q_pc_ref, q_pc_xor, q_ff_pc,
  output wire [1:0][3:0] q_pc_ia
);
  m_other u_o();
  m_sink u_sink(.d(pv_in matches '{hi: .pv_pc, lo: 4'd1} ? (a * pv_pc) ^ b : b), .q(q_pc));
  m_sink u_ref (.d(pv_in matches '{hi: .pv_ok, lo: 4'd1} ? (a * pv_ok) ^ b : b), .q(q_pc_ref));
  m_sink u_xor (.d(pv_in matches '{hi: .pv_pc_xor, lo: 4'd1} ? (a ^ pv_pc_xor ^ b) : b), .q(q_pc_xor));
  m_sink u_ia [2] (.d(pv_in matches '{hi: .pv_pc_ia, lo: 4'd1} ? (a * pv_pc_ia) ^ b : b), .q(q_pc_ia));
  m_ff_sink u_ffs(.clk(clk), .d(pv_in matches '{hi: .pv_pc_ff, lo: 4'd1} ? (a * pv_pc_ff) ^ b : b), .q(q_ff_pc));
endmodule
`default_nettype wire
"""
        p, d = _run_lde(sv_pc, "m_r10_pc")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_ref = _path_by_ep(d, "m_r10_pc.q_pc_ref")
        self.assertEqual(p_ref["comb_fo4"], 11.3, p_ref)
        for ep in ("m_r10_pc.q_pc", "m_r10_pc.q_pc_ia", "m_r10_pc.u_ffs.q_dpin"):
            pe = _path_by_ep(d, ep)
            self.assertEqual(pe["comb_fo4"], p_ref["comb_fo4"], (ep, pe, p_ref))
            self.assertFalse(any(s["signal"] == "[mul-0]" for s in pe["stages"]), (ep, pe))
        p_xor = _path_by_ep(d, "m_r10_pc.q_pc_xor")
        self.assertEqual(p_xor["comb_fo4"], 4.9, p_xor)
        self.assertFalse(any("GF2-Xor" in s["operator"] for s in p_xor["stages"]), p_xor)

    def test_14_verifier_round11_keep_regressions(self):
        # KEEP #1: package-function and $unit-function PatternVar, local Variable,
        # ForeachLoop Iterator, and FormalArgument must enter _NONPARAM_LEAF_NAMES
        # even when m_other is not instantiated, while safe pkg localparam still folds.
        sv_pkg = """
`default_nettype none
module m_other;
  localparam int pv_pkg_pv = 0;
  localparam int pv_pkg_xor = 0;
  localparam int pv_pkg_lv = 0;
  localparam int pv_pkg_vini = 0;
  localparam int pv_pkg_fe = 0;
  localparam int pv_unit_pv = 0;
endmodule
typedef struct packed { logic [3:0] hi; logic [3:0] lo; } u_st_t;
function automatic logic [3:0] unit_fn(input u_st_t s, input logic [3:0] a, b);
  return s matches '{hi: .pv_unit_pv, lo: 4'd1} ? (a * pv_unit_pv) ^ b : b;
endfunction
package pkg_v;
  typedef struct packed { logic [3:0] hi; logic [3:0] lo; } st_t;
  localparam int P_SAFE_PKG = 4;
  function automatic logic [3:0] fn_pv(input st_t s, input logic [3:0] a, b);
    return s matches '{hi: .pv_pkg_pv, lo: 4'd1} ? (a * pv_pkg_pv) ^ b : b;
  endfunction
  function automatic logic [3:0] fn_xor(input st_t s, input logic [3:0] a, b);
    return s matches '{hi: .pv_pkg_xor, lo: 4'd1} ? (a ^ pv_pkg_xor ^ b) : b;
  endfunction
  function automatic logic [3:0] fn_lv(input logic [3:0] a, b);
    logic [3:0] pv_pkg_lv;
    pv_pkg_lv = a + b;
    return (a * pv_pkg_lv) ^ b;
  endfunction
  function automatic logic [3:0] fn_vini(input st_t s, input logic [3:0] a, b);
    logic [3:0] t = s matches '{hi: .pv_pkg_vini, lo: 4'd1} ? (a * pv_pkg_vini) ^ b : b;
    return t;
  endfunction
  function automatic logic [3:0] fn_fe(input logic [3:0] a, b);
    logic [3:0] arr [2];
    logic [3:0] acc;
    arr[0] = a;
    arr[1] = b;
    acc = 4'd0;
    foreach (arr[pv_pkg_fe]) acc = acc ^ (a * pv_pkg_fe);
    return acc;
  endfunction
endpackage
module m_r11_pkg(
  input wire [3:0] a, b,
  input wire pkg_v::st_t s,
  input wire u_st_t su,
  output wire [3:0] q_pv, q_pv_ref, q_xor, q_xor_ref, q_lv, q_vini, q_unit, q_fe, q_safe
);
  function automatic logic [3:0] f_xor_ref(input pkg_v::st_t s0, input logic [3:0] x, y);
    return s0 matches '{hi: .pv_xok, lo: 4'd1} ? (x ^ pv_xok ^ y) : y;
  endfunction
  function automatic logic [3:0] f_pv_ref(input pkg_v::st_t s0, input logic [3:0] x, y);
    return s0 matches '{hi: .pv_pok, lo: 4'd1} ? (x * pv_pok) ^ y : y;
  endfunction
  assign q_pv      = pkg_v::fn_pv(s, a, b);
  assign q_pv_ref  = f_pv_ref(s, a, b);
  assign q_xor     = pkg_v::fn_xor(s, a, b);
  assign q_xor_ref = f_xor_ref(s, a, b);
  assign q_lv      = pkg_v::fn_lv(a, b);
  assign q_vini    = pkg_v::fn_vini(s, a, b);
  assign q_unit    = unit_fn(su, a, b);
  assign q_fe      = pkg_v::fn_fe(a, b);
  import pkg_v::P_SAFE_PKG;
  assign q_safe    = ~(a * P_SAFE_PKG);
endmodule
`default_nettype wire
"""
        p, d = _run_lde(sv_pkg, "m_r11_pkg")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_ref = _path_by_ep(d, "m_r11_pkg.q_pv_ref")
        self.assertEqual(p_ref["comb_fo4"], 11.3, p_ref)
        for ep in ("m_r11_pkg.q_pv", "m_r11_pkg.q_vini"):
            pe = _path_by_ep(d, ep)
            self.assertEqual(pe["comb_fo4"], p_ref["comb_fo4"], (ep, pe, p_ref))
            self.assertFalse(any(s["signal"] == "[mul-0]" for s in pe["stages"]), (ep, pe))
        p_xor = _path_by_ep(d, "m_r11_pkg.q_xor")
        p_xref = _path_by_ep(d, "m_r11_pkg.q_xor_ref")
        self.assertEqual(p_xor["comb_fo4"], 4.9, p_xor)
        self.assertEqual(p_xor["comb_fo4"], p_xref["comb_fo4"], (p_xor, p_xref))
        self.assertFalse(any("GF2-Xor" in s["operator"] for s in p_xor["stages"]), p_xor)
        p_lv = _path_by_ep(d, "m_r11_pkg.q_lv")
        self.assertEqual(p_lv["comb_fo4"], 13.6, p_lv)
        self.assertFalse(any(s["signal"] == "[mul-0]" for s in p_lv["stages"]), p_lv)
        p_safe = _path_by_ep(d, "m_r11_pkg.q_safe")
        self.assertTrue(any(s["operator"] == "MulPow2 (const)" for s in p_safe["stages"]), p_safe)

        # $unit functions and foreach-in-function are not inlined into paths today,
        # so assert their symbols directly in _NONPARAM_LEAF_NAMES / _safe_param_map.
        with tempfile.TemporaryDirectory(prefix="lde_p3b_r11_") as td:
            sv_path = os.path.join(td, "m_r11_pkg.sv")
            out_json = os.path.join(td, "out.json")
            with open(sv_path, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(sv_pkg)
            probe = (
                "import sys; sys.path.insert(0, %r)\n"
                "import cli, fo4_state, delay_calc\n"
                "res = {}\n"
                "orig = cli.calculate_tree_delay\n"
                "def spy(*a, **kw):\n"
                "    sm = delay_calc._safe_param_map()\n"
                "    np = fo4_state._NONPARAM_LEAF_NAMES\n"
                "    for k in ('pv_unit_pv', 'pv_pkg_fe', 'pv_pkg_pv', 'pv_pkg_lv', 'P_SAFE_PKG'):\n"
                "        res[k] = (k in np, k in sm)\n"
                "    cli.calculate_tree_delay = orig\n"
                "    return orig(*a, **kw)\n"
                "cli.calculate_tree_delay = spy\n"
                "sys.argv = ['lde.py', '--top', 'm_r11_pkg', '--terminal-only', '--no-report', '--format', 'json', '-o', %r, %r]\n"
                "try: cli.main()\n"
                "except SystemExit: pass\n"
                "assert res['pv_unit_pv'] == (True, False), res\n"
                "assert res['pv_pkg_fe'] == (True, False), res\n"
                "assert res['pv_pkg_pv'] == (True, False), res\n"
                "assert res['pv_pkg_lv'] == (True, False), res\n"
                "assert res['P_SAFE_PKG'] == (False, True), res\n"
            ) % (SRC, out_json, sv_path)
            sp = subprocess.run([sys.executable, "-B", "-c", probe], cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(sp.returncode, 0, sp.stdout + sp.stderr)

    def test_15_verifier_round12_keep_regressions(self):
        # KEEP #1 + NOTE #1/#2/#3: GenericClassDef (#(4) and #(8)), ClassProperty.initializer,
        # let port, and built-in class method synthetic arg `state` positive control.
        sv_gc = """
`default_nettype none
module m_other;
  localparam int pv_gc_pv = 0;
  localparam int pv_gc_xor = 0;
  localparam int pv_gc_spec8_pv = 0;
  localparam int pv_mod_gc_pv = 0;
  localparam int pv_cp_ini = 0;
  localparam int let_arg = 0;
endmodule
package pkg_gc;
  typedef struct packed { logic [3:0] hi; logic [3:0] lo; } st_t;
  localparam st_t LP_S = 8'd0;
  class C_plain;
    static logic [3:0] cp_ini = LP_S matches '{hi: .pv_cp_ini, lo: 4'd1} ? pv_cp_ini : 4'd0;
    static function automatic logic [3:0] ref_mul(input st_t s, input logic [3:0] a, b);
      return s matches '{hi: .pv_ref_m, lo: 4'd1} ? (a * pv_ref_m) ^ b : b;
    endfunction
    static function automatic logic [3:0] ref_xor(input st_t s, input logic [3:0] a, b);
      return s matches '{hi: .pv_ref_x, lo: 4'd1} ? (a ^ pv_ref_x ^ b) : b;
    endfunction
  endclass
  class C_gen #(parameter int W = 4);
    static function automatic logic [W-1:0] gf_mul(input st_t s, input logic [W-1:0] a, b);
      return s matches '{hi: .pv_gc_pv, lo: 4'd1} ? (a * pv_gc_pv) ^ b : b;
    endfunction
    static function automatic logic [W-1:0] gf_xor(input st_t s, input logic [W-1:0] a, b);
      return s matches '{hi: .pv_gc_xor, lo: 4'd1} ? (a ^ pv_gc_xor ^ b) : b;
    endfunction
    static function automatic logic [W-1:0] gf_s8(input st_t s, input logic [W-1:0] a, b);
      return s matches '{hi: .pv_gc_spec8_pv, lo: 4'd1} ? (a * pv_gc_spec8_pv) ^ b : b;
    endfunction
  endclass
endpackage
module m_r12_gc(
  input wire [3:0] a, b, input wire [7:0] a8, b8, input wire pkg_gc::st_t s,
  output wire [3:0] q_ref_mul, q_gc_mul, q_ref_xor, q_gc_xor, q_mod_gc, q_state_safe,
  output wire [7:0] q_gc_s8
);
  import pkg_gc::*;
  localparam int state = 4;
  let my_let(let_arg) = let_arg + 1;
  class GC_m #(parameter int W = 4);
    static function automatic logic [W-1:0] mf(input st_t ss, input logic [W-1:0] x, y);
      return ss matches '{hi: .pv_mod_gc_pv, lo: 4'd1} ? (x * pv_mod_gc_pv) ^ y : y;
    endfunction
  endclass
  assign q_ref_mul    = pkg_gc::C_plain::ref_mul(s, a, b);
  assign q_gc_mul     = pkg_gc::C_gen#(4)::gf_mul(s, a, b);
  assign q_ref_xor    = pkg_gc::C_plain::ref_xor(s, a, b);
  assign q_gc_xor     = pkg_gc::C_gen#(4)::gf_xor(s, a, b);
  assign q_gc_s8      = pkg_gc::C_gen#(8)::gf_s8(s, a8, b8);
  assign q_mod_gc     = GC_m#(4)::mf(s, a, b);
  assign q_state_safe = ~(a * state);
endmodule
`default_nettype wire
"""
        p, d = _run_lde(sv_gc, "m_r12_gc")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_rm = _path_by_ep(d, "m_r12_gc.q_ref_mul")
        p_gm = _path_by_ep(d, "m_r12_gc.q_gc_mul")
        p_mm = _path_by_ep(d, "m_r12_gc.q_mod_gc")
        p_s8 = _path_by_ep(d, "m_r12_gc.q_gc_s8")
        p_rx = _path_by_ep(d, "m_r12_gc.q_ref_xor")
        p_gx = _path_by_ep(d, "m_r12_gc.q_gc_xor")
        p_st = _path_by_ep(d, "m_r12_gc.q_state_safe")
        self.assertEqual(p_rm["comb_fo4"], 11.3, p_rm)
        self.assertEqual(p_gm["comb_fo4"], 11.3, p_gm)
        self.assertEqual(p_mm["comb_fo4"], 11.3, p_mm)
        self.assertEqual(p_s8["comb_fo4"], 15.3, p_s8)
        self.assertEqual(p_rx["comb_fo4"], 4.9, p_rx)
        self.assertEqual(p_gx["comb_fo4"], 4.9, p_gx)
        for ep, pe in (("q_gc_mul", p_gm), ("q_mod_gc", p_mm), ("q_gc_s8", p_s8)):
            self.assertFalse(any(s["signal"] == "[mul-0]" for s in pe["stages"]), (ep, pe))
        self.assertFalse(any("GF2-Xor" in s["operator"] for s in p_gx["stages"]), p_gx)
        self.assertTrue(any(s["operator"] == "MulPow2 (const)" for s in p_st["stages"]), p_st)

        with tempfile.TemporaryDirectory(prefix="lde_p3b_r12_") as td:
            sv_path = os.path.join(td, "m_r12_gc.sv")
            out_json = os.path.join(td, "out.json")
            with open(sv_path, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(sv_gc)
            probe = (
                "import sys; sys.path.insert(0, %r)\n"
                "import cli, fo4_state, delay_calc\n"
                "res = {}\n"
                "orig = cli.calculate_tree_delay\n"
                "def spy(*a, **kw):\n"
                "    sm = delay_calc._safe_param_map()\n"
                "    np = fo4_state._NONPARAM_LEAF_NAMES\n"
                "    for k in ('pv_gc_pv', 'pv_gc_xor', 'pv_gc_spec8_pv', 'pv_mod_gc_pv', 'pv_cp_ini', 'let_arg', 'state'):\n"
                "        res[k] = (k in np, k in sm)\n"
                "    cli.calculate_tree_delay = orig\n"
                "    return orig(*a, **kw)\n"
                "cli.calculate_tree_delay = spy\n"
                "sys.argv = ['lde.py', '--top', 'm_r12_gc', '--terminal-only', '--no-report', '--format', 'json', '-o', %r, %r]\n"
                "try: cli.main()\n"
                "except SystemExit: pass\n"
                "for k in ('pv_gc_pv', 'pv_gc_xor', 'pv_gc_spec8_pv', 'pv_mod_gc_pv', 'pv_cp_ini', 'let_arg'):\n"
                "    assert res[k] == (True, False), (k, res)\n"
                "assert res['state'] == (False, True), res\n"
            ) % (SRC, out_json, sv_path)
            sp = subprocess.run([sys.executable, "-B", "-c", probe], cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(sp.returncode, 0, sp.stdout + sp.stderr)

    def test_16_verifier_round13_keep_regressions(self):
        # KEEP #1 + NOTE #1/#3: array-locator/reduction explicit and implicit `item`
        # `with` iterators in always_comb, functions, packages, GenericClassDef,
        # nested `with`, keyword methods, and escaped identifiers must enter
        # _NONPARAM_LEAF_NAMES, while explicit-only iterators leave `localparam int item`
        # foldable.
        sv_iter = r"""
`default_nettype none
module m_other;
  localparam int pv_it = 0;
  localparam int pv_it_xor = 0;
  localparam int item = 0;
  localparam int pv_kx = 0;
  localparam int pv_row = 0;
  localparam int pv_col = 0;
  localparam int pv_fn_it = 0;
  localparam int pv_pkg_it = 0;
  localparam int pv_gc_it = 0;
  localparam int pv_esc_it = 0;
  localparam int pv_esc_uncalled = 0;
endmodule
package pkg_r13;
  function automatic logic [3:0] fn_it(input logic [3:0] x, y);
    logic [3:0] pa [2];
    pa[0] = x;
    pa[1] = y;
    return pa.sum(pv_pkg_it) with ((x * pv_pkg_it) ^ y);
  endfunction
  class C_it #(parameter int W = 4);
    static function automatic logic [W-1:0] gf_it(input logic [W-1:0] x, y);
      logic [W-1:0] ga [2];
      ga[0] = x;
      ga[1] = y;
      return ga.sum(pv_gc_it) with ((x * pv_gc_it) ^ y);
    endfunction
  endclass
endpackage
module m_r13_iter(
  input  wire  [3:0] a, b,
  output logic [3:0] q_it, q_it_ref, q_it_xor, q_it_xor_ref,
  output logic [3:0] q_item, q_item_p, q_kx, q_nest, q_esc_it,
  output wire  [3:0] q_fn, q_pkg, q_gc
);
  logic [3:0] arr [2];
  logic [3:0] arr2d [2][2];
  function automatic logic [3:0] f_it(input logic [3:0] x, y);
    logic [3:0] fa [2];
    fa[0] = x;
    fa[1] = y;
    return fa.sum(pv_fn_it) with ((x * pv_fn_it) ^ y);
  endfunction
  function automatic logic [3:0] f_uncalled(input logic [3:0] x);
    logic [3:0] \pv_esc_uncalled ;
    \pv_esc_uncalled = x;
    return \pv_esc_uncalled ;
  endfunction
  always_comb begin
    arr[0] = a;
    arr[1] = b;
    arr2d[0][0] = a;
    arr2d[0][1] = b;
    arr2d[1][0] = b;
    arr2d[1][1] = a;
    q_it         = arr.sum(pv_it) with ((a * pv_it) ^ b);
    q_it_ref     = arr.sum(pv_ok) with ((a * pv_ok) ^ b);
    q_it_xor     = arr.sum(pv_it_xor) with (a ^ pv_it_xor ^ b);
    q_it_xor_ref = arr.sum(pv_xok) with (a ^ pv_xok ^ b);
    q_item       = arr.sum with ((a * item) ^ b);
    q_item_p     = arr.sum() with ((a * item) ^ b);
    q_kx         = arr.xor(pv_kx) with ((a * pv_kx) ^ b);
    q_nest       = arr2d.sum(pv_row) with (pv_row.sum(pv_col) with ((a * pv_col) ^ b));
    q_esc_it     = arr.sum(\pv_esc_it ) with ((a * \pv_esc_it ) ^ b);
  end
  assign q_fn  = f_it(a, b);
  assign q_pkg = pkg_r13::fn_it(a, b);
  assign q_gc  = pkg_r13::C_it#(4)::gf_it(a, b);
endmodule
`default_nettype wire
"""
        p, d = _run_lde(sv_iter, "m_r13_iter")
        self.assertEqual(p.returncode, 0, p.stderr)
        p_ref = _path_by_ep(d, "m_r13_iter.q_it_ref")
        self.assertEqual(p_ref["comb_fo4"], 9.6, p_ref)
        for ep in (
            "m_r13_iter.q_it",
            "m_r13_iter.q_item",
            "m_r13_iter.q_item_p",
            "m_r13_iter.q_kx",
            "m_r13_iter.q_nest",
            "m_r13_iter.q_esc_it",
        ):
            pe = _path_by_ep(d, ep)
            self.assertEqual(pe["comb_fo4"], 9.6, (ep, pe))
            self.assertFalse(any(s["signal"] == "[mul-0]" for s in pe["stages"]), (ep, pe))
        p_x = _path_by_ep(d, "m_r13_iter.q_it_xor")
        p_xr = _path_by_ep(d, "m_r13_iter.q_it_xor_ref")
        self.assertEqual(p_x["comb_fo4"], 3.2, p_x)
        self.assertEqual(p_x["comb_fo4"], p_xr["comb_fo4"], (p_x, p_xr))
        self.assertFalse(any("GF2-Xor" in s["operator"] for s in p_x["stages"]), p_x)

        keys_iter = (
            "pv_it", "pv_it_xor", "item", "pv_kx", "pv_row", "pv_col",
            "pv_fn_it", "pv_pkg_it", "pv_gc_it", "pv_esc_it", "pv_esc_uncalled",
        )
        with tempfile.TemporaryDirectory(prefix="lde_p3b_r13_") as td:
            sv_path = os.path.join(td, "m_r13_iter.sv")
            out_json = os.path.join(td, "out.json")
            with open(sv_path, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(sv_iter)
            probe = (
                "import sys; sys.path.insert(0, %r)\n"
                "import cli, fo4_state, delay_calc\n"
                "res = {}\n"
                "orig = cli.calculate_tree_delay\n"
                "def spy(*a, **kw):\n"
                "    sm = delay_calc._safe_param_map()\n"
                "    np = fo4_state._NONPARAM_LEAF_NAMES\n"
                "    for k in %r:\n"
                "        res[k] = (k in np, k in sm)\n"
                "    cli.calculate_tree_delay = orig\n"
                "    return orig(*a, **kw)\n"
                "cli.calculate_tree_delay = spy\n"
                "sys.argv = ['lde.py', '--top', 'm_r13_iter', '--terminal-only', '--no-report', '--format', 'json', '-o', %r, %r]\n"
                "try: cli.main()\n"
                "except SystemExit: pass\n"
                "for k in %r:\n"
                "    assert res[k] == (True, False), (k, res)\n"
            ) % (SRC, keys_iter, out_json, sv_path, keys_iter)
            sp = subprocess.run([sys.executable, "-B", "-c", probe], cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(sp.returncode, 0, sp.stdout + sp.stderr)

        sv_item_safe = """
`default_nettype none
module m_r13_item_safe(
  input  wire  [3:0] a, b,
  output logic [3:0] q_exp,
  output wire  [3:0] q_safe
);
  localparam int item = 4;
  logic [3:0] arr [2];
  always_comb begin
    arr[0] = a;
    arr[1] = b;
    q_exp = arr.sum(pv_exp) with ((a * pv_exp) ^ b);
  end
  assign q_safe = ~(a * item);
endmodule
`default_nettype wire
"""
        p2, d2 = _run_lde(sv_item_safe, "m_r13_item_safe")
        self.assertEqual(p2.returncode, 0, p2.stderr)
        p_safe = _path_by_ep(d2, "m_r13_item_safe.q_safe")
        self.assertTrue(any(s["operator"] == "MulPow2 (const)" for s in p_safe["stages"]), p_safe)
        with tempfile.TemporaryDirectory(prefix="lde_p3b_r13_safe_") as td:
            sv_path = os.path.join(td, "m_r13_item_safe.sv")
            out_json = os.path.join(td, "out.json")
            with open(sv_path, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(sv_item_safe)
            probe = (
                "import sys; sys.path.insert(0, %r)\n"
                "import cli, fo4_state, delay_calc\n"
                "res = {}\n"
                "orig = cli.calculate_tree_delay\n"
                "def spy(*a, **kw):\n"
                "    sm = delay_calc._safe_param_map()\n"
                "    np = fo4_state._NONPARAM_LEAF_NAMES\n"
                "    for k in ('item', 'pv_exp'):\n"
                "        res[k] = (k in np, k in sm)\n"
                "    cli.calculate_tree_delay = orig\n"
                "    return orig(*a, **kw)\n"
                "cli.calculate_tree_delay = spy\n"
                "sys.argv = ['lde.py', '--top', 'm_r13_item_safe', '--terminal-only', '--no-report', '--format', 'json', '-o', %r, %r]\n"
                "try: cli.main()\n"
                "except SystemExit: pass\n"
                "assert res['item'] == (False, True), res\n"
                "assert res['pv_exp'] == (True, False), res\n"
            ) % (SRC, out_json, sv_path)
            sp = subprocess.run([sys.executable, "-B", "-c", probe], cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(sp.returncode, 0, sp.stdout + sp.stderr)


def _run_lde_with_env(sv_text, top, extra_env):
    import json
    with tempfile.TemporaryDirectory(prefix=f"lde_p3b_{top}_") as tmpdir:
        sv_path = os.path.join(tmpdir, f"{top}.sv")
        out_json = os.path.join(tmpdir, f"{top}.json")
        with open(sv_path, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(sv_text)
        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        env.update(extra_env)
        cmd = [
            sys.executable, "-B", os.path.join(SRC, "lde.py"),
            "--top", top, "--terminal-only", "--no-report",
            "--format", "json", "-o", out_json, sv_path,
        ]
        proc = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True)
        payload = None
        if proc.returncode == 0 and os.path.isfile(out_json):
            with open(out_json, "r", encoding="utf-8") as fh:
                payload = json.load(fh)
        return proc, payload


if __name__ == "__main__":
    unittest.main(verbosity=2)
