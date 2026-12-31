#!/usr/bin/env python3
"""Wave 2A frontend semantics, SV micro-fixtures, Yosys equiv, and Verilator cross-checks."""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
LDE = os.path.join(SRC, "lde.py")
if SRC not in sys.path:
    sys.path.insert(0, SRC)

import const_eval  # noqa: E402
import pyslang  # noqa: E402
import type_algebra  # noqa: E402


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
    # Unwrap outer ParenthesizedExpression added by harness.
    if expr.get("kind") == "ParenthesizedExpression":
        expr = expr.get("expression") or expr.get("expr") or expr
    return expr


def _run_lde(sv_text, top, extra_args=()):
    """Write sv_text to temp dir, run lde.py --format json, return (proc, json_dict_or_none)."""
    with tempfile.TemporaryDirectory(prefix=f"lde_p2a_{top}_") as tmpdir:
        sv_path = os.path.join(tmpdir, f"{top}.sv")
        out_json = os.path.join(tmpdir, f"{top}.json")
        with open(sv_path, "w", encoding="utf-8") as fh:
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
        data = None
        if proc.returncode == 0 and os.path.isfile(out_json):
            with open(out_json, "r", encoding="utf-8") as fh:
                data = json.load(fh)
        return proc, data


class Phase2AFrontendTest(unittest.TestCase):
    def test_01_const_eval_trunc_div_mod_and_sysfuncs(self):
        # IEEE 1800 truncating / and % (NOT Python floor division).
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("-7 / 2")), -3)
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("-7 % 2")), -1)
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("7 / -2")), -3)
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("7 % -2")), 1)
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("-7 / -2")), 3)
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("-7 % -2")), -1)

        # Bounded power and overflow guard (fail-closed -> None).
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("2 ** 5")), 32)
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("3 ** 4")), 81)
        self.assertIsNone(const_eval._eval_const_int(_sv_expr_json("2 ** 100")))
        self.assertIsNone(const_eval._eval_const_int(_sv_expr_json("2 ** -1")))

        # SignedCastExpression & system functions.
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("unsigned'(5)")), 5)
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("signed'(-3)")), -3)
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("$clog2(32)")), 5)
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("$clog2(33)")), 6)
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("$clog2(1)")), 0)
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("$countones(8'b1011_0010)")), 4)
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("$onehot(8'b0001_0000)")), 1)
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("$onehot(8'b0000_0000)")), 0)
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("$onehot0(8'b0000_0000)")), 1)
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("$onehot0(8'b0001_0010)")), 0)
        self.assertEqual(
            const_eval._eval_const_int(_sv_expr_json("$bits(my_t)"), {"__bits__my_t": 38}),
            38,
        )
        self.assertIsNone(const_eval._eval_const_int(_sv_expr_json("$bits(unknown_t)"), {}))

        # Unsized fill `'1` detector (must NOT collapse to plain integer 1).
        self.assertTrue(const_eval.is_unsized_fill_one(_sv_expr_json("'1")))
        self.assertFalse(const_eval.is_unsized_fill_one(_sv_expr_json("'0")))
        self.assertFalse(const_eval.is_unsized_fill_one(_sv_expr_json("1'b1")))

        # _r3_eval also uses truncating division.
        self.assertEqual(const_eval._r3_eval("-7 / 2", {}), -3)

    def test_02_type_algebra_signedness_and_intervals(self):
        S = type_algebra.Signedness
        infer = type_algebra.infer_signedness

        # Literal signedness.
        self.assertIs(infer(_sv_expr_json("42")), S.SIGNED)
        self.assertIs(infer(_sv_expr_json("8'd42")), S.UNSIGNED)
        self.assertIs(infer(_sv_expr_json("8'sd42")), S.SIGNED)

        # IEEE 1800 sec 11.8.1 unsigned-forcing constructs.
        self.assertIs(infer(_sv_expr_json("{a, b}"), signed_lookup=lambda _: S.SIGNED), S.UNSIGNED)
        self.assertIs(infer(_sv_expr_json("!a"), signed_lookup=lambda _: S.SIGNED), S.UNSIGNED)
        self.assertIs(infer(_sv_expr_json("|a"), signed_lookup=lambda _: S.SIGNED), S.UNSIGNED)
        self.assertIs(infer(_sv_expr_json("a < b"), signed_lookup=lambda _: S.SIGNED), S.UNSIGNED)
        self.assertIs(infer(_sv_expr_json("a[3:0]"), signed_lookup=lambda _: S.SIGNED), S.UNSIGNED)

        # Binary mixing rules & UNKNOWN fail-closed.
        both_s = infer(_sv_expr_json("a + b"), signed_lookup=lambda _: S.SIGNED)
        self.assertIs(both_s, S.SIGNED)
        mixed = infer(
            _sv_expr_json("a + b"),
            signed_lookup=lambda n: S.SIGNED if "identifier" in n and n["identifier"]["text"] == "a" else S.UNSIGNED,
        )
        self.assertIs(mixed, S.UNSIGNED)
        self.assertIs(infer(_sv_expr_json("a + b")), S.UNKNOWN)

        # Size cast vs Type cast disambiguation via type_lookup (sec 6.24.1).
        def tlookup(name):
            if name == "W_SZ":
                return ("size", None)
            if name == "u_t":
                return ("type", S.UNSIGNED)
            if name == "s_t":
                return ("type", S.SIGNED)
            return None

        self.assertIs(
            infer(_sv_expr_json("W_SZ'(a)"), type_lookup=tlookup, signed_lookup=lambda _: S.SIGNED),
            S.SIGNED,
        )
        self.assertIs(
            infer(_sv_expr_json("u_t'(a)"), type_lookup=tlookup, signed_lookup=lambda _: S.SIGNED),
            S.UNSIGNED,
        )
        self.assertIs(
            infer(_sv_expr_json("s_t'(a)"), type_lookup=tlookup, signed_lookup=lambda _: S.UNSIGNED),
            S.SIGNED,
        )
        # Unknown cast name must fail closed to UNKNOWN.
        self.assertIs(
            infer(_sv_expr_json("mystery_t'(a)"), type_lookup=tlookup, signed_lookup=lambda _: S.SIGNED),
            S.UNKNOWN,
        )

        # SignedCastExpression.
        self.assertIs(infer(_sv_expr_json("signed'(a)"), signed_lookup=lambda _: S.UNSIGNED), S.SIGNED)
        self.assertIs(infer(_sv_expr_json("unsigned'(a)"), signed_lookup=lambda _: S.SIGNED), S.UNSIGNED)

        # Interval helpers and boundary counterexamples.
        iv_u4 = type_algebra.interval_from_width(4, S.UNSIGNED)
        self.assertEqual(iv_u4, type_algebra.Interval(0, 15, S.UNSIGNED))
        self.assertEqual(type_algebra.interval_from_width(4, S.SIGNED), type_algebra.Interval(-8, 7, S.SIGNED))
        self.assertIsNone(type_algebra.interval_from_width(4, S.UNKNOWN))
        self.assertIsNone(type_algebra.interval_from_width(0, S.UNSIGNED))

        # X < 2*C proof boundary.
        self.assertTrue(type_algebra.can_simplify_unsigned_div_mod(type_algebra.Interval(0, 19, S.UNSIGNED), 10))
        self.assertFalse(type_algebra.can_simplify_unsigned_div_mod(type_algebra.Interval(0, 20, S.UNSIGNED), 10))
        self.assertFalse(type_algebra.can_simplify_unsigned_div_mod(type_algebra.Interval(0, 5, S.SIGNED), 10))

        # High slice provably zero.
        self.assertTrue(type_algebra.is_high_slice_provably_zero(type_algebra.Interval(0, 15, S.UNSIGNED), 4))
        self.assertFalse(type_algebra.is_high_slice_provably_zero(type_algebra.Interval(0, 16, S.UNSIGNED), 4))

        # Unsigned (X + C1) <op> C2 counterexample: W=4, X in [0, 3], C1=3, C2=2 -> NEVER wraps (3+3=6 < 16).
        # Mathematical threshold C2 - C1 = -1 -> X < -1 is ALWAYS False, X >= -1 is ALWAYS True.
        iv_0_3 = type_algebra.Interval(0, 3, S.UNSIGNED)
        self.assertEqual(type_algebra.fold_unsigned_add_cmp(iv_0_3, 3, 2, 4, "<"), ("const", False))
        self.assertEqual(type_algebra.fold_unsigned_add_cmp(iv_0_3, 3, 2, 4, "<="), ("const", False))
        self.assertEqual(type_algebra.fold_unsigned_add_cmp(iv_0_3, 3, 2, 4, "=="), ("const", False))
        self.assertEqual(type_algebra.fold_unsigned_add_cmp(iv_0_3, 3, 2, 4, ">="), ("const", True))
        self.assertEqual(type_algebra.fold_unsigned_add_cmp(iv_0_3, 3, 2, 4, "!="), ("const", True))
        # Safe subtraction case: (X + 3) < 5 -> X < 2.
        self.assertEqual(type_algebra.fold_unsigned_add_cmp(iv_0_3, 3, 5, 4, "<"), ("cmp", 2))
        # Potential overflow MUST fail closed: W=4, X in [0, 15], C1=3 -> 15+3=18 >= 16.
        self.assertIsNone(type_algebra.fold_unsigned_add_cmp(iv_u4, 3, 2, 4, "<"))

    def test_03_sv_power_signedcast_bits_and_for_inc(self):
        # (a) 2**s lowers to Pow2Shift (zero [B3-POWER] warning).
        sv_pow2 = (
            "module m_pow2(input logic clk, input logic rst_n, input logic [2:0] s, output logic [7:0] q);\n"
            "  logic [7:0] d;\n"
            "  assign d = 8'(2 ** s);\n"
            "  always_ff @(posedge clk or negedge rst_n) if (!rst_n) q <= '0; else q <= d;\n"
            "endmodule\n"
        )
        p, data = _run_lde(sv_pow2, "m_pow2")
        self.assertEqual(p.returncode, 0, p.stderr)
        ops = [st["operator"] for st in data["paths"][0]["stages"]]
        self.assertIn("Pow2Shift", ops)
        self.assertNotIn("[B3-POWER]", p.stdout + p.stderr)

        # (b) General a**b emits non-fatal [B3-POWER] warning and bills PowerFallback.
        sv_pow_gen = (
            "module m_powg(input logic clk, input logic rst_n, input logic [3:0] a, b, output logic [7:0] q);\n"
            "  logic [7:0] d;\n"
            "  assign d = 8'(a ** b);\n"
            "  always_ff @(posedge clk or negedge rst_n) if (!rst_n) q <= '0; else q <= d;\n"
            "endmodule\n"
        )
        p, data = _run_lde(sv_pow_gen, "m_powg")
        self.assertEqual(p.returncode, 0, p.stderr)
        ops = [st["operator"] for st in data["paths"][0]["stages"]]
        self.assertIn("PowerFallback", ops)
        self.assertIn("[B3-POWER]", p.stdout + p.stderr)

        # (c) SignedCastExpression + $bits(localparam type) + idx++ in unrolled for loop.
        # Note: AnsiPortList comma-continuation (`input vec_t a, b`) is tracked for Wave 2B.
        sv_bits_inc = (
            "module m_bits_inc #(\n"
            "  parameter int W = 4,\n"
            "  localparam type vec_t = logic [W-1:0]\n"
            ") (input logic clk, input logic rst_n, input vec_t a, input vec_t b, output vec_t q);\n"
            "  vec_t d;\n"
            "  always_comb begin : b_copy\n"
            "    automatic int unsigned idx = 0;\n"
            "    d = '0;\n"
            "    for (int unsigned i = 0; i < unsigned'($bits(vec_t)); i++) begin\n"
            "      d[i] = a[idx] ^ b[idx];\n"
            "      idx++;\n"
            "    end\n"
            "  end\n"
            "  always_ff @(posedge clk or negedge rst_n) if (!rst_n) q <= '0; else q <= d;\n"
            "endmodule\n"
        )
        p, data = _run_lde(sv_bits_inc, "m_bits_inc")
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertTrue(
            data["paths"][0]["startpoint"].startswith("m_bits_inc."),
            data["paths"][0]["startpoint"],
        )
        self.assertIn(data["paths"][0]["startpoint"], ("m_bits_inc.a", "m_bits_inc.b", "m_bits_inc.a[0]", "m_bits_inc.b[0]"))
        self.assertNotIn("MISS-TRUNCATION", p.stdout + p.stderr)
        self.assertIn("truncation=0", p.stdout + p.stderr)
        self.assertIn("loop-cut stage creations (walk): 0; LoopBreak-START reported paths: 0", p.stdout + p.stderr)

    def test_04_sv_vec_copy_xor_init_and_genvar_ifgen(self):
        # (a) Whole-vector default copy + per-element base-0-init XOR reduction (zero LoopBreak).
        sv_xor = (
            "module m_xor_vec(input logic clk, input logic rst_n, input logic [7:0] a, output logic [7:0] q);\n"
            "  logic [3:0] par;\n"
            "  logic [7:0] out_w;\n"
            "  always_comb begin\n"
            "    par = 0;\n"
            "    for (int unsigned i = 0; i < 4; i++) begin\n"
            "      for (int unsigned j = 0; j < 8; j++) begin\n"
            "        if (((i + j) & 1) == 0) par[i] = par[i] ^ a[j];\n"
            "      end\n"
            "    end\n"
            "  end\n"
            "  always_comb begin\n"
            "    out_w = a;\n"
            "    for (int unsigned i = 0; i < 4; i++) out_w[i] = par[i];\n"
            "  end\n"
            "  always_ff @(posedge clk or negedge rst_n) if (!rst_n) q <= '0; else q <= out_w;\n"
            "endmodule\n"
        )
        p, data = _run_lde(sv_xor, "m_xor_vec")
        self.assertEqual(p.returncode, 0, p.stderr)
        ops = [st["operator"] for st in data["paths"][0]["stages"]]
        self.assertNotIn("LoopBreak", ops)
        self.assertTrue(any("Tree Xor" in op for op in ops), f"Expected Tree Xor in {ops}")
        self.assertTrue(
            data["paths"][0]["startpoint"].startswith("m_xor_vec.a"),
            data["paths"][0]["startpoint"],
        )

        # (b) Genvar-folded IfGenerate inside LoopGenerate using derived localparam $clog2(W).
        # Note: bare-IfGenerate-free per-psig unrolling (cc_rr_arb_tree.sv:218) is tracked for Wave 2B.
        sv_gen = (
            "module m_gen_sub #(parameter int unsigned W = 2) (\n"
            "  input logic [W-1:0] x, output logic y\n"
            ");\n"
            "  if (W <= 1) begin : g_deg\n"
            "    assign y = x[0];\n"
            "  end else begin : g_tree\n"
            "    localparam int unsigned L = $clog2(W);\n"
            "    logic [2**L-1:0] t;\n"
            "    for (genvar lv = 0; unsigned'(lv) < L; lv++) begin : g_lv\n"
            "      if (unsigned'(lv) == L - 1) begin : g_last\n"
            "        for (genvar k = 0; k < 2**lv; k++) begin : g_k\n"
            "          assign t[2**lv - 1 + k] = x[k*2] | x[k*2 + 1];\n"
            "        end\n"
            "      end else begin : g_mid\n"
            "        for (genvar k = 0; k < 2**lv; k++) begin : g_k\n"
            "          assign t[2**lv - 1 + k] = t[2**(lv+1)-1+k*2] | t[2**(lv+1)-1+k*2+1];\n"
            "        end\n"
            "      end\n"
            "    end\n"
            "    assign y = t[0];\n"
            "  end\n"
            "endmodule\n"
            "module m_gen_top(input logic clk, input logic rst_n, input logic [7:0] x, output logic q);\n"
            "  logic d;\n"
            "  m_gen_sub #(.W(8)) u_s(.x(x), .y(d));\n"
            "  always_ff @(posedge clk or negedge rst_n) if (!rst_n) q <= 1'b0; else q <= d;\n"
            "endmodule\n"
        )
        p, data = _run_lde(sv_gen, "m_gen_top")
        self.assertEqual(p.returncode, 0, p.stderr)
        combined = p.stdout + p.stderr
        self.assertNotIn("MISS-TRUNCATION", combined)
        self.assertNotIn("NOSEL-MUX", combined)
        self.assertEqual(data["paths"][0]["startpoint"], "m_gen_top.x")
        or_count = sum(1 for st in data["paths"][0]["stages"] if st["operator"] == "Or")
        self.assertEqual(or_count, 3, f"Expected 3 tree Or levels for W=8, got {or_count}")

    @unittest.skipUnless(shutil.which("yosys"), "yosys not installed")
    def test_05_yosys_formal_equiv_multi_style(self):
        sv_gold = (
            "module eq_gold(input [3:0] a, b, input sel, output [3:0] y);\n"
            "  assign y = sel ? (a + b) : (a ^ b);\n"
            "endmodule\n"
        )
        sv_gate = (
            "module eq_gate(input [3:0] a, b, input sel, output reg [3:0] y);\n"
            "  always @(*) begin\n"
            "    if (sel) y = a + b;\n"
            "    else     y = a ^ b;\n"
            "  end\n"
            "endmodule\n"
        )
        with tempfile.TemporaryDirectory(prefix="lde_yosys_") as tmpdir:
            fg = os.path.join(tmpdir, "gold.v")
            fr = os.path.join(tmpdir, "gate.v")
            with open(fg, "w", encoding="utf-8") as fh:
                fh.write(sv_gold)
            with open(fr, "w", encoding="utf-8") as fh:
                fh.write(sv_gate)
            script = (
                f"read_verilog -sv {fg}; proc; opt; rename eq_gold gold; "
                f"read_verilog -sv {fr}; proc; opt; rename eq_gate gate; "
                "equiv_make gold gate equiv; "
                "equiv_simple; equiv_status -assert"
            )
            proc = subprocess.run(["yosys", "-q", "-p", script], capture_output=True, text=True)
            self.assertEqual(proc.returncode, 0, f"Yosys equiv failed:\n{proc.stdout}\n{proc.stderr}")

    @unittest.skipUnless(shutil.which("verilator"), "verilator not installed")
    def test_06_verilator_2state_semantic_crosscheck(self):
        sv_dut = (
            "module sv_sem_chk(\n"
            "  input  logic [1:0] x,\n"
            "  output logic signed [31:0] q_neg_pos,\n"
            "  output logic signed [31:0] r_neg_pos,\n"
            "  output logic signed [31:0] q_pos_neg,\n"
            "  output logic signed [31:0] r_pos_neg,\n"
            "  output logic               add_cmp_lt2\n"
            ");\n"
            "  assign q_neg_pos = (-7) / 2;\n"
            "  assign r_neg_pos = (-7) % 2;\n"
            "  assign q_pos_neg = 7 / (-2);\n"
            "  assign r_pos_neg = 7 % (-2);\n"
            "  assign add_cmp_lt2 = (({2'b00, x} + 4'd3) < 4'd2);\n"
            "endmodule\n"
        )
        cpp_tb = (
            '#include <cstdint>\n'
            '#include <cstdio>\n'
            '#include "Vsv_sem_chk.h"\n'
            'int main() {\n'
            '  Vsv_sem_chk dut;\n'
            '  for (int x = 0; x < 4; ++x) {\n'
            '    dut.x = x;\n'
            '    dut.eval();\n'
            '    if ((int32_t)dut.q_neg_pos != -3 || (int32_t)dut.r_neg_pos != -1) return 1;\n'
            '    if ((int32_t)dut.q_pos_neg != -3 || (int32_t)dut.r_pos_neg != 1) return 2;\n'
            '    if (dut.add_cmp_lt2 != 0) return 3;\n'
            '  }\n'
            '  std::printf("VERILATOR_2STATE_OK\\n");\n'
            '  return 0;\n'
            '}\n'
        )
        with tempfile.TemporaryDirectory(prefix="lde_veril_") as tmpdir:
            sv_path = os.path.join(tmpdir, "sv_sem_chk.sv")
            tb_path = os.path.join(tmpdir, "tb.cpp")
            with open(sv_path, "w", encoding="utf-8") as fh:
                fh.write(sv_dut)
            with open(tb_path, "w", encoding="utf-8") as fh:
                fh.write(cpp_tb)
            obj_dir = os.path.join(tmpdir, "obj")
            build = subprocess.run(
                [
                    "verilator",
                    "--cc",
                    "--exe",
                    "--build",
                    "-j",
                    "0",
                    "-Wall",
                    "--Mdir",
                    obj_dir,
                    sv_path,
                    tb_path,
                ],
                capture_output=True,
                text=True,
            )
            self.assertEqual(build.returncode, 0, f"Verilator build failed:\n{build.stdout}\n{build.stderr}")
            sim = subprocess.run([os.path.join(obj_dir, "Vsv_sem_chk")], capture_output=True, text=True)
            self.assertEqual(sim.returncode, 0, f"Verilator sim failed rc={sim.returncode}:\n{sim.stdout}\n{sim.stderr}")
            self.assertIn("VERILATOR_2STATE_OK", sim.stdout)

    def test_07_verifier_round1_keep_regressions(self):
        import ast_extract
        import fo4_state

        # KEEP #1: mutable tracked scalar `idx` must NOT be substituted into `idx++`;
        # verify on real cc_ecc_encode.sv via cli that data[2..37] map to 32 distinct data_i bits.
        probe_code = (
            f"import sys, json; sys.path.insert(0, {SRC!r}); import cli\n"
            "sys.argv = ['lde.py', '--top', 'wrap_cc_ecc_enc32', '--terminal-only', '--no-report',\n"
            "  '-DSYNTHESIS', '+incdir+tests/corpus/pulp_common_cells/include',\n"
            "  'tests/corpus/pulp_common_cells/src/cc_pkg.sv',\n"
            "  'tests/corpus/pulp_common_cells/src/cc_ecc_encode.sv',\n"
            "  'tests/corpus/pulp_common_cells/cc_wrappers.sv']\n"
            "orig = cli.build_hybrid_hierarchy; cap = {}\n"
            "def wb(*a, **kw):\n"
            "    r = orig(*a, **kw); cap['gsm'] = a[5]; return r\n"
            "cli.build_hybrid_hierarchy = wb\n"
            "cli.main()\n"
            "vals = [v['selectors'][0]['selector']['expr']['literal']['text'] "
            "for k, v in cap['gsm'].items() if k.startswith('wrap_cc_ecc_enc32.u_dut.data[')]\n"
            "assert len(vals) == 32 and len(set(vals)) == 32, f'Got {len(set(vals))}/{len(vals)}: {vals[:8]}'\n"
            "print('ECC_DISTINCT_OK')\n"
        )
        pr = subprocess.run([sys.executable, "-B", "-c", probe_code], cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(pr.returncode, 0, pr.stdout + pr.stderr)
        self.assertIn("ECC_DISTINCT_OK", pr.stdout)

        # KEEP #2: non-integer local declaration (`logic tmp;`) must NOT vanish inside a const-for block.
        sv_local_logic = (
            "module m_loc_logic(input logic clk, input logic rst_n, input logic [3:0] a, input logic [3:0] b, output logic [3:0] q);\n"
            "  logic [3:0] d;\n"
            "  always_comb begin : b_mix\n"
            "    automatic int unsigned idx = 0;\n"
            "    logic tmp;\n"
            "    tmp = a[0] & b[0];\n"
            "    d = '0;\n"
            "    for (int unsigned i = 0; i < 4; i++) begin\n"
            "      d[i] = tmp ^ a[idx];\n"
            "      idx++;\n"
            "    end\n"
            "  end\n"
            "  always_ff @(posedge clk or negedge rst_n) if (!rst_n) q <= '0; else q <= d;\n"
            "endmodule\n"
        )
        pl, dl = _run_lde(sv_local_logic, "m_loc_logic")
        self.assertEqual(pl.returncode, 0, pl.stderr)
        self.assertNotIn("MISS-TRUNCATION", pl.stdout + pl.stderr)
        ops = [st["operator"] for st in dl["paths"][0]["stages"]]
        self.assertIn("And", ops)
        self.assertIn("Xor", ops)

        # KEEP #3: width-dependent const_eval ops fail closed; signed based literals sign-extend.
        self.assertIsNone(const_eval._eval_const_int(_sv_expr_json("&4'b1111")))
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("&4'b0000")), 0)
        self.assertIsNone(const_eval._eval_const_int(_sv_expr_json("~4'b0000")))
        self.assertIsNone(const_eval._eval_const_int(_sv_expr_json("unsigned'(-1)")))
        self.assertIsNone(const_eval._eval_const_int(_sv_expr_json("-1 >> 1")))
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("-4 >>> 1")), -2)
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("8'sd255")), -1)
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("8'sd5")), 5)

        # KEEP #4: pyslang 11.0.0 emits 'Comma' tokens in calls and concatenations.
        self.assertEqual(len(const_eval._extract_invocation_args(_sv_expr_json("foo(1, 2)"))), 2)
        iv = type_algebra.eval_interval(
            _sv_expr_json("{2'b00, a}"),
            width_lookup=lambda _: 4,
            signed_lookup=lambda _: type_algebra.Signedness.UNSIGNED,
        )
        self.assertEqual(iv, type_algebra.Interval(0, 15, type_algebra.Signedness.UNSIGNED))

        # KEEP #5: base='1 (non-zero) OR-reduction must NOT unwrap its first branch.
        sv_or1 = (
            "module m_or1(input logic clk, input logic rst_n, input logic [3:0] a, output logic [1:0] q);\n"
            "  logic [1:0] acc;\n"
            "  always_comb begin\n"
            "    acc = '1;\n"
            "    for (int unsigned i = 0; i < 4; i++) begin\n"
            "      acc[0] = acc[0] | a[i];\n"
            "    end\n"
            "  end\n"
            "  always_ff @(posedge clk or negedge rst_n) if (!rst_n) q <= '0; else q <= acc;\n"
            "endmodule\n"
        )
        po, _ = _run_lde(sv_or1, "m_or1")
        self.assertEqual(po.returncode, 0, po.stderr)
        # Non-zero '1 init must NOT silently turn into a 0-init unwrapped reduction (LoopBreak stays visible).
        self.assertIn("loop-cut stage creations (walk):", po.stdout + po.stderr)
        self.assertNotIn("loop-cut stage creations (walk): 0;", po.stdout + po.stderr)

        # KEEP #6: compound assign (`idx += 2`) inside runtime branch poisons scalar_env.
        sv_cmpd = (
            "module m_cmpd(input logic sel, input logic [3:0] a);\n"
            "  always_comb begin\n"
            "    automatic int unsigned idx = 0;\n"
            "    if (sel) idx += 2;\n"
            "    for (int unsigned i = 0; i < 1; i++) begin\n"
            "      if (idx == 0) ;\n"
            "    end\n"
            "  end\n"
            "endmodule\n"
        )
        t = pyslang.syntax.SyntaxTree.fromText(sv_cmpd)
        doc = json.loads(t.root.to_json())
        senv = {"idx": 0}
        ast_extract._poison_modified_scalars(doc, senv)
        self.assertIsNone(senv["idx"])

        # KEEP #7: GenerateBlock TypeAlias `$bits(gb_t)` must be collected by _collect_elab_type_bits.
        sv_gb_bits = (
            "module m_gb_bits #(parameter bit EN = 1'b1) (\n"
            "  input logic clk, input logic rst_n, input logic [5:0] a, output logic [5:0] q\n"
            ");\n"
            "  logic [5:0] d;\n"
            "  if (EN) begin : g_en\n"
            "    localparam type gb_t = logic [5:0];\n"
            "    always_comb begin : b_g\n"
            "      automatic int unsigned idx = 0;\n"
            "      d = '0;\n"
            "      for (int unsigned i = 0; i < unsigned'($bits(gb_t)); i++) begin\n"
            "        d[i] = a[idx] ^ ~a[5 - idx];\n"
            "        idx++;\n"
            "      end\n"
            "    end\n"
            "  end\n"
            "  always_ff @(posedge clk or negedge rst_n) if (!rst_n) q <= '0; else q <= d;\n"
            "endmodule\n"
        )
        pg, dg = _run_lde(sv_gb_bits, "m_gb_bits")
        self.assertEqual(pg.returncode, 0, pg.stderr)
        combined_g = pg.stdout + pg.stderr
        self.assertIn("truncation=0", combined_g)
        ops_g = [st["operator"] for st in dg["paths"][0]["stages"]]
        self.assertIn("Xor", ops_g)
        self.assertIn("Unary Not", ops_g)
        for bit in range(6):
            self.assertIn(f"m_gb_bits.a[{bit}]", combined_g)
        self.assertTrue(fo4_state._UNROLL_CAP > 0)

        # Round-2 KEEP #1/#2: CaseStatement, unresolvable for, embedded idx++, and idx[0] writes poison idx.
        for label, body_stmt in (
            ("case", "case (sel) 1'b0: idx = 2; 1'b1: idx = 3; endcase"),
            ("unres_for", "for (int unsigned k = 0; k < n; k++) idx++;"),
            ("emb_inc", "y[0] = a[idx++];"),
            ("bit_write", "idx[0] = 1'b1;"),
        ):
            sv_p = (
                "module m_p(input logic sel, input int unsigned n, input logic [3:0] a, output logic [3:0] y);\n"
                "  always_comb begin\n"
                "    automatic int unsigned idx = 0;\n"
                "    y = '0;\n"
                "    for (int unsigned i = 0; i < 1; i++) ;\n"
                f"    {body_stmt}\n"
                "    y[1] = a[idx];\n"
                "  end\n"
                "endmodule\n"
            )
            pt = pyslang.syntax.SyntaxTree.fromText(sv_p)
            pdoc = json.loads(pt.root.to_json())
            lmap = {}
            ast_extract.walk_json_for_assignments(pdoc, lmap, const_map={})
            y1_node = lmap.get("y[1]")
            self.assertIsNotNone(y1_node, f"{label}: missing y[1]")
            # idx must be poisoned (NOT substituted as literal 0).
            self.assertNotIn('"0"', json.dumps(y1_node.get("selectors", [])), f"{label}: stale idx=0 leaked: {y1_node}")

        # Round-2 KEEP #3/#4: SignedCastExpression sign-ext, neg-vs-unsigned cmp, huge width guard.
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("signed'(8'hff)")), -1)
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("signed'(1'b1)")), -1)
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("signed'(8'h05)")), 5)
        self.assertIsNone(const_eval._eval_const_int(_sv_expr_json("(-1) < 1'b0")))
        self.assertIsNone(const_eval._eval_const_int(_sv_expr_json("1'b0 > (-1)")))
        self.assertIsNone(const_eval._eval_const_int(_sv_expr_json("999999999'sd1")))


if __name__ == "__main__":
    unittest.main(verbosity=2)
