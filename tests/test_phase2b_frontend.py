#!/usr/bin/env python3
"""Wave 2B frontend completeness, generate-local scoping, Yosys equiv, and Verilator checks."""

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
TESTS = os.path.join(ROOT, "tests")
if SRC not in sys.path:
    sys.path.insert(0, SRC)
if TESTS not in sys.path:
    sys.path.insert(0, TESTS)

import ast_extract  # noqa: E402
import const_eval  # noqa: E402
import fo4_state  # noqa: E402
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
    """Write sv_text to temp dir, run lde.py --format json, return (proc, json_dict_or_none)."""
    with tempfile.TemporaryDirectory(prefix=f"lde_p2b_{top}_") as tmpdir:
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


class Phase2BFrontendTest(unittest.TestCase):
    def test_01_ansi_port_continuation(self):
        sv = (
            "module m_ansi(\n"
            "  input  logic [3:0] a, b,\n"
            "  output logic [3:0] y, z,\n"
            "  input  logic [3:0] c, logic d,\n"
            "  input  logic [3:0] e, input f,\n"
            "  input  var   [3:0] g, var h\n"
            ");\n"
            "  assign y = (a ^ b) | c | e | g;\n"
            "  assign z = {3'b0, d & f & h};\n"
            "endmodule\n"
        )
        fo4_state.reset_global_state()
        tree = pyslang.syntax.SyntaxTree.fromText(sv)
        doc = json.loads(tree.root.to_json())
        ports = {}
        insts = []
        ast_extract.parse_module_interface(doc, ports, insts)
        ast_extract.extract_decl_widths(doc, "m_ansi", {})
        self.assertEqual(
            ports,
            {
                "a": "input",
                "b": "input",
                "y": "output",
                "z": "output",
                "c": "input",
                "d": "input",
                "e": "input",
                "f": "input",
                "g": "input",
                "h": "input",
            },
        )
        decls = fo4_state._R3_DECL["m_ansi"]
        for nm in ("a", "b", "y", "z", "c", "e", "g"):
            self.assertEqual(decls[nm], ((4,), 0, None), f"{nm}: {decls[nm]}")
        for nm in ("d", "f", "h"):
            self.assertEqual(decls[nm], ((), 0, None), f"{nm}: {decls[nm]}")

        sv_seq = (
            "module m_ansi_seq(\n"
            "  input  logic clk, rst_n,\n"
            "  input  logic [3:0] a, b,\n"
            "  output logic [3:0] y, z\n"
            ");\n"
            "  always_ff @(posedge clk or negedge rst_n) begin\n"
            "    if (!rst_n) begin\n"
            "      y <= '0;\n"
            "      z <= '0;\n"
            "    end else begin\n"
            "      y <= a ^ b;\n"
            "      z <= a & b;\n"
            "    end\n"
            "  end\n"
            "endmodule\n"
        )
        proc, data = _run_lde(sv_seq, "m_ansi_seq")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("truncation=0", proc.stdout + proc.stderr)
        self.assertIsNotNone(data)
        self.assertGreaterEqual(len(data["paths"]), 2)

    def test_02_generate_local_mangling_and_rr_arb8(self):
        # Nested shadowing (outer `logic s;` and inner `logic s;`), loop-body localparam,
        # and two unnamed sibling LoopGenerate blocks declaring local `logic t;`.
        sv = (
            "module m_gen_loc(input logic clk, rst_n, input logic [3:0] a, output logic [3:0] q);\n"
            "  logic [3:0] w1, w2, d;\n"
            "  for (genvar i = 0; i < 2; i++) begin : g_outer\n"
            "    localparam int unsigned Base = i * 2;\n"
            "    logic s;\n"
            "    assign s = a[Base];\n"
            "    for (genvar j = 0; j < 2; j++) begin : g_inner\n"
            "      logic s;\n"
            "      assign s = a[Base + j] ^ a[3 - j];\n"
            "      assign w1[Base + j] = s;\n"
            "    end\n"
            "    assign w2[i] = s;\n"
            "  end\n"
            "  for (genvar k = 0; k < 2; k++) begin\n"
            "    logic t;\n"
            "    assign t = w1[k] | w2[k];\n"
            "    assign d[k] = t;\n"
            "  end\n"
            "  for (genvar k = 0; k < 2; k++) begin\n"
            "    logic t;\n"
            "    assign t = w1[k + 2] & a[k + 2];\n"
            "    assign d[k + 2] = t;\n"
            "  end\n"
            "  always_ff @(posedge clk or negedge rst_n) if (!rst_n) q <= '0; else q <= d;\n"
            "endmodule\n"
        )
        fo4_state.reset_global_state()
        tree = pyslang.syntax.SyntaxTree.fromText(sv)
        doc = json.loads(tree.root.to_json())
        lmap = {}
        ast_extract.walk_json_for_assignments(doc, lmap, const_map={})
        self.assertIn("S1_N7_g_outer_0_s", lmap)
        self.assertIn("S1_N7_g_outer_1_s", lmap)
        self.assertIn("S2_N7_g_outer_0_N7_g_inner_0_s", lmap)
        self.assertIn("S2_N7_g_outer_1_N7_g_inner_1_s", lmap)
        # Sibling unnamed LoopGenerate blocks must get distinct mangled names.
        t_keys = sorted(k for k in lmap if k.endswith("_t"))
        self.assertEqual(len(t_keys), 4, f"Expected 4 distinct mangled t keys, got {t_keys}")
        self.assertEqual(len(set(t_keys)), 4)

        proc, data = _run_lde(sv, "m_gen_loc")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        combined = proc.stdout + proc.stderr
        self.assertIn("truncation=0", combined)
        self.assertNotIn("MISS-TRUNCATION", combined)
        self.assertTrue(
            data["paths"][0]["startpoint"].startswith("m_gen_loc.a"),
            data["paths"][0]["startpoint"],
        )

        # Real PULP cc_rr_arb_tree wrapper must unroll with zero truncations / warnings.
        case = CASE_MAP["wrap_cc_rr_arb8"]
        with tempfile.TemporaryDirectory(prefix="lde_p2b_rr_") as td:
            out = os.path.join(td, "rr.json")
            pr = run_case(case, out, report_dir=None)
            self.assertEqual(pr.returncode, 0, pr.stderr)
            logs = pr.stdout + "\n" + pr.stderr
            self.assertIn("truncation=0", logs)
            self.assertNotIn("MISS-TRUNCATION", logs)
            self.assertNotIn("NOSEL-MUX", logs)
            self.assertNotIn("GEN-BOUND-UNRESOLVED", logs)
            self.assertIn("loop-cut stage creations (walk): 0; LoopBreak-START reported paths: 0", logs)
            with open(out, "r", encoding="utf-8") as fh:
                rr_data = json.load(fh)
            eps = {p["endpoint"] for p in rr_data["paths"]}
            self.assertEqual(
                eps,
                {
                    "wrap_cc_rr_arb8.u_dut.rr_q_dpin",
                    "wrap_cc_rr_arb8.gnt_q_dpin",
                    "wrap_cc_rr_arb8.data_q_dpin",
                    "wrap_cc_rr_arb8.idx_q_dpin",
                    "wrap_cc_rr_arb8.req_q_dpin",
                },
            )

    def test_03_bare_ifgen_free_loop_generate(self):
        # No outer bare IfGenerate -- per-psig walk must still trigger for LoopGenerate.
        sv = (
            "module m_gen_sub #(parameter int unsigned W = 2) (\n"
            "  input logic [W-1:0] x, output logic y\n"
            ");\n"
            "  localparam int unsigned L = $clog2(W);\n"
            "  logic [2**L-1:0] t;\n"
            "  for (genvar lv = 0; unsigned'(lv) < L; lv++) begin : g_lv\n"
            "    for (genvar k = 0; k < 2**lv; k++) begin : g_k\n"
            "      if (unsigned'(lv) == L - 1) begin : g_leaf\n"
            "        assign t[2**lv - 1 + k] = x[k*2] | x[k*2 + 1];\n"
            "      end else begin : g_mid\n"
            "        assign t[2**lv - 1 + k] = t[2**(lv+1)-1+k*2] | t[2**(lv+1)-1+k*2+1];\n"
            "      end\n"
            "    end\n"
            "  end\n"
            "  assign y = t[0];\n"
            "endmodule\n"
            "module m_gen_top(input logic clk, rst_n, input logic [7:0] x, output logic q);\n"
            "  logic d;\n"
            "  m_gen_sub #(.W(8)) u_s(.x(x), .y(d));\n"
            "  always_ff @(posedge clk or negedge rst_n) if (!rst_n) q <= 1'b0; else q <= d;\n"
            "endmodule\n"
        )
        proc, data = _run_lde(sv, "m_gen_top")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        combined = proc.stdout + proc.stderr
        self.assertIn("truncation=0", combined)
        self.assertNotIn("MISS-TRUNCATION", combined)
        self.assertNotIn("NOSEL-MUX", combined)
        or_count = sum(1 for st in data["paths"][0]["stages"] if st["operator"] == "Or")
        self.assertEqual(or_count, 3, f"Expected 3 Or tree levels for W=8, got {or_count}")

    def test_04_multiple_concat_and_slice_lookup(self):
        # MultipleConcatenationExpression must trace the inner signal, not replication count.
        sv_mc = (
            "module m_mc(input logic clk, rst_n, sel, input logic [3:0] b, output logic [3:0] q);\n"
            "  always_ff @(posedge clk or negedge rst_n)\n"
            "    if (!rst_n) q <= '0; else q <= ({4{sel}} ^ b);\n"
            "endmodule\n"
        )
        proc, data = _run_lde(sv_mc, "m_mc")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        combined = proc.stdout + proc.stderr
        self.assertNotIn("[GENERIC-WALK]", combined)
        self.assertEqual(data["paths"][0]["startpoint"], "m_mc.sel")

        # wrap_cc_lzc32 must emit zero MultipleConcatenationExpression unhandled warnings.
        case = CASE_MAP["wrap_cc_lzc32"]
        with tempfile.TemporaryDirectory(prefix="lde_p2b_lzc_") as td:
            out = os.path.join(td, "lzc.json")
            pl = run_case(case, out, report_dir=None)
            self.assertEqual(pl.returncode, 0, pl.stderr)
            self.assertNotIn("MultipleConcatenationExpression", pl.stdout + "\n" + pl.stderr)

        # Multi-level slice arr[i][0:0] over registered arr[i] must resolve without truncation.
        sv_sl = (
            "module m_sl(input logic clk, rst_n, input logic [1:0] a, b, output logic [1:0] q);\n"
            "  logic [1:0] arr [2];\n"
            "  assign arr[0] = {a[0] & b[0], a[0] ^ b[0]};\n"
            "  assign arr[1] = {a[1] & b[1], a[1] ^ b[1]};\n"
            "  always_ff @(posedge clk or negedge rst_n)\n"
            "    if (!rst_n) q <= '0; else q <= {arr[1][0:0], arr[0][0:0]};\n"
            "endmodule\n"
        )
        ps, ds = _run_lde(sv_sl, "m_sl")
        self.assertEqual(ps.returncode, 0, ps.stderr)
        self.assertIn("truncation=0", ps.stdout + ps.stderr)
        self.assertNotIn("MISS-TRUNCATION", ps.stdout + ps.stderr)
        ops = [st["operator"] for st in ds["paths"][0]["stages"]]
        self.assertIn("Xor", ops)

    def test_05_wave2a_defer_and_const_eval_hardening(self):
        # _loop_body_lhs_names includes compound assignment operators.
        sv_cmpd = (
            "module m_l(input logic a);\n"
            "  logic x, y;\n"
            "  always_comb begin\n"
            "    x |= a;\n"
            "    y += a;\n"
            "  end\n"
            "endmodule\n"
        )
        cdoc = json.loads(pyslang.syntax.SyntaxTree.fromText(sv_cmpd).root.to_json())
        lhs = ast_extract._loop_body_lhs_names(cdoc)
        self.assertIn("x", lhs)
        self.assertIn("y", lhs)

        # Unsigned sized-literal masking, compound unsignedness, underflow & neg guards.
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("8'd300")), 44)
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("4'd16")), 0)
        self.assertIsNone(const_eval._eval_const_int(_sv_expr_json("(-1) < (1'b0 + 1'b0)")))
        self.assertIsNone(const_eval._eval_const_int(_sv_expr_json("1'b0 - 2")))
        self.assertIsNone(const_eval._eval_const_int(_sv_expr_json("-1'b1")))
        self.assertIsNone(const_eval._eval_const_int(_sv_expr_json("999999999'd1")))
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("5 - 2")), 3)
        self.assertEqual(const_eval._eval_const_int(_sv_expr_json("(-3) - 2")), -5)

        # $bits(runtime_expr) must short-circuit to 0.0 without walking runtime operands.
        sv_bits = (
            "module m_bits_rt(input logic clk, sel, input logic [7:0] a, b, output logic [7:0] q);\n"
            "  always_ff @(posedge clk) q <= sel ? 8'($bits(a + b)) : 8'd0;\n"
            "endmodule\n"
        )
        pb, db = _run_lde(sv_bits, "m_bits_rt")
        self.assertEqual(pb.returncode, 0, pb.stderr)
        self.assertEqual(len(db["paths"]), 1, db)
        self.assertEqual(db["paths"][0]["startpoint"], "m_bits_rt.sel")
        self.assertEqual(db["paths"][0]["comb_fo4"], 1.7)
        ops = [st["operator"] for st in db["paths"][0]["stages"]]
        self.assertNotIn("Add", ops)

        # type_algebra.eval_interval on SignedCastExpression.
        S = type_algebra.Signedness
        w4 = lambda _: 4
        su = lambda _: S.UNSIGNED
        ss = lambda _: S.SIGNED
        self.assertEqual(
            type_algebra.eval_interval(_sv_expr_json("unsigned'(a)"), width_lookup=w4, signed_lookup=su),
            type_algebra.Interval(0, 15, S.UNSIGNED),
        )
        self.assertIsNone(
            type_algebra.eval_interval(_sv_expr_json("unsigned'(s)"), width_lookup=w4, signed_lookup=ss),
        )
        self.assertEqual(
            type_algebra.eval_interval(_sv_expr_json("signed'(s)"), width_lookup=w4, signed_lookup=ss),
            type_algebra.Interval(-8, 7, S.SIGNED),
        )
        self.assertIsNone(
            type_algebra.eval_interval(_sv_expr_json("signed'(a)"), width_lookup=w4, signed_lookup=su),
        )

        # Direct NonblockingAssignment (`idx <= 3`) and secondary embedded `idx2++` poison tracked scalars.
        for label, stmt, var in (
            ("nb_assign", "idx <= 3;", "idx"),
            ("emb_rhs_inc", "y[0] = a[idx2++];", "idx2"),
        ):
            sv_p = (
                "module m_psn(input logic [3:0] a, output logic [3:0] y);\n"
                "  always_comb begin\n"
                f"    automatic int unsigned {var} = 0;\n"
                "    y = '0;\n"
                "    for (int unsigned i = 0; i < 1; i++) ;\n"
                f"    {stmt}\n"
                f"    y[1] = a[{var}];\n"
                "  end\n"
                "endmodule\n"
            )
            pdoc = json.loads(pyslang.syntax.SyntaxTree.fromText(sv_p).root.to_json())
            lmap = {}
            ast_extract.walk_json_for_assignments(pdoc, lmap, const_map={})
            self.assertNotIn('"0"', json.dumps(lmap["y[1]"].get("selectors", [])), label)

        # Module-header `parameter int W = $bits(T)` without any bare IfGenerate.
        sv_hdr_bits = (
            "module m_hb #(\n"
            "  parameter type T = logic [3:0],\n"
            "  parameter int W = $bits(T)\n"
            ") (input logic clk, rst_n, input logic [W-1:0] a, output logic [W-1:0] q);\n"
            "  logic [W-1:0] t;\n"
            "  for (genvar i = 0; i < W; i++) begin : g_b\n"
            "    assign t[i] = ~a[i] ^ a[(i + 1) % W];\n"
            "  end\n"
            "  always_ff @(posedge clk or negedge rst_n) if (!rst_n) q <= '0; else q <= t;\n"
            "endmodule\n"
        )
        ph, dh = _run_lde(sv_hdr_bits, "m_hb")
        self.assertEqual(ph.returncode, 0, ph.stderr)
        self.assertIn("truncation=0", ph.stdout + ph.stderr)
        self.assertNotIn("GEN-BOUND-UNRESOLVED", ph.stdout + ph.stderr)
        self.assertTrue(dh["paths"][0]["startpoint"].startswith("m_hb.a"), dh["paths"][0]["startpoint"])

    @unittest.skipUnless(shutil.which("yosys"), "yosys not installed")
    def test_06_yosys_multi_style_equivalence_torture(self):
        styles = {
            "s_assign": (
                "module s_assign(input logic [1:0] sel, input logic [3:0] a, b, c, d, output logic [3:0] y);\n"
                "  assign y = (sel == 2'd0) ? (a & b) : (sel == 2'd1) ? (b | c) : (sel == 2'd2) ? (c ^ d) : (a ^ d);\n"
                "endmodule\n"
            ),
            "s_ifelse": (
                "module s_ifelse(input logic [1:0] sel, input logic [3:0] a, b, c, d, output logic [3:0] y);\n"
                "  always_comb begin\n"
                "    if (sel == 2'd0)      y = a & b;\n"
                "    else if (sel == 2'd1) y = b | c;\n"
                "    else if (sel == 2'd2) y = c ^ d;\n"
                "    else                  y = a ^ d;\n"
                "  end\n"
                "endmodule\n"
            ),
            "s_case": (
                "module s_case(input logic [1:0] sel, input logic [3:0] a, b, c, d, output logic [3:0] y);\n"
                "  always_comb begin\n"
                "    case (sel)\n"
                "      2'd0:    y = a & b;\n"
                "      2'd1:    y = b | c;\n"
                "      2'd2:    y = c ^ d;\n"
                "      default: y = a ^ d;\n"
                "    endcase\n"
                "  end\n"
                "endmodule\n"
            ),
            "s_func": (
                "module s_func(input logic [1:0] sel, input logic [3:0] a, b, c, d, output logic [3:0] y);\n"
                "  function logic [3:0] mux4(input logic [1:0] s, input logic [3:0] x0, x1, x2, x3);\n"
                "    case (s)\n"
                "      2'd0:    mux4 = x0 & x1;\n"
                "      2'd1:    mux4 = x1 | x2;\n"
                "      2'd2:    mux4 = x2 ^ x3;\n"
                "      default: mux4 = x0 ^ x3;\n"
                "    endcase\n"
                "  endfunction\n"
                "  assign y = mux4(sel, a, b, c, d);\n"
                "endmodule\n"
            ),
        }
        with tempfile.TemporaryDirectory(prefix="lde_p2b_yosys_") as td:
            paths = {}
            for name, code in styles.items():
                p = os.path.join(td, f"{name}.sv")
                with open(p, "w", encoding="utf-8") as fh:
                    fh.write(code)
                paths[name] = p
            for other in ("s_ifelse", "s_case", "s_func"):
                script = (
                    f"read_verilog -sv {paths['s_assign']}; proc; opt; rename s_assign gold; "
                    f"read_verilog -sv {paths[other]}; proc; opt; rename {other} gate; "
                    "equiv_make gold gate equiv; equiv_simple; equiv_status -assert"
                )
                pr = subprocess.run(["yosys", "-q", "-p", script], capture_output=True, text=True)
                self.assertEqual(pr.returncode, 0, f"equiv failed for {other}:\n{pr.stdout}\n{pr.stderr}")

        depths = {}
        ops_by_style = {}
        for name, code in styles.items():
            wrapped = (
                code
                + f"module top_{name}(input logic clk, rst_n, input logic [1:0] sel,\n"
                + "  input logic [3:0] a, b, c, d, output logic [3:0] q);\n"
                + "  logic [3:0] w;\n"
                + f"  {name} u_dut(.sel(sel), .a(a), .b(b), .c(c), .d(d), .y(w));\n"
                + "  always_ff @(posedge clk or negedge rst_n) if (!rst_n) q <= '0; else q <= w;\n"
                + "endmodule\n"
            )
            pl, dl = _run_lde(wrapped, f"top_{name}")
            self.assertEqual(pl.returncode, 0, pl.stderr)
            self.assertIn("truncation=0", pl.stdout + pl.stderr)
            depths[name] = dl["paths"][0]["comb_fo4"]
            ops_by_style[name] = [st["operator"] for st in dl["paths"][0]["stages"]]
        self.assertTrue(
            any(op in ("Mux2:1", "Mux 4:1 (decoded)") for op in ops_by_style["s_func"]),
            f"s_func dropped case mux: {ops_by_style['s_func']}",
        )
        spread = max(depths.values()) - min(depths.values())
        self.assertLessEqual(spread, 3.5, f"Excessive style spread: {depths}")

    @unittest.skipUnless(shutil.which("verilator"), "verilator not installed")
    def test_07_verilator_wave2b_crosscheck(self):
        sv_dut = (
            "module sv_w2b_chk(\n"
            "  input  logic [3:0] a, b,\n"
            "  output logic [7:0] lit_300,\n"
            "  output logic [3:0] lit_16,\n"
            "  output logic signed [31:0] sc_neg1,\n"
            "  output logic       neg_lt_uadd,\n"
            "  output logic [3:0] sum_ab\n"
            ");\n"
            "  /* verilator lint_off WIDTH */\n"
            "  assign lit_300 = 8'd300;\n"
            "  assign lit_16  = 4'd16;\n"
            "  /* verilator lint_on WIDTH */\n"
            "  /* verilator lint_off WIDTHEXPAND */\n"
            "  assign sc_neg1 = signed'(8'hff);\n"
            "  /* verilator lint_on WIDTHEXPAND */\n"
            "  assign neg_lt_uadd = ((-1) < (1'b0 + 1'b0));\n"
            "  assign sum_ab = a ^ b;\n"
            "endmodule\n"
        )
        cpp_tb = (
            '#include <cstdint>\n'
            '#include <cstdio>\n'
            '#include "Vsv_w2b_chk.h"\n'
            'int main() {\n'
            '  Vsv_w2b_chk dut;\n'
            '  for (int a = 0; a < 16; ++a) {\n'
            '    for (int b = 0; b < 16; ++b) {\n'
            '      dut.a = a; dut.b = b; dut.eval();\n'
            '      if (dut.lit_300 != 44) return 1;\n'
            '      if (dut.lit_16 != 0) return 2;\n'
            '      if ((int32_t)dut.sc_neg1 != -1) return 3;\n'
            '      if (dut.neg_lt_uadd != 0) return 4;\n'
            '      if (dut.sum_ab != (a ^ b)) return 5;\n'
            '    }\n'
            '  }\n'
            '  std::printf("VERILATOR_W2B_OK\\n");\n'
            '  return 0;\n'
            '}\n'
        )
        with tempfile.TemporaryDirectory(prefix="lde_p2b_veril_") as td:
            sv_path = os.path.join(td, "sv_w2b_chk.sv")
            tb_path = os.path.join(td, "tb.cpp")
            obj_dir = os.path.join(td, "obj")
            with open(sv_path, "w", encoding="utf-8") as fh:
                fh.write(sv_dut)
            with open(tb_path, "w", encoding="utf-8") as fh:
                fh.write(cpp_tb)
            build = subprocess.run(
                ["verilator", "--cc", "--exe", "--build", "-j", "0", "-Wall", "--Mdir", obj_dir, sv_path, tb_path],
                capture_output=True,
                text=True,
            )
            self.assertEqual(build.returncode, 0, f"Verilator build failed:\n{build.stdout}\n{build.stderr}")
            sim = subprocess.run([os.path.join(obj_dir, "Vsv_w2b_chk")], capture_output=True, text=True)
            self.assertEqual(sim.returncode, 0, f"Verilator sim failed rc={sim.returncode}:\n{sim.stdout}\n{sim.stderr}")
            self.assertIn("VERILATOR_W2B_OK", sim.stdout)

    def test_08_verifier_round1_keep_regressions(self):
        # KEEP #1: LHS and inc/dec operand embedded `idx2++` must poison scalar_env.
        for label, stmt in (
            ("lhs_assign", "idx[idx2++] = 1'b1;"),
            ("lhs_nb", "idx[idx2++] <= 1'b1;"),
            ("lhs_cmpd", "idx[idx2++] += 1'b1;"),
            ("inc_operand", "arr[idx2++]++;"),
        ):
            sv_p = (
                "module m_k1(input logic [3:0] a, output logic [3:0] y);\n"
                "  always_comb begin\n"
                "    automatic int unsigned idx = 0;\n"
                "    automatic int unsigned idx2 = 0;\n"
                "    automatic int unsigned arr [4];\n"
                "    y = '0;\n"
                "    for (int unsigned i = 0; i < 1; i++) ;\n"
                f"    {stmt}\n"
                "    y[1] = a[idx2];\n"
                "  end\n"
                "endmodule\n"
            )
            pdoc = json.loads(pyslang.syntax.SyntaxTree.fromText(sv_p).root.to_json())
            lmap = {}
            ast_extract.walk_json_for_assignments(pdoc, lmap, const_map={})
            self.assertNotIn('"0"', json.dumps(lmap["y[1]"].get("selectors", [])), label)

        # KEEP #2: mixed signed/unsigned negative arithmetic, bitwise, and ternary fail closed.
        for expr in (
            "(-1) + 1'b0",
            "((-1) + 1'b0) < 0",
            "((-1) + 1'b0) < 5",
            "((-1) + 1'b0) > 0",
            "((-1) * 1'b1) < 0",
            "((-4) / 2'd2) < 0",
            "(1 ? (-1) : 1'b0) < 0",
            "(-1) & 1'b1",
            "(-1) | 1'b0",
            "(-1) ^ 1'b0",
        ):
            self.assertIsNone(const_eval._eval_const_int(_sv_expr_json(expr)), expr)

        # KEEP #3: _w31_eval_lps must NOT bypass _eval_const_int fail-closed guards via _w31_ceval.
        for expr in ("1'b0 - 2", "-1'b1", "~4'b0", "4'd1 - 4'd2"):
            vals, unres = ast_extract._w31_eval_lps([("P", _sv_expr_json(expr))], {})
            self.assertEqual(vals, {}, expr)
            self.assertEqual(unres, ["P"], expr)

        # KEEP #4: injective mangling prevents nested-vs-sibling and anon-vs-named collisions.
        sv_col = (
            "module m_col(input logic [1:0] a, b, output logic [1:0] y, z);\n"
            "  for (genvar i = 0; i < 1; i++) begin : g\n"
            "    for (genvar j = 0; j < 1; j++) begin : x\n"
            "      logic s;\n"
            "      assign s = a[0];\n"
            "      assign y[0] = s;\n"
            "    end\n"
            "  end\n"
            "  for (genvar i = 0; i < 1; i++) begin : g_0_x\n"
            "    logic s;\n"
            "    assign s = b[0];\n"
            "    assign z[0] = s;\n"
            "  end\n"
            "  for (genvar i = 0; i < 1; i++) begin\n"
            "    logic t;\n"
            "    assign t = a[1];\n"
            "    assign y[1] = t;\n"
            "  end\n"
            "  for (genvar i = 0; i < 1; i++) begin : gen_i_b1\n"
            "    logic t;\n"
            "    assign t = b[1];\n"
            "    assign z[1] = t;\n"
            "  end\n"
            "endmodule\n"
        )
        fo4_state.reset_global_state()
        cdoc = json.loads(pyslang.syntax.SyntaxTree.fromText(sv_col).root.to_json())
        cmap = {}
        ast_extract.walk_json_for_assignments(cdoc, cmap, const_map={})
        s_keys = [k for k in cmap if k.endswith("_s")]
        t_keys = [k for k in cmap if k.endswith("_t")]
        self.assertEqual(len(s_keys), 2, s_keys)
        self.assertEqual(len(t_keys), 2, t_keys)
        for k in s_keys + t_keys:
            self.assertNotEqual(cmap[k].get("kind"), "ArtificialMux", (k, cmap[k]))

        # KEEP #5: nested IfGenerate shadowing an outer LoopGenerate local fails closed.
        sv_ifsh = (
            "module m_ifsh(input logic [1:0] a, b, output logic [1:0] y, w);\n"
            "  for (genvar i = 0; i < 2; i++) begin : g_outer\n"
            "    logic s;\n"
            "    assign s = a[i];\n"
            "    if (1) begin : g_if\n"
            "      logic s;\n"
            "      assign s = b[i];\n"
            "      assign y[i] = s;\n"
            "    end\n"
            "    assign w[i] = s;\n"
            "  end\n"
            "endmodule\n"
        )
        idoc = json.loads(pyslang.syntax.SyntaxTree.fromText(sv_ifsh).root.to_json())
        lg = next(m for m in idoc["members"] if isinstance(m, dict) and m.get("kind") == "LoopGenerate")
        blk = lg["block"]
        self.assertEqual(ast_extract._collect_gen_local_signals(blk["members"], blk), ([], False))

        # KEEP #6: InterfacePortHeader resets prev_dir and prev_ty in AnsiPortList.
        sv_ifp = (
            "module m_ifp(input logic [3:0] m, interface u_if, my_if.mp u_mp, n);\n"
            "endmodule\n"
        )
        fo4_state.reset_global_state()
        pdoc = json.loads(pyslang.syntax.SyntaxTree.fromText(sv_ifp).root.to_json())
        ports = {}
        ast_extract.parse_module_interface(pdoc, ports, [])
        ast_extract.extract_decl_widths(pdoc, "m_ifp", {})
        self.assertEqual(ports, {"m": "input", "u_if": "inout", "u_mp": "inout", "n": "inout"})
        decls = fo4_state._R3_DECL["m_ifp"]
        self.assertEqual(decls["m"], ((4,), 0, None))
        self.assertEqual(decls["n"], ((), 0, None))

    def test_09_verifier_round2_keep_regressions(self):
        # KEEP-R2-1 + DEFER-1: runtime ConditionalStatement predicate ++ and embedded assign.
        for label, stmt in (
            ("if_idx_inc", "if (a[idx2++]) y[0] = 1'b1;"),
            ("if_bare_inc", "if (idx2++) y[0] = 1'b1;"),
            ("rhs_emb_assign", "y[0] = a[(idx2 = 2)];"),
            ("scalar_emb_assign", "idx = (idx2 = 2);"),
        ):
            sv_p = (
                "module m_r2k1(input logic [3:0] a, output logic [3:0] y);\n"
                "  always_comb begin\n"
                "    automatic int unsigned idx = 0;\n"
                "    automatic int unsigned idx2 = 0;\n"
                "    y = '0;\n"
                "    for (int unsigned i = 0; i < 1; i++) ;\n"
                f"    {stmt}\n"
                "    y[1] = a[idx2];\n"
                "  end\n"
                "endmodule\n"
            )
            pdoc = json.loads(pyslang.syntax.SyntaxTree.fromText(sv_p).root.to_json())
            lmap = {}
            ast_extract.walk_json_for_assignments(pdoc, lmap, const_map={})
            self.assertNotIn('"0"', json.dumps(lmap["y[1]"].get("selectors", [])), label)

        # KEEP-R2-2 + DEFER-2: non-loop generate arms and unnamed outer loops must not collide.
        sv_r2k2 = (
            "module m_r2k2(input logic a, b, output logic y0, y1, z0, z1, u0, u1);\n"
            "  if (1) begin : arm1\n"
            "    for (genvar i = 0; i < 1; i++) begin : g\n"
            "      logic s;\n"
            "      assign s = a;\n"
            "      assign y0 = s;\n"
            "    end\n"
            "  end\n"
            "  if (1) begin : arm2\n"
            "    for (genvar i = 0; i < 1; i++) begin : g\n"
            "      logic s;\n"
            "      assign s = b;\n"
            "      assign y1 = s;\n"
            "    end\n"
            "  end\n"
            "  if (1) for (genvar i = 0; i < 1; i++) begin : gb\n"
            "    logic s;\n"
            "    assign s = a;\n"
            "    assign z0 = s;\n"
            "  end\n"
            "  if (1) for (genvar i = 0; i < 1; i++) begin : gb\n"
            "    logic s;\n"
            "    assign s = b;\n"
            "    assign z1 = s;\n"
            "  end\n"
            "  for (genvar i = 0; i < 1; i++) begin\n"
            "    for (genvar j = 0; j < 1; j++) begin : g_in\n"
            "      logic s2;\n"
            "      assign s2 = a;\n"
            "      assign u0 = s2;\n"
            "    end\n"
            "  end\n"
            "  for (genvar i = 0; i < 1; i++) begin\n"
            "    for (genvar j = 0; j < 1; j++) begin : g_in\n"
            "      logic s2;\n"
            "      assign s2 = b;\n"
            "      assign u1 = s2;\n"
            "    end\n"
            "  end\n"
            "endmodule\n"
        )
        fo4_state.reset_global_state()
        rdoc = json.loads(pyslang.syntax.SyntaxTree.fromText(sv_r2k2).root.to_json())
        rmap = {}
        ast_extract.walk_json_for_assignments(rdoc, rmap, const_map={})
        s_keys = [k for k in rmap if k.endswith("_s")]
        s2_keys = [k for k in rmap if k.endswith("_s2")]
        self.assertEqual(len(s_keys), 4, s_keys)
        self.assertEqual(len(s2_keys), 2, s2_keys)
        for k in s_keys + s2_keys:
            self.assertNotEqual(rmap[k].get("kind"), "ArtificialMux", (k, rmap[k]))

        # KEEP-R3-1: unrollable ForLoopStatement header side effects must poison idx2.
        for label, stmt in (
            ("for_step_inc", "for (int unsigned j = 0; j < 1; j++, idx2++) y[0] = 1'b1;"),
            ("for_step_assign", "for (int unsigned j = 0; j < 1; j++, idx2 = 2) y[0] = 1'b1;"),
            ("for_init_assign", "for (int unsigned j = 0, k = (idx2 = 2); j < 1; j++) y[0] = 1'b1;"),
        ):
            sv_fh = (
                "module m_r3k1(input logic [3:0] a, output logic [3:0] y);\n"
                "  always_comb begin\n"
                "    automatic int unsigned idx2 = 0;\n"
                "    y = '0;\n"
                f"    {stmt}\n"
                "    y[1] = a[idx2];\n"
                "  end\n"
                "endmodule\n"
            )
            fdoc = json.loads(pyslang.syntax.SyntaxTree.fromText(sv_fh).root.to_json())
            fmap = {}
            ast_extract.walk_json_for_assignments(fdoc, fmap, const_map={})
            self.assertNotIn('"0"', json.dumps(fmap["y[1]"].get("selectors", [])), label)

        # KEEP-R3-2: identical arm labels across CaseGenerate/IfGenerate and in-loop CaseGenerate.
        sv_r3k2 = (
            "module m_r3k2(input logic a, b, output logic [1:0] y);\n"
            "  case (0)\n"
            "    0: begin : c0\n"
            "      for (genvar i = 0; i < 1; i++) begin : gc\n"
            "        logic s; assign s = a;\n"
            "      end\n"
            "    end\n"
            "    1: begin : c0\n"
            "      for (genvar i = 0; i < 1; i++) begin : gc\n"
            "        logic s; assign s = b;\n"
            "      end\n"
            "    end\n"
            "  endcase\n"
            "  if (1) begin : arm\n"
            "    for (genvar i = 0; i < 1; i++) begin : g\n"
            "      logic s; assign s = a;\n"
            "    end\n"
            "  end else begin : arm\n"
            "    for (genvar i = 0; i < 1; i++) begin : g\n"
            "      logic s; assign s = b;\n"
            "    end\n"
            "  end\n"
            "  for (genvar k = 0; k < 2; k++) begin : gl\n"
            "    case (k)\n"
            "      0: begin : arm\n"
            "        for (genvar i = 0; i < 1; i++) begin : gi\n"
            "          logic s; assign s = a; assign y[k] = s;\n"
            "        end\n"
            "      end\n"
            "      default: begin : arm\n"
            "        for (genvar i = 0; i < 1; i++) begin : gi\n"
            "          logic s; assign s = b; assign y[k] = s;\n"
            "        end\n"
            "      end\n"
            "    endcase\n"
            "  end\n"
            "endmodule\n"
        )
        fo4_state.reset_global_state()
        r3doc = json.loads(pyslang.syntax.SyntaxTree.fromText(sv_r3k2).root.to_json())
        r3map = {}
        ast_extract.walk_json_for_assignments(r3doc, r3map, const_map={})
        s3_keys = [k for k in r3map if k.endswith("_s")]
        self.assertEqual(len(s3_keys), 6, s3_keys)
        for k in s3_keys + ["y[0]", "y[1]"]:
            self.assertNotEqual(r3map[k].get("kind"), "ArtificialMux", (k, r3map[k]))


if __name__ == "__main__":
    unittest.main(verbosity=2)
