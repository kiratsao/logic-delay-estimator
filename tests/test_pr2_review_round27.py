#!/usr/bin/env python3
"""PR #2 Round 27 review regression suite (KEEP-82r, KEEP-85, KEEP-81r, KEEP-86)."""

import contextlib
import io
import json
import os
import random
import sys
import tempfile
import time
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
TESTS = os.path.join(ROOT, "tests")
for _p in (SRC, TESTS):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import test_pr2_review_round25 as r25
import test_pr2_review_round26 as r26


def _run_sv_json(sv_text, top="top", extra_args=(), env_extra=None, timeout_s=60):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r27_") as td:
        fp = os.path.join(td, "design.sv")
        with open(fp, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(sv_text)
        return r25._run_lde_json([fp], top, extra_args=extra_args, env_extra=env_extra, timeout_s=timeout_s)


def _run_sv_cache(sv_text, top="top", timeout_s=60):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r27c_") as td:
        fp = os.path.join(td, "design.sv")
        with open(fp, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(sv_text)
        return r25._run_lde_cache(fp, top=top, timeout_s=timeout_s)


def _run_sv_with_mti(sv_text, top="top"):
    import cli
    import delay_calc
    import fo4_state
    with tempfile.TemporaryDirectory(prefix="lde_pr2r27m_") as td:
        fp = os.path.join(td, "design.sv")
        out_j = os.path.join(td, "out.json")
        with open(fp, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(sv_text)
        fo4_state.reset_global_state()
        cnt = [0]
        orig_mti = delay_calc.mux_trace_idents

        def _wrap_mti(*a, **kw):
            cnt[0] += 1
            return orig_mti(*a, **kw)

        delay_calc.mux_trace_idents = _wrap_mti
        saved_argv = sys.argv
        buf = io.StringIO()
        t0 = time.process_time()
        try:
            sys.argv = [
                "cli.py", fp, "--top", top, "--no-report",
                "--max-paths", "100000", "--format", "json", "-o", out_j,
            ]
            with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(buf):
                cli.main()
        finally:
            sys.argv = saved_argv
            delay_calc.mux_trace_idents = orig_mti
        dt = time.process_time() - t0
        with open(out_j, "r", encoding="utf-8") as fh:
            data = json.load(fh)
        return data, cnt[0], dt


def _ep_comb(data):
    return {p["endpoint"]: p["comb_fo4"] for p in (data or {}).get("paths", [])}


def _ep_total(data):
    return {p["endpoint"]: p["total_fo4"] for p in (data or {}).get("paths", [])}


SV_K82R_1D = """\
module top(input logic [40:0] a, input logic [31:0] b, c, output logic [4:0] z0);
  logic [40:0] m;
  always_comb begin
    m = a;
    if (b[0]) m[20:16] = m[12:8] ^ c[4:0];
    if (b[1]) m[24:20] = m[20:16] + c[5:1];
    if (b[2]) m[32:28] = m[24:20] ^ c[6:2];
    if (b[3]) m[28:24] = m[32:28] + c[7:3];
    if (b[4]) m[4:0] = m[28:24] ^ c[8:4];
    if (b[5]) m[36:32] = m[4:0] + c[9:5];
    if (b[6]) m[16:12] = m[36:32] ^ c[10:6];
    if (b[7]) m[8:4] = m[16:12] + c[11:7];
    if (b[8]) m[40:36] = m[8:4] ^ c[12:8];
  end
  assign z0 = m[40:36];
endmodule
"""


def _gen_flat_perm(n, order, ops=None, head_read_slice=None):
    hi = 4 * n + 4
    lines = [
        f"module top(input logic [{hi}:0] a, input logic [{n - 1}:0] b, input logic [31:0] c, output logic [4:0] z0);",
        f"  logic [{hi}:0] m;",
        "  always_comb begin",
        "    m = a;",
    ]
    for idx in order:
        lo = 4 * idx
        op = ops[idx] if ops is not None else "+"
        if idx == 0:
            src = head_read_slice if head_read_slice is not None else "m[12:8]"
        else:
            plo = 4 * (idx - 1)
            src = f"m[{plo + 4}:{plo}]"
        lines.append(f"    if (b[{idx}]) m[{lo + 4}:{lo}] = {src} {op} c[4:0];")
    lines.append("  end")
    lines.append(f"  assign z0 = m[{4 * (n - 1) + 4}:{4 * (n - 1)}];")
    lines.append("endmodule")
    return "\n".join(lines) + "\n"


def _gen_stride(n, step):
    return _gen_flat_perm(n, [(i * step) % n for i in range(n)], head_read_slice="m[12:8]")


def _gen_indep_perm(n, order):
    hi = 4 * n + 3
    lines = [
        f"module top(input logic [{hi}:0] a, input logic [{n - 1}:0] b, input logic [31:0] c, output logic [3:0] z0);",
        f"  logic [{hi}:0] m;",
        "  always_comb begin",
        "    m = a;",
    ]
    for idx in order:
        lo = 4 * idx
        lines.append(f"    if (b[{idx}]) m[{lo + 3}:{lo}] = a[{lo + 3}:{lo}] + c[3:0];")
    lines.append("  end")
    lines.append("  assign z0 = m[3:0] ^ m[7:4];")
    lines.append("endmodule")
    return "\n".join(lines) + "\n"


SV_TRUE_RING = """\
module top(input logic [39:0] a, input logic [7:0] b, input logic [4:0] c, output logic [4:0] z0);
  logic [39:0] m;
  always_comb begin
    m = a;
    if (b[0]) m[4:0] = m[39:35] + c;
    if (b[1]) m[9:5] = m[4:0] + c;
    if (b[2]) m[14:10] = m[9:5] + c;
    if (b[3]) m[19:15] = m[14:10] + c;
    if (b[4]) m[24:20] = m[19:15] + c;
    if (b[5]) m[29:25] = m[24:20] + c;
    if (b[6]) m[34:30] = m[29:25] + c;
    if (b[7]) m[39:35] = m[34:30] + c;
  end
  assign z0 = m[39:35];
endmodule
"""


SV_K85_A = """\
module top(input logic [1:0] ridx, input logic [8:0] d0, d1, d2, d3, output logic [7:0] y);
  typedef struct packed { logic vld; logic [7:0] data; } e_t;
  e_t [3:0] mem;
  assign mem = {d3, d2, d1, d0};
  function automatic logic [7:0] sel(input e_t [3:0] t, input logic [1:0] i);
    return t[i].data;
  endfunction
  assign y = sel(mem, ridx);
endmodule
"""

SV_K85_A_DIRECT = """\
module top(input logic [1:0] ridx, input logic [8:0] d0, d1, d2, d3, output logic [7:0] y);
  typedef struct packed { logic vld; logic [7:0] data; } e_t;
  e_t [3:0] mem;
  assign mem = {d3, d2, d1, d0};
  assign y = mem[ridx].data;
endmodule
"""

SV_K85_B = """\
module top(
  input logic clk,
  input logic [3:0] ridx, r2, wi,
  input logic we,
  input logic [7:0] wd, k,
  output logic [7:0] y, y_ctl, y_other
);
  typedef struct packed { logic vld; logic [7:0] data; } e_t;
  e_t [15:0] mem;
  always_ff @(posedge clk) if (we) begin mem[wi].data <= wd; mem[wi].vld <= 1'b1; end
  function automatic logic [7:0] sel(input e_t [15:0] t, input logic [3:0] i);
    return t[i].data;
  endfunction
  assign y = sel(mem, ridx) + k;
  assign y_ctl = mem[ridx].data + k;
  assign y_other = mem[r2].data + k;
endmodule
"""


def _gen_k85_struct_ff(depth, idx_w):
    return (
        f"module top(input logic clk, input logic [{idx_w - 1}:0] ridx, wi, "
        f"input logic we, input logic [7:0] wd, k, output logic [7:0] y);\n"
        "  typedef struct packed { logic vld; logic [7:0] data; } e_t;\n"
        f"  e_t [{depth - 1}:0] mem;\n"
        "  always_ff @(posedge clk) if (we) begin mem[wi].data <= wd; mem[wi].vld <= 1'b1; end\n"
        f"  function automatic logic [7:0] sel(input e_t [{depth - 1}:0] t, input logic [{idx_w - 1}:0] i);\n"
        "    return t[i].data;\n"
        "  endfunction\n"
        "  assign y = sel(mem, ridx) + k;\n"
        "endmodule\n"
    )


def _gen_k85_struct_ff_direct(depth, idx_w):
    return (
        f"module top(input logic clk, input logic [{idx_w - 1}:0] ridx, wi, "
        f"input logic we, input logic [7:0] wd, k, output logic [7:0] y);\n"
        "  typedef struct packed { logic vld; logic [7:0] data; } e_t;\n"
        f"  e_t [{depth - 1}:0] mem;\n"
        "  always_ff @(posedge clk) if (we) begin mem[wi].data <= wd; mem[wi].vld <= 1'b1; end\n"
        "  assign y = mem[ridx].data + k;\n"
        "endmodule\n"
    )


SV_K85_UNPACKED = """\
module top(input logic [3:0] ridx, input logic [8:0] d [0:15], output logic [7:0] y, y_ctl);
  typedef struct packed { logic vld; logic [7:0] data; } e_t;
  e_t mem [0:15];
  genvar g;
  generate for (g = 0; g < 16; g++) assign mem[g] = d[g]; endgenerate
  function automatic logic [7:0] sel(input e_t t [0:15], input logic [3:0] i);
    return t[i].data;
  endfunction
  assign y = sel(mem, ridx);
  assign y_ctl = mem[ridx].data;
endmodule
"""

SV_K85_NESTED = """\
module top(input logic [1:0] ridx, input logic [8:0] d0, d1, d2, d3, output logic [7:0] y);
  typedef struct packed { logic vld; logic [7:0] data; } inner_t;
  typedef struct packed { inner_t sub; } e_t;
  e_t [3:0] mem;
  assign mem = {d3, d2, d1, d0};
  function automatic logic [7:0] sel(input e_t [3:0] t, input logic [1:0] i);
    return t[i].sub.data;
  endfunction
  assign y = sel(mem, ridx);
endmodule
"""

SV_K85_SLICE_STATIC = """\
module top(input logic [1:0] ridx, input logic [8:0] d0, d1, d2, d3, output logic [3:0] y);
  typedef struct packed { logic vld; logic [7:0] data; } e_t;
  e_t [3:0] mem;
  assign mem = {d3, d2, d1, d0};
  function automatic logic [3:0] sel(input e_t [3:0] t, input logic [1:0] i);
    return t[i].data[3:0];
  endfunction
  assign y = sel(mem, ridx);
endmodule
"""

SV_K85_SLICE_DYN = """\
module top(input logic [1:0] ridx, input logic [2:0] j, input logic [8:0] d0, d1, d2, d3, output logic y);
  typedef struct packed { logic vld; logic [7:0] data; } e_t;
  e_t [3:0] mem;
  assign mem = {d3, d2, d1, d0};
  function automatic logic sel(input e_t [3:0] t, input logic [1:0] i, input logic [2:0] b);
    return t[i].data[b];
  endfunction
  assign y = sel(mem, ridx, j);
endmodule
"""

SV_K85_MDIM = """\
module top(input logic [1:0] ridx, jdx, input logic [8:0] d [0:15], output logic [7:0] y);
  typedef struct packed { logic vld; logic [7:0] data; } e_t;
  e_t [3:0][3:0] mem;
  genvar r, c;
  generate for (r = 0; r < 4; r++) for (c = 0; c < 4; c++) assign mem[r][c] = d[r * 4 + c]; endgenerate
  function automatic logic [7:0] sel(input e_t [3:0][3:0] t, input logic [1:0] i, input logic [1:0] j);
    return t[i][j].data;
  endfunction
  assign y = sel(mem, ridx, jdx);
endmodule
"""

SV_K85_STATIC_IDX = """\
module top(input logic [8:0] d0, d1, d2, d3, output logic [7:0] y);
  typedef struct packed { logic vld; logic [7:0] data; } e_t;
  e_t [3:0] mem;
  assign mem = {d3, d2, d1, d0};
  function automatic logic [7:0] sel(input e_t [3:0] t, input logic [1:0] i);
    return t[i].data;
  endfunction
  assign y = sel(mem, 2'd1);
endmodule
"""

SV_K81R = """\
module top(input logic [7:0] p, w, output logic [7:0] y0, y1, y2, y3);
  function automatic logic [7:0] g(input logic [7:0] p, w); logic [7:0] x; g = p << x[2:0]; endfunction
  function automatic logic [7:0] g2(input logic [7:0] p, w); logic [7:0] x; g2 = p >>> x[2:0]; endfunction
  function automatic logic [7:0] g3(input logic [7:0] p, w); logic [7:0] x; g3 = p << (x[2:0] + 3'd1); endfunction
  assign y0 = g(p + w, w);
  assign y1 = g(p, w);
  assign y2 = g2(p, w);
  assign y3 = g3(p, w);
endmodule
"""

SV_K81R_PORT_CTL = """\
module top(input logic [7:0] p, w, x, output logic [7:0] y0, y1, y2, y3);
  function automatic logic [7:0] g(input logic [7:0] p, w, x); g = p << x[2:0]; endfunction
  function automatic logic [7:0] g2(input logic [7:0] p, w, x); g2 = p >>> x[2:0]; endfunction
  function automatic logic [7:0] g3(input logic [7:0] p, w, x); g3 = p << (x[2:0] + 3'd1); endfunction
  assign y0 = g(p + w, w, x);
  assign y1 = g(p, w, x);
  assign y2 = g2(p, w, x);
  assign y3 = g3(p, w, x);
endmodule
"""

SV_K81R_EXTRA = """\
module top(input logic [7:0] p, input logic [7:0] mem [0:7], output logic [7:0] y_bare, y_sel, y_init);
  function automatic logic [7:0] f_bare(input logic [7:0] a);
    logic [7:0] x;
    return a << x;
  endfunction
  function automatic logic [7:0] f_sel(input logic [7:0] m [0:7]);
    logic [7:0] x;
    return m[x[2:0]];
  endfunction
  function automatic logic [7:0] f_init(input logic [7:0] a);
    logic [7:0] x = 8'd0;
    return a << x[2:0];
  endfunction
  assign y_bare = f_bare(p);
  assign y_sel = f_sel(mem);
  assign y_init = f_init(p);
endmodule
"""


def _gen_k86_dag(rows, use_ps=True):
    s0, s3 = ("0 +: 5", "3 +: 5") if use_ps else ("4:0", "7:3")
    lines = [
        "module top(input logic [7:0] q [0:15], input logic [63:0] b, input logic [31:0] c, input logic [3:0] jj, output logic [7:0] y0);",
        f"  logic [{rows - 1}:0][7:0] m;",
        "  always_comb begin",
        f"    for (int i = 0; i < {rows}; i++) m[i] = q[i];",
    ]
    for i in range(1, rows):
        lines.append(f"    m[{i}][{s0}] = m[{i - 1}][{s3}] + c[4:0];")
        lines.append(f"    m[{i}][{s0}] = m[{i - 1}][{s0}] + c[5:1];")
        lines.append(f"    m[{i}][{s3}] = m[{i}][{s0}] + c[6:2];")
        lines.append(f"    m[{i}][{s3}] = m[{i - 1}][{s3}] + c[7:3];")
    lines.append("  end")
    lines.append(f"  assign y0 = m[{rows - 1}];")
    lines.append("endmodule")
    return "\n".join(lines) + "\n"


def _gen_k86_1jj(rows, use_ps=True):
    s0, s3 = ("0 +: 5", "3 +: 5") if use_ps else ("4:0", "7:3")
    lines = [
        "module top(input logic [7:0] q [0:15], input logic [63:0] b, input logic [31:0] c, input logic [3:0] jj, output logic [7:0] y0);",
        f"  logic [{rows - 1}:0][7:0] m;",
        "  always_comb begin",
        f"    for (int i = 0; i < {rows}; i++) m[i] = q[i];",
    ]
    for i in range(1, rows):
        lines.append(f"    m[{i}][{s0}] = m[{i - 1}][{s3}] + c[4:0];")
        lines.append(f"    m[{i}][{s0}] = m[{i - 1}][{s0}] + c[5:1];")
        lines.append(f"    m[{i}][{s3}] = m[{i}][{s0}] + c[6:2];")
        lines.append(f"    m[{i}][{s3}] = m[{i - 1}][{s3}] + c[7:3];")
        lines.append(f"    m[{i}][{s0}] = m[jj][{s0}] ^ c[8:4];")
    lines.append("  end")
    lines.append(f"  assign y0 = m[{rows - 1}];")
    lines.append("endmodule")
    return "\n".join(lines) + "\n"


def _gen_k86_dyn_jj(rows, use_ps=True):
    s0, s3 = ("0 +: 5", "3 +: 5") if use_ps else ("4:0", "7:3")
    lines = [
        "module top(input logic [7:0] q [0:15], input logic [63:0] b, input logic [31:0] c, input logic [3:0] jj, output logic [7:0] y0);",
        f"  logic [{rows - 1}:0][7:0] m;",
        "  always_comb begin",
        f"    for (int i = 0; i < {rows}; i++) m[i] = q[i];",
    ]
    for i in range(1, rows):
        lines.append(f"    m[{i}][{s0}] = m[{i - 1}][{s3}] + c[4:0];")
        lines.append(f"    m[{i}][{s0}] = m[{i - 1}][{s0}] + c[5:1];")
        lines.append(f"    m[{i}][{s3}] = m[{i}][{s0}] + c[6:2];")
        lines.append(f"    m[{i}][{s3}] = m[{i - 1}][{s3}] + c[7:3];")
        lines.append(f"    m[{i}][{s0}] = m[jj][{s3}] + c[8:4];")
        lines.append(f"    m[{i}][{s3}] = m[jj][{s0}] + c[9:5];")
    lines.append("  end")
    lines.append(f"  assign y0 = m[{rows - 1}];")
    lines.append("endmodule")
    return "\n".join(lines) + "\n"


def _gen_k86_wrap(rows, use_ps=True):
    s0, s3 = ("0 +: 5", "3 +: 5") if use_ps else ("4:0", "7:3")
    lines = [
        "module top(input logic [7:0] q [0:15], input logic [63:0] b, input logic [31:0] c, input logic [3:0] jj, output logic [7:0] y0);",
        f"  logic [{rows - 1}:0][7:0] m;",
        "  always_comb begin",
        f"    for (int i = 0; i < {rows}; i++) m[i] = q[i];",
    ]
    for i in range(rows):
        p = (i - 1) % rows
        lines.append(f"    m[{i}][{s0}] = m[{p}][{s3}] + c[4:0];")
        lines.append(f"    m[{i}][{s0}] = m[{p}][{s0}] + c[5:1];")
        lines.append(f"    m[{i}][{s3}] = m[{i}][{s0}] + c[6:2];")
        lines.append(f"    m[{i}][{s3}] = m[{p}][{s3}] + c[7:3];")
    lines.append("  end")
    lines.append(f"  assign y0 = m[{rows - 1}];")
    lines.append("endmodule")
    return "\n".join(lines) + "\n"


def _gen_k86_bidir(rows, use_ps=True):
    s0, s3 = ("0 +: 5", "3 +: 5") if use_ps else ("4:0", "7:3")
    lines = [
        "module top(input logic [7:0] q [0:15], input logic [63:0] b, input logic [31:0] c, input logic [3:0] jj, output logic [7:0] y0);",
        f"  logic [{rows - 1}:0][7:0] m;",
        "  always_comb begin",
        f"    for (int i = 0; i < {rows}; i++) m[i] = q[i];",
    ]
    for i in range(1, rows):
        lines.append(f"    m[{i}][{s0}] = m[{i - 1}][{s3}] + c[4:0];")
        lines.append(f"    m[{i}][{s0}] = m[{i - 1}][{s0}] + c[5:1];")
        lines.append(f"    m[{i}][{s3}] = m[{i}][{s0}] + c[6:2];")
        lines.append(f"    m[{i}][{s3}] = m[{i - 1}][{s3}] + c[7:3];")
        lines.append(f"    m[{i - 1}][{s0}] = m[{i}][{s0}] ^ c[8:4];")
        lines.append(f"    m[{i - 1}][{s3}] = m[{i}][{s3}] ^ c[9:5];")
    lines.append("  end")
    lines.append(f"  assign y0 = m[{rows - 1}];")
    lines.append("endmodule")
    return "\n".join(lines) + "\n"


class PR2ReviewRound27Test(unittest.TestCase):
    def test_01_keep82_residual_flat_vectors_and_perms(self):
        proc, data, dt = _run_sv_json(SV_K82R_1D)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertAlmostEqual(_ep_comb(data)["top.z0"], 32.0, places=4)
        self.assertLess(dt, 3.0)

        for n, step, expected, lim in (
            (9, 4, 54.0, 3.0),
            (16, 3, 96.0, 3.0),
            (64, 3, 384.0, 3.0),
            (130, 3, 780.0, 5.0),
        ):
            p, d, dt = _run_sv_json(_gen_stride(n, step), timeout_s=30)
            self.assertEqual(p.returncode, 0, (n, step, p.stderr))
            self.assertAlmostEqual(_ep_comb(d)["top.z0"], expected, places=4, msg=f"stride {n}/{step}")
            self.assertLess(dt, lim, f"stride {n}/{step} took {dt:.2f}s")

        rng = random.Random(20261229)
        for trial in range(20):
            n = rng.randint(6, 12)
            order = list(range(n))
            rng.shuffle(order)
            ops = ["^" if (i % 2 == 0) else "+" for i in range(n)]
            expected = sum(1.6 if op == "^" else 6.0 for op in ops)
            p, d, _ = _run_sv_json(_gen_flat_perm(n, order, ops=ops))
            self.assertEqual(p.returncode, 0, (trial, n, order, p.stderr))
            got = _ep_comb(d)["top.z0"]
            self.assertGreaterEqual(got + 1e-6, expected, f"trial={trial} n={n} order={order} got={got} exp={expected}")

        # Statement-order invariance: SV_K82 == SV_K82_REV and independent statements.
        p1, d1, _ = _run_sv_json(r26.SV_K82)
        p2, d2, _ = _run_sv_json(r26.SV_K82_REV)
        self.assertEqual(p1.returncode, 0, p1.stderr)
        self.assertEqual(p2.returncode, 0, p2.stderr)
        self.assertAlmostEqual(_ep_comb(d1)["top.z0"], _ep_comb(d2)["top.z0"], places=4)

        base_indep = None
        for order in ((0, 1, 2, 3, 4, 5), (5, 4, 3, 2, 1, 0), (3, 0, 5, 2, 4, 1), (2, 5, 1, 4, 0, 3)):
            pi, di, _ = _run_sv_json(_gen_indep_perm(6, order))
            self.assertEqual(pi.returncode, 0, pi.stderr)
            cur = _ep_comb(di)["top.z0"]
            if base_indep is None:
                base_indep = cur
            else:
                self.assertAlmostEqual(cur, base_indep, places=4)

        # True directed ring check (must stay finite, non-zero, and deterministic).
        pr, dr, dtr = _run_sv_json(SV_TRUE_RING)
        self.assertEqual(pr.returncode, 0, pr.stderr)
        self.assertGreater(_ep_comb(dr)["top.z0"], 0.0)
        self.assertLess(dtr, 3.0)

    def test_02_keep85_struct_array_func_arg(self):
        pa, da, _ = _run_sv_json(SV_K85_A)
        pd, dd, _ = _run_sv_json(SV_K85_A_DIRECT)
        self.assertEqual(pa.returncode, 0, pa.stderr)
        self.assertEqual(pd.returncode, 0, pd.stderr)
        self.assertAlmostEqual(_ep_comb(da)["top.y"], 3.4, places=4)
        self.assertAlmostEqual(_ep_comb(da)["top.y"], _ep_comb(dd)["top.y"], places=4)

        pb, db, _ = _run_sv_json(SV_K85_B)
        self.assertEqual(pb.returncode, 0, pb.stderr)
        self.assertNotIn("[DYNSEL-MEMO] endpoints=", pb.stderr)
        self.assertNotIn("[ERROR]", pb.stderr)
        cb, tb = _ep_comb(db), _ep_total(db)
        for k in ("top.y", "top.y_ctl", "top.y_other"):
            self.assertAlmostEqual(cb[k], 12.8, places=4, msg=k)
            self.assertAlmostEqual(tb[k], 14.8, places=4, msg=k)

        for depth, idx_w in ((4, 2), (8, 3), (16, 4), (64, 6)):
            pf, df, _ = _run_sv_json(_gen_k85_struct_ff(depth, idx_w))
            pfd, dfd, _ = _run_sv_json(_gen_k85_struct_ff_direct(depth, idx_w))
            self.assertEqual(pf.returncode, 0, (depth, pf.stderr))
            self.assertEqual(pfd.returncode, 0, (depth, pfd.stderr))
            self.assertAlmostEqual(_ep_comb(df)["top.y"], _ep_comb(dfd)["top.y"], places=4, msg=f"depth={depth}")

        pu, du, _ = _run_sv_json(SV_K85_UNPACKED)
        self.assertEqual(pu.returncode, 0, pu.stderr)
        eu = _ep_comb(du)
        self.assertIn("top.y", eu)
        self.assertAlmostEqual(eu["top.y"], eu["top.y_ctl"], places=4)

        for name, sv, exp in (
            ("nested", SV_K85_NESTED, 3.4),
            ("slice_static", SV_K85_SLICE_STATIC, 3.4),
            ("slice_dyn", SV_K85_SLICE_DYN, 8.5),
            ("mdim", SV_K85_MDIM, 3.4),
        ):
            pv, dv, _ = _run_sv_json(sv)
            self.assertEqual(pv.returncode, 0, (name, pv.stderr))
            self.assertAlmostEqual(_ep_comb(dv)["top.y"], exp, places=4, msg=name)

        ps, ds, _ = _run_sv_json(SV_K85_STATIC_IDX)
        self.assertEqual(ps.returncode, 0, ps.stderr)
        self.assertNotIn("top.y", _ep_comb(ds))

    def test_03_keep81_residual_uninit_shift(self):
        pr, dr, _ = _run_sv_json(SV_K81R)
        pc, dc, _ = _run_sv_json(SV_K81R_PORT_CTL)
        self.assertEqual(pr.returncode, 0, pr.stderr)
        self.assertEqual(pc.returncode, 0, pc.stderr)
        er, ec = _ep_comb(dr), _ep_comb(dc)
        for k, exp in (("top.y0", 11.1), ("top.y1", 5.1), ("top.y2", 5.1), ("top.y3", 9.1)):
            self.assertAlmostEqual(er[k], exp, places=4, msg=k)
            self.assertAlmostEqual(er[k], ec[k], places=4, msg=k)

        pe, de, _ = _run_sv_json(SV_K81R_EXTRA)
        self.assertEqual(pe.returncode, 0, pe.stderr)
        ee = _ep_comb(de)
        self.assertAlmostEqual(ee["top.y_bare"], 5.1, places=4)
        self.assertIn("top.y_sel", ee)
        self.assertGreater(ee["top.y_sel"], 0.0)
        self.assertNotIn("top.y_init", ee)

    def test_04_keep86_reconvergent_indexed_part_select(self):
        cases = (
            ("dag", _gen_k86_dag, (4, 6, 8, 12)),
            ("1jj", _gen_k86_1jj, (6, 8)),
            ("dyn_jj", _gen_k86_dyn_jj, (4, 6, 8)),
            ("wrap", _gen_k86_wrap, (6, 8, 12)),
            ("bidir", _gen_k86_bidir, (6, 8)),
        )
        for name, gen_fn, rows_list in cases:
            for rows in rows_list:
                pp, dp, dtp = _run_sv_json(gen_fn(rows, True), timeout_s=15)
                pc, dc, dtc = _run_sv_json(gen_fn(rows, False), timeout_s=15)
                self.assertEqual(pp.returncode, 0, (name, rows, pp.stderr))
                self.assertEqual(pc.returncode, 0, (name, rows, pc.stderr))
                self.assertLess(dtp, 2.0, f"{name}_{rows}_+: took {dtp:.2f}s")
                self.assertLess(dtc, 2.0, f"{name}_{rows}_: took {dtc:.2f}s")
                ep, ec = _ep_comb(dp), _ep_comb(dc)
                self.assertIn("top.y0", ep, f"{name}_{rows}_+: missing top.y0")
                self.assertIn("top.y0", ec, f"{name}_{rows}_: missing top.y0")
                self.assertAlmostEqual(ep["top.y0"], ec["top.y0"], places=4, msg=f"{name}_{rows}")

        for name, sv, mti_cap in (
            ("dag_6_ps", _gen_k86_dag(6, True), 200),
            ("dyn_jj_6_ps", _gen_k86_dyn_jj(6, True), 250),
            ("wrap_6_ps", _gen_k86_wrap(6, True), 250),
        ):
            data, mti_cnt, dt = _run_sv_with_mti(sv)
            self.assertIn("top.y0", _ep_comb(data), name)
            self.assertLess(mti_cnt, mti_cap, f"{name} mti={mti_cnt}")
            self.assertLess(dt, 2.0, f"{name} dt={dt:.2f}s")

    def test_05_cross_mode_equivalence(self):
        reps = (
            ("k82r", SV_K82R_1D),
            ("k85b", SV_K85_B),
            ("k81r", SV_K81R),
            ("k86_dag6", _gen_k86_dag(6, True)),
            ("k86_dyn6", _gen_k86_dyn_jj(6, True)),
        )
        for name, sv in reps:
            p0, d0, _ = _run_sv_json(sv, env_extra={"LDE_O1_MEMO": "0"})
            p1, d1, _ = _run_sv_json(sv, env_extra={"LDE_O1_MEMO": "1"})
            self.assertEqual(p0.returncode, 0, (name, "o1=0", p0.stderr))
            self.assertEqual(p1.returncode, 0, (name, "o1=1", p1.stderr))
            self.assertEqual(_ep_comb(d0), _ep_comb(d1), f"{name} O1_MEMO mismatch")

            pw, dw, _ = _run_sv_json(sv, env_extra={"LDE_W27_AGREE": "1", "LDE_W28_M3": "1"})
            self.assertEqual(pw.returncode, 0, (name, "w27+m3", pw.stderr))
            self.assertEqual(_ep_comb(d1), _ep_comb(dw), f"{name} W27+M3 mismatch")

            pp, dp, _ = _run_sv_json(sv, extra_args=("--workers", "2"))
            self.assertEqual(pp.returncode, 0, (name, "workers=2", pp.stderr))
            self.assertEqual(_ep_comb(d1), _ep_comb(dp), f"{name} workers=2 mismatch")

            (pc1, dc1), (pc2, dc2) = _run_sv_cache(sv)
            self.assertEqual(pc1.returncode, 0, (name, "cache1", pc1.stderr))
            self.assertEqual(pc2.returncode, 0, (name, "cache2", pc2.stderr))
            self.assertEqual(_ep_comb(d1), _ep_comb(dc1), f"{name} cache1 mismatch")
            self.assertEqual(_ep_comb(d1), _ep_comb(dc2), f"{name} cache2 mismatch")

    def test_06_verifier_r1_regressions(self):
        import delay_calc
        import fo4_state
        # Finding #1: Site B struct-member slice overlapping sibling edge in _scc_direct_dep_graph.
        fo4_state.reset_global_state()
        try:
            gmap = {
                "m": {"kind": "IdentifierName", "identifier": {"text": "p"}},
                "m[0]": {"kind": "IdentifierName", "identifier": {"text": "p0"}},
                "m[0].f[3:0]": {"kind": "IdentifierName", "identifier": {"text": "m[0].f[2:0]"}},
                "m[0].f[5:2]": {
                    "kind": "AddExpression",
                    "left": {"kind": "IdentifierName", "identifier": {"text": "a"}},
                    "right": {"kind": "IdentifierName", "identifier": {"text": "b"}},
                    "operatorToken": {"text": "+"},
                },
            }
            fo4_state._ARRAY_BASE_INDEX["m["] = ["m[0]", "m[0].f[3:0]", "m[0].f[5:2]"]
            comp = frozenset(("m[0].f[3:0]", "m[0].f[5:2]"))
            comp_ordered = ("m[0].f[3:0]", "m[0].f[5:2]")
            ctx = delay_calc.RunCtx(gmap, {}, delay_calc.DepSet(), set(), {})
            preds, _, _ = delay_calc._scc_direct_dep_graph(ctx, comp, comp_ordered, frozenset(), gmap)
            self.assertIn("m[0].f[5:2]", preds["m[0].f[3:0]"])
        finally:
            fo4_state.reset_global_state()

        # Finding #2: ScopedName(ElementSelectExpression(mem, ridx), sub) inside ArtificialExprMember.
        fo4_state.reset_global_state()
        _saved_svcs = (
            delay_calc._is_parameter_name,
            delay_calc.get_bit_width_from_elaborator,
            delay_calc._lazy_splice_for,
            delay_calc._inst_params_svc,
            delay_calc._inst_all_params_svc,
        )
        try:
            _widths = {
                "top.mem": 36, "top.mem[0]": 9, "top.mem[0].sub": 9,
                "top.mem[0].sub.data": 8, "top.ridx": 2, "top.a": 8, "top.b": 8,
            }
            delay_calc.set_elab_services(
                lambda *_a, **_kw: False,
                lambda _imap, nm, *_a, **_kw: _widths.get(nm, 0),
                lambda *_a, **_kw: None,
            )
            gmap = {
                "top.mem[0].sub.data": {
                    "kind": "BinaryExpression",
                    "left": {"kind": "IdentifierName", "identifier": {"text": "top.a"}},
                    "right": {"kind": "IdentifierName", "identifier": {"text": "top.b"}},
                    "operatorToken": {"text": "+"},
                },
                "top.mem[1].sub.data": {"kind": "IdentifierName", "identifier": {"text": "top.a"}},
                "top.mem[2].sub.data": {"kind": "IdentifierName", "identifier": {"text": "top.a"}},
                "top.mem[3].sub.data": {"kind": "IdentifierName", "identifier": {"text": "top.a"}},
            }
            fo4_state._ARRAY_BASE_INDEX["top.mem["] = [
                "top.mem[0].sub.data", "top.mem[1].sub.data",
                "top.mem[2].sub.data", "top.mem[3].sub.data",
            ]
            fo4_state._STRUCT_MEMBER_CHILDREN["top.mem[0].sub"] = ["top.mem[0].sub.data"]
            fo4_state._STRUCT_MEMBER_CHILDREN["top.mem[0]"] = ["top.mem[0].sub"]
            fo4_state._STRUCT_MEMBER_CHILDREN["top.mem[0].sub.data"] = []
            fo4_state._STRUCT_MEMBER_CHILDREN["top.mem[top.ridx].sub.data"] = []

            class _FakeSym:
                kind = "Port"

            class _FakeScope:
                def find(self, nm):
                    return _FakeSym() if nm == "ridx" else None

            fake_imap = {"top": _FakeScope()}
            ese_node = {
                "kind": "ArtificialExprMember",
                "expr": {
                    "kind": "ScopedName",
                    "left": {
                        "kind": "ElementSelectExpression",
                        "left": {"kind": "IdentifierName", "identifier": {"text": "top.mem"}},
                        "selector": {
                            "kind": "BitSelect",
                            "expr": {"kind": "IdentifierName", "identifier": {"text": "top.ridx"}},
                        },
                    },
                    "separator": {"kind": "Dot", "text": "."},
                    "right": {"kind": "IdentifierName", "identifier": {"text": "sub"}},
                },
                "member_tag": {"kind": "Identifier", "text": "data"},
            }
            isn_node = {
                "kind": "ArtificialExprMember",
                "expr": {
                    "kind": "ScopedName",
                    "left": {
                        "kind": "IdentifierSelectName",
                        "identifier": {"kind": "Identifier", "text": "top.mem"},
                        "selectors": [{
                            "kind": "ElementSelect",
                            "selector": {
                                "kind": "BitSelect",
                                "expr": {"kind": "IdentifierName", "identifier": {"text": "top.ridx"}},
                            },
                        }],
                    },
                    "separator": {"kind": "Dot", "text": "."},
                    "right": {"kind": "IdentifierName", "identifier": {"text": "sub"}},
                },
                "member_tag": {"kind": "Identifier", "text": "data"},
            }
            ctx_e = delay_calc.RunCtx(gmap, {}, delay_calc.DepSet(), set(), fake_imap)
            ctx_i = delay_calc.RunCtx(gmap, {}, delay_calc.DepSet(), set(), fake_imap)
            d_ese, st_ese = delay_calc.calculate_tree_delay(ese_node, ctx_e, 1)
            d_isn, st_isn = delay_calc.calculate_tree_delay(isn_node, ctx_i, 1)
            self.assertAlmostEqual(d_ese, d_isn, places=4)
            self.assertTrue(
                any("DynSel" in (s.get("operator") or "") for s in st_ese),
                f"Expected DynSel stage in ESE form, got {[s.get('operator') for s in st_ese]}",
            )
            self.assertTrue(
                any("DynSel" in (s.get("operator") or "") for s in st_isn),
                f"Expected DynSel stage in ISN form, got {[s.get('operator') for s in st_isn]}",
            )
            self.assertGreater(d_ese, 6.0)
        finally:
            delay_calc.set_elab_services(*_saved_svcs)
            fo4_state.reset_global_state()

        # Finding #3: uninitialized struct local field used as shift amount.
        sv_uninit_struct = (
            "module top(input logic [7:0] p, output logic [7:0] y);\n"
            "  typedef struct packed { logic [7:0] x; } s_t;\n"
            "  function automatic logic [7:0] f(input logic [7:0] a);\n"
            "    s_t s;\n"
            "    return a << s.x[2:0];\n"
            "  endfunction\n"
            "  assign y = f(p);\n"
            "endmodule\n"
        )
        ps3, ds3, _ = _run_sv_json(sv_uninit_struct)
        self.assertEqual(ps3.returncode, 0, ps3.stderr)
        self.assertAlmostEqual(_ep_comb(ds3)["top.y"], 5.1, places=4)

        # Finding #8d: SV_TRUE_RING reversed statement order equality.
        ring_lines = SV_TRUE_RING.splitlines()
        body_stmts = ring_lines[4:12]
        sv_ring_rev = "\n".join(ring_lines[:4] + list(reversed(body_stmts)) + ring_lines[12:]) + "\n"
        pf, df, _ = _run_sv_json(SV_TRUE_RING)
        pr, dr, _ = _run_sv_json(sv_ring_rev)
        self.assertEqual(pf.returncode, 0, pf.stderr)
        self.assertEqual(pr.returncode, 0, pr.stderr)
        self.assertAlmostEqual(_ep_comb(df)["top.z0"], _ep_comb(dr)["top.z0"], places=4)


if __name__ == "__main__":
    unittest.main()
