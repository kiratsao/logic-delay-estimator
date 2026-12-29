#!/usr/bin/env python3
"""PR #2 Round 25 review regression suite (KEEP-79, KEEP-73r, KEEP-75r, NOTE-160, KEEP-77r, KEEP-78r, KEEP-80)."""

import glob
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
if SRC not in sys.path:
    sys.path.insert(0, SRC)


def _run_lde_json(sv_files, top, extra_args=(), env_extra=None, timeout_s=60):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r25_") as td:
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


def _run_lde_noreport(sv_files, top, extra_args=(), timeout_s=60):
    cmd = [
        sys.executable, "-B", os.path.join(SRC, "cli.py"),
        "--top", top, "--no-report",
    ]
    cmd.extend(extra_args)
    cmd.extend(sv_files)
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    t0 = time.monotonic()
    proc = subprocess.run(
        cmd, cwd=ROOT, env=env, capture_output=True, text=True, timeout=timeout_s
    )
    dt = time.monotonic() - t0
    return proc, dt


def _run_lde_cache(sv_file, top="top", timeout_s=60):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r25c_") as td:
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


SV_S1_PACKED = """\
module top(input logic [31:0] b, c, input logic [7:0] q [0:3], input logic [1:0] sel, output logic [7:0] y, output logic [4:0] z0, z1);
  typedef struct packed { logic [7:0] f; } s_t;
  s_t s [0:3];
  always_comb begin
    for (int i = 0; i < 4; i++) s[i].f = q[i];
    for (int i = 0; i < 4; i++) begin
      if (b[2*i]) s[i].f[7:3] = s[i].f[4:0] + c[4:0];
      if (i < 3 && b[2*i+1]) s[(i+1)%4].f[4:0] = s[i].f[7:3] + c[9:5];
    end
    for (int i = 3; i >= 0; i--) begin
      if (b[2*i+16]) s[i].f[4:0] = s[i].f[7:3] + c[14:10];
      if (i > 0 && b[2*i+17]) s[(i+3)%4].f[7:3] = s[i].f[4:0] + c[19:15];
    end
  end
  assign y = s[sel].f;
  assign z0 = s[0].f[4:0];
  assign z1 = s[3].f[7:3];
endmodule
"""

SV_S1_UNPACKED = SV_S1_PACKED.replace("typedef struct packed", "typedef struct")

SV_S1_NOSTRUCT = """\
module top(input logic [31:0] b, c, input logic [7:0] q [0:3], input logic [1:0] sel, output logic [7:0] y, output logic [4:0] z0, z1);
  logic [7:0] s [0:3];
  always_comb begin
    for (int i = 0; i < 4; i++) s[i] = q[i];
    for (int i = 0; i < 4; i++) begin
      if (b[2*i]) s[i][7:3] = s[i][4:0] + c[4:0];
      if (i < 3 && b[2*i+1]) s[(i+1)%4][4:0] = s[i][7:3] + c[9:5];
    end
    for (int i = 3; i >= 0; i--) begin
      if (b[2*i+16]) s[i][4:0] = s[i][7:3] + c[14:10];
      if (i > 0 && b[2*i+17]) s[(i+3)%4][7:3] = s[i][4:0] + c[19:15];
    end
  end
  assign y = s[sel];
  assign z0 = s[0][4:0];
  assign z1 = s[3][7:3];
endmodule
"""

SV_H_STRUCT_UD = """\
module top(input logic clk, input logic [31:0] b, c, input logic [7:0] q [0:3], input logic [1:0] sel, output logic [7:0] y0_q, output logic [4:0] z0_q, z1_q);
  typedef struct packed { logic [7:0] f; } s_t;
  s_t s [0:3];
  always_comb begin
    for (int i = 0; i < 4; i++) s[i].f = q[i];
    for (int i = 0; i < 4; i++) begin
      if (b[2*i]) s[i].f[7:3] = s[i].f[4:0] + c[4:0];
      if (i < 3 && b[2*i+1]) s[(i+1)%4].f[4:0] = s[i].f[7:3] + c[9:5];
    end
    for (int i = 3; i >= 0; i--) begin
      if (b[2*i+16]) s[i].f[4:0] = s[i].f[7:3] + c[14:10];
      if (i > 0 && b[2*i+17]) s[(i+3)%4].f[7:3] = s[i].f[4:0] + c[19:15];
    end
  end
  always_ff @(posedge clk) begin
    y0_q <= s[sel].f;
    z0_q <= s[0].f[4:0];
    z1_q <= s[3].f[7:3];
  end
endmodule
"""

SV_S1_DOWNUP = """\
module top(input logic [31:0] b, c, input logic [7:0] q [0:3], input logic [1:0] sel, output logic [7:0] y, output logic [4:0] z0, z1);
  typedef struct packed { logic [7:0] f; } s_t;
  s_t s [0:3];
  always_comb begin
    for (int i = 0; i < 4; i++) s[i].f = q[i];
    for (int i = 3; i >= 0; i--) begin
      if (b[2*i+16]) s[i].f[4:0] = s[i].f[7:3] + c[14:10];
      if (i > 0 && b[2*i+17]) s[(i+3)%4].f[7:3] = s[i].f[4:0] + c[19:15];
    end
    for (int i = 0; i < 4; i++) begin
      if (b[2*i]) s[i].f[7:3] = s[i].f[4:0] + c[4:0];
      if (i < 3 && b[2*i+1]) s[(i+1)%4].f[4:0] = s[i].f[7:3] + c[9:5];
    end
  end
  assign y = s[sel].f;
  assign z0 = s[0].f[4:0];
  assign z1 = s[3].f[7:3];
endmodule
"""

SV_S1_ZIGZAG = """\
module top(input logic [31:0] b, c, input logic [7:0] q [0:3], input logic [1:0] sel, output logic [7:0] y, output logic [4:0] z0, z1);
  typedef struct packed { logic [7:0] f; } s_t;
  s_t s [0:3];
  always_comb begin
    for (int i = 0; i < 4; i++) s[i].f = q[i];
    if (b[0]) s[0].f[7:3] = s[0].f[4:0] + c[4:0];
    if (b[1]) s[3].f[4:0] = s[0].f[7:3] + c[9:5];
    if (b[2]) s[3].f[7:3] = s[3].f[4:0] + c[4:0];
    if (b[3]) s[1].f[4:0] = s[3].f[7:3] + c[9:5];
    if (b[4]) s[1].f[7:3] = s[1].f[4:0] + c[4:0];
    if (b[5]) s[2].f[4:0] = s[1].f[7:3] + c[9:5];
    if (b[6]) s[2].f[7:3] = s[2].f[4:0] + c[4:0];
    if (b[16]) s[2].f[4:0] = s[2].f[7:3] + c[14:10];
    if (b[17]) s[1].f[7:3] = s[2].f[4:0] + c[19:15];
    if (b[18]) s[1].f[4:0] = s[1].f[7:3] + c[14:10];
    if (b[19]) s[3].f[7:3] = s[1].f[4:0] + c[19:15];
    if (b[20]) s[3].f[4:0] = s[3].f[7:3] + c[14:10];
    if (b[21]) s[0].f[7:3] = s[3].f[4:0] + c[19:15];
    if (b[22]) s[0].f[4:0] = s[0].f[7:3] + c[14:10];
  end
  assign y = s[sel].f;
  assign z0 = s[0].f[4:0];
  assign z1 = s[2].f[7:3];
endmodule
"""


def _gen_k75r(iters):
    return (
        "module top(input logic [7:0] q [0:7], input logic [31:0] a, d, e, "
        "input logic [1:0] idx, jdx, output logic [7:0] y);\n"
        f"  logic [7:0] m [0:1] [0:{iters}];\n"
        "  always_comb begin\n"
        f"    for (int k = 0; k <= {iters}; k++) begin m[0][k] = q[k%8]; m[1][k] = q[(k+4)%8]; end\n"
        f"    for (int i = 0; i < {iters}; i++) begin\n"
        f"      m[1][{iters}-i][2 +: 4] = m[0][1][jdx +: 4] + a[3:0];\n"
        "      if (d[i]) m[1][i][3 +: 4] = m[0][i][3 +: 4] ^ d[4:1];\n"
        "    end\n"
        f"    for (int i = 0; i < {iters}; i++)\n"
        f"      if (e[i]) m[1][i][6 -: 2] = m[1][{iters}-i][2 +: 2] + a[11:10];\n"
        "  end\n"
        "  assign y = m[1][jdx];\n"
        "endmodule\n"
    )


def _gen_note160(n):
    return (
        f"module top(input logic [{n-1}:0] b, a, input logic [3:0] idx, "
        f"input logic [2:0] j, k, input logic [7:0] q [0:{n-1}], output logic [7:0] y);\n"
        f"  logic [7:0] m [0:{n-1}];\n"
        "  always_comb begin\n"
        f"    for (int i = 0; i < {n}; i++) m[i] = q[i];\n"
        f"    for (int i = 0; i < {n}; i++)\n"
        "      if (b[i]) m[i][j] = m[idx][k] ^ a[i];\n"
        "  end\n"
        "  assign y = m[idx];\n"
        "endmodule\n"
    )


SV_K72_RES = """\
module top(input logic [7:0] q [0:3], input logic [7:0] a, input logic [3:0] b,
           input logic [2:0] idx, input logic [1:0] jdx, output logic [7:0] y);
  logic [7:0] m [0:3];
  always_comb begin
    for (int k = 0; k < 4; k++) m[k] = q[k];
    for (int i = 0; i < 4; i++)
      if (b[i]) m[i][idx] = m[i][0] ^ a[i];
  end
  assign y = m[jdx];
endmodule
"""


def _gen_k77(n):
    return (
        f"module top #(parameter int N={n}) (\n"
        "  input logic clk, rst_n, we,\n"
        "  input logic [7:0] addr,\n"
        "  input logic [31:0] wdata, wmask,\n"
        "  output logic [31:0] rdata\n"
        ");\n"
        "  logic [31:0] r [0:N-1];\n"
        "  genvar g;\n"
        "  generate\n"
        "    for (g = 0; g < N; g++) begin : g_csr\n"
        "      localparam logic [31:0] RO = 32'hFF00_0000;\n"
        "      logic sel;\n"
        "      assign sel = we && (addr == g[7:0]);\n"
        "      logic [31:0] nxt;\n"
        "      always_comb begin\n"
        "        nxt = r[g];\n"
        "        for (int k = 0; k < 32; k++)\n"
        "          if (sel && wmask[k] && !RO[k]) nxt[k] = wdata[k];\n"
        "      end\n"
        "      always_ff @(posedge clk or negedge rst_n)\n"
        "        if (!rst_n) r[g] <= 32'd0;\n"
        "        else r[g] <= nxt;\n"
        "    end\n"
        "  endgenerate\n"
        "  always_comb begin\n"
        "    rdata = 32'd0;\n"
        "    for (int i = 0; i < N; i++)\n"
        "      if (addr == i[7:0]) rdata = r[i];\n"
        "  end\n"
        "endmodule\n"
    )


SV_K78_BASE = """\
module top (input logic clk, input logic [63:0] a, input logic [63:0] b, input logic [63:0] c, output logic [4-1:0] y);
  for (genvar g = 0; g < 4; g++) begin
   if (g < 2) begin : lo
    logic [5-1:0] t, u;
    assign t = a[5-1:0] ^ b[5-1:0];
    assign u = b[5-1:0] & c[5-1:0];
    assign y[g] = (t + u) < c[5-1:0];
   end else begin
    logic [29-1:0] t, u;
    assign t = a[29-1:0] ^ b[29-1:0];
    assign u = b[29-1:0] & c[29-1:0];
    assign y[g] = (t + u) < c[29-1:0];
   end
  end
endmodule
"""

SV_K78_BOTH_LBL = SV_K78_BASE.replace("end else begin", "end else begin : hi")

SV_K78_WIDE_FIRST = (
    SV_K78_BASE
    .replace("if (g < 2)", "if (g >= 2)")
    .replace("5-1", "TMP_W")
    .replace("29-1", "5-1")
    .replace("TMP_W", "29-1")
)

SV_K78_TWO_IF = """\
module top (input logic clk, input logic [63:0] a, input logic [63:0] b, input logic [63:0] c, output logic [4-1:0] y);
  for (genvar g = 0; g < 4; g++) begin
   if (g < 2) begin : lo
    logic [5-1:0] t, u;
    assign t = a[5-1:0] ^ b[5-1:0];
    assign u = b[5-1:0] & c[5-1:0];
    assign y[g] = (t + u) < c[5-1:0];
   end
   if (g >= 2) begin : hi
    logic [29-1:0] t, u;
    assign t = a[29-1:0] ^ b[29-1:0];
    assign u = b[29-1:0] & c[29-1:0];
    assign y[g] = (t + u) < c[29-1:0];
   end
  end
endmodule
"""

SV_K78_CASE_GEN = """\
module top (input logic clk, input logic [63:0] a, input logic [63:0] b, input logic [63:0] c, output logic [4-1:0] y);
  for (genvar g = 0; g < 4; g++) begin
   case (g < 2)
    1'b1: begin : lo
     logic [5-1:0] t, u;
     assign t = a[5-1:0] ^ b[5-1:0];
     assign u = b[5-1:0] & c[5-1:0];
     assign y[g] = (t + u) < c[5-1:0];
    end
    default: begin : hi
     logic [29-1:0] t, u;
     assign t = a[29-1:0] ^ b[29-1:0];
     assign u = b[29-1:0] & c[29-1:0];
     assign y[g] = (t + u) < c[29-1:0];
    end
   endcase
  end
endmodule
"""

SV_K78_PER_BR_LP = """\
module top (input logic clk, input logic [63:0] a, input logic [63:0] b, input logic [63:0] c, output logic [4-1:0] y);
  for (genvar g = 0; g < 4; g++) begin
   if (g < 2) begin : lo
    localparam int W = 5;
    logic [W-1:0] t, u;
    assign t = a[W-1:0] ^ b[W-1:0];
    assign u = b[W-1:0] & c[W-1:0];
    assign y[g] = (t + u) < c[W-1:0];
   end else begin : hi
    localparam int W = 29;
    logic [W-1:0] t, u;
    assign t = a[W-1:0] ^ b[W-1:0];
    assign u = b[W-1:0] & c[W-1:0];
    assign y[g] = (t + u) < c[W-1:0];
   end
  end
endmodule
"""

SV_K80_7W = """\
module top(input logic clk, input logic [31:0] a, b, c, d, e, input logic [1:0] idx, jdx, kdx, input logic [2:0] jj, input logic [7:0] q [0:15], output logic [7:0] y0, output logic [4:0] z0);
  logic [7:0] m [0:3];
  always_comb begin
    m[0] = q[0]; m[1] = q[1]; m[2] = q[2]; m[3] = q[3];
    if (b[0]) m[0][3 +: 5] = m[0][0 +: 5] + c[0 +: 5];
    if (b[1]) m[1][0 +: 5] = m[0][3 +: 5] + c[1 +: 5];
    if (b[2]) m[2][0 +: 5] = m[0][3 +: 5] + c[2 +: 5];
    if (b[3]) m[1][3 +: 5] = m[1][0 +: 5] + c[3 +: 5];
    if (b[4]) m[2][3 +: 5] = m[2][0 +: 5] + c[4 +: 5];
    if (b[5]) m[3][0 +: 5] = m[2][3 +: 5] + c[5 +: 5];
    if (b[6]) m[3][0 +: 5] = m[1][3 +: 5] + c[6 +: 5];
  end
  assign y0 = m[jdx];
  assign z0 = m[3][0 +: 5];
endmodule
"""

SV_K80_5W_2SRC = """\
module top(input logic clk, input logic [31:0] b, c, input logic [1:0] jdx, input logic [7:0] q [0:3], output logic [7:0] y0, output logic [4:0] z0);
  logic [7:0] m [0:2];
  always_comb begin
    m[0] = q[0]; m[1] = q[1]; m[2] = q[2];
    if (b[0]) m[0][3 +: 5] = m[0][0 +: 5] + c[0 +: 5];
    if (b[1]) m[1][0 +: 5] = m[0][3 +: 5] + c[1 +: 5];
    if (b[2]) m[1][3 +: 5] = m[1][0 +: 5] + c[2 +: 5];
    if (b[3]) m[2][0 +: 5] = m[1][3 +: 5] + c[3 +: 5];
    if (b[4]) m[2][0 +: 5] = m[0][3 +: 5] + c[4 +: 5];
  end
  assign y0 = m[jdx];
  assign z0 = m[2][0 +: 5];
endmodule
"""

SV_K80_5W_ALT = """\
module top(input logic clk, input logic [31:0] b, c, input logic [1:0] jdx, input logic [7:0] q [0:3], output logic [7:0] y0, output logic [4:0] z0);
  logic [7:0] m [0:2];
  always_comb begin
    m[0] = q[0]; m[1] = q[1]; m[2] = q[2];
    if (b[0]) m[0][3 +: 5] = m[0][0 +: 5] + c[0 +: 5];
    if (b[1]) m[1][0 +: 5] = m[0][3 +: 5] + c[1 +: 5];
    if (b[2]) m[1][3 +: 5] = m[1][0 +: 5] + c[2 +: 5];
    if (b[3]) m[2][0 +: 5] = m[1][3 +: 5] + c[3 +: 5];
    if (b[4]) m[2][3 +: 5] = m[2][0 +: 5] + c[4 +: 5];
  end
  assign y0 = m[jdx];
  assign z0 = m[2][3 +: 5];
endmodule
"""

SV_K80_IFELSE = """\
module top(input logic [7:0] a, b, input logic sel, output logic [7:0] z0);
  logic [7:0] m [0:1];
  always_comb begin
    m[0] = a;
    if (sel) m[0][0 +: 4] = a[3:0] + b[3:0];
    else m[0][0 +: 4] = a[7:4] + b[7:4];
  end
  assign z0 = m[0][0 +: 4];
endmodule
"""


class PR2ReviewRound25Test(unittest.TestCase):
    def test_01_keep79_hygiene(self):
        files = sorted(set(
            glob.glob(os.path.join(ROOT, "src", "*.py"))
            + glob.glob(os.path.join(ROOT, "tests", "*.py"))
            + glob.glob(os.path.join(ROOT, "tests", "truth", "*"))
        ))
        bad = []
        for path in files:
            if not os.path.isfile(path):
                continue
            with open(path, "rb") as fh:
                raw = fh.read()
            issues = []
            if any(b >= 128 for b in raw):
                issues.append("non-ascii")
            if b"\r" in raw:
                issues.append("CR")
            if b"\t" in raw:
                issues.append("TAB")
            if raw and not raw.endswith(b"\n"):
                issues.append("no-trailing-lf")
            for idx, line in enumerate(raw.split(b"\n"), 1):
                if line.endswith(b" "):
                    issues.append(f"trailing-ws:{idx}")
                    break
            if issues:
                bad.append((os.path.relpath(path, ROOT), issues))
        self.assertEqual(bad, [], f"Hygiene violations: {bad}")

    def test_02_keep73r_struct_updown(self):
        with tempfile.TemporaryDirectory(prefix="lde_r25_k73_") as td:
            for name, code in (
                ("s1_packed", SV_S1_PACKED),
                ("s1_unpacked", SV_S1_UNPACKED),
                ("s1_nostruct", SV_S1_NOSTRUCT),
            ):
                sv = _write_file(os.path.join(td, f"{name}.sv"), code)
                p, d, dt = _run_lde_json([sv], "top", timeout_s=20)
                self.assertEqual(p.returncode, 0, (name, p.stderr))
                ep = _ep_delays(d)
                self.assertAlmostEqual(ep["top.z0"], 61.6, places=2, msg=name)
                self.assertAlmostEqual(ep["top.z1"], 61.6, places=2, msg=name)
                self.assertAlmostEqual(ep["top.y"], 76.1, places=2, msg=name)
                self.assertLess(dt, 5.0, (name, dt))

            sv_h = _write_file(os.path.join(td, "h_struct_ud.sv"), SV_H_STRUCT_UD)
            ph, dh, dth = _run_lde_json([sv_h], "top", timeout_s=20)
            self.assertEqual(ph.returncode, 0, ph.stderr)
            eph = _ep_delays(dh)
            self.assertAlmostEqual(eph["top.z0_q_dpin"], 61.6, places=2)
            self.assertAlmostEqual(eph["top.z1_q_dpin"], 61.6, places=2)
            self.assertAlmostEqual(eph["top.y0_q_dpin"], 76.1, places=2)
            self.assertLess(dth, 5.0, dth)

            for name, code in (
                ("s1_downup", SV_S1_DOWNUP),
                ("s1_zigzag", SV_S1_ZIGZAG),
            ):
                sv = _write_file(os.path.join(td, f"{name}.sv"), code)
                p, d, dt = _run_lde_json([sv], "top", timeout_s=20)
                self.assertEqual(p.returncode, 0, (name, p.stderr))
                ep = _ep_delays(d)
                self.assertGreaterEqual(ep["top.z0"], 47.8, (name, ep))
                self.assertGreaterEqual(ep["top.z1"], 47.8, (name, ep))
                self.assertGreaterEqual(ep["top.y"], 57.2, (name, ep))
                self.assertLess(dt, 5.0, (name, dt))

    def test_03_keep75r_and_note160(self):
        with tempfile.TemporaryDirectory(prefix="lde_r25_k75_") as td:
            for iters in (6, 7, 8):
                sv = _write_file(os.path.join(td, f"k75r_{iters}.sv"), _gen_k75r(iters))
                p, d, dt = _run_lde_json([sv], "top", timeout_s=20)
                self.assertEqual(p.returncode, 0, (iters, p.stderr))
                ep = _ep_delays(d)
                self.assertGreaterEqual(ep["top.y"], 39.9, (iters, ep))
                self.assertLess(dt, 5.0, f"KEEP-75r iters={iters} took {dt:.2f}s")

            for n in (9, 10, 11):
                sv = _write_file(os.path.join(td, f"n160_{n}.sv"), _gen_note160(n))
                p, d, dt = _run_lde_json([sv], "top", timeout_s=20)
                self.assertEqual(p.returncode, 0, (n, p.stderr))
                self.assertIn("top.y", _ep_delays(d))
                self.assertLess(dt, 5.0, f"NOTE-160 N={n} took {dt:.2f}s")

            sv_72 = _write_file(os.path.join(td, "k72r.sv"), SV_K72_RES)
            p72, d72, _ = _run_lde_json([sv_72], "top", timeout_s=20)
            self.assertEqual(p72.returncode, 0, p72.stderr)
            self.assertAlmostEqual(_ep_delays(d72)["top.y"], 10.1, places=2)

    def test_04_keep77r_csr_scale_and_const_eval(self):
        import const_eval

        lit_hex = {
            "kind": "IntegerVectorExpression",
            "size": {"text": "32"},
            "base": {"text": "'h"},
            "value": {"text": "FF00_0000"},
        }
        self.assertEqual(const_eval._sv_parse_lit(lit_hex), (0xFF000000, 32, False))
        lit_zero = {"kind": "UnbasedUnsizedLiteralExpression", "literal": {"text": "'0"}}
        self.assertEqual(const_eval._sv_parse_lit(lit_zero), (0, 1, False))

        sel_hit = {
            "kind": "ArtificialExprSelect",
            "expr": lit_hex,
            "selectors": [{
                "kind": "ElementSelect",
                "selector": {
                    "kind": "BitSelect",
                    "expr": {"kind": "IntegerLiteralExpression", "literal": {"text": "24"}},
                },
            }],
        }
        self.assertEqual(const_eval._eval_const_expr_select(sel_hit), (1, 1, False))
        sel_miss = {
            "kind": "ArtificialExprSelect",
            "expr": lit_hex,
            "selectors": [{
                "kind": "ElementSelect",
                "selector": {
                    "kind": "BitSelect",
                    "expr": {"kind": "IntegerLiteralExpression", "literal": {"text": "23"}},
                },
            }],
        }
        self.assertEqual(const_eval._eval_const_expr_select(sel_miss), (0, 1, False))

        false_lit = {
            "kind": "IntegerVectorExpression",
            "size": {"text": "1"},
            "base": {"text": "'d"},
            "value": {"text": "0"},
        }
        true_lit = {
            "kind": "IntegerVectorExpression",
            "size": {"text": "1"},
            "base": {"text": "'d"},
            "value": {"text": "1"},
        }
        unknown_id = {"kind": "IdentifierName", "identifier": {"text": "unknown_sig"}}
        and_node = {
            "kind": "LogicalAndExpression",
            "operatorToken": {"text": "&&"},
            "left": unknown_id,
            "right": false_lit,
        }
        or_node = {
            "kind": "LogicalOrExpression",
            "operatorToken": {"text": "||"},
            "left": unknown_id,
            "right": true_lit,
        }
        self.assertEqual(const_eval.eval_const_sv_cond(and_node), 0)
        self.assertEqual(const_eval.eval_const_sv_cond(or_node), 1)

        import ast_extract
        import delay_calc
        import fo4_state

        for udig in ("\u00b2", "\u0663"):
            u_lit = {"kind": "IntegerLiteralExpression", "literal": {"text": udig}}
            self.assertIsNone(const_eval._sv_parse_lit(u_lit))
            self.assertIsNone(ast_extract._fast_plain_lit_info(u_lit))
            u_vec = {
                "kind": "IntegerVectorExpression",
                "size": {"text": "4"},
                "base": {"text": "'d"},
                "value": {"text": udig},
            }
            self.assertIsNone(ast_extract._fast_plain_lit_info(u_vec))

        folded_base = {
            "kind": "IntegerLiteralExpression",
            "literal": {"text": "32'd5"},
            "__folded_sym": True,
        }
        folded_sel = {
            "kind": "ArtificialExprSelect",
            "expr": folded_base,
            "selectors": [{
                "kind": "ElementSelect",
                "selector": {
                    "kind": "BitSelect",
                    "expr": {"kind": "IntegerLiteralExpression", "literal": {"text": "0"}},
                },
            }],
        }
        sub_out = ast_extract._substitute_idents(folded_sel, "i", 0)
        self.assertEqual(sub_out.get("kind"), "ArtificialExprSelect")
        self.assertTrue(sub_out["expr"].get("__folded_sym"))

        for meta_k in ("__folded_sym", "__orig_src"):
            for on_sel in (False, True):
                b_node = {"kind": "IntegerLiteralExpression", "literal": {"text": "32'd5"}}
                s_node = {"kind": "IntegerLiteralExpression", "literal": {"text": "0"}}
                if on_sel:
                    s_node[meta_k] = True
                else:
                    b_node[meta_k] = True
                fs_node = {
                    "kind": "ArtificialExprSelect",
                    "expr": b_node,
                    "selectors": [{
                        "kind": "ElementSelect",
                        "selector": {"kind": "BitSelect", "expr": s_node},
                    }],
                }
                fs_out = ast_extract._fold_const_selects(fs_node, {})
                self.assertEqual(fs_out.get("kind"), "ArtificialExprSelect", (meta_k, on_sel))
                if on_sel:
                    self.assertTrue(fs_out["selectors"][0]["selector"]["expr"].get(meta_k))
                else:
                    self.assertTrue(fs_out["expr"].get(meta_k))

        oob_sel = {
            "kind": "ArtificialExprSelect",
            "expr": {"kind": "IntegerLiteralExpression", "literal": {"text": "4'd5"}},
            "selectors": [{
                "kind": "ElementSelect",
                "selector": {
                    "kind": "BitSelect",
                    "expr": {"kind": "IntegerLiteralExpression", "literal": {"text": "7"}},
                },
            }],
        }
        self.assertEqual(ast_extract._fold_const_selects(oob_sel, {}).get("kind"), "ArtificialExprSelect")

        fo4_state.reset_global_state()
        try:
            fo4_state._OPTIONAL_WRITE_KEYS.add("top.arr[0]")
            ctx = delay_calc.RunCtx(
                signal_map={"top.arr[0]": {"kind": "IntegerLiteralExpression", "literal": {"text": "1'd0"}}},
                memo={},
                current_path=delay_calc.DepSet(),
                rhs_deps={},
                inst_map={},
            )
            res = delay_calc._walk_optional_write_fallback_m3("top.arr[0]", ctx, 0, 1.5, [], None)
            self.assertEqual(res, (1.5, [], None))
        finally:
            fo4_state.reset_global_state()

        with tempfile.TemporaryDirectory(prefix="lde_r25_k77_") as td:
            sv = _write_file(os.path.join(td, "k77_192.sv"), _gen_k77(192))
            p_nr, dt_nr = _run_lde_noreport([sv], "top", timeout_s=30)
            self.assertEqual(p_nr.returncode, 0, p_nr.stderr)
            self.assertLess(dt_nr, 12.0, f"K77 N=192 --no-report took {dt_nr:.2f}s")

            p, d, _ = _run_lde_json([sv], "top", timeout_s=30)
            self.assertEqual(p.returncode, 0, p.stderr)
            ep = _ep_delays(d)
            self.assertAlmostEqual(ep["top.rdata"], 18.2, places=2)
            self.assertAlmostEqual(ep["top.r[0]_dpin"], 8.3, places=2)
            self.assertAlmostEqual(ep["top.S1_N5_g_csr_0_nxt[0]"], 6.6, places=2)
            nxt_bits = [k for k in ep if re.fullmatch(r"top\.S1_N5_g_csr_0_nxt\[\d+\]", k)]
            self.assertEqual(len(nxt_bits), 24, sorted(nxt_bits))

    def test_05_keep78r_ifgen_in_forgen(self):
        with tempfile.TemporaryDirectory(prefix="lde_r25_k78_") as td:
            for name, code in (
                ("base", SV_K78_BASE),
                ("both_lbl", SV_K78_BOTH_LBL),
                ("wide_first", SV_K78_WIDE_FIRST),
                ("two_if", SV_K78_TWO_IF),
                ("case_gen", SV_K78_CASE_GEN),
                ("per_br_lp", SV_K78_PER_BR_LP),
            ):
                sv = _write_file(os.path.join(td, f"k78_{name}.sv"), code)
                p, d, _ = _run_lde_json([sv], "top", timeout_s=20)
                self.assertEqual(p.returncode, 0, (name, p.stderr))
                ep = _ep_delays(d)
                vals = [ep[f"top.y[{i}]"] for i in range(4)]
                self.assertEqual(vals, [13.6, 13.6, 21.6, 21.6], (name, vals))

    def test_06_keep80_implicit_hold_and_determinism(self):
        with tempfile.TemporaryDirectory(prefix="lde_r25_k80_") as td:
            for name, code, checks in (
                ("k80_7w", SV_K80_7W, {"top.z0": 34.2, "top.y0": 35.9}),
                ("k80_5w_2src", SV_K80_5W_2SRC, {"top.z0": 34.2, "top.y0": 35.9}),
                ("k80_5w_alt", SV_K80_5W_ALT, {"top.z0": 41.9, "top.y0": 43.6}),
                ("k80_ifelse", SV_K80_IFELSE, {"top.z0": 5.7}),
            ):
                sv = _write_file(os.path.join(td, f"{name}.sv"), code)
                p, d, _ = _run_lde_json([sv], "top", timeout_s=20)
                self.assertEqual(p.returncode, 0, (name, p.stderr))
                ep = _ep_delays(d)
                for k, want in checks.items():
                    self.assertAlmostEqual(ep[k], want, places=2, msg=(name, k, ep))

            for name, code in (
                ("s1_packed", SV_S1_PACKED),
                ("k75r_6", _gen_k75r(6)),
                ("k78_base", SV_K78_BASE),
                ("k80_7w", SV_K80_7W),
            ):
                sv = _write_file(os.path.join(td, f"det_{name}.sv"), code)
                p_ref, d_ref, _ = _run_lde_json([sv], "top", timeout_s=20)
                self.assertEqual(p_ref.returncode, 0, (name, p_ref.stderr))
                ref = _ep_delays(d_ref)

                pw, dw, _ = _run_lde_json([sv], "top", extra_args=("--workers", "2"), timeout_s=30)
                self.assertEqual(pw.returncode, 0, (name, "workers", pw.stderr))
                self.assertEqual(_ep_delays(dw), ref, (name, "workers"))

                (pc1, dc1), (pc2, dc2) = _run_lde_cache(sv, "top", timeout_s=20)
                self.assertEqual(pc1.returncode, 0, (name, "cache1", pc1.stderr))
                self.assertEqual(pc2.returncode, 0, (name, "cache2", pc2.stderr))
                self.assertEqual(_ep_delays(dc1), ref, (name, "cache1"))
                self.assertEqual(_ep_delays(dc2), ref, (name, "cache2"))

                pm0, dm0, _ = _run_lde_json(
                    [sv], "top", env_extra={"LDE_O1_MEMO": "0"}, timeout_s=20
                )
                self.assertEqual(pm0.returncode, 0, (name, "memo0", pm0.stderr))
                self.assertEqual(_ep_delays(dm0), ref, (name, "memo0"))

                p27, d27, _ = _run_lde_json(
                    [sv], "top",
                    env_extra={"LDE_W27_AGREE": "1", "LDE_M3_SHADOW": "1"},
                    timeout_s=30,
                )
                self.assertEqual(p27.returncode, 0, (name, "w27m3", p27.stderr))
                self.assertEqual(_ep_delays(d27), ref, (name, "w27m3"))


if __name__ == "__main__":
    unittest.main()
