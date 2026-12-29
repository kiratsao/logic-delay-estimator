#!/usr/bin/env python3
"""PR #2 Round 22 review regression suite (KEEP-69 overlapping optional writes BFS/re-entry)."""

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
    with tempfile.TemporaryDirectory(prefix="lde_pr2r22_") as td:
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


def _gen_keep69_loop(n, width=4, op="+", bus_w=None):
    bw = bus_w if bus_w is not None else max(64, n + width + 4)
    return (
        f"module top(input logic [{bw - 1}:0] a, b, output logic [{bw - 1}:0] y);\n"
        "  always_comb begin\n"
        "    y = a;\n"
        f"    for (int i = 0; i < {n}; i++)\n"
        f"      if (b[i]) y[i +: {width}] = a[i +: {width}] {op} y[i +: {width}];\n"
        "  end\n"
        "endmodule\n"
    )


def _gen_shifted_chain(n):
    return (
        "module top(input logic [63:0] a, b, output logic [63:0] y,\n"
        "           output logic [3:0] z0, z1, z5);\n"
        "  always_comb begin\n"
        "    y = a;\n"
        "    if (b[0]) y[0 +: 4] = a[0 +: 4];\n"
        f"    for (int i = 1; i < {n}; i++)\n"
        "      if (b[i]) y[i +: 4] = a[i +: 4] + y[(i - 1) +: 4];\n"
        "  end\n"
        "  assign z0 = y[0 +: 4];\n"
        "  assign z1 = y[1 +: 4];\n"
        "  assign z5 = y[5 +: 4];\n"
        "endmodule\n"
    )


def _gen_tworead_chain(n):
    return (
        "module top(input logic [63:0] a, b, output logic [63:0] y);\n"
        "  always_comb begin\n"
        "    y = a;\n"
        "    if (b[0]) y[0 +: 4] = a[0 +: 4];\n"
        "    if (b[1]) y[1 +: 4] = a[1 +: 4];\n"
        f"    for (int i = 2; i < {n}; i++)\n"
        "      if (b[i]) y[i +: 4] = y[(i - 1) +: 4] + y[(i - 2) +: 4];\n"
        "  end\n"
        "endmodule\n"
    )


def _gen_circular_chain(n):
    return (
        "module top(input logic [63:0] a, b, output logic [63:0] y);\n"
        "  always_comb begin\n"
        "    y = a;\n"
        f"    for (int i = 0; i < {n}; i++)\n"
        f"      if (b[i]) y[i +: 4] = a[i +: 4] + y[((i + 1) % {n}) +: 4];\n"
        "  end\n"
        "endmodule\n"
    )


SV_REV_HEAVY = (
    "module top(input logic [63:0] a, b, output logic [63:0] t, output logic [3:0] z);\n"
    "  always_comb begin\n"
    "    t = a;\n"
    "    if (b[2]) t[6 +: 4] = a[6 +: 4] * b[6 +: 4];\n"
    "    if (b[1]) t[3 +: 4] = a[3 +: 4] + t[3 +: 4];\n"
    "    if (b[0]) t[0 +: 4] = a[0 +: 4] * t[0 +: 4];\n"
    "  end\n"
    "  assign z = t[0 +: 4];\n"
    "endmodule\n"
)

SV_UNPACKED = (
    "module top(input logic [3:0] b, input logic [31:0] a, d, output logic [31:0] z);\n"
    "  logic [31:0] t [8];\n"
    "  always_comb begin\n"
    "    t[0:3] = '{default: a};\n"
    "    if (b[0]) t[0:3] = '{default: d};\n"
    "    if (b[1]) t[1:4] = '{default: a + d};\n"
    "    if (b[2]) t[2:5] = '{default: a * d};\n"
    "  end\n"
    "  assign z = t[0];\n"
    "endmodule\n"
)

SV_PACKED_STRUCT_ARR = (
    "typedef struct packed { logic [15:0] hi; logic [15:0] lo; } pair_t;\n"
    "module top(input logic [3:0] b, input logic [31:0] a, c, output logic [15:0] z0);\n"
    "  pair_t [3:0] s;\n"
    "  always_comb begin\n"
    "    s = '0;\n"
    "    if (b[0]) s[0].lo     = a[15:0];\n"
    "    if (b[1]) s[0][31:16] = a[31:16] * c[15:0];\n"
    "    if (b[2]) s[0].hi     = s[0][31:16] + c[31:16];\n"
    "    if (b[3]) s[0][23:8]  = s[0].hi + a[23:8];\n"
    "  end\n"
    "  assign z0 = s[0].lo;\n"
    "endmodule\n"
)

SV_MSIB_PACKED_NO_WANC = (
    "typedef struct packed { logic [15:0] hi; logic [15:0] lo; } pair_t;\n"
    "module top(input logic [3:0] b, input logic [31:0] a, c, d, output logic [15:0] z0);\n"
    "  pair_t [3:0] s;\n"
    "  always_comb begin\n"
    "    s = '0;\n"
    "    if (b[0]) s[0].lo     = a[15:0];\n"
    "    if (b[1]) s[0][18:8]  = s[0][31:20] + d[10:0];\n"
    "    if (b[2]) s[0][31:20] = a[31:20];\n"
    "    if (b[3]) s[0].hi     = a[31:16] * c[15:0];\n"
    "  end\n"
    "  assign z0 = s[0].lo;\n"
    "endmodule\n"
)

SV_MSIB_3LEVEL = (
    "typedef struct packed { logic [15:0] hi; logic [15:0] lo; } pair_t;\n"
    "module top(input logic [5:0] b, input logic [31:0] a, c, d, output logic [15:0] z0);\n"
    "  pair_t [3:0] s;\n"
    "  always_comb begin\n"
    "    s = '0;\n"
    "    if (b[0]) s[0].lo     = a[15:0];\n"
    "    if (b[1]) s[0][18:8]  = s[0][23:20] + d[10:0];\n"
    "    if (b[2]) s[0][23:20] = a[23:20];\n"
    "    if (b[3]) s[0][25:22] = s[0][31:28] + d[3:0];\n"
    "    if (b[4]) s[0][31:28] = a[31:28];\n"
    "    if (b[5]) s[0].hi     = a[31:16] * c[15:0];\n"
    "  end\n"
    "  assign z0 = s[0].lo;\n"
    "endmodule\n"
)

SV_COLON_CROSS_ROW = (
    "module top(input logic [15:0] a, c, d, output logic [3:0] z0);\n"
    "  logic [1:0][63:0] y;\n"
    "  always_comb begin\n"
    "    y[0][3:0] = a[3:0];\n"
    "    y[0][4:1] = y[1][3:0] + d[3:0];\n"
    "    y[1][3:0] = a[7:4];\n"
    "    y[1][4:1] = a[11:8] * c[3:0];\n"
    "  end\n"
    "  assign z0 = y[0][3:0];\n"
    "endmodule\n"
)

SV_MSYM_CROSS_ROW = (
    "module top(input logic [15:0] a, c, d, input logic [5:0] i, j, output logic [3:0] z0);\n"
    "  logic [1:0][63:0] y;\n"
    "  always_comb begin\n"
    "    y[0][0] = a[0];\n"
    "    y[0][i] = y[1][0] & d[0];\n"
    "    y[1][0] = a[1];\n"
    "    y[1][j] = (a[7:4] == c[7:4]);\n"
    "  end\n"
    "  assign z0 = {3'b0, y[0][0]};\n"
    "endmodule\n"
)

SV_INDEP_3ARR = (
    "typedef struct packed { logic [15:0] hi; logic [15:0] lo; } pair_t;\n"
    "module top(input logic [3:0] b, input logic [31:0] a, c, d, output logic [15:0] z0);\n"
    "  pair_t [3:0] p, q, r;\n"
    "  always_comb begin\n"
    "    p = '0; q = '0; r = '0;\n"
    "    if (b[0]) p[0].lo     = a[15:0];\n"
    "    if (b[1]) p[0][31:16] = q[0].lo + d[15:0];\n"
    "    if (b[2]) q[0].lo     = a[15:0];\n"
    "    if (b[3]) q[0][31:16] = r[0].lo + c[15:0];\n"
    "    if (b[0]) r[0].lo     = a[15:0];\n"
    "    if (b[1]) r[0][31:16] = a[31:16] * c[15:0];\n"
    "  end\n"
    "  assign z0 = p[0].lo;\n"
    "endmodule\n"
)

SV_B4 = (
    "module top(input logic [3:0] b, input logic [31:0] a, c, d, output logic [3:0] zp);\n"
    "  logic [31:0] p, s;\n"
    "  always_comb begin\n"
    "    p = '0; s = '0;\n"
    "    if (b[0]) p[3:0]   = a[3:0];\n"
    "    if (b[1]) p[6:2]   = s[3:0] + d[4:0];\n"
    "    if (b[0]) s[3:0]   = a[3:0];\n"
    "    if (b[1]) s[6:2]   = s[11:8] + d[4:0];\n"
    "    if (b[2]) s[11:8]  = a[11:8];\n"
    "    if (b[3]) s[15:10] = a[15:10] * c[5:0];\n"
    "  end\n"
    "  assign zp = p[3:0];\n"
    "endmodule\n"
)

SV_E2 = (
    "module top(input logic [5:0] b, input logic [31:0] a, c, d, output logic [3:0] z0);\n"
    "  logic [31:0] s;\n"
    "  always_comb begin\n"
    "    s = '0;\n"
    "    if (b[0]) s[3:0]   = a[3:0];\n"
    "    if (b[1]) s[6:2]   = s[11:8] + d[4:0];\n"
    "    if (b[2]) s[11:8]  = a[11:8];\n"
    "    if (b[3]) s[14:10] = s[20:16] + d[4:0];\n"
    "    if (b[4]) s[20:16] = a[20:16];\n"
    "    if (b[5]) s[24:19] = a[24:19] * c[5:0];\n"
    "  end\n"
    "  assign z0 = s[3:0];\n"
    "endmodule\n"
)

SV_ABA_DISJOINT = (
    "module top(input logic [5:0] b, input logic [31:0] a, c, d, output logic [3:0] z0);\n"
    "  logic [31:0] x, y;\n"
    "  always_comb begin\n"
    "    x = '0; y = '0;\n"
    "    if (b[0]) x[3:0]   = a[3:0];\n"
    "    if (b[1]) x[6:2]   = y[3:0] + d[4:0];\n"
    "    if (b[2]) y[3:0]   = a[3:0];\n"
    "    if (b[3]) y[6:2]   = x[20:16] + d[4:0];\n"
    "    if (b[4]) x[20:16] = a[20:16];\n"
    "    if (b[5]) x[24:19] = a[24:19] * c[5:0];\n"
    "  end\n"
    "  assign z0 = x[3:0];\n"
    "endmodule\n"
)


def _gen_e_chain(k):
    lines = ["  logic [255:0] s;", "  always_comb begin", "    s = '0;"]
    for i in range(k):
        lo = i * 8
        lines.append(f"    if (b[{2 * i}]) s[{lo + 3}:{lo}] = a[{lo + 3}:{lo}];")
        if i + 1 < k:
            nlo = (i + 1) * 8
            lines.append(f"    if (b[{2 * i + 1}]) s[{lo + 6}:{lo + 2}] = s[{nlo + 3}:{nlo}] + d[4:0];")
        else:
            lines.append(f"    if (b[{2 * i + 1}]) s[{lo + 6}:{lo + 2}] = a[{lo + 6}:{lo + 2}] * c[4:0];")
    lines.append("  end")
    lines.append("  assign z0 = s[3:0];")
    return (
        "module top(input logic [63:0] b, input logic [255:0] a,\n"
        "           input logic [31:0] c, d, output logic [3:0] z0);\n"
        + "\n".join(lines) + "\nendmodule\n"
    )


def _gen_atk2_chain(k):
    lines = ["  logic [127:0] s;", "  always_comb begin", "    s = '0;"]
    for i in range(k):
        lo = i * 4
        lines.append(f"    if (b[{2 * i}]) s[{lo + 3}:{lo}] = a[{lo + 3}:{lo}];")
        if i + 1 < k:
            nlo = (i + 1) * 4
            lines.append(f"    if (b[{2 * i + 1}]) s[{lo + 5}:{lo + 2}] = s[{nlo + 3}:{nlo}] + d[3:0];")
        else:
            lines.append(f"    if (b[{2 * i + 1}]) s[{lo + 5}:{lo + 2}] = a[{lo + 5}:{lo + 2}] * c[3:0];")
    lines.append("  end")
    lines.append("  assign z = s[3:0];")
    return (
        "module top(input logic [63:0] b, input logic [127:0] a,\n"
        "           input logic [31:0] c, d, output logic [3:0] z);\n"
        + "\n".join(lines) + "\nendmodule\n"
    )


SV_XC6 = (
    "module top(input logic [63:0] a, b, output logic [63:0] x, y);\n"
    "  always_comb begin\n"
    "    x = a; y = a;\n"
    "    for (int i = 0; i < 6; i++) begin\n"
    "      if (b[i])      x[i +: 4] = a[i +: 4] + y[i +: 4];\n"
    "      if (b[i + 12]) y[i +: 4] = a[i +: 4] + x[i +: 4];\n"
    "    end\n"
    "  end\n"
    "endmodule\n"
)

SV_3BASE6 = (
    "module top(input logic [63:0] a, b, output logic [63:0] x, y, z);\n"
    "  always_comb begin\n"
    "    x = a; y = a; z = a;\n"
    "    for (int i = 0; i < 6; i++) begin\n"
    "      if (b[i])      x[i +: 4] = a[i +: 4] + y[i +: 4];\n"
    "      if (b[i + 8])  y[i +: 4] = a[i +: 4] + z[i +: 4];\n"
    "      if (b[i + 16]) z[i +: 4] = a[i +: 4] + x[i +: 4];\n"
    "    end\n"
    "  end\n"
    "endmodule\n"
)

SV_3BASE12 = (
    "module top(input logic [63:0] a, b, output logic [63:0] x, y, z);\n"
    "  always_comb begin\n"
    "    x = a; y = a; z = a;\n"
    "    for (int i = 0; i < 12; i++) begin\n"
    "      if (b[i])      x[i +: 4] = a[i +: 4] + y[i +: 4];\n"
    "      if (b[i + 12]) y[i +: 4] = a[i +: 4] + z[i +: 4];\n"
    "      if (b[i + 24]) z[i +: 4] = a[i +: 4] + x[i +: 4];\n"
    "    end\n"
    "  end\n"
    "endmodule\n"
)

SV_5BASE8 = (
    "module top(input logic [63:0] a, b, output logic [63:0] v0, v1, v2, v3, v4);\n"
    "  always_comb begin\n"
    "    v0 = a; v1 = a; v2 = a; v3 = a; v4 = a;\n"
    "    for (int i = 0; i < 8; i++) begin\n"
    "      if (b[i])      v0[i +: 4] = a[i +: 4] + v1[i +: 4];\n"
    "      if (b[i + 8])  v1[i +: 4] = a[i +: 4] + v2[i +: 4];\n"
    "      if (b[i + 16]) v2[i +: 4] = a[i +: 4] + v3[i +: 4];\n"
    "      if (b[i + 24]) v3[i +: 4] = a[i +: 4] + v4[i +: 4];\n"
    "      if (b[i + 32]) v4[i +: 4] = a[i +: 4] + v0[i +: 4];\n"
    "    end\n"
    "  end\n"
    "endmodule\n"
)

SV_SH_W6_12 = (
    "module top(input logic [63:0] a, b, output logic [5:0] z);\n"
    "  logic [63:0] y;\n"
    "  always_comb begin\n"
    "    y = a;\n"
    "    for (int i = 0; i < 12; i++)\n"
    "      if (b[i]) y[i +: 6] = a[i +: 6] + y[(i + 1) +: 6];\n"
    "  end\n"
    "  assign z = y[11 +: 6];\n"
    "endmodule\n"
)

SV_SH_W6_16 = (
    "module top(input logic [63:0] a, b, output logic [5:0] z);\n"
    "  logic [63:0] y;\n"
    "  always_comb begin\n"
    "    y = a;\n"
    "    for (int i = 0; i < 16; i++)\n"
    "      if (b[i]) y[i +: 6] = a[i +: 6] + y[(i + 1) +: 6];\n"
    "  end\n"
    "  assign z = y[15 +: 6];\n"
    "endmodule\n"
)

SV_XC12_2BIT = (
    "module top(input logic [63:0] a, b, output logic [63:0] x, y);\n"
    "  always_comb begin\n"
    "    x = a; y = a;\n"
    "    for (int i = 0; i < 12; i++) begin\n"
    "      if (b[i])      x[i +: 2] = a[i +: 2] + y[i +: 2];\n"
    "      if (b[i + 12]) y[i +: 2] = a[i +: 2] + x[i +: 2];\n"
    "    end\n"
    "  end\n"
    "endmodule\n"
)

SV_XC_VIA_WIRE10 = (
    "module top(input logic [63:0] a, b, output logic [63:0] x, y);\n"
    "  logic [63:0] t;\n"
    "  assign t = y;\n"
    "  always_comb begin\n"
    "    x = a; y = a;\n"
    "    for (int i = 0; i < 10; i++) begin\n"
    "      if (b[i])      x[i +: 4] = a[i +: 4] + t[i +: 4];\n"
    "      if (b[i + 12]) y[i +: 4] = a[i +: 4] + x[i +: 4];\n"
    "    end\n"
    "  end\n"
    "endmodule\n"
)

SV_DAG_EVENODD24 = (
    "module top(input logic [63:0] a, b, output logic [63:0] y);\n"
    "  always_comb begin\n"
    "    y = a;\n"
    "    for (int i = 0; i < 24; i++) begin\n"
    "      if (i % 2 == 0) begin\n"
    "        if (b[i]) y[i +: 4] = a[i +: 4] + y[(i + 2) +: 4];\n"
    "      end else begin\n"
    "        if (b[i] && i >= 2) y[i +: 4] = a[i +: 4] + y[(i - 2) +: 4];\n"
    "      end\n"
    "    end\n"
    "  end\n"
    "endmodule\n"
)

SV_E2_FP = (
    "module top(input logic [7:0] b, input logic [31:0] a, c, d, output logic [3:0] z0);\n"
    "  logic [31:0] s;\n"
    "  always_comb begin\n"
    "    s = '0;\n"
    "    if (b[0]) s[3:0]   = a[3:0];\n"
    "    if (b[1]) s[6:2]   = s[11:8] + d[4:0];\n"
    "    if (b[2]) s[11:8]  = a[11:8];\n"
    "    if (b[3]) s[14:10] = s[20:16] + d[4:0];\n"
    "    if (b[4]) s[20:16] = a[20:16];\n"
    "    if (b[5]) s[24:19] = a[24:19] * c[5:0];\n"
    "    if (b[6]) s[9:5]   = a[9:5];\n"
    "    if (b[7]) s[18:13] = a[18:13];\n"
    "  end\n"
    "  assign z0 = s[3:0];\n"
    "endmodule\n"
)

SV_HEAVY_RHS = (
    "module top(input logic en, input logic [63:0] a, b, c, output logic [3:0] z0);\n"
    "  logic [63:0] s, t;\n"
    "  always_comb begin\n"
    "    s = a;\n"
    "    if (en) t = a * c;\n"
    "    if (b[0]) s[3:0]   = a[3:0];\n"
    "    if (b[1]) s[6:2]   = t[3:0] + a[4:0];\n"
    "    if (b[2]) s[5:1]   = a[5:1];\n"
    "    if (b[3]) t[3:0]   = a[3:0];\n"
    "    if (b[4]) t[6:2]   = s[11:8] + a[4:0];\n"
    "    if (b[5]) s[11:8]  = a[11:8];\n"
    "    if (b[6]) s[14:10] = a[14:10];\n"
    "    if (b[7]) s[9:5]   = a[9:5];\n"
    "    if (b[8]) s[13:9]  = a[13:9];\n"
    "  end\n"
    "  assign z0 = s[3:0];\n"
    "endmodule\n"
)

SV_HARD_ATK_DEF = (
    "module top(input logic en, input logic [63:0] a, b, output logic [3:0] z);\n"
    "  logic [63:0] x, y;\n"
    "  always_comb begin\n"
    "    x = a;\n"
    "    if (en) y = a * b;\n"
    "    else    y = a;\n"
    "    if (b[0]) x[0 +: 4] = a[0 +: 4];\n"
    "    for (int i = 1; i < 8; i++) begin\n"
    "      if (b[i])      x[i +: 4] = a[i +: 4] + y[i +: 4];\n"
    "      if (b[i + 8])  y[i +: 4] = a[i +: 4] + x[i +: 4];\n"
    "    end\n"
    "  end\n"
    "  assign z = x[0 +: 4];\n"
    "endmodule\n"
)

SV_B1_N4 = (
    "module top(input logic en, input logic [63:0] a, b,\n"
    "           output logic [63:0] x, y, output logic [3:0] zx);\n"
    "  always_comb begin\n"
    "    x = a;\n"
    "    if (en) y = a * b;\n"
    "    else    y = a;\n"
    "    for (int i = 0; i < 4; i++) begin\n"
    "      if (b[i])     x[i +: 4] = a[i +: 4] + y[i +: 4];\n"
    "      if (b[i + 8]) y[i +: 4] = a[i +: 4] + x[i +: 4];\n"
    "    end\n"
    "  end\n"
    "  assign zx = x[0 +: 4];\n"
    "endmodule\n"
)

SV_B2_HEAVY_ROW1 = (
    "module top(input logic en, input logic [63:0] a, b, output logic [3:0] z0);\n"
    "  logic [1:0][63:0] y;\n"
    "  always_comb begin\n"
    "    y[0] = a;\n"
    "    if (en) y[1] = a * b;\n"
    "    for (int i = 0; i < 10; i++) begin\n"
    "      if (b[i])      y[0][i +: 4] = a[i +: 4] + y[1][i +: 4];\n"
    "      if (b[i + 12]) y[1][i +: 4] = a[i +: 4] + y[0][i +: 4];\n"
    "    end\n"
    "  end\n"
    "  assign z0 = y[0][0 +: 4];\n"
    "endmodule\n"
)

SV_B2_WROW_NOGMAP_UNPACKED = (
    "module top(input logic [63:0] a, b, output logic [3:0] z0);\n"
    "  logic [63:0] y [0:1];\n"
    "  always_comb begin\n"
    "    for (int i = 0; i < 10; i++) begin\n"
    "      if (b[i])      y[0][i +: 4] = a[i +: 4] + (|y[1]);\n"
    "      if (b[i + 12]) y[1][i +: 4] = a[i +: 4] + (|y[0]);\n"
    "    end\n"
    "  end\n"
    "  assign z0 = y[0][0 +: 4];\n"
    "endmodule\n"
)

SV_B2_WROW_NOGMAP_PACKED_A = (
    "module top(input logic [63:0] a, b, output logic [3:0] z0);\n"
    "  logic [1:0][63:0] y;\n"
    "  always_comb begin\n"
    "    y = {a, a};\n"
    "    for (int i = 0; i < 10; i++) begin\n"
    "      if (b[i])      y[0][i +: 4] = a[i +: 4] + (|y[1]);\n"
    "      if (b[i + 12]) y[1][i +: 4] = a[i +: 4] + (|y[0]);\n"
    "    end\n"
    "  end\n"
    "  assign z0 = y[0][0 +: 4];\n"
    "endmodule\n"
)

SV_B2_WROW_NOGMAP_PACKED_ZERO = (
    "module top(input logic [63:0] a, b, output logic [3:0] z0);\n"
    "  logic [1:0][63:0] y;\n"
    "  always_comb begin\n"
    "    y = '0;\n"
    "    for (int i = 0; i < 10; i++) begin\n"
    "      if (b[i])      y[0][i +: 4] = a[i +: 4] + (|y[1]);\n"
    "      if (b[i + 12]) y[1][i +: 4] = a[i +: 4] + (|y[0]);\n"
    "    end\n"
    "  end\n"
    "  assign z0 = y[0][0 +: 4];\n"
    "endmodule\n"
)

SV_B2_SYM_READ_10_UNPACKED = (
    "module top(input logic [63:0] a, b, input logic [3:0] k, output logic [3:0] z0);\n"
    "  logic [63:0] y [0:1];\n"
    "  always_comb begin\n"
    "    for (int i = 0; i < 10; i++) begin\n"
    "      if (b[i])      y[0][i +: 4] = a[i +: 4] + y[1][k];\n"
    "      if (b[i + 12]) y[1][i +: 4] = a[i +: 4] + y[0][k];\n"
    "    end\n"
    "  end\n"
    "  assign z0 = y[0][0 +: 4];\n"
    "endmodule\n"
)

SV_1D_SYM_READ_10 = (
    "module top(input logic [15:0] a, input logic [9:0] b, input logic [3:0] k, output logic [15:0] y);\n"
    "  always_comb begin\n"
    "    y = '0;\n"
    "    for (int i = 0; i < 10; i++)\n"
    "      if (b[i]) y[i +: 4] = a[i +: 4] + y[k];\n"
    "  end\n"
    "endmodule\n"
)

SV_CHAIN260_SCC = (
    "module top(input logic [63:0] a, b, output logic [3:0] z);\n"
    "  logic [63:0] y;\n"
    + "".join(f"  logic [3:0] w{j};\n" for j in range(270))
    + "  assign w0 = y[0 +: 4];\n"
    + "".join(f"  assign w{j} = w{j - 1};\n" for j in range(1, 270))
    + "  always_comb begin\n"
    "    y = a;\n"
    "    for (int i = 0; i < 12; i++)\n"
    "      if (b[i]) y[i +: 4] = a[i +: 4] + (i == 11 ? w269 : y[(i + 1) +: 4]);\n"
    "  end\n"
    "  assign z = y[0 +: 4];\n"
    "endmodule\n"
)

SV_B2_SYM_2D_HOLE = (
    "module top(input logic [63:0] a, b, input logic [3:0] k, output logic [3:0] z0);\n"
    "  logic [63:0] y [0:1];\n"
    "  always_comb begin\n"
    "    if (b[30]) y[0:1] = '{default: a};\n"
    "    for (int i = 0; i < 10; i++) begin\n"
    "      if (b[i])      y[0][i +: 4] = a[i +: 4] + y[1][k];\n"
    "      if (b[i + 12]) y[1][i +: 4] = a[i +: 4] + y[0][k];\n"
    "    end\n"
    "  end\n"
    "  assign z0 = y[0][0 +: 4];\n"
    "endmodule\n"
)

SV_B2_SYM_STRUCT_HOLE = (
    "module top(input logic [63:0] a, b, input logic [3:0] k, output logic [3:0] z0);\n"
    "  typedef struct packed { logic [31:0] hi; logic [31:0] f; } p_t;\n"
    "  p_t [1:0] s;\n"
    "  always_comb begin\n"
    "    if (b[30]) s[0].f = a[31:0];\n"
    "    if (b[31]) s[1].f = a[63:32];\n"
    "    for (int i = 0; i < 10; i++) begin\n"
    "      if (b[i])      s[0][i +: 4] = a[i +: 4] + s[1][k];\n"
    "      if (b[i + 12]) s[1][i +: 4] = a[i +: 4] + s[0][k];\n"
    "    end\n"
    "  end\n"
    "  assign z0 = s[0][0 +: 4];\n"
    "endmodule\n"
)

SV_1D_SYM_WRITE_10 = (
    "module top(input logic [15:0] a, input logic [10:0] b, input logic [3:0] k, output logic [15:0] y);\n"
    "  always_comb begin\n"
    "    y = '0;\n"
    "    if (b[10]) y[k] = a[0];\n"
    "    for (int i = 0; i < 10; i++)\n"
    "      if (b[i]) y[i +: 4] = a[i +: 4] + y[k];\n"
    "  end\n"
    "endmodule\n"
)

SV_1D_SYM_WRITE_SPACED_READ = (
    "module top(input logic [15:0] a, input logic [10:0] b, input logic [3:0] k, output logic [15:0] y);\n"
    "  always_comb begin\n"
    "    y = '0;\n"
    "    if (b[10]) y[k] = a[0];\n"
    "    for (int i = 0; i < 10; i++)\n"
    "      if (b[i]) y[i +: 4] = a[i +: 4] + y[ k ];\n"
    "  end\n"
    "endmodule\n"
)

SV_B2_SYM_2D_HOLE_WRITE = (
    "module top(input logic [63:0] a, b, input logic [3:0] k, output logic [3:0] z0);\n"
    "  logic [63:0] y [0:1];\n"
    "  always_comb begin\n"
    "    if (b[30]) y[0:1] = '{default: a};\n"
    "    if (b[25]) y[1][k] = a[0];\n"
    "    for (int i = 0; i < 10; i++) begin\n"
    "      if (b[i])      y[0][i +: 4] = a[i +: 4] + y[1][k];\n"
    "      if (b[i + 12]) y[1][i +: 4] = a[i +: 4] + y[0][k];\n"
    "    end\n"
    "  end\n"
    "  assign z0 = y[0][0 +: 4];\n"
    "endmodule\n"
)


class PR2ReviewRound22Test(unittest.TestCase):
    def test_01_keep69_repro_and_scaling(self):
        with tempfile.TemporaryDirectory(prefix="lde_r22_s1_") as td:
            sv_12 = _write_file(os.path.join(td, "k69_12.sv"), _gen_keep69_loop(12))
            p12, d12, dt12 = _run_lde_json([sv_12], "top", timeout_s=15)
            self.assertEqual(p12.returncode, 0, p12.stderr)
            self.assertAlmostEqual(_ep_delays(d12)["top.y"], 28.4, places=2)
            self.assertLess(dt12, 5.0, f"KEEP-69 N=12 took {dt12:.2f}s")

            lines = "\n".join(
                f"    if (b[{i}]) y[{i} +: 4] = a[{i} +: 4] + y[{i} +: 4];"
                for i in range(12)
            )
            sv_unroll = _write_file(
                os.path.join(td, "k69_unroll12.sv"),
                "module top(input logic [63:0] a, b, output logic [63:0] y);\n"
                "  always_comb begin\n"
                "    y = a;\n"
                f"{lines}\n"
                "  end\n"
                "endmodule\n",
            )
            pu, du, dtu = _run_lde_json([sv_unroll], "top", timeout_s=15)
            self.assertEqual(pu.returncode, 0, pu.stderr)
            self.assertAlmostEqual(_ep_delays(du)["top.y"], 28.4, places=2)
            self.assertLess(dtu, 5.0, f"KEEP-69 unrolled N=12 took {dtu:.2f}s")

            for n, expected in ((16, 35.2), (32, 62.4), (64, 116.8)):
                sv = _write_file(
                    os.path.join(td, f"k69_{n}.sv"),
                    _gen_keep69_loop(n, width=4, bus_w=max(64, n + 16)),
                )
                p, d, dt = _run_lde_json([sv], "top", timeout_s=15)
                self.assertEqual(p.returncode, 0, (n, p.stderr))
                self.assertAlmostEqual(_ep_delays(d)["top.y"], expected, places=2, msg=n)
                self.assertLess(dt, 5.0, f"KEEP-69 N={n} took {dt:.2f}s")

    def test_02_keep69_slice_widths_and_ops(self):
        with tempfile.TemporaryDirectory(prefix="lde_r22_s2_") as td:
            for label, sv_text, expected in (
                ("xor_14", _gen_keep69_loop(14, width=4, op="^"), 27.0),
                ("xor_16", _gen_keep69_loop(16, width=4, op="^"), 30.4),
                ("w3_16", _gen_keep69_loop(16, width=3, op="+"), 35.2),
                ("w3_24", _gen_keep69_loop(24, width=3, op="+"), 48.8),
                ("w8_16", _gen_keep69_loop(16, width=8, op="+"), 39.2),
                ("w8_24", _gen_keep69_loop(24, width=8, op="+"), 52.8),
                (
                    "minuscolon_16",
                    "module top(input logic [63:0] a, b, output logic [63:0] y);\n"
                    "  always_comb begin\n"
                    "    y = a;\n"
                    "    for (int i = 0; i < 16; i++)\n"
                    "      if (b[i]) y[(i + 3) -: 4] = a[(i + 3) -: 4] + y[(i + 3) -: 4];\n"
                    "  end\n"
                    "endmodule\n",
                    35.2,
                ),
            ):
                sv = _write_file(os.path.join(td, f"{label}.sv"), sv_text)
                p, d, dt = _run_lde_json([sv], "top", timeout_s=15)
                self.assertEqual(p.returncode, 0, (label, p.stderr))
                self.assertAlmostEqual(_ep_delays(d)["top.y"], expected, places=2, msg=label)
                self.assertLess(dt, 5.0, f"{label} took {dt:.2f}s")

            # Explicit [i+3:i] syntax unrolled at N=16.
            exp_lines = "\n".join(
                f"    if (b[{i}]) y[{i + 3}:{i}] = a[{i + 3}:{i}] + y[{i + 3}:{i}];"
                for i in range(16)
            )
            sv_exp = _write_file(
                os.path.join(td, "exp_16.sv"),
                "module top(input logic [63:0] a, b, output logic [63:0] y, output logic [3:0] z);\n"
                "  always_comb begin\n"
                "    y = a;\n"
                f"{exp_lines}\n"
                "  end\n"
                "  assign z = y[3:0];\n"
                "endmodule\n",
            )
            pe, de, dte = _run_lde_json([sv_exp], "top", timeout_s=15)
            self.assertEqual(pe.returncode, 0, pe.stderr)
            ep_exp = _ep_delays(de)
            self.assertAlmostEqual(ep_exp["top.z"], 4.0, places=2)
            self.assertAlmostEqual(ep_exp["top.y[3:0]"], 4.0, places=2)
            self.assertLess(dte, 5.0, f"exp_16 took {dte:.2f}s")

            # Controls: non-overlapping, 2-bit, unconditional, ternary.
            controls = {
                "non_ovlp": (
                    "module top(input logic [63:0] a, b, output logic [63:0] y);\n"
                    "  always_comb begin\n"
                    "    y = a;\n"
                    "    for (int i = 0; i < 16; i++)\n"
                    "      if (b[i]) y[4*i +: 4] = a[4*i +: 4] + y[4*i +: 4];\n"
                    "  end\n"
                    "endmodule\n",
                    35.2,
                ),
                "w2_16": (_gen_keep69_loop(16, width=2, op="+"), 31.2),
                "uncond_16": (
                    "module top(input logic [63:0] a, output logic [63:0] y);\n"
                    "  always_comb begin\n"
                    "    y = a;\n"
                    "    for (int i = 0; i < 16; i++)\n"
                    "      y[i +: 4] = a[i +: 4] + y[i +: 4];\n"
                    "  end\n"
                    "endmodule\n",
                    48.0,
                ),
                "ternary_16": (
                    "module top(input logic [63:0] a, b, output logic [63:0] y);\n"
                    "  always_comb begin\n"
                    "    y = a;\n"
                    "    for (int i = 0; i < 16; i++)\n"
                    "      y[i +: 4] = b[i] ? (a[i +: 4] + y[i +: 4]) : y[i +: 4];\n"
                    "  end\n"
                    "endmodule\n",
                    38.6,
                ),
            }
            for label, (sv_text, expected) in controls.items():
                sv = _write_file(os.path.join(td, f"ctl_{label}.sv"), sv_text)
                p, d, dt = _run_lde_json([sv], "top", timeout_s=15)
                self.assertEqual(p.returncode, 0, (label, p.stderr))
                self.assertAlmostEqual(_ep_delays(d)["top.y"], expected, places=2, msg=label)
                self.assertLess(dt, 5.0, f"control {label} took {dt:.2f}s")

    def test_03_keep69_nested_reentry_r1_c1_and_cross_arrays(self):
        with tempfile.TemporaryDirectory(prefix="lde_r22_s3_") as td:
            # Verifier R1 C1 regressions and 3-array independent chain.
            for label, sv_text, expected in (
                ("packed_struct_arr", SV_PACKED_STRUCT_ARR, 35.7),
                ("msib_packed_no_wanc", SV_MSIB_PACKED_NO_WANC, 26.0),
                ("msib_3level", SV_MSIB_3LEVEL, 41.1),
                ("colon_cross_row", SV_COLON_CROSS_ROW, 12.0),
                ("msym_cross_row", SV_MSYM_CROSS_ROW, 25.0),
                ("indep_3arr", SV_INDEP_3ARR, 32.0),
            ):
                sv = _write_file(os.path.join(td, f"{label}.sv"), sv_text)
                p, d, dt = _run_lde_json([sv], "top", timeout_s=15)
                self.assertEqual(p.returncode, 0, (label, p.stderr))
                self.assertAlmostEqual(_ep_delays(d)["top.z0"], expected, places=2, msg=label)
                self.assertLess(dt, 5.0, f"{label} took {dt:.2f}s")

            sv_s6 = _write_file(os.path.join(td, "sh6.sv"), _gen_shifted_chain(6))
            ps6, ds6, dts6 = _run_lde_json([sv_s6], "top", timeout_s=15)
            self.assertEqual(ps6.returncode, 0, ps6.stderr)
            eps6 = _ep_delays(ds6)
            self.assertAlmostEqual(eps6["top.y"], 30.2, places=2)
            self.assertAlmostEqual(eps6["top.z0"], 30.2, places=2)
            self.assertAlmostEqual(eps6["top.z1"], 30.2, places=2)
            self.assertAlmostEqual(eps6["top.z5"], 34.2, places=2)
            self.assertLess(dts6, 5.0)

            sv_s16 = _write_file(os.path.join(td, "sh16.sv"), _gen_shifted_chain(16))
            ps16, ds16, dts16 = _run_lde_json([sv_s16], "top", timeout_s=15)
            self.assertEqual(ps16.returncode, 0, ps16.stderr)
            self.assertAlmostEqual(_ep_delays(ds16)["top.y"], 87.2, places=2)
            self.assertLess(dts16, 5.0, f"shifted N=16 took {dts16:.2f}s")

            sv_tr6 = _write_file(os.path.join(td, "tr6.sv"), _gen_tworead_chain(6))
            ptr6, dtr6, _ = _run_lde_json([sv_tr6], "top", timeout_s=15)
            self.assertEqual(ptr6.returncode, 0, ptr6.stderr)
            self.assertAlmostEqual(_ep_delays(dtr6)["top.y"], 26.2, places=2)

            sv_tr16 = _write_file(os.path.join(td, "tr16.sv"), _gen_tworead_chain(16))
            ptr16, dtr16, dttr16 = _run_lde_json([sv_tr16], "top", timeout_s=15)
            self.assertEqual(ptr16.returncode, 0, ptr16.stderr)
            self.assertAlmostEqual(_ep_delays(dtr16)["top.y"], 83.2, places=2)
            self.assertLess(dttr16, 5.0, f"tworead N=16 took {dttr16:.2f}s")

            sv_c6 = _write_file(os.path.join(td, "c6.sv"), _gen_circular_chain(6))
            pc6, dc6, _ = _run_lde_json([sv_c6], "top", timeout_s=15)
            self.assertEqual(pc6.returncode, 0, pc6.stderr)
            self.assertAlmostEqual(_ep_delays(dc6)["top.y"], 38.2, places=2)

            sv_c16 = _write_file(os.path.join(td, "c16.sv"), _gen_circular_chain(16))
            pc16, dc16, dtc16 = _run_lde_json([sv_c16], "top", timeout_s=15)
            self.assertEqual(pc16.returncode, 0, pc16.stderr)
            self.assertAlmostEqual(_ep_delays(dc16)["top.y"], 95.2, places=2)
            self.assertLess(dtc16, 5.0, f"circular N=16 took {dtc16:.2f}s")

            # Cross-base cyclic (x <-> y) and acyclic (x -> y) overlapping loops.
            sv_xc = _write_file(
                os.path.join(td, "1d_cross12.sv"),
                "module top(input logic [63:0] a, b, output logic [63:0] x, y);\n"
                "  always_comb begin\n"
                "    x = a; y = a;\n"
                "    for (int i = 0; i < 12; i++) begin\n"
                "      if (b[i]) x[i +: 4] = a[i +: 4] + y[i +: 4];\n"
                "      if (b[i + 12]) y[i +: 4] = a[i +: 4] + x[i +: 4];\n"
                "    end\n"
                "  end\n"
                "endmodule\n",
            )
            pxc, dxc, dtxc = _run_lde_json([sv_xc], "top", timeout_s=20)
            self.assertEqual(pxc.returncode, 0, pxc.stderr)
            epxc = _ep_delays(dxc)
            self.assertAlmostEqual(epxc["top.x"], 106.8, places=2)
            self.assertAlmostEqual(epxc["top.y"], 106.8, places=2)
            self.assertLess(dtxc, 5.0, f"1d_cross N=12 took {dtxc:.2f}s")

            # Verifier R2 C1 regressions, deep acyclic, degree-2 lines, and dense SCCs.
            for label, sv_text, ep_checks in (
                ("b4", SV_B4, {"top.zp": 20.0}),
                ("e2", SV_E2, {"top.z0": 22.0}),
                ("e10", _gen_e_chain(10), {"top.z0": 48.0}),
                ("aba_disjoint", SV_ABA_DISJOINT, {"top.z0": 22.0}),
                ("atk2_2", _gen_atk2_chain(2), {"top.z": 12.0}),
                ("atk2_10", _gen_atk2_chain(10), {"top.z": 44.0}),
                ("3base6", SV_3BASE6, {"top.x": 81.1, "top.y": 81.1, "top.z": 81.1}),
                ("3base12", SV_3BASE12, {"top.x": 154.8, "top.y": 154.8, "top.z": 154.8}),
                ("5base8", SV_5BASE8, {"top.v0": 170.8}),
                ("sh_w6_12", SV_SH_W6_12, {"top.z": 92.4}),
                ("sh_w6_16", SV_SH_W6_16, {"top.z": 123.2}),
                ("c20", _gen_circular_chain(20), {"top.y": 118.0}),
                ("xc12_2bit", SV_XC12_2BIT, {}),
                ("xc_via_wire10", SV_XC_VIA_WIRE10, {}),
                ("dag_evenodd24", SV_DAG_EVENODD24, {}),
                ("e2_fp", SV_E2_FP, {"top.z0": 22.0}),
                ("heavy_rhs", SV_HEAVY_RHS, {"top.z0": 28.0}),
                ("hard_atk_def", SV_HARD_ATK_DEF, {"top.z": 99.3}),
                ("B2_heavy_row1", SV_B2_HEAVY_ROW1, {"top.y[1]": 41.0, "top.z0": 100.0}),
            ):
                sv = _write_file(os.path.join(td, f"{label}.sv"), sv_text)
                p, d, dt = _run_lde_json([sv], "top", timeout_s=15)
                self.assertEqual(p.returncode, 0, (label, p.stderr))
                ep_map = _ep_delays(d)
                for ep_name, expected in ep_checks.items():
                    self.assertAlmostEqual(ep_map[ep_name], expected, places=2, msg=(label, ep_name))
                self.assertLess(dt, 5.0, f"{label} took {dt:.2f}s")

            sv_b1 = _write_file(os.path.join(td, "B1_n4.sv"), SV_B1_N4)
            pb1, db1, dtb1 = _run_lde_json([sv_b1], "top", timeout_s=15)
            self.assertEqual(pb1.returncode, 0, pb1.stderr)
            epb1 = _ep_delays(db1)
            self.assertGreaterEqual(epb1["top.x"], 42.0)
            self.assertGreaterEqual(epb1["top.zx"], 36.0)
            self.assertGreaterEqual(epb1["top.y"], 32.0)
            self.assertLess(dtb1, 5.0, f"B1_n4 took {dtb1:.2f}s")

            sv_xa = _write_file(
                os.path.join(td, "1d_cross_acyc16.sv"),
                "module top(input logic [63:0] a, b, output logic [63:0] x, y);\n"
                "  always_comb begin\n"
                "    x = a; y = a;\n"
                "    for (int i = 0; i < 16; i++) begin\n"
                "      if (b[i]) x[i +: 4] = a[i +: 4] + x[i +: 4];\n"
                "      if (b[i + 16]) y[i +: 4] = x[i +: 4] + y[i +: 4];\n"
                "    end\n"
                "  end\n"
                "endmodule\n",
            )
            pxa, dxa, dtxa = _run_lde_json([sv_xa], "top", timeout_s=15)
            self.assertEqual(pxa.returncode, 0, pxa.stderr)
            epxa = _ep_delays(dxa)
            self.assertAlmostEqual(epxa["top.x"], 35.2, places=2)
            self.assertAlmostEqual(epxa["top.y"], 70.4, places=2)
            self.assertLess(dtxa, 5.0, f"1d_cross_acyc N=16 took {dtxa:.2f}s")

            sv_bo = _write_file(
                os.path.join(td, "base_opt16.sv"),
                "module top(input logic en, input logic [63:0] a, b,\n"
                "           output logic [63:0] y, output logic [3:0] z);\n"
                "  always_comb begin\n"
                "    if (en) y = a * b;\n"
                "    for (int i = 0; i < 16; i++)\n"
                "      if (b[i]) y[i +: 4] = a[i +: 4] + y[i +: 4];\n"
                "  end\n"
                "  assign z = y[0 +: 4];\n"
                "endmodule\n",
            )
            pbo, dbo, dtbo = _run_lde_json([sv_bo], "top", timeout_s=15)
            self.assertEqual(pbo.returncode, 0, pbo.stderr)
            epbo = _ep_delays(dbo)
            self.assertAlmostEqual(epbo["top.y"], 51.2, places=2)
            self.assertAlmostEqual(epbo["top.z"], 51.2, places=2)
            self.assertLess(dtbo, 5.0, f"base_opt N=16 took {dtbo:.2f}s")

            sv_rh = _write_file(os.path.join(td, "rh.sv"), SV_REV_HEAVY)
            prh, drh, _ = _run_lde_json([sv_rh], "top", timeout_s=15)
            self.assertEqual(prh.returncode, 0, prh.stderr)
            eprh = _ep_delays(drh)
            self.assertAlmostEqual(eprh["top.t"], 21.1, places=2)
            self.assertAlmostEqual(eprh["top.z"], 17.1, places=2)

            sv_up = _write_file(os.path.join(td, "up.sv"), SV_UNPACKED)
            pup, dup, _ = _run_lde_json([sv_up], "top", timeout_s=15)
            self.assertEqual(pup.returncode, 0, pup.stderr)
            self.assertAlmostEqual(_ep_delays(dup)["top.z"], 20.0, places=2)

            sv_2dc = _write_file(
                os.path.join(td, "2d_cond16.sv"),
                "module top(input logic [63:0] a, b, output logic [3:0] z);\n"
                "  logic [1:0][63:0] y;\n"
                "  always_comb begin\n"
                "    y = '0;\n"
                "    for (int i = 0; i < 16; i++)\n"
                "      if (b[i]) y[0][i +: 4] = a[i +: 4] + y[0][i +: 4];\n"
                "  end\n"
                "  assign z = y[0][0 +: 4];\n"
                "endmodule\n",
            )
            p2dc, d2dc, dt2dc = _run_lde_json([sv_2dc], "top", timeout_s=15)
            self.assertEqual(p2dc.returncode, 0, p2dc.stderr)
            self.assertAlmostEqual(_ep_delays(d2dc)["top.z"], 4.0, places=2)
            self.assertLess(dt2dc, 5.0, f"2d_cond N=16 took {dt2dc:.2f}s")

            lines_2dc = "\n".join(
                f"    if (b[{i}]) y[0][{i + 3}:{i}] = a[{i + 3}:{i}] + y[0][{i + 3}:{i}];"
                for i in range(16)
            )
            sv_2dcol = _write_file(
                os.path.join(td, "2d_cond16_colon.sv"),
                "module top(input logic [63:0] a, b, output logic [3:0] z);\n"
                "  logic [1:0][63:0] y;\n"
                "  always_comb begin\n"
                "    y = '0;\n"
                f"{lines_2dc}\n"
                "  end\n"
                "  assign z = y[0][3:0];\n"
                "endmodule\n",
            )
            p2dcol, d2dcol, dt2dcol = _run_lde_json([sv_2dcol], "top", timeout_s=15)
            self.assertEqual(p2dcol.returncode, 0, p2dcol.stderr)
            self.assertAlmostEqual(_ep_delays(d2dcol)["top.z"], 4.0, places=2)
            self.assertLess(dt2dcol, 5.0, f"2d_cond16_colon took {dt2dcol:.2f}s")

            # Non-exact-key 2D read must keep its primary overlapping-sibling chain (no C1 drop).
            sv_2d_prim = _write_file(
                os.path.join(td, "2d_nonexact.sv"),
                "module top(input logic [15:0] a, b, output logic [2:0] z);\n"
                "  logic [1:0][15:0] y;\n"
                "  always_comb begin\n"
                "    y[0][3:0] = a[3:0] * b[3:0];\n"
                "    y[0][7:4] = {2'b0, y[0][1:0]} + a[7:4];\n"
                "  end\n"
                "  assign z = y[0][6:4];\n"
                "endmodule\n",
            )
            p2dp, d2dp, _ = _run_lde_json([sv_2d_prim], "top", timeout_s=15)
            self.assertEqual(p2dp.returncode, 0, p2dp.stderr)
            self.assertGreaterEqual(_ep_delays(d2dp)["top.z"], 12.0)

    def test_04_keep69_memo_workers_cache_w27_bucket_and_unwind(self):
        with tempfile.TemporaryDirectory(prefix="lde_r22_s4_") as td:
            sv_12 = _write_file(os.path.join(td, "k69_12.sv"), _gen_keep69_loop(12))
            sv_16 = _write_file(os.path.join(td, "k69_16.sv"), _gen_keep69_loop(16))
            sv_s6 = _write_file(os.path.join(td, "sh6.sv"), _gen_shifted_chain(6))
            sv_up = _write_file(os.path.join(td, "up.sv"), SV_UNPACKED)
            sv_rh = _write_file(os.path.join(td, "rh.sv"), SV_REV_HEAVY)
            sv_psa = _write_file(os.path.join(td, "psa.sv"), SV_PACKED_STRUCT_ARR)
            sv_mpn = _write_file(os.path.join(td, "mpn.sv"), SV_MSIB_PACKED_NO_WANC)
            sv_ccr = _write_file(os.path.join(td, "ccr.sv"), SV_COLON_CROSS_ROW)
            sv_mcr = _write_file(os.path.join(td, "mcr.sv"), SV_MSYM_CROSS_ROW)
            sv_m3l = _write_file(os.path.join(td, "m3l.sv"), SV_MSIB_3LEVEL)
            sv_i3a = _write_file(os.path.join(td, "i3a.sv"), SV_INDEP_3ARR)
            sv_b4 = _write_file(os.path.join(td, "b4.sv"), SV_B4)
            sv_e2 = _write_file(os.path.join(td, "e2.sv"), SV_E2)
            sv_xc6 = _write_file(os.path.join(td, "xc6.sv"), SV_XC6)
            sv_3b6 = _write_file(os.path.join(td, "3b6.sv"), SV_3BASE6)
            sv_sw6 = _write_file(os.path.join(td, "sw6.sv"), SV_SH_W6_12)
            sv_e2f = _write_file(os.path.join(td, "e2f.sv"), SV_E2_FP)
            sv_hr = _write_file(os.path.join(td, "hr.sv"), SV_HEAVY_RHS)
            sv_b1 = _write_file(os.path.join(td, "b1.sv"), SV_B1_N4)
            sv_b2 = _write_file(os.path.join(td, "b2.sv"), SV_B2_HEAVY_ROW1)
            sv_ha = _write_file(os.path.join(td, "ha.sv"), SV_HARD_ATK_DEF)

            for label, sv in (
                ("k69_12", sv_12),
                ("sh6", sv_s6),
                ("up", sv_up),
                ("rh", sv_rh),
                ("psa", sv_psa),
                ("mpn", sv_mpn),
                ("ccr", sv_ccr),
                ("mcr", sv_mcr),
                ("b4", sv_b4),
                ("e2", sv_e2),
                ("msib_3level", sv_m3l),
                ("indep_3arr", sv_i3a),
                ("xc6", sv_xc6),
                ("3base6", sv_3b6),
                ("sh_w6_12", sv_sw6),
                ("e2_fp", sv_e2f),
                ("heavy_rhs", sv_hr),
                ("B1_n4", sv_b1),
                ("B2_heavy_row1", sv_b2),
                ("hard_atk_def", sv_ha),
            ):
                p1, d1, _ = _run_lde_json([sv], "top", env_extra={"LDE_O1_MEMO": "1"}, timeout_s=15)
                p0, d0, _ = _run_lde_json([sv], "top", env_extra={"LDE_O1_MEMO": "0"}, timeout_s=15)
                self.assertEqual(p1.returncode, 0, (label, p1.stderr))
                self.assertEqual(p0.returncode, 0, (label, p0.stderr))
                self.assertEqual(_ep_delays(d1), _ep_delays(d0), label)

            for label, sv in (("k69_16", sv_16), ("sh6", sv_s6), ("psa", sv_psa)):
                p1, d1, _ = _run_lde_json([sv], "top", timeout_s=15)
                pw, dw, _ = _run_lde_json([sv], "top", extra_args=["--workers", "2"], timeout_s=20)
                self.assertEqual(p1.returncode, 0, (label, p1.stderr))
                self.assertEqual(pw.returncode, 0, (label, pw.stderr))
                self.assertEqual(_ep_delays(d1), _ep_delays(dw), label)

            for label, sv in (("k69_12", sv_12), ("sh6", sv_s6), ("psa", sv_psa)):
                cpath = os.path.join(td, f"{label}.cache")
                pc1, dc1, _ = _run_lde_json([sv], "top", extra_args=["--cache", cpath], timeout_s=15)
                pc2, dc2, _ = _run_lde_json([sv], "top", extra_args=["--cache", cpath], timeout_s=15)
                self.assertEqual(pc1.returncode, 0, (label, pc1.stderr))
                self.assertEqual(pc2.returncode, 0, (label, pc2.stderr))
                self.assertEqual(_ep_delays(dc1), _ep_delays(dc2), label)

            for label, sv in (
                ("k69_12", sv_12),
                ("sh6", sv_s6),
                ("psa", sv_psa),
                ("mpn", sv_mpn),
                ("b4", sv_b4),
                ("e2", sv_e2),
                ("msib_3level", sv_m3l),
                ("indep_3arr", sv_i3a),
                ("xc6", sv_xc6),
                ("3base6", sv_3b6),
                ("sh_w6_12", sv_sw6),
                ("e2_fp", sv_e2f),
                ("heavy_rhs", sv_hr),
                ("B1_n4", sv_b1),
                ("B2_heavy_row1", sv_b2),
                ("hard_atk_def", sv_ha),
            ):
                pref, dref, _ = _run_lde_json([sv], "top", timeout_s=15)
                pw27, dw27, _ = _run_lde_json(
                    [sv], "top", env_extra={"LDE_W27_AGREE": "1"}, timeout_s=20
                )
                self.assertEqual(pref.returncode, 0, (label, pref.stderr))
                self.assertEqual(pw27.returncode, 0, (label, pw27.stderr))
                self.assertEqual(_ep_delays(dref), _ep_delays(dw27), label)

            for label, sv_txt, extra_args, timeout_s, ep_check in (
                ("b2_wrow_unp", SV_B2_WROW_NOGMAP_UNPACKED, (), 10, ("top.z0", 30.0, "ge")),
                ("b2_wrow_pa", SV_B2_WROW_NOGMAP_PACKED_A, (), 10, ("top.z0", 30.0, "ge")),
                ("b2_wrow_pz", SV_B2_WROW_NOGMAP_PACKED_ZERO, (), 10, ("top.z0", 30.0, "ge")),
                ("b2_sym_unp", SV_B2_SYM_READ_10_UNPACKED, (), 10, ("top.z0", 139.0, "eq")),
                ("b2_sym_2d_hole", SV_B2_SYM_2D_HOLE, (), 10, ("top.z0", 139.0, "eq")),
                ("b2_sym_struct_hole", SV_B2_SYM_STRUCT_HOLE, (), 10, ("top.z0", 139.0, "eq")),
                ("1d_sym_10", SV_1D_SYM_READ_10, (), 10, ("top.y", 135.8, "eq")),
                ("1d_sym_write_10", SV_1D_SYM_WRITE_10, (), 10, ("top.y", 135.8, "eq")),
                ("1d_sym_write_sp", SV_1D_SYM_WRITE_SPACED_READ, (), 10, ("top.y", 135.8, "eq")),
                ("2d_hole_sym_wr", SV_B2_SYM_2D_HOLE_WRITE, (), 10, ("top.z0", 139.0, "eq")),
                ("chain260_scc", SV_CHAIN260_SCC, ("--terminal-only",), 15, ("top.z", 94.5, "eq")),
            ):
                sv = _write_file(os.path.join(td, f"{label}.sv"), sv_txt)
                p1, d1, dt1 = _run_lde_json(
                    [sv], "top", extra_args=extra_args,
                    env_extra={"LDE_O1_MEMO": "1"}, timeout_s=timeout_s,
                )
                p0, d0, dt0 = _run_lde_json(
                    [sv], "top", extra_args=extra_args,
                    env_extra={"LDE_O1_MEMO": "0"}, timeout_s=timeout_s,
                )
                pw27, dw27, dtw27 = _run_lde_json(
                    [sv], "top", extra_args=extra_args,
                    env_extra={"LDE_W27_AGREE": "1"}, timeout_s=timeout_s,
                )
                self.assertEqual(p1.returncode, 0, (label, p1.stderr))
                self.assertEqual(p0.returncode, 0, (label, p0.stderr))
                self.assertEqual(pw27.returncode, 0, (label, pw27.stderr))
                ep1 = _ep_delays(d1)
                self.assertEqual(ep1, _ep_delays(d0), label)
                self.assertEqual(ep1, _ep_delays(dw27), label)
                max_dt = 8.0 if label == "chain260_scc" else 5.0
                self.assertLess(dt1, max_dt, f"{label}[m1] took {dt1:.2f}s")
                self.assertLess(dt0, max_dt, f"{label}[m0] took {dt0:.2f}s")
                self.assertLess(dtw27, max_dt, f"{label}[w27] took {dtw27:.2f}s")
                ep_k, ep_v, ep_cmp = ep_check
                if ep_cmp == "ge":
                    self.assertGreaterEqual(ep1[ep_k], ep_v, (label, ep_k))
                else:
                    self.assertAlmostEqual(ep1[ep_k], ep_v, places=2, msg=(label, ep_k))

        if SRC not in sys.path:
            sys.path.insert(0, SRC)
        import fo4_state
        import delay_calc

        cases = [
            ("m[3:2]", ["m[3][7]", "m[1][7]", "m[2][0]", "m[3:2]"]),
            ("t[3]", ["t[2:3].f", "t[0:1].f", "t[2:3].g", "t[3].f"]),
            ("m[3:3]", ["m[3]", "m[3][7]", "m[2]"]),
            ("m[3]", ["m[3:3]", "m[2:2]"]),
            ("y[2+:4]", ["y[0+:4]", "y[5+:4]", "y[6+:4]", "y[8-:4]", "y[2+:4]"]),
            ("y[5-:3]", ["y[2+:2]", "y[3+:2]", "y[6+:2]", "y[5]"]),
            ("t[2][3:1]", ["t[2][7:4]", "t[2][4:2]", "t[2][1:0]", "t[1][3:1]"]),
            ("s[2].f", ["s[2][31:16]", "s[2].g", "s[2:3].f", "s[1].f"]),
            ("y[2+:4]", ["other[2+:4]", "y[3+:4]", "y_extra[2+:4]"]),
            ("a[b[0]]", ["a[b[0]]", "a[0:3]", "a[b[1]]"]),
            ("n[-2:1]", ["n[-1:2]", "n[-4:-3]", "n[0]"]),
            ("bad[2:0", ["bad[1]", "bad[3:0]"]),
            ("y[3:0]", ["y[0]", "y[1]", "y[2]", "y[3]"]),
            ("y[3]:foo", ["y[3]", "y[3:0]", "y[2]"]),
            ("y[3]", ["y[3]:foo", "y[3][0]:foo", "y[2]"]),
            ("y[3][0]:foo", ["y[3]", "y[3][0]", "y[3][0:1]"]),
            ("m[3]", ["m[3]:foo", "m[3:3]"]),
        ]
        for key, cands in cases:
            pfx = key[:key.find("[") + 1]
            pbucket, _, _ = fo4_state.build_opt_bucket_info(pfx, cands)
            self.assertEqual(
                list(fo4_state.opt_overlapping_siblings_bucket(key, pbucket)),
                fo4_state.opt_overlapping_siblings(key, cands),
                (key, cands),
            )
        # Direct mixed-bucket call must still honor bucket prefix filtering.
        mixed_pbucket, _, _ = fo4_state.build_opt_bucket_info(
            "y[", ["other[3+:4]", "y[3+:4]"]
        )
        self.assertEqual(
            fo4_state.opt_overlapping_siblings_bucket("y[2+:4]", mixed_pbucket),
            ("y[3+:4]",),
        )
        self.assertEqual(
            fo4_state.opt_overlapping_siblings_bucket("other[2+:4]", mixed_pbucket),
            (),
        )
        # Scaling check: O(M log M) range, point-write, and mixed buckets stay under 0.5s.
        t0 = time.monotonic()
        c_rng = [f"top.y[{i}+:4]" for i in range(1000)]
        pb_rng, _, _ = fo4_state.build_opt_bucket_info("top.y[", c_rng)
        tot_rng = sum(len(fo4_state.opt_overlapping_siblings_bucket(k, pb_rng)) for k in c_rng)
        dt_rng = time.monotonic() - t0
        self.assertEqual(tot_rng, 5988)
        self.assertLess(dt_rng, 0.5, f"M=1000 range bucket took {dt_rng:.3f}s")

        t0 = time.monotonic()
        c_pt = [f"top.y[{i}]" for i in range(2000)]
        pb_pt, _, _ = fo4_state.build_opt_bucket_info("top.y[", c_pt)
        self.assertFalse(pb_pt[-1])
        tot_pt = sum(len(fo4_state.opt_overlapping_siblings_bucket(k, pb_pt)) for k in c_pt)
        dt_pt = time.monotonic() - t0
        self.assertEqual(tot_pt, 0)
        self.assertLess(dt_pt, 0.5, f"M=2000 point bucket took {dt_pt:.3f}s")

        t0 = time.monotonic()
        c_mix = [f"top.y[{i}]" for i in range(4000)] + ["top.y[3999:0]"]
        pb_mix, _, _ = fo4_state.build_opt_bucket_info("top.y[", c_mix)
        tot_mix = sum(len(fo4_state.opt_overlapping_siblings_bucket(k, pb_mix)) for k in c_mix)
        dt_mix = time.monotonic() - t0
        self.assertEqual(tot_mix, 8000)
        self.assertLess(dt_mix, 0.5, f"M=4000 mixed bucket took {dt_mix:.3f}s")

        _, has_nested_1, dot_map_1 = fo4_state.build_opt_bucket_info(
            "t[", ["t[0].f", "t[0].sub.g", "t[1][2]"]
        )
        self.assertTrue(has_nested_1)
        self.assertEqual(dot_map_1["t[0]"], ["t[0].f", "t[0].sub.g"])
        self.assertEqual(dot_map_1["t[0].sub"], ["t[0].sub.g"])
        _, has_nested_0, dot_map_0 = fo4_state.build_opt_bucket_info(
            "y[", ["y[0+:4]", "y[1+:4]", "y[2+:4]"]
        )
        self.assertFalse(has_nested_0)
        self.assertEqual(dot_map_0, {})
        self.assertFalse(delay_calc._has_nonlit_opt_bracket("top.x[0+:4]"))
        self.assertFalse(delay_calc._has_nonlit_opt_bracket("top.x[4-:2]"))
        self.assertFalse(delay_calc._has_nonlit_opt_bracket("top.y[3:0]"))
        self.assertTrue(delay_calc._has_nonlit_opt_bracket("top.y[k]"))
        self.assertTrue(delay_calc._has_nonlit_opt_bracket("top.y[1][k]"))
        self.assertTrue(delay_calc._has_nonlit_opt_bracket("top.y[1][k+:4]"))
        self.assertTrue(delay_calc._has_nonlit_opt_bracket("top.y[0+:4].f[k]"))
        self.assertFalse(delay_calc._has_nonlit_opt_bracket("top.y[0+:4][1:0]"))
        self.assertFalse(delay_calc._has_nonlit_opt_bracket("top.y[0+:4].f[3:0]"))
        self.assertTrue(delay_calc._has_nonlit_opt_bracket("top.y[a[0]]"))
        self.assertTrue(delay_calc._has_nonlit_opt_bracket("top.y[k][3:0]"))
        self.assertTrue(delay_calc._has_nonlit_opt_bracket("top.y[0+:4"))
        self.assertTrue(delay_calc._has_nonlit_opt_bracket("top.y[3:0"))
        self.assertTrue(delay_calc._has_nonlit_opt_bracket("top.y[3"))
        self.assertTrue(delay_calc._has_nonlit_opt_bracket("top.y[0][3"))
        self.assertTrue(delay_calc._has_nonlit_opt_bracket("top.y[0].f[3"))
        self.assertTrue(delay_calc._has_nonlit_opt_bracket("top.y[0+:4][0"))
        self.assertTrue(delay_calc._has_nonlit_opt_bracket("top.y[0+:4] [k]"))

        # Unit check: _opt_dense_scc_info tags all 12 ring keys across a 270-wire bridge.
        fo4_state.reset_global_state()
        try:
            def _id_n(nm):
                return {"kind": "IdentifierName", "identifier": {"text": nm}}

            sigs_270 = {}
            y_keys = [f"top.y[{i}+:4]" for i in range(12)]
            for i in range(12):
                rhs = _id_n("top.w269" if i == 11 else y_keys[i + 1])
                sigs_270[y_keys[i]] = rhs
            sigs_270["top.w0"] = _id_n(y_keys[0])
            for j in range(1, 270):
                sigs_270[f"top.w{j}"] = _id_n(f"top.w{j - 1}")
            fo4_state._OPTIONAL_WRITE_KEYS.update(y_keys)
            fo4_state._ARRAY_BASE_INDEX["top.y["] = list(y_keys)
            ctx_270 = delay_calc.RunCtx(sigs_270, {}, delay_calc.DepSet(), set(), {})
            smap_270, _, comp_270, _, wire_ctx_270 = delay_calc._opt_dense_scc_info(ctx_270)
            self.assertEqual(len(smap_270), 12)
            self.assertEqual(len(comp_270), 1)
            self.assertIn("top.w269", wire_ctx_270[0])
            self.assertTrue(wire_ctx_270[0]["top.w269"] != 0)
        finally:
            fo4_state.reset_global_state()

        # Verifier R3 transitive rewalk_full unit test.
        fo4_state.reset_global_state()
        try:
            sigs = {
                "top.a[0:1]": 1.0, "top.a[1:2]": 1.0, "top.x": 1.0,
                "top.mid": 1.0, "top.q[0]": 1.0, "top.q[0:1]": 99.0,
            }
            fo4_state._OPTIONAL_WRITE_KEYS.update(sigs.keys())
            fo4_state._ARRAY_BASE_INDEX["top.a["] = ["top.a[0:1]", "top.a[1:2]"]
            fo4_state._ARRAY_BASE_INDEX["top.q["] = ["top.q[0]", "top.q[0:1]"]
            fo4_state._STRUCT_MEMBER_CHILDREN["top.a[0:1]"] = ["top.x"]
            fo4_state._STRUCT_MEMBER_CHILDREN["top.a[1:2]"] = ["top.mid"]
            fo4_state._STRUCT_MEMBER_CHILDREN["top.x"] = ["top.mid"]
            fo4_state._STRUCT_MEMBER_CHILDREN["top.mid"] = ["top.q[0]"]
            cp = delay_calc.DepSet({"top.a[0:1]"})
            ctx = delay_calc.RunCtx(sigs, {}, cp, set(), {})
            orig_w4 = delay_calc._w4_walk_signal

            def _mock_w4(name, node, ctx_, depth, *a, **kw):
                return (float(node), [delay_calc._make_stage(float(node), "Mock", signal=name)])

            delay_calc._w4_walk_signal = _mock_w4
            try:
                bd, _, _ = delay_calc._walk_optional_write_fallback_m3(
                    "top.a[0:1]", ctx, 0, 1.0, [], None
                )
            finally:
                delay_calc._w4_walk_signal = orig_w4
            self.assertAlmostEqual(bd, 99.0, places=2)
            self.assertEqual(set(cp), {"top.a[0:1]"})
        finally:
            fo4_state.reset_global_state()

        # Verifier R4 synth -> rewalk_full unit test (synth must not poison visited).
        fo4_state.reset_global_state()
        try:
            tag = "\x01opt_fb_scc:0"
            b_safe = {"kind": "IdentifierName", "identifier": {"text": "top.safe_in"}}
            b_bad = {"kind": "IdentifierName", "identifier": {"text": "top.s_bad"}}
            anc_mux = {
                "kind": "ArtificialMux",
                "branches": [b_safe, b_bad],
                "selects": [],
                "branch_origins": ["stmt", "loop"],
            }
            sigs_sr = {
                "top.start[0:1]": 1.0,
                "top.scc_k[0:1]": 1.0,
                "top.non_scc": 1.0,
                "top.scc_k": anc_mux,
                "top.scc_k.hi": 99.0,
                "top.s_bad": 5.0,
            }
            fo4_state._OPTIONAL_WRITE_KEYS.update(
                ("top.start[0:1]", "top.scc_k[0:1]", "top.non_scc", "top.scc_k", "top.scc_k.hi")
            )
            fo4_state._STRUCT_MEMBER_CHILDREN["top.start[0:1]"] = ["top.scc_k[0:1]", "top.non_scc"]
            fo4_state._STRUCT_MEMBER_CHILDREN["top.non_scc"] = ["top.scc_k"]
            fo4_state._STRUCT_MEMBER_CHILDREN["top.scc_k"] = ["top.scc_k.hi"]
            cp = delay_calc.DepSet({"top.start[0:1]", tag})
            ctx = delay_calc.RunCtx(sigs_sr, {}, cp, set(), {})
            ctx.opt_scc_map = (
                {"top.scc_k[0:1]": tag, "top.s_bad": tag},
                {},
                {tag: (frozenset({"top.scc_k[0:1]", "top.s_bad"}), 1)},
                {},
                None,
            )
            orig_w4 = delay_calc._w4_walk_signal
            orig_ctd = delay_calc.calculate_tree_delay

            def _mock_w4_sr(name, node, ctx_, depth, *a, **kw):
                val = 10.0 if isinstance(node, dict) else float(node)
                return (val, [delay_calc._make_stage(val, "Mock", signal=name)])

            def _mock_ctd_sr(node, ctx_, depth=0, *a, **kw):
                return (10.0, [delay_calc._make_stage(10.0, "MockSynth", signal="synth")])

            delay_calc._w4_walk_signal = _mock_w4_sr
            delay_calc.calculate_tree_delay = _mock_ctd_sr
            try:
                bd, _, _ = delay_calc._walk_optional_write_fallback_m3(
                    "top.start[0:1]", ctx, 0, 1.0, [], None
                )
            finally:
                delay_calc._w4_walk_signal = orig_w4
                delay_calc.calculate_tree_delay = orig_ctd
            self.assertAlmostEqual(bd, 99.0, places=2)
            self.assertEqual(set(cp), {"top.start[0:1]", tag})
        finally:
            fo4_state.reset_global_state()

        # Verifier R5 two-SCC synth_visited unit test (shared ancestor under two active SCC tags).
        fo4_state.reset_global_state()
        try:
            t0 = "\x01opt_fb_scc:0"
            t1 = "\x01opt_fb_scc:1"
            c0 = {"kind": "IdentifierName", "identifier": {"text": "top.c0"}}
            c1 = {"kind": "IdentifierName", "identifier": {"text": "top.c1"}}
            shared_mux = {
                "kind": "ArtificialMux",
                "branches": [c0, c1],
                "selects": [],
                "branch_origins": ["stmt", "stmt"],
            }
            sigs_2s = {
                "top.start": 1.0,
                "top.shared_anc.k0": 1.0,
                "top.shared_anc.k1": 1.0,
                "top.shared_anc": shared_mux,
                "top.c0": c0,
                "top.c1": c1,
            }
            fo4_state._OPTIONAL_WRITE_KEYS.update(
                ("top.start", "top.shared_anc.k0", "top.shared_anc.k1", "top.shared_anc")
            )
            fo4_state._STRUCT_MEMBER_CHILDREN["top.start"] = [
                "top.shared_anc.k0", "top.shared_anc.k1",
            ]
            cp = delay_calc.DepSet({"top.start", t0, t1})
            ctx = delay_calc.RunCtx(sigs_2s, {}, cp, set(), {})
            ctx.opt_scc_map = (
                {"top.shared_anc.k0": t0, "top.shared_anc.k1": t1, "top.c0": t0, "top.c1": t1},
                {},
                {
                    t0: (frozenset({"top.shared_anc.k0", "top.c0"}), 1),
                    t1: (frozenset({"top.shared_anc.k1", "top.c1"}), 2),
                },
                {},
                None,
            )
            orig_w4 = delay_calc._w4_walk_signal
            orig_ctd = delay_calc.calculate_tree_delay

            def _mock_w4_2s(name, node, ctx_, depth, *a, **kw):
                return (1.0, [delay_calc._make_stage(1.0, "Mock", signal=name)])

            def _mock_ctd_2s(node, ctx_, depth=0, *a, **kw):
                val = 77.0 if node is c0 else 10.0
                return (val, [delay_calc._make_stage(val, "MockSynth", signal="synth")])

            delay_calc._w4_walk_signal = _mock_w4_2s
            delay_calc.calculate_tree_delay = _mock_ctd_2s
            try:
                bd, _, _ = delay_calc._walk_optional_write_fallback_m3(
                    "top.start", ctx, 0, 1.0, [], None
                )
            finally:
                delay_calc._w4_walk_signal = orig_w4
                delay_calc.calculate_tree_delay = orig_ctd
            self.assertAlmostEqual(bd, 77.0, places=2)
            self.assertEqual(set(cp), {"top.start", t0, t1})
        finally:
            fo4_state.reset_global_state()

        # Verifier R4 _safe_anc_default_node unit test (__loop_jump_conds, branch_origins, single unwrap, _DIAG_NOSEL_MUX).
        fo4_state.reset_global_state()
        try:
            tag = "\x01opt_fb_scc:0"
            b0 = {"kind": "IdentifierName", "identifier": {"text": "top.in0"}}
            b_bad = {"kind": "IdentifierName", "identifier": {"text": "top.bad"}}
            b2 = {"kind": "IdentifierName", "identifier": {"text": "top.in2"}}
            s_bad = {"kind": "IdentifierName", "identifier": {"text": "top.bad"}}
            j_safe = {"kind": "IdentifierName", "identifier": {"text": "top.in0"}}
            j_bad = {"kind": "IdentifierName", "identifier": {"text": "top.bad"}}
            mux_2safe = {
                "kind": "ArtificialMux",
                "branches": [b0, b_bad, b2],
                "branch_origins": ["stmt", "loop", "stmt"],
                "selects": [s_bad],
                "__loop_jump_conds": [j_safe, j_bad],
            }
            mux_1safe = {
                "kind": "ArtificialMux",
                "branches": [b0, b_bad],
                "branch_origins": ["stmt", "loop"],
                "selects": [s_bad],
                "__loop_jump_conds": [j_bad],
            }
            sigs_sd = {
                "top.m2": mux_2safe,
                "top.m1": mux_1safe,
                "top.bad": {"kind": "IdentifierName", "identifier": {"text": "top.bad"}},
            }
            ctx_sd = delay_calc.RunCtx(sigs_sd, {}, delay_calc.DepSet(), set(), {})
            cbt = {tag: (frozenset({"top.bad"}), 1)}
            sc = {}
            k2, n2 = delay_calc._safe_anc_default_node(ctx_sd, "top.m2", tag, cbt, sc)
            self.assertEqual(k2, "synth")
            self.assertEqual(len(n2["branches"]), 2)
            self.assertEqual(n2["branch_origins"], ["stmt", "stmt"])
            self.assertEqual(n2["__loop_jump_conds"], [j_safe])
            self.assertEqual(len(n2["selects"]), 1)
            ns_before = (
                fo4_state._DIAG_NOSEL_MUX["accumulate"],
                fo4_state._DIAG_NOSEL_MUX["last_write"],
                fo4_state._DIAG_NOSEL_MUX["multi_driver"],
                len(fo4_state._DIAG_NOSEL_MUX["samples"]),
            )
            prev_elab = (
                delay_calc._is_parameter_name,
                delay_calc.get_bit_width_from_elaborator,
                delay_calc._lazy_splice_for,
                delay_calc._inst_params_svc,
                delay_calc._inst_all_params_svc,
            )
            delay_calc.set_elab_services(
                lambda *_a, **_kw: False,
                lambda *_a, **_kw: 1,
                lambda *_a, **_kw: None,
            )
            try:
                delay_calc.calculate_tree_delay(n2, ctx_sd, 0)
            finally:
                delay_calc.set_elab_services(*prev_elab)
            ns_after = (
                fo4_state._DIAG_NOSEL_MUX["accumulate"],
                fo4_state._DIAG_NOSEL_MUX["last_write"],
                fo4_state._DIAG_NOSEL_MUX["multi_driver"],
                len(fo4_state._DIAG_NOSEL_MUX["samples"]),
            )
            self.assertEqual(ns_before, ns_after)
            k1, n1 = delay_calc._safe_anc_default_node(ctx_sd, "top.m1", tag, cbt, sc)
            self.assertEqual(k1, "synth")
            self.assertIs(n1, b0)
        finally:
            fo4_state.reset_global_state()

        # Exception-unwind check across prefix, anc, sib (with dense-SCC marker), and ck paths.
        unwind_cases = (
            ("prefix", "top.s.lo", {"top.s": {}, "top.s.lo": {}}, {}, {}, {"top.s.lo": "\x01opt_fb_scc:0"}),
            ("anc", "top.y[0+:4]", {"top.y": {}, "top.y[0+:4]": {}}, {"top.y[": ["top.y[0+:4]"]}, {}, {"top.y[0+:4]": "\x01opt_fb_scc:0"}),
            ("sib", "top.y[0+:4]", {"top.y[0+:4]": {}, "top.y[1+:4]": {}}, {"top.y[": ["top.y[0+:4]", "top.y[1+:4]"]}, {}, {"top.y[0+:4]": "\x01opt_fb_scc:0"}),
            ("ck", "top.s", {"top.s": {}, "top.s.lo": {}}, {}, {"top.s": ["top.s.lo"]}, {}),
        )
        for path_label, start_k, sigs, arr_idx, smc, scc_map in unwind_cases:
            fo4_state.reset_global_state()
            try:
                fo4_state._OPTIONAL_WRITE_KEYS.update(sigs.keys())
                fo4_state._ARRAY_BASE_INDEX.update(arr_idx)
                fo4_state._STRUCT_MEMBER_CHILDREN.update(smc)
                cp = delay_calc.DepSet({start_k})
                ctx = delay_calc.RunCtx(sigs, {}, cp, set(), {})
                ctx.opt_scc_map = (dict(scc_map), {}, {}, {}, None)
                orig_w4 = delay_calc._w4_walk_signal

                def _boom(name, node, ctx_, depth, *a, **kw):
                    raise RuntimeError(f"injected-unwind-{path_label}")

                delay_calc._w4_walk_signal = _boom
                try:
                    with self.assertRaisesRegex(RuntimeError, f"injected-unwind-{path_label}"):
                        delay_calc._walk_optional_write_fallback_m3(
                            start_k, ctx, 0, 1.0, [], None
                        )
                finally:
                    delay_calc._w4_walk_signal = orig_w4
                self.assertEqual(set(cp), {start_k}, path_label)
            finally:
                fo4_state.reset_global_state()

        # Exception-unwind check for _walk_partial_agg_enclosing, _walk_sym_aliases, _aggregate_elem_max, _w31_dynsel_walk, and _w31_portagg_walk with SCC markers.
        for fn_label, start_k, sigs, arr_idx, sym_idx, scc_map, agg_smap, call_fn in (
            (
                "pae",
                "top.y[0+:4]",
                {"top.y[0+:4]": {}, "top.y[1+:4]": {}},
                {"top.y[": ["top.y[0+:4]", "top.y[1+:4]"]},
                {},
                {"top.y[0+:4]": "\x01opt_fb_scc:0"},
                {},
                lambda k, c: delay_calc._walk_partial_agg_enclosing(k, c, 0, 1.0, []),
            ),
            (
                "sym",
                "top.y[0][0+:4]",
                {"top.y[0][0+:4]": {}, "top.y[0][1+:4]": {}},
                {"top.y[": ["top.y[0][0+:4]", "top.y[0][1+:4]"]},
                {"top.y[": ["top.y[0][0+:4]", "top.y[0][1+:4]"]},
                {"top.y[0][0+:4]": "\x01opt_fb_scc:0"},
                {},
                lambda k, c: delay_calc._walk_sym_aliases(k, c, 0, 1.0, [], include_dyn_sym=True),
            ),
            (
                "aggmax",
                "top.y[0]",
                {"top.y[0][0+:4]": {}},
                {"top.y[": ["top.y[0][0+:4]"]},
                {},
                {},
                {"top.y[0]": "\x01opt_fb_scc:0"},
                lambda k, c: delay_calc._aggregate_elem_max(k, c, 0),
            ),
            (
                "dynsel",
                "top.y[0][0+:4]",
                {"top.y[0][0+:4]": {}},
                {"top.y[": ["top.y[0][0+:4]"]},
                {},
                {"top.y[0][0+:4]": "\x01opt_fb_scc:0"},
                {},
                lambda k, c: delay_calc._w31_dynsel_walk("top.y", [k], [k], c, 0, None, None),
            ),
            (
                "portagg",
                "top.y[0][0+:4]",
                {"top.y[0][0+:4]": {}},
                {"top.y[": ["top.y[0][0+:4]"]},
                {},
                {"top.y[0][0+:4]": "\x01opt_fb_scc:0"},
                {},
                lambda k, c: delay_calc._w31_portagg_walk(
                    "top.y[k]", "top.y", [k], [k], [], c, 0, None, False, None, -1.0, False, {}, block_per_elem=True
                ),
            ),
            (
                "dpc",
                "top.y[0]",
                {"top.y[0]": {}, "top.y[0][0+:4]": {}},
                {"top.y[": ["top.y[0][0+:4]"]},
                {},
                {"top.y[0][0+:4]": "\x01opt_fb_scc:0"},
                {},
                lambda k, c: delay_calc._walk_deeper_partial_children(k, c, 0, 1.0, []),
            ),
        ):
            fo4_state.reset_global_state()
            try:
                fo4_state._OPTIONAL_WRITE_KEYS.update(sigs.keys())
                fo4_state._ARRAY_BASE_INDEX.update(arr_idx)
                fo4_state._ARRAY_SYM_INDEX.update(sym_idx)
                fo4_state._ARRAY_PARAM_SYM_INDEX.update(sym_idx)
                init_cp = {"top.y[k]"} if fn_label in ("dynsel", "portagg") else {start_k}
                cp = delay_calc.DepSet(init_cp)
                ctx = delay_calc.RunCtx(sigs, {}, cp, set(), {})
                ctx.opt_scc_map = (dict(scc_map), dict(agg_smap), {}, {}, None)
                orig_w4 = delay_calc._w4_walk_signal

                def _boom2(name, node, ctx_, depth, *a, **kw):
                    raise RuntimeError(f"injected-unwind-{fn_label}")

                delay_calc._w4_walk_signal = _boom2
                try:
                    with self.assertRaisesRegex(RuntimeError, f"injected-unwind-{fn_label}"):
                        call_fn(start_k, ctx)
                finally:
                    delay_calc._w4_walk_signal = orig_w4
                self.assertEqual(set(cp), init_cp, fn_label)
            finally:
                fo4_state.reset_global_state()


if __name__ == "__main__":
    unittest.main()
