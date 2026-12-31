#!/usr/bin/env python3
"""PR #2 Round 31 review regression suite (KEEP-97, KEEP-98, KEEP-99, KEEP-100, KEEP-94r, KEEP-101)."""

import os
import sys
import unittest

TESTS = os.path.dirname(os.path.abspath(__file__))
if TESTS not in sys.path:
    sys.path.insert(0, TESTS)

import test_pr2_review_round27 as r27
import test_pr2_review_round30 as r30


def _make_sc(n):
    lines = [
        f"module top(input logic [7:0] q [0:10], input logic [7:0] c, output logic [7:0] y [{n - 1}:0]);",
        "  logic [7:0] m [0:10];",
        "  logic [7:0] w;",
        "  always_comb begin",
        "    for (int k = 0; k < 11; k++) m[k] = q[k];",
        "    for (int k = 2; k < 11; k++) begin",
        "      m[k] = m[k-1] + c;",
        "      m[k] = m[k] + m[k-2];",
        "    end",
        "    w = m[10] ^ c;",
    ]
    for i in range(n):
        lines.append(f"    y[{i}] = w + {i};")
    lines.extend(["  end", "endmodule"])
    return "\n".join(lines) + "\n"


def _make_sl(n):
    lines = [
        f"module top(input logic [15:0] a, input logic [{n - 1}:0] b, input logic [4:0] c, output logic [4:0] z);",
        "  logic [2:0][15:0] m;",
        "  always_comb begin",
        "    m[0] = a; m[1] = a; m[2] = a;",
    ]
    for k in range(n):
        r = k % 3
        nr = (k + 1) % 3
        lo = (k * 2) % 11
        lines.append(f"    if (b[{k}]) m[{r}][{lo} +: 5] = m[{nr}][{lo} +: 5] + c;")
    lines.extend(["  end", "  assign z = m[0][0 +: 5];", "endmodule"])
    return "\n".join(lines) + "\n"


def _make_sbp(n):
    lines = [
        f"module top(input logic [7:0] q [0:{n - 1}], input logic [7:0] c, input logic sel, output logic [7:0] z [{n - 1}:0]);",
        f"  logic [7:0] a [0:{n - 1}], b [0:{n - 1}], w [0:{n - 1}];",
        "  always_comb begin",
        f"    for (int i = 0; i < {n}; i++) begin a[i] = q[i]; b[i] = q[i]; end",
        f"    for (int i = 0; i < {n}; i++) begin w[i] = a[i] ^ c; if (sel) b[i] = w[i] + c; a[i] = b[i] ^ w[i]; z[i] = a[i]; end",
        "  end",
        "endmodule",
    ]
    return "\n".join(lines) + "\n"


def _make_k1_iq(n):
    w = (n - 1).bit_length()
    return f"""\
typedef struct packed {{logic [0:0] vld; logic [1:0] rdy; logic [5:0] ta; logic [5:0] tb;}} e_t;
module top(input logic clk, input logic al, input logic [{w - 1}:0] ai, input logic [5:0] ata, atb, input logic [0:0] wv, input logic [0:0][5:0] wt, output logic [{w - 1}:0] gi, output logic gv);
  e_t [{n - 1}:0] q_e;
  e_t [{n - 1}:0] n_e;
  always_comb begin
    n_e = q_e;
    if (al) begin n_e[ai].vld = 1'b1; n_e[ai].rdy = 2'b00; n_e[ai].ta = ata; n_e[ai].tb = atb; end
    for (int i = 0; i < {n}; i++) for (int w = 0; w < 1; w++) begin
    if (wv[w] && n_e[i].vld && n_e[i].ta == wt[w]) n_e[i].rdy[0] = 1'b1;
    if (wv[w] && n_e[i].vld && n_e[i].tb == wt[w]) n_e[i].rdy[1] = 1'b1;
    end
    gv = 1'b0; gi = '0;
    for (int i = {n - 1}; i >= 0; i--) if (n_e[i].vld && n_e[i].rdy[0] && n_e[i].rdy[1]) begin gv = 1'b1; gi = i[{w - 1}:0]; end
    for (int i = 0; i < {n}; i++) if (gv && gi == i[{w - 1}:0]) n_e[i].vld = 1'b0;
  end
  always_ff @(posedge clk) begin
    q_e <= n_e;
  end
endmodule
"""


def _make_sbuf_packed(n):
    w = (n - 1).bit_length()
    return f"""\
typedef struct packed {{logic [0:0] vld; logic [0:0] cmt; logic [5:0] addr; logic [7:0] data;}} sb_e_t;
module top(input logic clk, input logic enq, input logic fl, input logic ret, input logic [{w - 1}:0] ai, input logic [5:0] qaddr, input logic [7:0] wdata, output logic mhit, output logic [7:0] mdata);
  sb_e_t [{n - 1}:0] q_e, n_e;
  logic [{w - 1}:0] ri; logic rv;
  always_comb begin
    n_e = q_e;
    if (fl) for (int i = 0; i < {n}; i++) if (!n_e[i].cmt) n_e[i].vld = 1'b0;
    rv = 1'b0; ri = '0;
    for (int i = {n - 1}; i >= 0; i--) if (n_e[i].vld && n_e[i].cmt) begin rv = 1'b1; ri = i[{w - 1}:0]; end
    if (ret && rv) n_e[ri].vld = 1'b0;
    if (enq) begin n_e[ai].vld = 1'b1; n_e[ai].cmt = 1'b0; n_e[ai].addr = qaddr; n_e[ai].data = wdata; end
    mhit = 1'b0; mdata = '0;
    for (int i = 0; i < {n}; i++) if (n_e[i].vld && n_e[i].addr == qaddr) begin mhit = 1'b1; mdata = n_e[i].data; end
  end
  always_ff @(posedge clk) q_e <= n_e;
endmodule
"""


def _make_c2_agem(two_d=True):
    decl = (
        "logic [N-1:0][N-1:0] q_age, n_age;"
        if two_d else
        "logic [N-1:0] q_age [N-1:0]; logic [N-1:0] n_age [N-1:0];"
    )
    rst_age = "n_age = q_age;" if two_d else "for (int i = 0; i < N; i++) n_age[i] = q_age[i];"
    ff_age = "q_age <= n_age;" if two_d else "for (int i = 0; i < N; i++) q_age[i] <= n_age[i];"
    return f"""\
module top #(parameter N=16) (
    input logic clk, input logic al, input logic [3:0] ai,
    input logic [5:0] ata, atb, input logic wv, input logic [5:0] wt,
    output logic [3:0] gi, output logic gv
);
    logic [N-1:0] q_vld, n_vld, elig, oldest;
    logic [N-1:0][1:0] q_rdy, n_rdy;
    logic [N-1:0][5:0] q_ta, n_ta, q_tb, n_tb;
    {decl}
    always_comb begin
        n_vld = q_vld; n_rdy = q_rdy; n_ta = q_ta; n_tb = q_tb; {rst_age}
        if (al) begin n_vld[ai] = 1'b1; n_rdy[ai] = 2'b00; n_ta[ai] = ata; n_tb[ai] = atb; n_age[ai] = n_vld; end
        for (int i = 0; i < N; i++) begin
            if (wv && n_vld[i] && n_ta[i] == wt) n_rdy[i][0] = 1'b1;
            if (wv && n_vld[i] && n_tb[i] == wt) n_rdy[i][1] = 1'b1;
        end
        for (int i = 0; i < N; i++) elig[i] = n_vld[i] & n_rdy[i][0] & n_rdy[i][1];
        for (int i = 0; i < N; i++) begin
            oldest[i] = elig[i];
            for (int j = 0; j < N; j++) if (i != j && elig[j] && n_age[j][i]) oldest[i] = 1'b0;
        end
        gv = 1'b0; gi = '0;
        for (int i = N-1; i >= 0; i--) if (oldest[i]) begin gv = 1'b1; gi = i[3:0]; end
        for (int i = 0; i < N; i++) if (gv && gi == i[3:0]) n_vld[i] = 1'b0;
    end
    always_ff @(posedge clk) begin q_vld <= n_vld; q_rdy <= n_rdy; q_ta <= n_ta; q_tb <= n_tb; {ff_age} end
endmodule
"""


def _make_iqage_nest(n, clear_by_gi=True):
    w = (n - 1).bit_length()
    clr = (
        f"for (int i = 0; i < {n}; i++) if (gv && gi == i[{w - 1}:0]) n_vld[i] = 1'b0;"
        if clear_by_gi else "if (gv) n_vld[gi] = 1'b0;"
    )
    return f"""\
module top(input logic clk, input logic al, input logic [{w - 1}:0] ai, input logic [5:0] ata, input logic wv, input logic [5:0] wt, output logic gv, output logic [{w - 1}:0] gi, output logic [7:0] best_age);
  logic [{n - 1}:0] q_vld, n_vld, q_rdy, n_rdy;
  logic [5:0] q_ta [{n - 1}:0], n_ta [{n - 1}:0];
  logic [7:0] q_age [{n - 1}:0], n_age [{n - 1}:0];
  always_comb begin
    n_vld = q_vld; n_rdy = q_rdy;
    for (int i = 0; i < {n}; i++) begin n_ta[i] = q_ta[i]; n_age[i] = q_age[i]; end
    if (al) begin n_vld[ai] = 1'b1; n_rdy[ai] = 1'b0; n_ta[ai] = ata; n_age[ai] = '0; end
    for (int i = 0; i < {n}; i++) if (wv && n_vld[i] && n_ta[i] == wt) n_rdy[i] = 1'b1;
    gv = 1'b0; gi = '0; best_age = '0;
    for (int i = 0; i < {n}; i++) if (n_vld[i] && n_rdy[i]) if (n_age[i] >= best_age) begin
      gv = 1'b1; gi = i[{w - 1}:0]; best_age = n_age[i];
    end
    {clr}
  end
  always_ff @(posedge clk) begin q_vld <= n_vld; q_rdy <= n_rdy; for (int i = 0; i < {n}; i++) begin q_ta[i] <= n_ta[i]; q_age[i] <= n_age[i]; end end
endmodule
"""


SV_K99 = """\
module top(input logic clk, input logic [31:0] a, input logic [31:0] b, c, d, e, input logic [1:0] idx, input logic [2:0] jj, input logic [7:0] q [0:15], output logic [4:0] z7);
  typedef struct packed { logic [7:0] f0; logic [7:0] f1; } m_t;
  m_t [3:0] m;
  always_comb begin
    m[0].f0 = q[0];
    m[1].f0 = q[1];
    m[2].f0 = q[2];
    m[3].f0 = q[3];
    m[0].f1 = q[4];
    m[1].f1 = q[5];
    m[2].f1 = q[6];
    m[3].f1 = q[7];
    m[idx].f0[7:3] = m[1].f0[7:3] ^ c[0 +: 5];
    m[3].f1[3 +: 5] = m[idx].f0[3 +: 5] ^ c[5 +: 5];
    m[2].f1[4:0] = m[3].f1[3 +: 5] ^ c[6 +: 5];
    m[jj[1:0]].f1 = m[2].f1 + c[4 +: 8];
    m[3].f1 = m[jj[1:0]].f1 ^ c[8 +: 8];
  end
  assign z7 = m[3].f1[3 +: 5];
endmodule
"""

SV_K100 = """\
module top(input logic clk, input logic [31:0] a, input logic [31:0] b, c, d, e, input logic [1:0] idx, input logic [2:0] jj, input logic [7:0] q [0:15], output logic [4:0] z4);
  typedef struct packed { logic [7:0] f0; } m_t;
  m_t [1:0] m;
  logic [1:0][7:0] t;
  always_comb begin
    m[0].f0 = q[0];
    m[1].f0 = q[1];
    t[0] = q[8];
    t[1] = q[9];
    m[0].f0[7:3] = t[1][7 -: 5] ^ c[0 +: 5];
    t[0][3 +: 5] = m[0].f0[7:3] ^ c[1 +: 5];
    m[0].f0[0 +: 5] = (t[0][4 -: 5] + t[1][3 +: 5]);
    t[0][4 -: 5] = m[0].f0[0 +: 5] + c[3 +: 5];
  end
  assign z4 = t[0][4 -: 5];
endmodule
"""

SV_AGEM_MIN_2D = """\
module top #(parameter N=16) (
    input logic clk, input logic al, input logic [3:0] ai,
    input logic [N-1:0] rdy, output logic [N-1:0] oldest
);
    logic [N-1:0] q_vld, n_vld, elig;
    logic [N-1:0][N-1:0] q_age, n_age;
    always_comb begin
        n_vld = q_vld; n_age = q_age;
        if (al) begin n_vld[ai] = 1'b1; n_age[ai] = n_vld; end
        for (int i = 0; i < N; i++) elig[i] = n_vld[i] & rdy[i];
        for (int i = 0; i < N; i++) begin
            oldest[i] = elig[i];
            for (int j = 0; j < N; j++) if (i != j && elig[j] && n_age[j][i]) oldest[i] = 1'b0;
        end
        for (int i = 0; i < N; i++) if (oldest[i]) n_vld[i] = 1'b0;
    end
    always_ff @(posedge clk) begin q_vld <= n_vld; q_age <= n_age; end
endmodule
"""

SV_AGEM_FLAT_PS = SV_AGEM_MIN_2D.replace(
    "logic [N-1:0][N-1:0] q_age, n_age;", "logic [N*N-1:0] q_age, n_age;"
).replace(
    "n_age[ai] = n_vld;", "n_age[ai*N +: N] = n_vld;"
).replace(
    "n_age[j][i]", "n_age[j*N + i]"
)

SV_AGEM_2D_ROW = SV_AGEM_MIN_2D.replace(
    "for (int i = 0; i < N; i++) if (oldest[i]) n_vld[i] = 1'b0;",
    "for (int i = 0; i < N; i++) if (oldest[i]) begin n_vld[i] = 1'b0; n_age[i] = '0; end",
)

SV_AGEM_SV1 = """\
module top #(parameter N=16) (
    input logic clk, input logic al, input logic [3:0] ai,
    input logic [N-1:0] rdy, output logic [3:0] gi, output logic gv
);
    logic [N-1:0] q_vld, n_vld, elig, oldest;
    logic [N-1:0][N-1:0] q_age, n_age;
    always_comb begin
        n_vld = q_vld; n_age = q_age;
        if (al) begin n_vld[ai] = 1'b1; n_age[ai] = q_vld; end
        for (int i = 0; i < N; i++) elig[i] = n_vld[i] && rdy[i];
        for (int i = 0; i < N; i++) begin
            oldest[i] = elig[i];
            for (int j = 0; j < N; j++) if (i != j && elig[j] && n_age[j][i]) oldest[i] = 1'b0;
        end
        gv = 1'b0; gi = '0;
        for (int i = N-1; i >= 0; i--) if (oldest[i]) begin gv = 1'b1; gi = i[3:0]; end
        for (int i = 0; i < N; i++) if (gv && gi == i[3:0]) begin n_vld[i] = 1'b0; n_age[i] = '0; end
    end
    always_ff @(posedge clk) begin q_vld <= n_vld; q_age <= n_age; end
endmodule
"""

SV_AGEM_SV2 = SV_AGEM_SV1.replace(
    "begin n_vld[i] = 1'b0; n_age[i] = '0; end",
    "n_vld[i] = 1'b0;\n        for (int i = 0; i < N; i++) if (gv) n_age[i] = n_age[i] & ~(16'd1 << gi);",
)

SV_C12O_3 = """\
module top(input logic [15:0] a, input logic [31:0] c, output logic [4:0] z7);
  logic [1:0][15:0] m;
  always_comb begin
    m[0] = a; m[1] = a;
    m[1][4:0] = m[0][4:0] + c[4:0];
    m[1][6:2] = m[1][4:0] + c[9:5];
    m[1][8:4] = m[1][6:2] + c[14:10];
  end
  assign z7 = m[1][8:4];
endmodule
"""

SV_C12O_UNWR = """\
module top(input logic [15:0] a, input logic [31:0] c, output logic [4:0] z7);
  logic [1:0][15:0] m;
  always_comb begin
    m[0] = a; m[1] = a;
    m[1][4:0] = m[0][4:0] + c[4:0];
    m[1][8:4] = m[1][6:2] + c[9:5];
    m[1][12:8] = m[1][10:6] + c[14:10];
  end
  assign z7 = m[1][12:8];
endmodule
"""

SV_C12O_4 = """\
module top(input logic [19:0] a, input logic [31:0] c, output logic [4:0] z8);
  logic [1:0][19:0] m;
  always_comb begin
    m[0] = a; m[1] = a;
    m[1][4:0] = m[0][4:0] + c[4:0];
    m[1][8:4] = m[1][6:2] + c[9:5];
    m[1][12:8] = m[1][10:6] + c[14:10];
    m[1][16:12] = m[1][14:10] + c[19:15];
  end
  assign z8 = m[1][16:12];
endmodule
"""

SV_K101_WHOLE_IF = """\
module top(input logic [7:0] a, input logic [4:0] c, input logic en, output logic [4:0] z);
  logic [7:0] m;
  always_comb begin
    m = a;
    if (en) m[0 +: 5] = a[0 +: 5] + c;
    z = m[3 +: 5] + c;
  end
endmodule
"""

SV_K101_1D_IF = """\
module top(input logic [7:0] a, input logic [4:0] c, input logic en, output logic [4:0] z);
  logic [1:0][7:0] m;
  always_comb begin
    m[0] = a; m[1] = a;
    if (en) m[1][0 +: 5] = m[0][0 +: 5] + c;
    z = m[1][3 +: 5] + c;
  end
endmodule
"""


class TestPR2ReviewRound31(unittest.TestCase):
    def test_01_keep97_seq_chain_and_slice_fb_cpu(self):
        for n in (6, 8, 10, 12):
            p, d, dt = r27._run_sv_json(_make_sc(n), timeout_s=20)
            self.assertEqual(p.returncode, 0, (f"Sc_{n}", p.stderr))
            self.assertLess(dt, 4.0, f"Sc_{n} took {dt:.2f}s")
            if n == 12:
                self.assertLess(dt, 3.5, f"Sc_12 took {dt:.2f}s")
            ep = r27._ep_comb(d)
            self.assertGreater(ep["top.y[0]"], 0.0)
            self.assertAlmostEqual(ep["top.m[10]"], 2.0, places=4)

        psl, dsl, dtsl = r27._run_sv_json(_make_sl(15), timeout_s=20)
        self.assertEqual(psl.returncode, 0, psl.stderr)
        self.assertLess(dtsl, 4.0, f"Sl_15 took {dtsl:.2f}s")
        self.assertGreater(r27._ep_comb(dsl)["top.m[0]"], 0.0)

        psbp, dsbp, dtsbp = r27._run_sv_json(_make_sbp(16), timeout_s=20)
        self.assertEqual(psbp.returncode, 0, psbp.stderr)
        self.assertLess(dtsbp, 4.0, f"Sbp_16 took {dtsbp:.2f}s")
        self.assertGreater(r27._ep_comb(dsbp)["top.a[0]"], 0.0)

    def test_02_keep98_struct_queue_monotonic_and_mb_parity(self):
        p15, d15, dt15 = r27._run_sv_json(_make_k1_iq(15), timeout_s=20)
        p16, d16, dt16 = r27._run_sv_json(_make_k1_iq(16), timeout_s=20)
        self.assertEqual(p15.returncode, 0, p15.stderr)
        self.assertEqual(p16.returncode, 0, p16.stderr)
        self.assertLess(dt15, 5.0, f"K1_iq15 took {dt15:.2f}s")
        self.assertLess(dt16, 5.0, f"K1_iq16 took {dt16:.2f}s")
        e15, e16 = r27._ep_comb(d15), r27._ep_comb(d16)
        self.assertAlmostEqual(e15["top.gv"], 48.7, places=4)
        self.assertAlmostEqual(e15["top.gi"], 45.1, places=4)
        self.assertAlmostEqual(e16["top.gv"], 50.4, places=4)
        self.assertAlmostEqual(e16["top.gi"], 46.8, places=4)
        self.assertGreater(e16["top.gv"], e15["top.gv"])
        self.assertGreater(e16["top.gi"], e15["top.gi"])

        expected_iq = {15: 46.7, 16: 48.4, 17: 53.6, 32: 79.1, 64: 135.0}
        prev_gv = 0.0
        for n in (15, 16, 17, 32, 64):
            p, d, dt = r27._run_sv_json(r30._make_iq(n, with_alloc=True), timeout_s=25)
            self.assertEqual(p.returncode, 0, (n, p.stderr))
            gv = r27._ep_comb(d)["top.gv"]
            self.assertAlmostEqual(gv, expected_iq[n], places=4, msg=f"IQ N={n}")
            self.assertGreater(gv, prev_gv)
            prev_gv = gv
            if n == 64:
                self.assertLess(dt, 8.0, f"IQ64 took {dt:.2f}s")

        ps15, ds15, dts15 = r27._run_sv_json(_make_sbuf_packed(15), timeout_s=20)
        ps16, ds16, dts16 = r27._run_sv_json(_make_sbuf_packed(16), timeout_s=20)
        self.assertEqual(ps15.returncode, 0, ps15.stderr)
        self.assertEqual(ps16.returncode, 0, ps16.stderr)
        self.assertLess(dts15, 5.0, f"sbuf15 took {dts15:.2f}s")
        self.assertLess(dts16, 5.0, f"sbuf16 took {dts16:.2f}s")
        es15, es16 = r27._ep_comb(ds15), r27._ep_comb(ds16)
        self.assertGreater(es16["top.mdata"], es15["top.mdata"])

        prev_hi = 0.0
        for n, exp_hit, exp_hi in ((15, 18.6, 44.1), (16, 20.6, 46.8), (32, 23.6, 77.0)):
            pt, dt_ep, dtt = r27._run_sv_json(r30._make_tlb_packed(n), timeout_s=20)
            self.assertEqual(pt.returncode, 0, (f"tlb{n}", pt.stderr))
            self.assertLess(dtt, 5.0, f"tlb{n} took {dtt:.2f}s")
            et = r27._ep_comb(dt_ep)
            self.assertGreaterEqual(et["top.hit"], exp_hit)
            self.assertGreaterEqual(et["top.hi"], exp_hi)
            self.assertGreater(et["top.hi"], prev_hi)
            prev_hi = et["top.hi"]

    def test_03_keep99_small_array_sym_cl_and_keep100_mutual_slices(self):
        p99, d99, _ = r27._run_sv_json(SV_K99, timeout_s=20)
        self.assertEqual(p99.returncode, 0, p99.stderr)
        self.assertAlmostEqual(r27._ep_comb(d99)["top.z7"], 19.3, places=4)

        p100, d100, _ = r27._run_sv_json(SV_K100, timeout_s=20)
        self.assertEqual(p100.returncode, 0, p100.stderr)
        self.assertAlmostEqual(r27._ep_comb(d100)["top.z4"], 15.2, places=4)

        p95, d95, _ = r27._run_sv_json(r30.SV_K95, timeout_s=20)
        self.assertEqual(p95.returncode, 0, p95.stderr)
        z2 = r27._ep_comb(d95)["top.z2"]
        self.assertGreaterEqual(z2, 41.9)
        self.assertAlmostEqual(z2, 45.3, places=4)

        p186, d186, _ = r27._run_sv_json(r30.SV_N186, timeout_s=20)
        self.assertEqual(p186.returncode, 0, p186.stderr)
        self.assertAlmostEqual(r27._ep_comb(d186)["top.y1"], 24.8, places=4)

    def test_04_keep94r_flat_table_and_age_matrix_cpu(self):
        pf16, df16, dtf16 = r27._run_sv_json(r30._make_tlb_flat(16), timeout_s=20)
        pf32, df32, dtf32 = r27._run_sv_json(r30._make_tlb_flat(32), timeout_s=25)
        self.assertEqual(pf16.returncode, 0, pf16.stderr)
        self.assertEqual(pf32.returncode, 0, pf32.stderr)
        self.assertLess(dtf16, 4.5, f"TLB_FL_16 took {dtf16:.2f}s")
        self.assertLess(dtf32, 6.0, f"TLB_FL_32 took {dtf32:.2f}s")
        ef16, ef32 = r27._ep_comb(df16), r27._ep_comb(df32)
        for k, v in (("top.hit", 20.6), ("top.multi", 18.6), ("top.hi", 46.8)):
            self.assertAlmostEqual(ef16[k], v, places=4)
        for k, v in (("top.hit", 23.6), ("top.multi", 21.6), ("top.hi", 77.0)):
            self.assertAlmostEqual(ef32[k], v, places=4)

        for label, sv, lim, floor_map in (
            ("c2_agem_1d_16", _make_c2_agem(False), 5.0, {"top.gv": 38.7, "top.gi": 35.1}),
            ("c2_agem_2d_16", _make_c2_agem(True), 5.0, {"top.gv": 38.7, "top.gi": 35.1}),
            ("sv_min_2d", SV_AGEM_MIN_2D, 4.0, {"top.oldest[0]": 27.5}),
            ("sv_flat_ps", SV_AGEM_FLAT_PS, 4.0, {"top.oldest[0]": 31.9}),
            ("sv_2d_row", SV_AGEM_2D_ROW, 4.0, {"top.oldest[0]": 27.5}),
            ("sv1", SV_AGEM_SV1, 5.0, {"top.gv": 82.1, "top.gi": 78.5}),
            ("sv2", SV_AGEM_SV2, 5.0, {"top.gv": 82.1, "top.gi": 78.5}),
        ):
            p, d, dt = r27._run_sv_json(sv, timeout_s=20)
            self.assertEqual(p.returncode, 0, (label, p.stderr))
            self.assertLess(dt, lim, f"{label} took {dt:.2f}s (limit {lim}s)")
            ep = r27._ep_comb(d)
            for k, fv in floor_map.items():
                self.assertGreaterEqual(ep[k], fv, msg=(label, k, ep[k], fv))

        for label, sv, lim, exp_gv, max_gv in (
            ("iqage_nest16", _make_iqage_nest(16, True), 6.0, 83.1, 150.0),
            ("iqage_nest32", _make_iqage_nest(32, True), 18.0, 141.0, 200.0),
            ("iqage_cdyn16", _make_iqage_nest(16, False), 4.0, 48.3, 100.0),
            ("iqage_cdyn32", _make_iqage_nest(32, False), 5.0, 77.0, 150.0),
        ):
            p, d, dt = r27._run_sv_json(sv, timeout_s=25)
            self.assertEqual(p.returncode, 0, (label, p.stderr))
            self.assertLess(dt, lim, f"{label} took {dt:.2f}s (limit {lim}s)")
            gv = r27._ep_comb(d)["top.gv"]
            self.assertAlmostEqual(gv, exp_gv, places=4, msg=label)
            self.assertLess(gv, max_gv, label)

    def test_05_keep101_overlapping_partial_slice_writes(self):
        for label, sv, ep_name, exp_v in (
            ("c12o_3", SV_C12O_3, "top.z7", 18.0),
            ("c12o_unwr", SV_C12O_UNWR, "top.z7", 18.0),
            ("c12o_4", SV_C12O_4, "top.z8", 24.0),
            ("k101_whole_if", SV_K101_WHOLE_IF, "top.z", 13.7),
            ("k101_1d_if", SV_K101_1D_IF, "top.z", 13.7),
        ):
            p, d, _ = r27._run_sv_json(sv, timeout_s=20)
            self.assertEqual(p.returncode, 0, (label, p.stderr))
            self.assertAlmostEqual(r27._ep_comb(d)[ep_name], exp_v, places=4, msg=label)

    def test_06_cross_mode_invariance_and_m3_shadow(self):
        cases = (
            ("Sc_8", _make_sc(8)),
            ("Sl_15", _make_sl(15)),
            ("K1_iq16", _make_k1_iq(16)),
            ("SV_K99", SV_K99),
            ("SV_K100", SV_K100),
            ("C12o_3", SV_C12O_3),
            ("K101_whole_if", SV_K101_WHOLE_IF),
            ("sv_min_2d", SV_AGEM_MIN_2D),
            ("sv_flat_ps", SV_AGEM_FLAT_PS),
            ("sv_2d_row", SV_AGEM_2D_ROW),
            ("sv1", SV_AGEM_SV1),
            ("c2_agem_2d_16", _make_c2_agem(True)),
            ("TLB_FL_16", r30._make_tlb_flat(16)),
        )
        for name, sv in cases:
            p1, d1, _ = r27._run_sv_json(sv, env_extra={"PYTHONHASHSEED": "1"}, timeout_s=30)
            p0, d0, _ = r27._run_sv_json(sv, env_extra={"LDE_O1_MEMO": "0"}, timeout_s=30)
            pm, dm, _ = r27._run_sv_json(
                sv, env_extra={"LDE_W27_AGREE": "1", "LDE_M3_SHADOW": "1"}, timeout_s=30
            )
            pw, dw, _ = r27._run_sv_json(sv, extra_args=("--workers", "2"), timeout_s=30)
            ps, ds, _ = r27._run_sv_json(sv, env_extra={"PYTHONHASHSEED": "7"}, timeout_s=30)
            (pc1, dc1), (pc2, dc2) = r27._run_sv_cache(sv, timeout_s=30)
            for tag, pr in (
                ("base", p1), ("o1=0", p0), ("m3", pm),
                ("w2", pw), ("seed7", ps), ("cache1", pc1), ("cache2", pc2),
            ):
                self.assertEqual(pr.returncode, 0, (name, tag, pr.stderr))
            base_ep = r27._ep_comb(d1)
            self.assertEqual(base_ep, r27._ep_comb(d0), f"{name} O1=0 mismatch")
            self.assertEqual(base_ep, r27._ep_comb(dm), f"{name} W27+M3 mismatch")
            self.assertEqual(base_ep, r27._ep_comb(dw), f"{name} workers=2 mismatch")
            self.assertEqual(base_ep, r27._ep_comb(ds), f"{name} PYTHONHASHSEED=7 mismatch")
            self.assertEqual(base_ep, r27._ep_comb(dc1), f"{name} cache1 mismatch")
            self.assertEqual(base_ep, r27._ep_comb(dc2), f"{name} cache2 mismatch")
            m3_log = pm.stdout + "\n" + pm.stderr
            bad_m3 = [
                ln for ln in m3_log.splitlines()
                if "M3-SHADOW" in ln and "status=" in ln and (
                    "reconcile=OK" not in ln
                    or ("col=B " in ln and "sound=yes" not in ln)
                    or ("col=AE " in ln and "sound=yes" not in ln)
                )
            ]
            self.assertEqual(bad_m3, [], f"{name} bad M3-SHADOW lines: {bad_m3}")

    def test_07_unit_invariants_in_comp_and_seq_self(self):
        src_dir = os.path.join(os.path.dirname(TESTS), "src")
        if src_dir not in sys.path:
            sys.path.insert(0, src_dir)
        import delay_calc
        import fo4_state

        def _id(nm):
            return {"kind": "IdentifierName", "identifier": {"text": nm}}

        def _add(a, b):
            return {"kind": "BinaryExpression", "operatorToken": {"kind": "Op", "text": "+"}, "left": a, "right": b}

        fo4_state.reset_global_state()
        try:
            gmap = {
                "top.n_e[0]": {"kind": "ArtificialMux", "branches": []},
                "top.p_e[0]": {"kind": "PortCrossing", "expr": _id("top.ext_arr[0]")},
                "top.a_e[0]": _id("top.other_arr[0]"),
                "top.n_age[1]": {"kind": "ArtificialMux", "branches": []},
            }
            comp = frozenset(gmap.keys())
            ctx = delay_calc.RunCtx(gmap, {}, delay_calc.DepSet(), {}, {})

            self.assertTrue(delay_calc._in_comp_or_field_alias(("<scc-r-no>", "top.n_e[0]", "top.gv"), comp, gmap, ctx))
            self.assertTrue(delay_calc._in_comp_or_field_alias(("<scc-hub-local>", "T0", 1), comp, gmap, ctx))
            self.assertTrue(delay_calc._in_comp_or_field_alias(delay_calc._W31B_ANC + "top.n_e[0]", comp, gmap, ctx))
            self.assertFalse(delay_calc._in_comp_or_field_alias(delay_calc._W31B_ANC + "top.other", comp, gmap, ctx))
            self.assertTrue(delay_calc._in_comp_or_field_alias(("<w4-lhs-2d>", "top.n_e[0]"), comp, gmap, ctx))
            self.assertFalse(delay_calc._in_comp_or_field_alias(("<w4-lhs-2d>", "top.other"), comp, gmap, ctx))

            self.assertTrue(delay_calc._in_comp_or_field_alias("top.n_age[1][0]", comp, gmap, ctx))
            self.assertFalse(delay_calc._in_comp_or_field_alias("top.p_e[0][0]", comp, gmap, ctx))
            self.assertFalse(delay_calc._in_comp_or_field_alias("top.a_e[0][0]", comp, gmap, ctx))
            self.assertFalse(delay_calc._in_comp_or_field_alias("top.n_e[0].t1[3:0]", comp, gmap, ctx))

            # Missing _ARRAY_BASE_INDEX must still reject external symbolic alias on 2-D slice.
            fo4_state.index_array_sym_key("top.n_age[ai]")
            gmap["top.n_age[ai]"] = _id("top.x")
            self.assertFalse(delay_calc._in_comp_or_field_alias("top.n_age[1][0]", comp, gmap, ctx))
            self.assertTrue(delay_calc._in_comp_or_field_alias("top.n_age[1][0]", comp | {"top.n_age[ai]"}, gmap, ctx))

            # External deeper child must reject 2-D slice.
            fo4_state._ARRAY_BASE_INDEX["top.n_age["] = ["top.n_age[1]", "top.n_age[1][0][0]"]
            gmap["top.n_age[1][0][0]"] = _id("top.y")
            ctx2 = delay_calc.RunCtx(gmap, {}, delay_calc.DepSet(), {}, {})
            self.assertFalse(delay_calc._in_comp_or_field_alias("top.n_age[1][0]", comp | {"top.n_age[ai]"}, gmap, ctx2))

            # _ast_mentions_signal: direct hit, normalized bracket hit, miss, memo hit.
            cache = {}
            ast_hit = _add(_id("top.m[1][7:3]"), _id("top.c"))
            ast_miss = _add(_id("top.m[0][7:3]"), _id("top.c"))
            self.assertTrue(delay_calc._ast_mentions_signal(ast_hit, "top.m[1][7:3]", "top.m[1][7:3]", cache))
            self.assertTrue(delay_calc._ast_mentions_signal(ast_hit, "top.m[1][7:3]", "top.m[1][7:3]", cache))
            self.assertFalse(delay_calc._ast_mentions_signal(ast_miss, "top.m[1][7:3]", "top.m[1][7:3]", cache))
            ast_norm = _add(_id("top.m[top.idx][7:3]"), _id("top.c"))
            self.assertTrue(delay_calc._ast_mentions_signal(ast_norm, "top.m[idx][7:3]", "top.m[idx][7:3]", cache))

            # _suspend_seq_self / _resume_seq_self LIFO restore.
            tok = ("<seq-self-v>", "top.a[0]", 1)
            ctx_s = delay_calc.RunCtx({}, {}, delay_calc.DepSet({tok}), {}, {})
            ctx_s.seq_self_active = ("top.a[0]", tok, (1.0, [], frozenset(), frozenset(), None, 0, frozenset()))
            prev = delay_calc._suspend_seq_self(ctx_s)
            self.assertIsNotNone(prev)
            self.assertIsNone(ctx_s.seq_self_active)
            self.assertNotIn(tok, ctx_s.current_path)
            delay_calc._resume_seq_self(ctx_s, prev)
            self.assertEqual(ctx_s.seq_self_active, prev)
            self.assertIn(tok, ctx_s.current_path)
            self.assertIsNone(delay_calc._suspend_seq_self(delay_calc.RunCtx({}, {}, delay_calc.DepSet(), {}, {})))

            # Verifier R1: bool_opt_memo invalidation/keying across _R3_SCOPE, _W1_GENERATION, _SSA_WIDTH_SIG,
            # and <scc-hub-local> selects list detection.
            saved_scope = fo4_state._R3_SCOPE[0]
            saved_gen = fo4_state._W1_GENERATION[0]
            saved_ssa = (
                list(fo4_state._SSA_VAL_STACK),
                list(fo4_state._SSA_WIDTH_STACK),
                list(fo4_state._SSA_WIDTH_SIG),
            )
            saved_svcs = (
                delay_calc._is_parameter_name,
                delay_calc.get_bit_width_from_elaborator,
                delay_calc._lazy_splice_for,
                delay_calc._inst_params_svc,
                delay_calc._inst_all_params_svc,
            )
            try:
                def _lit(txt):
                    return {"kind": "IntegerLiteralExpression", "literal": {"kind": "IntegerLiteral", "text": txt}}

                def _eq(sig, val):
                    return {
                        "kind": "EqualityExpression",
                        "operatorToken": {"kind": "Op", "text": "=="},
                        "left": _id(sig),
                        "right": _lit(val),
                    }

                taut_or = {
                    "kind": "LogicalOrExpression",
                    "operatorToken": {"kind": "Op", "text": "||"},
                    "left": _eq("s", "0"),
                    "right": _eq("s", "1"),
                }

                # Case 1: _depth=0 _R3_SCOPE switch modA (1b) -> modB (8b).
                widths = {"modA": 1, "modB": 8}
                delay_calc.set_elab_services(
                    lambda *a, **k: False,
                    lambda em, nm: widths.get(fo4_state._R3_SCOPE[0], 8),
                    lambda *a, **k: None,
                )
                fo4_state.reset_global_state()
                ctx_bo = delay_calc.RunCtx({"s": None}, {}, delay_calc.DepSet(), set(), {})
                fo4_state._R3_SCOPE[0] = "modA"
                d_a, _ = delay_calc.calculate_tree_delay(taut_or, ctx_bo, _depth=0)
                self.assertAlmostEqual(d_a, 0.0, places=4)
                fo4_state._NODE_WIDTH_CACHE.clear()
                fo4_state._NODE_PROBE_CACHE.clear()
                fo4_state._R3_SCOPE[0] = "modB"
                d_b, _ = delay_calc.calculate_tree_delay(taut_or, ctx_bo, _depth=0)
                self.assertGreater(d_b, 0.0)
                self.assertFalse(any(k[3] == "modA" for k in ctx_bo.bool_opt_memo))

                # Case 2: mid-walk _W1_GENERATION bump at _depth=1 with constant _R3_SCOPE="modA".
                gen_w = {0: 1, 1: 8}
                delay_calc.set_elab_services(
                    lambda *a, **k: False,
                    lambda em, nm: gen_w.get(fo4_state._W1_GENERATION[0], 8),
                    lambda *a, **k: None,
                )
                fo4_state.reset_global_state()
                ctx_bo2 = delay_calc.RunCtx({"s": None}, {}, delay_calc.DepSet(), set(), {})
                fo4_state._R3_SCOPE[0] = "modA"
                ctx_bo2.ssa_frame_ids.append(1)
                d_g1, _ = delay_calc.calculate_tree_delay(taut_or, ctx_bo2, _depth=1)
                self.assertAlmostEqual(d_g1, 0.0, places=4)
                fo4_state._NODE_WIDTH_CACHE.clear()
                fo4_state._NODE_PROBE_CACHE.clear()
                fo4_state._W1_GENERATION[0] += 1
                ctx_bo2.ssa_frame_ids[-1] = 2
                d_g2, _ = delay_calc.calculate_tree_delay(taut_or, ctx_bo2, _depth=1)
                self.assertGreater(d_g2, 0.0)

                # Case 3: _SSA_WIDTH_SIG change at _depth=1 on ArtificialSsaSlot (no manual width-cache clear).
                delay_calc.set_elab_services(
                    lambda *a, **k: False,
                    lambda em, nm: 8,
                    lambda *a, **k: None,
                )
                fo4_state.reset_global_state()
                slot = {"kind": "ArtificialSsaSlot", "slot_tag": {"text": "__fnarg_s"}}
                taut_ssa = {
                    "kind": "LogicalOrExpression",
                    "operatorToken": {"kind": "Op", "text": "||"},
                    "left": {
                        "kind": "EqualityExpression",
                        "operatorToken": {"kind": "Op", "text": "=="},
                        "left": slot,
                        "right": _lit("0"),
                    },
                    "right": {
                        "kind": "EqualityExpression",
                        "operatorToken": {"kind": "Op", "text": "=="},
                        "left": slot,
                        "right": _lit("1"),
                    },
                }
                ctx_bo3 = delay_calc.RunCtx({"s": None}, {}, delay_calc.DepSet(), set(), {})
                fo4_state._SSA_VAL_STACK.append({
                    "__fnarg_s": (1.0, [{"delay": 1.0, "operator": "Input", "signal": "s"}], frozenset(), frozenset(), False)
                })
                fo4_state._SSA_WIDTH_STACK.append({"__fnarg_s": 1})
                fo4_state._SSA_WIDTH_SIG.append(101)
                ctx_bo3.ssa_frame_ids.append(1)
                d_w1, _ = delay_calc.calculate_tree_delay(taut_ssa, ctx_bo3, _depth=1)
                self.assertAlmostEqual(d_w1, 0.0, places=4)
                fo4_state._SSA_WIDTH_STACK[-1] = {"__fnarg_s": 8}
                fo4_state._SSA_WIDTH_SIG[-1] = 202
                ctx_bo3.ssa_frame_ids[-1] = 2
                d_w2, _ = delay_calc.calculate_tree_delay(taut_ssa, ctx_bo3, _depth=1)
                self.assertGreater(d_w2, 0.0)
                self.assertEqual({k[4] for k in ctx_bo3.bool_opt_memo}, {101, 202})

                # Case 4: <scc-hub-local> must detect hub signal inside selects list for non-const branches.
                fo4_state.reset_global_state()
                delay_calc.set_elab_services(
                    lambda *a, **k: False,
                    lambda em, nm: 8,
                    lambda *a, **k: None,
                )
                mux_node = {
                    "kind": "ArtificialMux",
                    "selects": [_id("top.gv")],
                    "branches": [_add(_id("top.a"), _id("top.b")), _id("top.c")],
                }
                gmap_hl = {"top.n_e[0]": mux_node, "top.a": None, "top.b": None, "top.c": None, "top.gv": None}
                s_sc = {}
                ctx_hl = delay_calc.RunCtx(gmap_hl, {}, delay_calc.DepSet({"top.gv"}), set(), {})
                ctx_hl.scc_step = (
                    "T_HL", frozenset(("top.n_e[0]",)), "top.other", {}, {}, s_sc,
                    None, {}, frozenset(), {}, frozenset(), {}, ("top.gv",),
                )
                hl_res = delay_calc._w4_scc_dispatch("top.n_e[0]", mux_node, ctx_hl, 1)
                self.assertIsNotNone(hl_res)
                self.assertGreater(hl_res[0], 0.0)
                self.assertIs(s_sc[("_hl_info", "T_HL", "top.n_e[0]")][0], True)
                self.assertEqual(s_sc[("_hl_info", "T_HL", "top.n_e[0]")][1], ("top.gv",))
            finally:
                fo4_state._R3_SCOPE[0] = saved_scope
                fo4_state._W1_GENERATION[0] = saved_gen
                fo4_state._SSA_VAL_STACK[:] = saved_ssa[0]
                fo4_state._SSA_WIDTH_STACK[:] = saved_ssa[1]
                fo4_state._SSA_WIDTH_SIG[:] = saved_ssa[2]
                delay_calc.set_elab_services(*saved_svcs)
        finally:
            fo4_state.reset_global_state()


if __name__ == "__main__":
    unittest.main()
