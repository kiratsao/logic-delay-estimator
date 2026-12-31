#!/usr/bin/env python3
"""PR #2 Round 13 review regression suite (KEEP-32, KEEP-34, KEEP-35, KEEP-36, KEEP-40, KEEP-41, NOTE-95)."""

import json
import os
import re
import resource
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")


def _run_lde_json(sv_files, top, extra_args=(), env_extra=None, timeout_s=30):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r13_") as td:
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
        r0 = resource.getrusage(resource.RUSAGE_CHILDREN)
        proc = subprocess.run(
            cmd, cwd=ROOT, env=env, capture_output=True, text=True, timeout=timeout_s
        )
        r1 = resource.getrusage(resource.RUSAGE_CHILDREN)
        cpu_s = (r1.ru_utime - r0.ru_utime) + (r1.ru_stime - r0.ru_stime)
        data = None
        if os.path.isfile(out_j):
            with open(out_j, "r", encoding="utf-8") as fh:
                data = json.load(fh)
        return proc, data, cpu_s


def _paths_by_ep(data):
    out = {}
    for p in (data or {}).get("paths") or []:
        ep = p.get("endpoint")
        val = p.get("comb_fo4")
        if ep is None:
            continue
        if ep not in out or (val is not None and (out[ep].get("comb_fo4") or -1.0) < val):
            out[ep] = p
    return out


def _write_file(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    return path


class TestPr2ReviewRound13(unittest.TestCase):
    def test_keep32a_post_trip_reads(self):
        with tempfile.TemporaryDirectory(prefix="lde_r13_k32a_") as td:
            sv1 = _write_file(
                os.path.join(td, "k32a_1.sv"),
                "module top(input logic [31:0] a,b,d, output logic [31:0] y, yc);\n"
                "  function automatic logic [31:0] f(input logic [31:0] c,z,w);\n"
                "    logic [31:0] r,t;\n"
                "    r=c; t=z;\n"
                "    for(int i=0;i<192;i++) r={r[30:0],r[31]};\n"
                "    for(int i=0;i<192;i++) t={t[0],t[31:1]};\n"
                "    for(int j=0;j<4;j++) t=t*r;\n"
                "    return t;\n"
                "  endfunction\n"
                "  assign y=f(a,b,d);\n"
                "  logic [31:0] m1,m2,m3;\n"
                "  assign m1=b*a; assign m2=m1*a; assign m3=m2*a; assign yc=m3*a;\n"
                "endmodule\n",
            )
            p1, d1, _ = _run_lde_json([sv1], "top")
            self.assertEqual(p1.returncode, 0, (p1.stdout, p1.stderr))
            eps1 = _paths_by_ep(d1)
            self.assertAlmostEqual(eps1["top.y"]["comb_fo4"], 80.0, places=2)
            self.assertAlmostEqual(eps1["top.y"]["comb_fo4"], eps1["top.yc"]["comb_fo4"], places=2)

            sv2 = _write_file(
                os.path.join(td, "k32a_2.sv"),
                "module top(input logic [31:0] a,b,d, input logic [127:0] x, output logic [31:0] y, yc);\n"
                "  function automatic logic [31:0] f(input logic [31:0] c,w, input logic [127:0] s);\n"
                "    logic [31:0] r; r=c;\n"
                "    for(int i=0;i<128;i++) if(s[i]) r={1'b0,r[31:1]};\n"
                "    r=r+w; r=r*w; r=r*w; r=r+w;\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y=f(a,d,x);\n"
                "  logic [31:0] c0,c1,c2,c3;\n"
                "  always_comb begin c0=a; for(int i=0;i<128;i++) if(x[i]) c0={1'b0,c0[31:1]}; end\n"
                "  assign c1=c0+d; assign c2=c1*d; assign c3=c2*d; assign yc=c3+d;\n"
                "endmodule\n",
            )
            p2, d2, _ = _run_lde_json([sv2], "top")
            self.assertEqual(p2.returncode, 0, (p2.stdout, p2.stderr))
            eps2 = _paths_by_ep(d2)
            self.assertAlmostEqual(eps2["top.y"]["comb_fo4"], 277.6, places=1)

            sv3 = _write_file(
                os.path.join(td, "k32a_callcap.sv"),
                "module top(input logic [31:0] a,b,z, output logic [31:0] y);\n"
                "  function automatic logic [31:0] sh(input logic [31:0] x, w, input int k);\n"
                "    return (x * w) >> (k % 16);\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, w, zz);\n"
                "    logic [31:0] r; r = 0;\n"
                + "".join(f"    r = r | sh(x, w, {i});\n" for i in range(520))
                + "    r = r + zz;\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(a, b, z);\n"
                "endmodule\n",
            )
            p3, d3, _ = _run_lde_json([sv3], "top")
            out3 = p3.stdout + p3.stderr
            self.assertEqual(p3.returncode, 0, out3)
            self.assertIn("fn-inline-calls", out3)
            self.assertGreaterEqual(_paths_by_ep(d3)["top.y"]["comb_fo4"], 34.0)

    def test_keep32b_tripped_loop_monotonic(self):
        with tempfile.TemporaryDirectory(prefix="lde_r13_k32b_") as td:
            vals = {}
            for bound in (96, 192, 256):
                sv = _write_file(
                    os.path.join(td, f"k32b_{bound}.sv"),
                    "module top(input logic [31:0] a,b,d, input logic [255:0] e, output logic [31:0] y);\n"
                    "  function automatic logic [31:0] f(input logic [31:0] c, input logic [255:0] x);\n"
                    "    logic [31:0] r; r=c;\n"
                    f"    for(int i=0;i<{bound};i++) if(x[i]) r={{r[30:0],r[31]^r[21]}};\n"
                    "    return r;\n"
                    "  endfunction\n"
                    "  assign y=f(a,e);\n"
                    "endmodule\n",
                )
                proc, data, cpu_s = _run_lde_json([sv], "top")
                out = proc.stdout + proc.stderr
                self.assertEqual(proc.returncode, 0, (bound, out))
                self.assertNotIn("[DEPTH-LIMIT]", out, bound)
                self.assertLess(cpu_s, 5.0, (bound, cpu_s))
                m_depth = re.search(r"\[ASTDEPTH\] max node depth: (\d+)", out)
                if m_depth is not None:
                    self.assertLessEqual(int(m_depth.group(1)), 450, (bound, m_depth.group(1)))
                vals[bound] = _paths_by_ep(data)["top.y"]["comb_fo4"]
            self.assertLess(vals[96], vals[192], vals)
            self.assertLess(vals[192], vals[256], vals)
            self.assertGreaterEqual(vals[256], 436.8, vals)

    def test_keep32c_cpu_time(self):
        with tempfile.TemporaryDirectory(prefix="lde_r13_k32c_") as td:
            for bound, expected in ((192, 326.4), (256, 435.2)):
                sv = _write_file(
                    os.path.join(td, f"k32c_{bound}.sv"),
                    "module top(input logic [31:0] a, input logic [255:0] e, output logic [31:0] y);\n"
                    "  function automatic logic [31:0] f(input logic [31:0] c, input logic [255:0] x);\n"
                    "    logic [31:0] r; r=c;\n"
                    f"    for(int i=0;i<{bound};i++) if(x[i]) r={{1'b0,r[31:1]}};\n"
                    "    return r;\n"
                    "  endfunction\n"
                    "  assign y=f(a,e);\n"
                    "endmodule\n",
                )
                proc, data, cpu_s = _run_lde_json([sv], "top", timeout_s=15)
                out = proc.stdout + proc.stderr
                self.assertEqual(proc.returncode, 0, (bound, out))
                self.assertNotIn("[DEPTH-LIMIT]", out, bound)
                self.assertLess(cpu_s, 5.0, (bound, cpu_s))
                self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], expected, places=1)

            sv3 = _write_file(
                os.path.join(td, "k32c_3call.sv"),
                "module top(input logic [31:0] a,b,d,e, output logic [31:0] y);\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, z);\n"
                "    logic [31:0] r; r = x;\n"
                + "".join(f"    r = r ^ (z + 32'd{i});\n" for i in range(128))
                + "    return r;\n"
                "  endfunction\n"
                "  logic [31:0] w,v;\n"
                "  assign w=f(a,b); assign v=f(d,e); assign y=f(w,v);\n"
                "endmodule\n",
            )
            p3, d3, cpu3 = _run_lde_json([sv3], "top", timeout_s=15)
            out3 = p3.stdout + p3.stderr
            self.assertEqual(p3.returncode, 0, out3)
            self.assertNotIn("[DEPTH-LIMIT]", out3)
            self.assertLess(cpu3, 5.0, cpu3)
            self.assertIn("top.y", _paths_by_ep(d3))

            sv4 = _write_file(
                os.path.join(td, "k32c_3c_or.sv"),
                "module top(input logic [31:0] a,b,d,e, output logic [31:0] y);\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, z);\n"
                "    logic [31:0] r; r = x;\n"
                + "".join(f"    r = (r ^ z) | (r + 32'd{i});\n" for i in range(128))
                + "    return r;\n"
                "  endfunction\n"
                "  logic [31:0] w,v;\n"
                "  assign w=f(a,b); assign v=f(d,e); assign y=f(w,v);\n"
                "endmodule\n",
            )
            p4, d4, cpu4 = _run_lde_json([sv4], "top", timeout_s=15)
            out4 = p4.stdout + p4.stderr
            self.assertEqual(p4.returncode, 0, out4)
            self.assertNotIn("[DEPTH-LIMIT]", out4)
            self.assertLess(cpu4, 5.0, cpu4)
            self.assertIn("top.y", _paths_by_ep(d4))

    def test_keep34_else_condition_arrival(self):
        with tempfile.TemporaryDirectory(prefix="lde_r13_k34_") as td:
            sv = _write_file(
                os.path.join(td, "k34.sv"),
                "module top(input logic [31:0] a,b, input logic s, input logic [31:0] d, output logic [31:0] y);\n"
                "  logic [31:0] t [4], m; assign m=a*b;\n"
                "  always_comb begin\n"
                "    t[0]=d; t[1]=d; t[2]=d; t[3]=d;\n"
                "    if(m[3]) t[2]=a; else t[1]=a;\n"
                "  end\n"
                "  assign y={24'd0,t[1][7:0]}^a;\n"
                "endmodule\n",
            )
            proc, data, _ = _run_lde_json([sv], "top")
            self.assertEqual(proc.returncode, 0, (proc.stdout, proc.stderr))
            self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], 23.3, places=1)

    def test_keep35a_struct_local_plain_actual(self):
        variants = {
            "ri": ("logic", "input logic [4:0] i,", "r[i]", 8.5),
            "add": ("logic [31:0]", "", "r+32'd1", 10.0),
            "shr": ("logic [31:0]", "input logic [4:0] i,", "r>>i", 10.0),
            "red": ("logic", "", "^r", 8.0),
        }
        with tempfile.TemporaryDirectory(prefix="lde_r13_k35a_") as td:
            for tag, (rtype, extra_p, ret_e, exact_v) in variants.items():
                port_i = "input logic [4:0] i," if extra_p else ""
                arg_i = ",i" if extra_p else ""
                sv = _write_file(
                    os.path.join(td, f"k35a_{tag}.sv"),
                    "typedef struct packed {logic [15:0] p; logic [15:0] q;} st;\n"
                    f"module top(input logic [31:0] d, input logic [15:0] a, input logic k, {port_i} output {rtype} y);\n"
                    f"  function automatic {rtype} f(input logic [15:0] x, input logic [31:0] z, input logic k{', ' + extra_p[:-1] if extra_p else ''});\n"
                    "    st r; r=z; if(k) r.q=x; return " + ret_e + ";\n"
                    "  endfunction\n"
                    f"  assign y=f(a,d,k{arg_i});\n"
                    "endmodule\n",
                )
                proc, data, _ = _run_lde_json([sv], "top")
                out = proc.stdout + proc.stderr
                self.assertEqual(proc.returncode, 0, (tag, out))
                self.assertNotRegex(out, r"\[B4\] [1-9]\d* width-probe failure", tag)
                eps = _paths_by_ep(data)
                self.assertIn("top.y", eps, tag)
                if exact_v is not None:
                    self.assertGreaterEqual(eps["top.y"]["comb_fo4"], exact_v, (tag, eps))

            sv_nested = _write_file(
                os.path.join(td, "k35a_nested.sv"),
                "typedef struct packed {logic [7:0] u; logic [7:0] v;} inner_t;\n"
                "typedef struct packed {inner_t hi; inner_t lo;} outer_t;\n"
                "module top(input logic [31:0] d, input logic [7:0] a, input logic k, output logic [7:0] y);\n"
                "  function automatic logic [7:0] f(input logic [7:0] x, input logic [31:0] z, input logic k);\n"
                "    outer_t r; r=z; if(k) r.hi.u=x; return r.hi.v + 8'd1;\n"
                "  endfunction\n"
                "  assign y=f(a,d,k);\n"
                "endmodule\n",
            )
            pn, dn, _ = _run_lde_json([sv_nested], "top")
            outn = pn.stdout + pn.stderr
            self.assertEqual(pn.returncode, 0, outn)
            self.assertNotRegex(outn, r"\[B4\] [1-9]\d* width-probe failure")
            epsn = _paths_by_ep(dn)
            self.assertIn("top.y", epsn)
            self.assertGreaterEqual(epsn["top.y"]["comb_fo4"], 8.0, epsn)

    def test_keep35b_part_written_width(self):
        with tempfile.TemporaryDirectory(prefix="lde_r13_k35b_") as td:
            sv32 = _write_file(
                os.path.join(td, "k35b_32.sv"),
                "module top(input logic [15:0] a,b, input logic [31:0] d, output logic [31:0] y, yc);\n"
                "  function automatic logic [31:0] f(input logic [15:0] x,w, input logic [31:0] z);\n"
                "    logic [31:0] r; r[15:0]=x; r[31:16]=w; return r+z;\n"
                "  endfunction\n"
                "  assign y=f(a,b,d);\n"
                "  logic [31:0] v; assign v={b,a}; assign yc=v+d;\n"
                "endmodule\n",
            )
            p32, d32, _ = _run_lde_json([sv32], "top")
            self.assertEqual(p32.returncode, 0, (p32.stdout, p32.stderr))
            e32 = _paths_by_ep(d32)
            self.assertAlmostEqual(e32["top.y"]["comb_fo4"], 10.0, places=2)
            self.assertAlmostEqual(e32["top.y"]["comb_fo4"], e32["top.yc"]["comb_fo4"], places=2)

            sv64 = _write_file(
                os.path.join(td, "k35b_64.sv"),
                "module top(input logic [31:0] a,b, input logic [63:0] d, output logic [63:0] y, yc);\n"
                "  function automatic logic [63:0] f(input logic [31:0] x,w, input logic [63:0] z);\n"
                "    logic [63:0] r; r[31:0]=x; r[63:32]=w; return r+z;\n"
                "  endfunction\n"
                "  assign y=f(a,b,d);\n"
                "  logic [63:0] v; assign v={b,a}; assign yc=v+d;\n"
                "endmodule\n",
            )
            p64, d64, _ = _run_lde_json([sv64], "top")
            self.assertEqual(p64.returncode, 0, (p64.stdout, p64.stderr))
            e64 = _paths_by_ep(d64)
            self.assertAlmostEqual(e64["top.y"]["comb_fo4"], 12.0, places=2)
            self.assertAlmostEqual(e64["top.y"]["comb_fo4"], e64["top.yc"]["comb_fo4"], places=2)

            sv_st = _write_file(
                os.path.join(td, "k35b_st.sv"),
                "typedef struct packed {logic [15:0] p; logic [15:0] q;} st;\n"
                "module top(input logic [31:0] d, input logic [15:0] a, output logic [31:0] y);\n"
                "  function automatic logic [31:0] f(input logic [15:0] x, input logic [31:0] z);\n"
                "    st r; r=z; r.q=x; return r+32'd1;\n"
                "  endfunction\n"
                "  assign y=f(a,d);\n"
                "endmodule\n",
            )
            ps, ds, _ = _run_lde_json([sv_st], "top")
            self.assertEqual(ps.returncode, 0, (ps.stdout, ps.stderr))
            self.assertAlmostEqual(_paths_by_ep(ds)["top.y"]["comb_fo4"], 10.0, places=2)

    def test_keep36_nonbare_xor_recurrence(self):
        cases = (
            ("rot", "module top(input logic [7:0] d,k, output logic [7:0] c);\n"
                    "  always_comb begin c=d; for(int i=0;i<2;i++) c={c[6:0],c[7]}^k; end\nendmodule\n",
             "top.c", 3.2),
            ("mul4", "module top(input logic [31:0] a,b,k, output logic [31:0] c);\n"
                     "  logic [31:0] d; assign d=a*b;\n"
                     "  always_comb begin c=d; for(int i=0;i<4;i++) c={c[30:0],c[31]}^k; end\nendmodule\n",
             "top.c", 24.8),
            ("shl", "module top(input logic [7:0] d,k, output logic [7:0] c);\n"
                    "  always_comb begin c=d; for(int i=0;i<2;i++) c=(c<<1)^k; end\nendmodule\n",
             "top.c", 3.2),
            ("addd", "module top(input logic [7:0] d,k, output logic [7:0] c);\n"
                     "  always_comb begin c=d; for(int i=0;i<2;i++) c=(c+d)^k; end\nendmodule\n",
             "top.c", 3.2),
            ("inv", "module top(input logic [7:0] d,k, output logic [7:0] c);\n"
                    "  always_comb begin c=d; for(int i=0;i<2;i++) c=~c^k; end\nendmodule\n",
             "top.c", 3.2),
            ("add77", "module top(input logic [31:0] d,k, output logic [31:0] y);\n"
                      "  always_comb begin y=d; for(int i=0;i<2;i++) y=(y+32'd77)^k; end\nendmodule\n",
             "top.y", 4.8),
        )
        with tempfile.TemporaryDirectory(prefix="lde_r13_k36_") as td:
            for tag, sv_txt, ep, min_v in cases:
                sv = _write_file(os.path.join(td, f"k36_{tag}.sv"), sv_txt)
                proc, data, _ = _run_lde_json([sv], "top")
                self.assertEqual(proc.returncode, 0, (tag, proc.stdout, proc.stderr))
                eps = _paths_by_ep(data)
                self.assertIn(ep, eps, (tag, eps))
                self.assertGreaterEqual(eps[ep]["comb_fo4"], min_v, (tag, eps))

            sv_ok = _write_file(
                os.path.join(td, "k36_ok_xor.sv"),
                "module top(input logic [7:0] a,b,en, output logic [7:0] y);\n"
                "  always_comb begin y=a; for(int i=0;i<3;i++) y=y^b^en; end\n"
                "endmodule\n",
            )
            pok, dok, _ = _run_lde_json([sv_ok], "top")
            self.assertEqual(pok.returncode, 0, (pok.stdout, pok.stderr))
            eok = _paths_by_ep(dok)
            self.assertIn("top.y", eok, eok)
            self.assertLessEqual(eok["top.y"]["comb_fo4"], 8.0, eok)

    def test_keep40_jump_and_observed_accum(self):
        with tempfile.TemporaryDirectory(prefix="lde_r13_k40_") as td:
            sv_cb = _write_file(
                os.path.join(td, "k40_cb.sv"),
                "module top(input logic clk, rst, en, input logic [31:0] a,b,d, input logic [7:0] s, output logic [31:0] y, y2);\n"
                "  logic [31:0] m; assign m=a*b;\n"
                "  always_comb begin\n"
                "    y='0;\n"
                "    for (int i=0;i<8;i++) begin\n"
                "      if (s[i]) continue;\n"
                "      y=y+m[4*i+:4];\n"
                "    end\n"
                "  end\n"
                "  always_comb begin\n"
                "    y2='0;\n"
                "    for (int i=0;i<8;i++) begin\n"
                "      if (m[i]) break;\n"
                "      y2=y2+32'd1;\n"
                "    end\n"
                "  end\n"
                "endmodule\n",
            )
            pcb, dcb, _ = _run_lde_json([sv_cb], "top")
            out_cb = pcb.stdout + pcb.stderr
            self.assertEqual(pcb.returncode, 0, out_cb)
            self.assertNotIn("[CONST-START]", out_cb)
            eps_cb = _paths_by_ep(dcb)
            self.assertGreaterEqual(eps_cb["top.y"]["comb_fo4"], 50.0, eps_cb)
            self.assertGreaterEqual(eps_cb["top.y2"]["comb_fo4"], 30.0, eps_cb)

            sv_f8 = _write_file(
                os.path.join(td, "k40_f8.sv"),
                "module top(input logic [31:0] a, b, output logic [7:0] s1, s2);\n"
                "  logic [31:0] m; assign m = a * b;\n"
                "  always_comb begin\n"
                "    s1 = 0; s2 = 0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      s1 = s1 + m[8*i +: 8];\n"
                "      s2 = s2 + s1;\n"
                "    end\n"
                "  end\n"
                "endmodule\n",
            )
            pf8, df8, _ = _run_lde_json([sv_f8], "top")
            self.assertEqual(pf8.returncode, 0, (pf8.stdout, pf8.stderr))
            self.assertGreaterEqual(_paths_by_ep(df8)["top.s2"]["comb_fo4"], 44.0)

            sv_f32 = _write_file(
                os.path.join(td, "k40_f32.sv"),
                "module top(input logic [31:0] a, b, output logic [31:0] s1, s2);\n"
                "  logic [31:0] m; assign m = a * b;\n"
                "  always_comb begin\n"
                "    s1 = 0; s2 = 0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      s1 = s1 + m[8*i +: 8];\n"
                "      s2 = s2 + s1;\n"
                "    end\n"
                "  end\n"
                "endmodule\n",
            )
            pf32, df32, _ = _run_lde_json([sv_f32], "top")
            self.assertEqual(pf32.returncode, 0, (pf32.stdout, pf32.stderr))
            self.assertGreaterEqual(_paths_by_ep(df32)["top.s2"]["comb_fo4"], 48.0)

            sv_mid = _write_file(
                os.path.join(td, "k40_mid.sv"),
                "module top(input logic [31:0] a, b, output logic [31:0] acc, mid);\n"
                "  logic [31:0] m; assign m = a * b;\n"
                "  always_comb begin\n"
                "    acc = 0; mid = 0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      acc = acc + m[8*i +: 8];\n"
                "      if (i == 2) mid = acc;\n"
                "    end\n"
                "  end\n"
                "endmodule\n",
            )
            pm, dm, _ = _run_lde_json([sv_mid], "top")
            self.assertEqual(pm.returncode, 0, (pm.stdout, pm.stderr))
            self.assertGreaterEqual(_paths_by_ep(dm)["top.mid"]["comb_fo4"], 46.8)

            sv_p16 = _write_file(
                os.path.join(td, "k40_p16.sv"),
                "module top(input logic [31:0] a, b, output logic [31:0] acc, output logic [31:0] ps [16]);\n"
                "  logic [31:0] m; assign m = a * b;\n"
                "  always_comb begin\n"
                "    acc = 0;\n"
                "    for (int i = 0; i < 16; i++) begin\n"
                "      acc = acc + m[(2*i) +: 2];\n"
                "      ps[i] = acc;\n"
                "    end\n"
                "  end\n"
                "endmodule\n",
            )
            pp, dp, _ = _run_lde_json([sv_p16], "top")
            self.assertEqual(pp.returncode, 0, (pp.stdout, pp.stderr))
            self.assertGreaterEqual(_paths_by_ep(dp)["top.ps[15]"]["comb_fo4"], 60.0)

            r1_cases = [
                (
                    "case_break_m40",
                    "module top(input logic [31:0] a,b,c, output logic [31:0] y);\n"
                    "  logic [31:0] m; assign m=(a*b)*c;\n"
                    "  always_comb begin\n"
                    "    y=32'd0;\n"
                    "    for (int i=0;i<8;i++) begin\n"
                    "      case (m[i]) 1'b1: break; default: ; endcase\n"
                    "      y=y+32'd1;\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                    70.0,
                    True,
                ),
                (
                    "if_nest_cont_case_m40",
                    "module top(input logic [31:0] a,b,c, input logic [7:0] s, output logic [31:0] y);\n"
                    "  logic [31:0] m; assign m=(a*b)*c;\n"
                    "  always_comb begin\n"
                    "    y=32'd0;\n"
                    "    for (int i=0;i<8;i++) begin\n"
                    "      if (s[i]) begin case (m[i]) 1'b1: continue; default: ; endcase end\n"
                    "      y=y+32'd1;\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                    70.0,
                    True,
                ),
                (
                    "case_item_expr_cont",
                    "module top(input logic [31:0] a,b,c, output logic [31:0] y);\n"
                    "  logic [31:0] m; assign m=(a*b)*c;\n"
                    "  always_comb begin\n"
                    "    y=32'd0;\n"
                    "    for (int i=0;i<8;i++) begin\n"
                    "      case (1'b1) m[i]: continue; default: ; endcase\n"
                    "      y=y+32'd1;\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                    70.0,
                    True,
                ),
                (
                    "case_arm_nested_if_brk",
                    "module top(input logic [31:0] a,b,c, input logic [7:0] s, output logic [31:0] y);\n"
                    "  logic [31:0] m; assign m=(a*b)*c;\n"
                    "  always_comb begin\n"
                    "    y=32'd0;\n"
                    "    for (int i=0;i<8;i++) begin\n"
                    "      case (s[i]) 1'b1: if (m[i]) break; default: ; endcase\n"
                    "      y=y+32'd1;\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                    70.0,
                    True,
                ),
                (
                    "unbraced_nested_if_cont",
                    "module top(input logic [31:0] a,b,c, input logic [7:0] s, output logic [31:0] y);\n"
                    "  logic [31:0] m; assign m=(a*b)*c;\n"
                    "  always_comb begin\n"
                    "    y=32'd0;\n"
                    "    for (int i=0;i<8;i++) begin\n"
                    "      if (s[i]) if (m[i]) continue;\n"
                    "      y=y+32'd1;\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                    70.0,
                    True,
                ),
                (
                    "elseif_cont",
                    "module top(input logic [31:0] a,b,c, input logic [7:0] s, output logic [31:0] y);\n"
                    "  logic [31:0] m; assign m=(a*b)*c;\n"
                    "  always_comb begin\n"
                    "    y=32'd0;\n"
                    "    for (int i=0;i<8;i++) begin\n"
                    "      if (s[i]) y=y+32'd2;\n"
                    "      else if (m[i]) continue;\n"
                    "      y=y+32'd1;\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                    48.0,
                    True,
                ),
                (
                    "temp_var_acc_break",
                    "module top(input logic [31:0] a,b,c, output logic [31:0] y);\n"
                    "  logic [31:0] m, t; assign m=(a*b)*c;\n"
                    "  always_comb begin\n"
                    "    y=32'd0; t=32'd0;\n"
                    "    for (int i=0;i<8;i++) begin\n"
                    "      if (m[i]) break;\n"
                    "      t=y+32'd1;\n"
                    "      y=t;\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                    50.0,
                    True,
                ),
                (
                    "case_earlier_nonconst_default_brk",
                    "module top(input logic [31:0] a,b,c, output logic [31:0] y);\n"
                    "  logic [31:0] m; assign m=(a*b)*c;\n"
                    "  always_comb begin\n"
                    "    y=32'd0;\n"
                    "    for (int i=0;i<8;i++) begin\n"
                    "      case (1'b1) m[i]: ; default: break; endcase\n"
                    "      y=y+32'd1;\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                    70.0,
                    True,
                ),
                (
                    "case_nonconst_no_y_then_default_cont",
                    "module top(input logic [31:0] a,b,c, output logic [31:0] y);\n"
                    "  logic [31:0] m; assign m=(a*b)*c;\n"
                    "  always_comb begin\n"
                    "    y=32'd0;\n"
                    "    for (int i=0;i<8;i++) begin\n"
                    "      case (1'b1) m[i]: ; default: continue; endcase\n"
                    "      y=y+32'd1;\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                    70.0,
                    True,
                ),
                (
                    "case_default_first_brk_later_nonconst",
                    "module top(input logic [31:0] a,b,c, output logic [31:0] y);\n"
                    "  logic [31:0] m; assign m=(a*b)*c;\n"
                    "  always_comb begin\n"
                    "    y=32'd0;\n"
                    "    for (int i=0;i<8;i++) begin\n"
                    "      case (1'b1) default: break; m[i]: ; endcase\n"
                    "      y=y+32'd1;\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                    70.0,
                    True,
                ),
                (
                    "case_earlier_nonconst_later_brk",
                    "module top(input logic [31:0] a,b,c, input logic [7:0] s, output logic [31:0] y);\n"
                    "  logic [31:0] m; assign m=(a*b)*c;\n"
                    "  always_comb begin\n"
                    "    y=32'd0;\n"
                    "    for (int i=0;i<8;i++) begin\n"
                    "      case (1'b1) m[i]: ; s[i]: break; default: ; endcase\n"
                    "      y=y+32'd1;\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                    70.0,
                    True,
                ),
                (
                    "case_nonconst_with_y_then_default_brk",
                    "module top(input logic [31:0] a,b,c, output logic [31:0] y);\n"
                    "  logic [31:0] m; assign m=(a*b)*c;\n"
                    "  always_comb begin\n"
                    "    y=32'd0;\n"
                    "    for (int i=0;i<8;i++) begin\n"
                    "      case (1'b1) m[i]: y=y+32'd2; default: break; endcase\n"
                    "      y=y+32'd1;\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                    60.0,
                    True,
                ),
                (
                    "case_comma_list_default_brk",
                    "module top(input logic [31:0] a,b,c, input logic [7:0] s, output logic [31:0] y);\n"
                    "  logic [31:0] m; assign m=(a*b)*c;\n"
                    "  always_comb begin\n"
                    "    y=32'd0;\n"
                    "    for (int i=0;i<8;i++) begin\n"
                    "      case (1'b1) s[i], m[i]: ; default: break; endcase\n"
                    "      y=y+32'd1;\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                    70.0,
                    True,
                ),
            ]
            for cname, csrc, min_fo4, no_csa in r1_cases:
                sv_r = _write_file(os.path.join(td, f"{cname}.sv"), csrc)
                pr, dr, _ = _run_lde_json([sv_r], "top")
                outr = pr.stdout + pr.stderr
                self.assertEqual(pr.returncode, 0, (cname, outr))
                self.assertNotIn("[CONST-START]", outr, cname)
                epsr = _paths_by_ep(dr)
                self.assertIn("top.y", epsr, cname)
                self.assertGreaterEqual(epsr["top.y"]["comb_fo4"], min_fo4, (cname, epsr["top.y"]))
                if no_csa:
                    ops = [s.get("operator", "") for s in epsr["top.y"].get("stages", [])]
                    self.assertFalse(any("CSA" in op for op in ops), (cname, ops))

            sv_dead = _write_file(
                os.path.join(td, "const_case_dead_break.sv"),
                "module top(input logic [31:0] a,b, output logic [31:0] y);\n"
                "  always_comb begin\n"
                "    y=32'd0;\n"
                "    for (int i=0;i<8;i++) begin\n"
                "      case (1'b0) 1'b1: break; default: ; endcase\n"
                "      y=y+32'd1;\n"
                "    end\n"
                "  end\n"
                "endmodule\n",
            )
            pd, dd, _ = _run_lde_json([sv_dead], "top")
            self.assertEqual(pd.returncode, 0, (pd.stdout, pd.stderr))
            self.assertAlmostEqual(_paths_by_ep(dd)["top.y"]["comb_fo4"], 18.0, places=2)

    def test_keep41_generate_pipeline_dpin(self):
        with tempfile.TemporaryDirectory(prefix="lde_r13_k41_") as td:
            sv = _write_file(
                os.path.join(td, "k41.sv"),
                "module top(input logic clk, input logic [31:0] a,b,d, output logic [31:0] y);\n"
                "  logic [31:0] st [4];\n"
                "  assign st[0]=a*b;\n"
                "  for (genvar g=0;g<3;g++) begin : P\n"
                "    logic [31:0] c;\n"
                "    assign c=st[g]+(d<<g);\n"
                "    always_ff @(posedge clk) st[g+1]<=c;\n"
                "  end\n"
                "  assign y=st[3];\n"
                "endmodule\n",
            )
            p1, d1, _ = _run_lde_json([sv], "top")
            self.assertEqual(p1.returncode, 0, (p1.stdout, p1.stderr))
            e1 = _paths_by_ep(d1)
            self.assertAlmostEqual(e1["top.st[1]_dpin"]["comb_fo4"], 30.0, places=2)

            p2, d2, _ = _run_lde_json([sv], "top", extra_args=["--terminal-only"])
            self.assertEqual(p2.returncode, 0, (p2.stdout, p2.stderr))
            e2 = _paths_by_ep(d2)
            worst_t = max(v["comb_fo4"] for v in e2.values())
            self.assertGreaterEqual(worst_t, 30.0, e2)

            sv_sc = _write_file(
                os.path.join(td, "k41_scalar.sv"),
                "module top(input logic clk, input logic [31:0] a,b,d, output logic [31:0] y);\n"
                "  logic [31:0] s0,s1,s2,s3;\n"
                "  assign s0=a*b;\n"
                "  always_ff @(posedge clk) s1<=s0+(d<<0);\n"
                "  always_ff @(posedge clk) s2<=s1+(d<<1);\n"
                "  always_ff @(posedge clk) s3<=s2+(d<<2);\n"
                "  assign y=s3;\n"
                "endmodule\n",
            )
            psc, dsc, _ = _run_lde_json([sv_sc], "top")
            self.assertEqual(psc.returncode, 0, (psc.stdout, psc.stderr))
            self.assertAlmostEqual(_paths_by_ep(dsc)["top.s1_dpin"]["comb_fo4"], 30.0, places=2)


if __name__ == "__main__":
    unittest.main()
