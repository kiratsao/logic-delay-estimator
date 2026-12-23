#!/usr/bin/env python3
"""Wave 4A gates: ChunkedDepSet, frozenset interning, gc.freeze, seekable framed cache, CSR, 3-tier warm start."""

import ast
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
TESTS = os.path.dirname(os.path.abspath(__file__))
if SRC not in sys.path:
    sys.path.insert(0, SRC)

import cache_contract
import cache_store
import fo4_state
import incremental
import utils


def _run_lde_cmd(args_list, extra_env=None, cwd=None):
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    if extra_env:
        env.update(extra_env)
    cmd = [sys.executable, "-B", os.path.join(SRC, "lde.py")] + list(args_list)
    return subprocess.run(cmd, cwd=cwd or ROOT, env=env, capture_output=True, text=True)


def _read_bytes(path):
    with open(path, "rb") as fh:
        return fh.read()


def _strip_timestamps(text):
    import re
    return re.sub(r"^\d{2}:\d{2}:\d{2} ", "", text, flags=re.MULTILINE)


class Phase4ACacheTest(unittest.TestCase):
    def test_01_chunked_depset_and_frozenset_interning(self):
        rng = random.Random(20261223)
        for trial in range(200):
            cs = rng.choice([1, 2, 3, 4, 8, 16, 64])
            cds = utils.ChunkedDepSet(chunk_size=cs)
            ref = set()
            for _ in range(rng.randint(0, 40)):
                op = rng.choice(["add", "add", "update", "discard", "contains", "copy"])
                val = rng.randint(0, 25)
                if op == "add":
                    cds.add(val)
                    ref.add(val)
                elif op == "update":
                    batch = [rng.randint(0, 25) for _ in range(rng.randint(0, 6))]
                    if rng.random() < 0.3:
                        cds.update(utils.ChunkedDepSet(batch, chunk_size=3))
                    else:
                        cds.update(batch)
                    ref.update(batch)
                elif op == "discard":
                    cds.discard(val)
                    ref.discard(val)
                elif op == "contains":
                    self.assertEqual(val in cds, val in ref, (trial, val))
                elif op == "copy":
                    cp = cds.copy()
                    self.assertEqual(set(cp), ref)
                    self.assertEqual(len(cp), len(ref))
                    cp.add(999)
                    self.assertNotIn(999, cds)
            self.assertEqual(len(cds), len(ref))
            self.assertEqual(bool(cds), bool(ref))
            self.assertEqual(set(cds), ref)
            self.assertEqual(cds.to_frozenset(), frozenset(ref))
            other_vals = {rng.randint(0, 30) for _ in range(rng.randint(0, 12))}
            other_cds = utils.ChunkedDepSet(other_vals, chunk_size=5)
            self.assertEqual(cds.isdisjoint(other_vals), ref.isdisjoint(other_vals))
            self.assertEqual(cds.isdisjoint(other_cds), ref.isdisjoint(other_vals))
            self.assertEqual(cds.issubset(other_vals), ref.issubset(other_vals))
            self.assertEqual(cds.issubset(other_cds), ref.issubset(other_vals))
            self.assertEqual(other_cds.issubset(cds), other_vals.issubset(ref))

        with self.assertRaises(ValueError):
            utils.ChunkedDepSet(chunk_size=0)
        with self.assertRaises(ValueError):
            utils.ChunkedDepSet(chunk_size=True)

        # Verify interning works and PERF-2a/2b checks stay 100% green on a real RTL run.
        sv_path = os.path.join(TESTS, "rtl", "t06_functions_loops.sv")
        with tempfile.TemporaryDirectory(prefix="lde_p4a_perf_") as td:
            out_j = os.path.join(td, "out.json")
            p = _run_lde_cmd(
                ["--top", "t06_functions_loops", "--terminal-only", "--no-report",
                 "--format", "json", "-o", out_j, sv_path],
                extra_env={"LDE_PERF2A_CHECK": "1", "LDE_PERF2B_CHECK": "1"},
            )
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            self.assertTrue(os.path.isfile(out_j))

        # Direct frozenset interning identity check
        import delay_calc
        fo4_state.reset_global_state()
        f1 = delay_calc._intern_frozenset(frozenset(["a", "b"]))
        f2 = delay_calc._intern_frozenset(frozenset(["b", "a"]))
        self.assertIs(f1, f2)
        self.assertIs(type(f1), frozenset)
        big = frozenset(range(40))
        self.assertIs(delay_calc._intern_frozenset(big), big)
        fo4_state.reset_global_state()
        self.assertEqual(len(fo4_state._FS_INTERN_CACHE), 0)

    def test_02_cache_container_seekable_csr_and_fail_closed(self):
        # Zero pickle audit across all Layer-3 modules.
        for mod in ("cache_contract.py", "cache_store.py", "incremental.py"):
            with open(os.path.join(SRC, mod), "r", encoding="utf-8") as fh:
                src = fh.read()
            tree = ast.parse(src, filename=mod)
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertNotEqual(alias.name.split(".")[0], "pickle", mod)
                elif isinstance(node, ast.ImportFrom) and node.module:
                    self.assertNotEqual(node.module.split(".")[0], "pickle", mod)

        # CSRGraph round-trip, deduplication, and cycle-safe closure.
        edges = [("a", "b"), ("b", "c"), ("c", "a"), ("a", "b"), ("d", "e"), ("b", "d")]
        csr = cache_store.CSRGraph.from_edges(edges)
        self.assertEqual(csr.neighbors("a"), ["b"])
        self.assertEqual(csr.neighbors("b"), ["c", "d"])
        self.assertEqual(csr.reverse_closure(["a"]), {"a", "b", "c", "d", "e"})
        self.assertEqual(csr.reverse_closure(["missing"]), {"missing"})
        csr2 = cache_store.CSRGraph.from_bytes(csr.to_bytes())
        self.assertEqual(csr2.nodes, csr.nodes)
        self.assertEqual(csr2.reverse_closure(["b"]), csr.reverse_closure(["b"]))

        # Malformed CSR bytes fail closed.
        raw_csr = bytearray(csr.to_bytes())
        self.assertRaises(cache_store.CacheCorruptError, cache_store.CSRGraph.from_bytes, b"BAD!")
        raw_bad = bytearray(raw_csr)
        raw_bad[0] ^= 0xFF
        self.assertRaises(cache_store.CacheCorruptError, cache_store.CSRGraph.from_bytes, bytes(raw_bad))
        self.assertRaises(cache_store.CacheCorruptError, cache_store.CSRGraph.from_bytes, bytes(raw_csr[:-1]))
        self.assertRaises(cache_store.CacheCorruptError, cache_store.CSRGraph.from_bytes, bytes(raw_csr) + b"\x00")

        with tempfile.TemporaryDirectory(prefix="lde_p4a_store_") as td:
            cpath = os.path.join(td, "sub", "cache.ldec")
            prov = {"complete": True, "schema": 2}
            results = {
                "top_name": "m",
                "temp_delays": {
                    "m.y": [3.5, [{"delay": 1.0, "operator": "Xor", "signal": "m.a"},
                                  {"delay": 2.5, "operator": "Add", "signal": "m.y"}]],
                },
            }
            gctx = {"global_ctx_sha256": "0" * 64}
            memo_entries = {
                "m.k1": [[1.0, [{"delay": 1.0, "operator": "And", "signal": "m.a"}], ["e1"], ["n1"], [], 2]],
                "m.k2": [[2.0, [{"delay": 2.0, "operator": "Or", "signal": "m.b"}], [], [], ["t1"], 1]],
            }
            cache_store.write_cache_file(cpath, prov, results, gctx, csr, memo_entries=memo_entries)
            with cache_store.CacheReader(cpath) as r:
                # Preserve exact dict key insertion order in results.
                r_res = r.read_json_frame("results")
                self.assertEqual(r_res, results)
                self.assertEqual(list(r_res["temp_delays"]["m.y"][1][0].keys()), ["delay", "operator", "signal"])
                self.assertEqual(r.read_csr_graph().reverse_closure(["a"]), {"a", "b", "c", "d", "e"})
                self.assertTrue(r.has_memo_key("m.k1"))
                self.assertFalse(r.has_memo_key("m.nope"))
                self.assertEqual(r.read_memo_key("m.k2"), memo_entries["m.k2"])

            # Non-finite float rejected on write.
            bad_res = {"bad": float("nan")}
            with self.assertRaises(cache_store.CacheCorruptError):
                cache_store.write_cache_file(os.path.join(td, "nan.ldec"), prov, bad_res, gctx, csr)

            # Corrupt header, trailer, footer directory, frame blob, and memo blob.
            orig = _read_bytes(cpath)
            with cache_store.CacheReader(cpath) as r:
                f_prov = r.directory["frames"]["provenance"]
                f_res = r.directory["frames"]["results"]
                m_idx = r.load_memo_index()
                m_k1_off = m_idx["m.k1"][0]
                dir_off = len(orig) - cache_store.TRAILER_STRUCT.size - 1
            for label, offset in (
                ("header", 0),
                ("trailer", len(orig) - 1),
                ("footer_dir", dir_off),
                ("prov_frame", f_prov["offset"]),
                ("res_frame", f_res["offset"]),
                ("memo_k1", m_k1_off),
            ):
                bad = bytearray(orig)
                bad[offset] ^= 0x55
                bp = os.path.join(td, f"bad_{label}.ldec")
                with open(bp, "wb") as fh:
                    fh.write(bad)
                try:
                    with cache_store.CacheReader(bp) as r:
                        if label in ("prov_frame",):
                            r.read_json_frame("provenance")
                        elif label in ("res_frame",):
                            r.read_json_frame("results")
                        elif label == "memo_k1":
                            r.read_memo_key("m.k1")
                    self.fail(f"Expected CacheCorruptError for {label}")
                except cache_store.CacheCorruptError:
                    pass

            # Inject truncated file.
            tp = os.path.join(td, "trunc.ldec")
            with open(tp, "wb") as fh:
                fh.write(orig[:20])
            self.assertRaises(cache_store.CacheCorruptError, cache_store.CacheReader, tp)

    def test_03_tier1_warm_start_byte_identical_and_invalidation(self):
        with tempfile.TemporaryDirectory(prefix="lde_p4a_t1_") as td:
            inc1 = os.path.join(td, "inc1")
            inc2 = os.path.join(td, "inc2")
            os.makedirs(inc1)
            os.makedirs(inc2)
            sub_h = os.path.join(inc2, "sub.svh")
            defs_h = os.path.join(inc1, "defs.svh")
            sv_p = os.path.join(td, "top.sv")
            fl_p = os.path.join(td, "design.f")
            cfg_p = os.path.join(td, "cfg.json")
            cache_p = os.path.join(td, "design.ldec")
            with open(sub_h, "w", encoding="utf-8") as fh:
                fh.write("`define W 8\n")
            with open(defs_h, "w", encoding="utf-8") as fh:
                fh.write("`include \"sub.svh\"\n")
            with open(sv_p, "w", encoding="utf-8") as fh:
                fh.write(
                    "`include \"defs.svh\"\n"
                    "module m_t1(\n"
                    "  input logic clk,\n"
                    "  input logic [`W-1:0] a, b,\n"
                    "  output logic [`W-1:0] q\n"
                    ");\n"
                    "  always_ff @(posedge clk) q <= (a + b) ^ `MVAL;\n"
                    "endmodule\n"
                )
            with open(fl_p, "w", encoding="utf-8") as fh:
                fh.write(f"+incdir+{inc1}+{inc2}\n{sv_p}\n")
            with open(cfg_p, "w", encoding="utf-8") as fh:
                json.dump({"macro_defines": ["`define MVAL 8'h5a"]}, fh)

            # Cold run (writes cache)
            j_cold = os.path.join(td, "cold.json")
            p_cold = _run_lde_cmd([
                "--top", "m_t1", "--terminal-only", "--no-report",
                "--config", cfg_p, "--cache", cache_p,
                "--format", "json", "-o", j_cold, "-f", fl_p,
            ])
            self.assertEqual(p_cold.returncode, 0, p_cold.stdout + p_cold.stderr)
            self.assertIn("[CACHE] wrote cache", p_cold.stdout)
            cold_json_bytes = _read_bytes(j_cold)

            # Tier-1 warm hit (same JSON, zero parse/elaborate/walk)
            j_warm = os.path.join(td, "warm.json")
            p_warm = _run_lde_cmd([
                "--top", "m_t1", "--terminal-only", "--no-report",
                "--config", cfg_p, "--cache", cache_p,
                "--format", "json", "-o", j_warm, "-f", fl_p,
            ], extra_env={"LDE_GC_FREEZE": "0", "LDE_O1_MEMO": "0"})
            self.assertEqual(p_warm.returncode, 0, p_warm.stdout + p_warm.stderr)
            self.assertIn("[CACHE] Tier-1 warm hit:", p_warm.stdout)
            self.assertNotIn("Parsing & Elaborating", p_warm.stdout)
            self.assertEqual(_read_bytes(j_warm), cold_json_bytes)

            # Tier-1 warm hit reused across output format (--format csv --detail and stdout)
            c_cold = os.path.join(td, "cold.csv")
            c_warm = os.path.join(td, "warm.csv")
            p_ccold = _run_lde_cmd([
                "--top", "m_t1", "--terminal-only", "--no-report", "--detail",
                "--config", cfg_p, "--no-cache", "--cache", cache_p,
                "--format", "csv", "-o", c_cold, "-f", fl_p,
            ])
            self.assertEqual(p_ccold.returncode, 0, p_ccold.stdout + p_ccold.stderr)
            p_cwarm = _run_lde_cmd([
                "--top", "m_t1", "--terminal-only", "--no-report", "--detail",
                "--config", cfg_p, "--cache", cache_p,
                "--format", "csv", "-o", c_warm, "-f", fl_p,
            ])
            self.assertEqual(p_cwarm.returncode, 0, p_cwarm.stdout + p_cwarm.stderr)
            self.assertIn("[CACHE] Tier-1 warm hit:", p_cwarm.stdout)
            self.assertEqual(_read_bytes(c_warm), _read_bytes(c_cold))

            # Semantic knob invalidates Tier-1
            j_sem = os.path.join(td, "sem.json")
            p_sem = _run_lde_cmd([
                "--top", "m_t1", "--terminal-only", "--no-report",
                "--config", cfg_p, "--cache", cache_p, "--cache-readonly",
                "--format", "json", "-o", j_sem, "-f", fl_p,
            ], extra_env={"LDE_UNROLL_CAP": "128"})
            self.assertEqual(p_sem.returncode, 0, p_sem.stdout + p_sem.stderr)
            self.assertNotIn("[CACHE] Tier-1 warm hit:", p_sem.stdout)
            self.assertNotIn("[CACHE] wrote cache", p_sem.stdout)

            # Transitive .svh racy same-size overwrite invalidates Tier-1
            with open(sub_h, "w", encoding="utf-8") as fh:
                fh.write("`define W 4\n")
            j_svh = os.path.join(td, "svh.json")
            p_svh = _run_lde_cmd([
                "--top", "m_t1", "--terminal-only", "--no-report",
                "--config", cfg_p, "--cache", cache_p, "--cache-readonly",
                "--format", "json", "-o", j_svh, "-f", fl_p,
            ])
            self.assertEqual(p_svh.returncode, 0, p_svh.stdout + p_svh.stderr)
            self.assertNotIn("[CACHE] Tier-1 warm hit:", p_svh.stdout)
            # Restore sub.svh to W=8, then test incdir shadowing in inc1.
            with open(sub_h, "w", encoding="utf-8") as fh:
                fh.write("`define W 8\n")
            # Refresh cache so timestamps/sha match W=8 cleanly.
            p_ref = _run_lde_cmd([
                "--top", "m_t1", "--terminal-only", "--no-report",
                "--config", cfg_p, "--cache", cache_p,
                "--format", "json", "-o", j_cold, "-f", fl_p,
            ])
            self.assertEqual(p_ref.returncode, 0, p_ref.stdout + p_ref.stderr)
            shadow_h = os.path.join(inc1, "sub.svh")
            with open(shadow_h, "w", encoding="utf-8") as fh:
                fh.write("`define W 16\n")
            p_shad = _run_lde_cmd([
                "--top", "m_t1", "--terminal-only", "--no-report",
                "--config", cfg_p, "--cache", cache_p, "--cache-readonly",
                "--format", "json", "-o", j_svh, "-f", fl_p,
            ])
            self.assertEqual(p_shad.returncode, 0, p_shad.stdout + p_shad.stderr)
            self.assertNotIn("[CACHE] Tier-1 warm hit:", p_shad.stdout)

    def test_04_tier3_incremental_bidirectional_closure_and_lazy_memo(self):
        def _write_sv(path, cone_a, cone_b, arr_expr, width=4, signed_kw=""):
            with open(path, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(
                    f"module m_inc(\n"
                    f"  input logic clk,\n"
                    f"  input logic {signed_kw}[{width-1}:0] a, b, c, d,\n"
                    f"  input logic sel,\n"
                    f"  output logic [{width-1}:0] qa, qb, qarr, qc\n"
                    f");\n"
                    f"  logic [{width-1}:0] arr [2];\n"
                    f"  assign arr[0] = a;\n"
                    f"  assign arr[1] = b;\n"
                    f"  logic [{width-1}:0] mid_a, mid_b;\n"
                    f"  assign mid_a = {cone_a};\n"
                    f"  assign mid_b = {cone_b};\n"
                    f"  always_ff @(posedge clk) begin\n"
                    f"    qa   <= mid_a;\n"
                    f"    qb   <= mid_b;\n"
                    f"    qarr <= {arr_expr};\n"
                    f"    qc   <= c ^ d;\n"
                    f"  end\n"
                    f"endmodule\n"
                )

        with tempfile.TemporaryDirectory(prefix="lde_p4a_t3_") as td:
            sv_p = os.path.join(td, "m_inc.sv")
            cache_p = os.path.join(td, "inc.ldec")
            j_cold = os.path.join(td, "cold.json")
            j_inc = os.path.join(td, "inc.json")

            # Run 1: seed cache
            _write_sv(sv_p, "a + b", "c + d", "arr[sel]")
            p1 = _run_lde_cmd([
                "--top", "m_inc", "--terminal-only", "--no-report",
                "--cache", cache_p, "--format", "json", "-o", j_cold, sv_p,
            ])
            self.assertEqual(p1.returncode, 0, p1.stdout + p1.stderr)
            self.assertIn("[CACHE] wrote cache", p1.stdout)

            # Edit 1: modify ONLY cone A (qa dirty; qb, qarr, qc clean).
            _write_sv(sv_p, "(a + b) ^ (a & b)", "c + d", "arr[sel]")
            p_c = _run_lde_cmd([
                "--top", "m_inc", "--terminal-only", "--no-report",
                "--no-cache", "--format", "json", "-o", j_cold, sv_p,
            ])
            p_i = _run_lde_cmd([
                "--top", "m_inc", "--terminal-only", "--no-report",
                "--cache", cache_p, "--format", "json", "-o", j_inc, sv_p,
            ])
            self.assertEqual(p_c.returncode, 0, p_c.stdout + p_c.stderr)
            self.assertEqual(p_i.returncode, 0, p_i.stdout + p_i.stderr)
            self.assertIn("[CACHE] Tier-3 incremental: recomputing 1/4 roots (reusing 3 clean roots)", p_i.stdout)
            self.assertEqual(_read_bytes(j_inc), _read_bytes(j_cold))

            # Edit 2: move dependency on arr[sel] -> c + d (bidirectional old U new closure)
            _write_sv(sv_p, "(a + b) ^ (a & b)", "c + d", "c + d + arr[sel]")
            p_c2 = _run_lde_cmd([
                "--top", "m_inc", "--terminal-only", "--no-report",
                "--no-cache", "--format", "json", "-o", j_cold, sv_p,
            ])
            p_i2 = _run_lde_cmd([
                "--top", "m_inc", "--terminal-only", "--no-report",
                "--cache", cache_p, "--format", "json", "-o", j_inc, sv_p,
            ])
            self.assertEqual(p_c2.returncode, 0, p_c2.stdout + p_c2.stderr)
            self.assertEqual(p_i2.returncode, 0, p_i2.stdout + p_i2.stderr)
            self.assertIn("[CACHE] Tier-3 incremental:", p_i2.stdout)
            self.assertEqual(_read_bytes(j_inc), _read_bytes(j_cold))

            # Edit 3: width change must fall back cleanly to cold (global_ctx changed).
            _write_sv(sv_p, "(a + b) ^ (a & b)", "c + d", "c + d + arr[sel]", width=8)
            p_c3 = _run_lde_cmd([
                "--top", "m_inc", "--terminal-only", "--no-report",
                "--no-cache", "--format", "json", "-o", j_cold, sv_p,
            ])
            p_i3 = _run_lde_cmd([
                "--top", "m_inc", "--terminal-only", "--no-report",
                "--cache", cache_p, "--format", "json", "-o", j_inc, sv_p,
            ])
            self.assertEqual(p_c3.returncode, 0, p_c3.stdout + p_c3.stderr)
            self.assertEqual(p_i3.returncode, 0, p_i3.stdout + p_i3.stderr)
            self.assertIn("Tier-3 fallback to cold", p_i3.stdout)
            self.assertEqual(_read_bytes(j_inc), _read_bytes(j_cold))

            # Edit 4: signedness change must also fall back cleanly to cold.
            _write_sv(sv_p, "(a + b) ^ (a & b)", "c + d", "c + d + arr[sel]", width=8, signed_kw="signed ")
            p_c4 = _run_lde_cmd([
                "--top", "m_inc", "--terminal-only", "--no-report",
                "--no-cache", "--format", "json", "-o", j_cold, sv_p,
            ])
            p_i4 = _run_lde_cmd([
                "--top", "m_inc", "--terminal-only", "--no-report",
                "--cache", cache_p, "--format", "json", "-o", j_inc, sv_p,
            ])
            self.assertEqual(p_c4.returncode, 0, p_c4.stdout + p_c4.stderr)
            self.assertEqual(p_i4.returncode, 0, p_i4.stdout + p_i4.stderr)
            self.assertIn("Tier-3 fallback to cold", p_i4.stdout)
            self.assertEqual(_read_bytes(j_inc), _read_bytes(j_cold))

            # Verify zero-comb transition stays byte-identical.
            _write_sv(sv_p, "8'd0", "c + d", "c + d + arr[sel]", width=8, signed_kw="signed ")
            p_c5 = _run_lde_cmd([
                "--top", "m_inc", "--terminal-only", "--no-report",
                "--no-cache", "--format", "json", "-o", j_cold, sv_p,
            ])
            p_i5 = _run_lde_cmd([
                "--top", "m_inc", "--terminal-only", "--no-report",
                "--cache", cache_p, "--format", "json", "-o", j_inc, sv_p,
            ])
            self.assertEqual(p_c5.returncode, 0, p_c5.stdout + p_c5.stderr)
            self.assertEqual(p_i5.returncode, 0, p_i5.stdout + p_i5.stderr)
            self.assertEqual(_read_bytes(j_inc), _read_bytes(j_cold))

    def test_05_corrupt_cache_and_partial_timeout_never_cached(self):
        sv_p = os.path.join(TESTS, "rtl", "t01_basic_comb.sv")
        with tempfile.TemporaryDirectory(prefix="lde_p4a_bad_") as td:
            cache_p = os.path.join(td, "c.ldec")
            j_cold = os.path.join(td, "cold.json")
            j_ro = os.path.join(td, "ro.json")
            j_heal = os.path.join(td, "heal.json")

            p_cold = _run_lde_cmd([
                "--top", "t01_basic_comb", "--terminal-only", "--no-report",
                "--no-cache", "--format", "json", "-o", j_cold, sv_p,
            ])
            self.assertEqual(p_cold.returncode, 0, p_cold.stdout + p_cold.stderr)
            cold_bytes = _read_bytes(j_cold)

            # Write corrupt garbage to cache file; readonly must NOT overwrite it.
            garbage = b"NOT_A_VALID_LDE_CACHE_CONTAINER_AT_ALL_1234567890"
            with open(cache_p, "wb") as fh:
                fh.write(garbage)
            p_ro = _run_lde_cmd([
                "--top", "t01_basic_comb", "--terminal-only", "--no-report",
                "--cache", cache_p, "--cache-readonly",
                "--format", "json", "-o", j_ro, sv_p,
            ])
            self.assertEqual(p_ro.returncode, 0, p_ro.stdout + p_ro.stderr)
            self.assertIn("corrupt cache container", p_ro.stdout)
            self.assertEqual(_read_bytes(j_ro), cold_bytes)
            self.assertEqual(_read_bytes(cache_p), garbage)

            # Writable run atomically heals the corrupt cache.
            p_heal = _run_lde_cmd([
                "--top", "t01_basic_comb", "--terminal-only", "--no-report",
                "--cache", cache_p, "--format", "json", "-o", j_heal, sv_p,
            ])
            self.assertEqual(p_heal.returncode, 0, p_heal.stdout + p_heal.stderr)
            self.assertIn("[CACHE] wrote cache", p_heal.stdout)
            self.assertEqual(_read_bytes(j_heal), cold_bytes)

            # Corrupt a lazy memo blob directly and verify Tier-3 mid-walk fallback.
            sv_m = os.path.join(td, "lazy_m.sv")
            c_m = os.path.join(td, "lazy.ldec")
            j_lc = os.path.join(td, "lc.json")
            j_lf = os.path.join(td, "lf.json")
            sv_txt = (
                "module m_lz(input logic clk, input logic [3:0] a, b, c, d,\n"
                "            output logic [3:0] qa, qb);\n"
                "  logic [3:0] sh1, sh2;\n"
                "  assign sh1 = a + b;\n"
                "  assign sh2 = sh1 ^ c;\n"
                "  always_ff @(posedge clk) begin\n"
                "    qa <= sh2 + d;\n"
                "    qb <= sh2 & c;\n"
                "  end\n"
                "endmodule\n"
            )
            with open(sv_m, "w", encoding="utf-8") as fh:
                fh.write(sv_txt)
            p_l1 = _run_lde_cmd([
                "--top", "m_lz", "--terminal-only", "--no-report",
                "--cache", c_m, "--format", "json", "-o", j_lc, sv_m,
            ])
            self.assertEqual(p_l1.returncode, 0, p_l1.stdout + p_l1.stderr)
            with cache_store.CacheReader(c_m) as r:
                mi = r.load_memo_index()
                if mi:
                    k_any = sorted(mi.keys())[0]
                    k_off = mi[k_any][0]
                else:
                    k_off = None
            if k_off is not None:
                raw_c = bytearray(_read_bytes(c_m))
                raw_c[k_off] ^= 0xFF
                with open(c_m, "wb") as fh:
                    fh.write(raw_c)
                with open(sv_m, "w", encoding="utf-8") as fh:
                    fh.write(sv_txt.replace("sh2 + d", "sh2 + (d ^ 4'h3)"))
                p_lc2 = _run_lde_cmd([
                    "--top", "m_lz", "--terminal-only", "--no-report",
                    "--no-cache", "--format", "json", "-o", j_lc, sv_m,
                ])
                p_lf2 = _run_lde_cmd([
                    "--top", "m_lz", "--terminal-only", "--no-report",
                    "--cache", c_m, "--cache-readonly",
                    "--format", "json", "-o", j_lf, sv_m,
                ])
                self.assertEqual(p_lc2.returncode, 0, p_lc2.stdout + p_lc2.stderr)
                self.assertEqual(p_lf2.returncode, 0, p_lf2.stdout + p_lf2.stderr)
                self.assertEqual(_read_bytes(j_lf), _read_bytes(j_lc))

            # Partial / capped run (LDE_UNROLL_CAP=2) must NEVER write a cache.
            sv_cap = os.path.join(td, "cap.sv")
            c_cap = os.path.join(td, "cap.ldec")
            j_cap = os.path.join(td, "cap.json")
            with open(sv_cap, "w", encoding="utf-8") as fh:
                fh.write(
                    "module m_cap(input logic clk, input logic [7:0] a, output logic [3:0] q);\n"
                    "  logic [3:0] cnt;\n"
                    "  always_comb begin\n"
                    "    cnt = 4'd0;\n"
                    "    for (int i = 0; i < 8; i++) cnt = cnt + {3'd0, a[i]};\n"
                    "  end\n"
                    "  always_ff @(posedge clk) q <= cnt;\n"
                    "endmodule\n"
                )
            p_cap = _run_lde_cmd(
                ["--top", "m_cap", "--terminal-only", "--no-report",
                 "--cache", c_cap, "--format", "json", "-o", j_cap, sv_cap],
                extra_env={"LDE_UNROLL_CAP": "2"},
            )
            self.assertEqual(p_cap.returncode, 2, p_cap.stdout + p_cap.stderr)
            self.assertFalse(os.path.exists(c_cap), "Partial capped run must not write cache")

    def test_06_pulp_corpus_cold_eq_warm_eq_incremental_and_gc_freeze(self):
        if TESTS not in sys.path:
            sys.path.insert(0, TESTS)
        from manifest import GOLDEN_CASES
        by_id = {c["case_id"]: c for c in GOLDEN_CASES}
        targets = ("wrap_cc_rr_arb8", "wrap_cc_popcount32", "wrap_cc_fifo8")
        with tempfile.TemporaryDirectory(prefix="lde_p4a_pulp_") as td:
            for cid in targets:
                case = by_id[cid]
                cache_p = os.path.join(td, f"{cid}.ldec")
                j_cold0 = os.path.join(td, f"{cid}_cold0.json")
                j_cold1 = os.path.join(td, f"{cid}_cold1.json")
                j_warm = os.path.join(td, f"{cid}_warm.json")
                base_args = ["--top", case["top"]]
                if case.get("terminal_only"):
                    base_args.append("--terminal-only")
                base_args.append("--no-report")
                base_args.extend(case["args"])
                files = [os.path.join(ROOT, f) for f in case["files"]]
                p0 = _run_lde_cmd(
                    base_args + ["--no-cache", "--format", "json", "-o", j_cold0] + files,
                    extra_env={"LDE_GC_FREEZE": "0"},
                )
                p1 = _run_lde_cmd(
                    base_args + ["--cache", cache_p, "--format", "json", "-o", j_cold1] + files,
                    extra_env={"LDE_GC_FREEZE": "1"},
                )
                pw = _run_lde_cmd(
                    base_args + ["--cache", cache_p, "--format", "json", "-o", j_warm] + files,
                    extra_env={"LDE_GC_FREEZE": "1"},
                )
                self.assertEqual(p0.returncode, 0, p0.stdout + p0.stderr)
                self.assertEqual(p1.returncode, 0, p1.stdout + p1.stderr)
                self.assertEqual(pw.returncode, 0, pw.stdout + pw.stderr)
                self.assertIn("[CACHE] wrote cache", p1.stdout)
                self.assertIn("[CACHE] Tier-1 warm hit:", pw.stdout)
                b0 = _read_bytes(j_cold0)
                b1 = _read_bytes(j_cold1)
                bw = _read_bytes(j_warm)
                self.assertEqual(b0, b1, f"{cid}: gc.freeze changed bytes")
                self.assertEqual(b0, bw, f"{cid}: Tier-1 warm hit changed bytes")

                # Verify stdout report body parity on Tier-1 warm hit too.
                ps_cold = _run_lde_cmd(base_args + ["--no-cache"] + files)
                ps_warm = _run_lde_cmd(base_args + ["--cache", cache_p] + files)
                self.assertEqual(ps_cold.returncode, 0, ps_cold.stdout + ps_cold.stderr)
                self.assertEqual(ps_warm.returncode, 0, ps_warm.stdout + ps_warm.stderr)
                self.assertIn("[CACHE] Tier-1 warm hit:", ps_warm.stdout)
                sep = "=" * 80
                self.assertIn(sep, ps_cold.stdout)
                self.assertIn(sep, ps_warm.stdout)
                def _extract_report_body(out_txt):
                    s = out_txt.index(sep)
                    e = out_txt.rindex(sep) + len(sep)
                    return out_txt[s:e]
                body_cold = _extract_report_body(ps_cold.stdout)
                body_warm = _extract_report_body(ps_warm.stdout)
                self.assertEqual(body_cold, body_warm, f"{cid}: stdout report body drifted")

    def test_07_verifier_round1_keep_regressions(self):
        import zlib

        with tempfile.TemporaryDirectory(prefix="lde_p4a_r1_") as td:
            # KEEP-1: typedef width, struct packed layout, signedness, and array of typedef struct
            # must all change global_ctx_sha256 and fall back to cold.
            sv_td = os.path.join(td, "td.sv")
            c_td = os.path.join(td, "td.ldec")
            j_c = os.path.join(td, "td_cold.json")
            j_i = os.path.join(td, "td_inc.json")

            def _td_rtl(w_decl="logic [3:0]", s_decl="logic [3:0]",
                        st_fields="logic a; logic [2:0] b;",
                        inner_fields="logic p; logic [1:0] q;"):
                return (
                    "package p_td;\n"
                    f"  typedef struct packed {{ {inner_fields} }} in_t;\n"
                    "  typedef struct packed { in_t h; logic tag; } out_t;\n"
                    "endpackage\n"
                    f"typedef {w_decl} my_w_t;\n"
                    f"typedef {s_decl} my_s_t;\n"
                    f"typedef struct packed {{ {st_fields} }} my_st_t;\n"
                    "module m_td(\n"
                    "  input logic clk,\n"
                    "  input my_w_t x, y,\n"
                    "  input my_s_t sx, sy,\n"
                    "  input my_st_t st,\n"
                    "  input p_td::out_t arr [2],\n"
                    "  output logic [7:0] qw, qs, qst, qa\n"
                    ");\n"
                    "  always_ff @(posedge clk) begin\n"
                    "    qw  <= 8'(x + y);\n"
                    "    qs  <= 8'(sx + sy);\n"
                    "    qst <= 8'(st.a + st.b);\n"
                    "    qa  <= 8'(arr[0].h.p + arr[1].h.q + arr[0].tag);\n"
                    "  end\n"
                    "endmodule\n"
                )

            with open(sv_td, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(_td_rtl())
            p0 = _run_lde_cmd([
                "--top", "m_td", "--terminal-only", "--no-report",
                "--cache", c_td, "--format", "json", "-o", j_c, sv_td,
            ])
            self.assertEqual(p0.returncode, 0, p0.stdout + p0.stderr)
            self.assertIn("[CACHE] wrote cache", p0.stdout)

            mutations = [
                ("width", dict(w_decl="logic [7:0]")),
                ("signed", dict(s_decl="logic signed [3:0]")),
                ("struct_fields", dict(st_fields="logic [1:0] a; logic [1:0] b;")),
                ("pkg_array_struct", dict(inner_fields="logic [1:0] p; logic q;")),
            ]
            for label, kw in mutations:
                with open(sv_td, "w", encoding="utf-8", newline="\n") as fh:
                    fh.write(_td_rtl(**kw))
                pc = _run_lde_cmd([
                    "--top", "m_td", "--terminal-only", "--no-report",
                    "--no-cache", "--format", "json", "-o", j_c, sv_td,
                ])
                pi = _run_lde_cmd([
                    "--top", "m_td", "--terminal-only", "--no-report",
                    "--cache", c_td, "--format", "json", "-o", j_i, sv_td,
                ])
                self.assertEqual(pc.returncode, 0, f"{label}: {pc.stdout + pc.stderr}")
                self.assertEqual(pi.returncode, 0, f"{label}: {pi.stdout + pi.stderr}")
                self.assertIn("Tier-3 fallback to cold", pi.stdout, label)
                self.assertEqual(_read_bytes(j_i), _read_bytes(j_c), label)

            # KEEP-2: -y library shadowing (direct CLI and filelist detection) bypasses Tier-1.
            lib1 = os.path.join(td, "lib1")
            lib2 = os.path.join(td, "lib2")
            os.makedirs(lib1)
            os.makedirs(lib2)
            top_y = os.path.join(td, "top_y.sv")
            fl_y = os.path.join(td, "y.f")
            c_y = os.path.join(td, "y.ldec")
            j_yc = os.path.join(td, "yc.json")
            j_yw = os.path.join(td, "yw.json")
            with open(top_y, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(
                    "module top_y(input logic clk, input logic [3:0] a, b, output logic [3:0] q);\n"
                    "  logic [3:0] w;\n"
                    "  sub u_sub(.a(a), .b(b), .y(w));\n"
                    "  always_ff @(posedge clk) q <= w;\n"
                    "endmodule\n"
                )
            with open(os.path.join(lib2, "sub.sv"), "w", encoding="utf-8", newline="\n") as fh:
                fh.write(
                    "module sub(input logic [3:0] a, b, output logic [3:0] y);\n"
                    "  assign y = a & b;\n"
                    "endmodule\n"
                )
            p_y1 = _run_lde_cmd([
                "--top", "top_y", "--terminal-only", "--no-report",
                "--cache", c_y, "--format", "json", "-o", j_yc,
                "-y", lib1, "-y", lib2, top_y,
            ])
            self.assertEqual(p_y1.returncode, 0, p_y1.stdout + p_y1.stderr)
            self.assertIn("[CACHE] wrote cache", p_y1.stdout)
            with open(os.path.join(lib1, "sub.sv"), "w", encoding="utf-8", newline="\n") as fh:
                fh.write(
                    "module sub(input logic [3:0] a, b, output logic [3:0] y);\n"
                    "  assign y = (a + b) ^ (a & b);\n"
                    "endmodule\n"
                )
            p_yc = _run_lde_cmd([
                "--top", "top_y", "--terminal-only", "--no-report",
                "--no-cache", "--format", "json", "-o", j_yc,
                "-y", lib1, "-y", lib2, top_y,
            ])
            p_yw = _run_lde_cmd([
                "--top", "top_y", "--terminal-only", "--no-report",
                "--cache", c_y, "--format", "json", "-o", j_yw,
                "-y", lib1, "-y", lib2, top_y,
            ])
            self.assertEqual(p_yc.returncode, 0, p_yc.stdout + p_yc.stderr)
            self.assertEqual(p_yw.returncode, 0, p_yw.stdout + p_yw.stderr)
            self.assertIn("Tier-1 bypassed due to -y/libdir", p_yw.stdout)
            self.assertNotIn("Tier-1 warm hit:", p_yw.stdout)
            self.assertEqual(_read_bytes(j_yw), _read_bytes(j_yc))
            # Filelist containing -y also marks has_ylib=True and bypasses Tier-1.
            inc_y = os.path.join(td, "inc_y")
            os.makedirs(inc_y)
            with open(fl_y, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(f"-y {inc_y}\n{os.path.join(lib1, 'sub.sv')}\n{top_y}\n")
            c_yf = os.path.join(td, "yf.ldec")
            p_yf1 = _run_lde_cmd([
                "--top", "top_y", "--terminal-only", "--no-report",
                "--cache", c_yf, "--format", "json", "-o", j_yc, "-f", fl_y,
            ])
            p_yf2 = _run_lde_cmd([
                "--top", "top_y", "--terminal-only", "--no-report",
                "--cache", c_yf, "--cache-readonly", "--format", "json", "-o", j_yw, "-f", fl_y,
            ])
            self.assertEqual(p_yf1.returncode, 0, p_yf1.stdout + p_yf1.stderr)
            self.assertEqual(p_yf2.returncode, 0, p_yf2.stdout + p_yf2.stderr)
            self.assertIn("Tier-1 bypassed due to -y/libdir", p_yf2.stdout)
            self.assertNotIn("Tier-1 warm hit:", p_yf2.stdout)

            # KEEP-3: hidden capped loop under --max-paths 1 must NOT write a cache.
            sv_hid = os.path.join(td, "hid_cap.sv")
            c_hid = os.path.join(td, "hid_cap.ldec")
            j_hid = os.path.join(td, "hid_cap.json")
            with open(sv_hid, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(
                    "module m_hid(input logic clk, input logic [7:0] a, b, c, d,\n"
                    "             output logic [7:0] q_deep, output logic [3:0] q_loop);\n"
                    "  logic [3:0] cnt;\n"
                    "  always_comb begin\n"
                    "    cnt = 4'd0;\n"
                    "    for (int i = 0; i < 8; i++) cnt = cnt + {3'd0, a[i]};\n"
                    "  end\n"
                    "  always_ff @(posedge clk) begin\n"
                    "    q_deep <= ((a + b) ^ (c + d)) + (a & d);\n"
                    "    q_loop <= cnt;\n"
                    "  end\n"
                    "endmodule\n"
                )
            p_h1 = _run_lde_cmd(
                ["--top", "m_hid", "--terminal-only", "--no-report",
                 "--max-paths", "1", "--cache", c_hid, "--format", "json", "-o", j_hid, sv_hid],
                extra_env={"LDE_UNROLL_CAP": "2"},
            )
            self.assertEqual(p_h1.returncode, 0, p_h1.stdout + p_h1.stderr)
            self.assertFalse(os.path.exists(c_hid), "Hidden capped loop must not write cache")
            p_h2 = _run_lde_cmd(
                ["--top", "m_hid", "--terminal-only", "--no-report",
                 "--max-paths", "100", "--cache", c_hid, "--format", "json", "-o", j_hid, sv_hid],
                extra_env={"LDE_UNROLL_CAP": "2"},
            )
            self.assertEqual(p_h2.returncode, 2, p_h2.stdout + p_h2.stderr)
            self.assertFalse(os.path.exists(c_hid))

            # KEEP-4: parameter type T must hash deterministically (no DeclaredType 0x... leak).
            sv_tp = os.path.join(td, "tp.sv")
            c_tp = os.path.join(td, "tp.ldec")
            j_tpc = os.path.join(td, "tpc.json")
            j_tpi = os.path.join(td, "tpi.json")

            def _tp_rtl(qa_expr):
                return (
                    "typedef logic [3:0] my_tp_t;\n"
                    "module sub_tp #(parameter type T = logic) (input T x, output T y);\n"
                    "  assign y = x;\n"
                    "endmodule\n"
                    "module top_tp #(parameter type T = my_tp_t) (\n"
                    "  input logic clk, input T a, b, c, d, output T qa, qb\n"
                    ");\n"
                    "  T wa;\n"
                    "  sub_tp #(.T(T)) u_a(.x(a), .y(wa));\n"
                    "  always_ff @(posedge clk) begin\n"
                    f"    qa <= {qa_expr};\n"
                    "    qb <= c + d;\n"
                    "  end\n"
                    "endmodule\n"
                )

            with open(sv_tp, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(_tp_rtl("wa + b"))
            p_tp1 = _run_lde_cmd([
                "--top", "top_tp", "--terminal-only", "--no-report",
                "--cache", c_tp, "--format", "json", "-o", j_tpc, sv_tp,
            ])
            self.assertEqual(p_tp1.returncode, 0, p_tp1.stdout + p_tp1.stderr)
            with open(sv_tp, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(_tp_rtl("(wa + b) ^ (wa & b)"))
            p_tpc = _run_lde_cmd([
                "--top", "top_tp", "--terminal-only", "--no-report",
                "--no-cache", "--format", "json", "-o", j_tpc, sv_tp,
            ])
            p_tpi = _run_lde_cmd([
                "--top", "top_tp", "--terminal-only", "--no-report",
                "--cache", c_tp, "--format", "json", "-o", j_tpi, sv_tp,
            ])
            self.assertEqual(p_tpc.returncode, 0, p_tpc.stdout + p_tpc.stderr)
            self.assertEqual(p_tpi.returncode, 0, p_tpi.stdout + p_tpi.stderr)
            self.assertIn("Tier-3 incremental: recomputing 1/", p_tpi.stdout)
            self.assertEqual(_read_bytes(j_tpi), _read_bytes(j_tpc))

            # KEEP-5: malformed valid-CRC memo entries & corrupt memo_index must raise CacheCorruptError.
            csr = cache_store.CSRGraph.from_edges([("a", "b")])
            bad_memo_cases = [
                ("str_delay", [["bad", [], [], [], [], 0]]),
                ("bool_delay", [[True, [], [], [], [], 0]]),
                ("str_stages", [[1.0, "notalist", [], [], [], 0]]),
                ("str_elist", [[1.0, [], "notalist", [], [], 0]]),
                ("unhashable_elist", [[1.0, [], [{"k": 1}], [], [], 0]]),
                ("bool_span", [[1.0, [], [], [], [], True]]),
                ("neg_span", [[1.0, [], [], [], [], -1]]),
            ]
            for label, bad_val in bad_memo_cases:
                cp = os.path.join(td, f"bm_{label}.ldec")
                cache_store.write_cache_file(
                    cp,
                    {"complete": True},
                    {"top_name": "m", "temp_delays": {}},
                    {"global_ctx_sha256": "0" * 64},
                    csr,
                    memo_entries={"m.k": bad_val},
                )
                with cache_store.CacheReader(cp) as r:
                    ov = incremental.LazyMemoOverlay(r, set())
                    with self.assertRaises(cache_store.CacheCorruptError, msg=label):
                        ov.get("m.k")
                    self.assertTrue(ov.lazy_corrupt, label)

            # Corrupt memo_index frame bytes and verify has_memo_key failure sets lazy_corrupt.
            cp_mi = os.path.join(td, "bad_mi.ldec")
            cache_store.write_cache_file(
                cp_mi,
                {"complete": True},
                {"top_name": "m", "temp_delays": {}},
                {"global_ctx_sha256": "0" * 64},
                csr,
                memo_entries={"m.k": [[1.0, [], [], [], [], 0]]},
            )
            with cache_store.CacheReader(cp_mi) as r:
                mi_off = r.directory["frames"]["memo_index"]["offset"]
            raw_mi = bytearray(_read_bytes(cp_mi))
            raw_mi[mi_off] ^= 0xAA
            with open(cp_mi, "wb") as fh:
                fh.write(raw_mi)
            with cache_store.CacheReader(cp_mi) as r:
                ov = incremental.LazyMemoOverlay(r, set())
                with self.assertRaises(cache_store.CacheCorruptError):
                    ov.get("m.k")
                self.assertTrue(ov.lazy_corrupt)

            # NOTE checks: float schema_version=2.0 rejected by CacheReader.
            cp_sv = os.path.join(td, "bad_sv.ldec")
            cache_store.write_cache_file(
                cp_sv, {"complete": True}, {"top_name": "m", "temp_delays": {}},
                {"global_ctx_sha256": "0" * 64}, csr,
            )
            raw_sv = _read_bytes(cp_sv)
            t_sz = cache_store.TRAILER_STRUCT.size
            dir_off, dir_len, _dir_crc, tmagic = cache_store.TRAILER_STRUCT.unpack(raw_sv[-t_sz:])
            dir_obj = json.loads(zlib.decompress(raw_sv[dir_off:dir_off + dir_len]).decode("utf-8"))
            dir_obj["schema_version"] = 2.0
            new_dir_comp = zlib.compress(
                json.dumps(dir_obj, sort_keys=True, separators=(",", ":")).encode("utf-8"),
                level=6,
            )
            new_trl = cache_store.TRAILER_STRUCT.pack(
                dir_off, len(new_dir_comp), zlib.crc32(new_dir_comp) & 0xFFFFFFFF, tmagic,
            )
            with open(cp_sv, "wb") as fh:
                fh.write(raw_sv[:dir_off] + new_dir_comp + new_trl)
            self.assertRaises(cache_store.CacheCorruptError, cache_store.CacheReader, cp_sv)

            # NOTE checks: try_tier1_warm_hit rejects malformed temp_delays even with valid provenance.
            snap = cache_contract.snapshot_file(sv_tp)
            pk = cache_contract.build_provenance_key((sv_tp,), "single-unit", "11.0.0")
            prov_ok = {
                "complete": True,
                "cache_written_ns": time.time_ns() + 10_000_000_000,
                "provenance_key": cache_contract.provenance_to_dict(pk),
                "file_snapshots": [snap],
                "include_snapshots": [],
                "include_resolutions": [],
            }
            for lbl, bad_res in (
                ("td_list", {"top_name": "m", "temp_delays": []}),
                ("td_bool_delay", {"top_name": "m", "temp_delays": {"m.a": [True, []]}}),
            ):
                cp_t1 = os.path.join(td, f"t1_{lbl}.ldec")
                cache_store.write_cache_file(cp_t1, prov_ok, bad_res, {"global_ctx_sha256": "0" * 64}, csr)
                self.assertIsNone(incremental.try_tier1_warm_hit(cp_t1, pk, (), None), lbl)

            # NOTE checks: verify_file_snapshot rejects bool stat fields.
            now_ns = time.time_ns() + 10_000_000_000
            for idx in (1, 2, 3, 4):
                bad_snap = list(snap)
                bad_snap[idx] = True
                self.assertFalse(cache_contract.verify_file_snapshot(bad_snap, now_ns), idx)

            # NOTE checks: empty ChunkedDepSet validates iterable arg in issubset/isdisjoint.
            with self.assertRaises(TypeError):
                utils.ChunkedDepSet().issubset(123)
            with self.assertRaises(TypeError):
                utils.ChunkedDepSet().isdisjoint(123)

    def test_08_verifier_round2_keep_regressions(self):
        import zlib

        with tempfile.TemporaryDirectory(prefix="lde_p4a_r2_") as td:
            # KEEP-R2-1a: exact Round 2 top_1l repro (memo-hit blindness on whole-struct redirect).
            sv_1l = os.path.join(td, "top_1l.sv")
            c_1l = os.path.join(td, "top_1l.ldec")
            j_c = os.path.join(td, "c.json")
            j_i = os.path.join(td, "i.json")

            def _rtl_1l(p_expr):
                return (
                    "typedef struct packed { logic v; } t1;\n"
                    "module top_1l(input logic clk, input logic a, b, c, d, output logic qa, qb);\n"
                    "  t1 src, dst;\n"
                    f"  assign src.v = {p_expr};\n"
                    "  assign dst = src;\n"
                    "  logic mid;\n"
                    "  assign mid = dst.v;\n"
                    "  always_ff @(posedge clk) begin\n"
                    "    qa <= mid ^ (a ^ b);\n"
                    "    qb <= mid & d;\n"
                    "  end\n"
                    "endmodule\n"
                )

            with open(sv_1l, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(_rtl_1l("c ^ d"))
            p1 = _run_lde_cmd([
                "--top", "top_1l", "--terminal-only", "--no-report",
                "--cache", c_1l, "--format", "json", "-o", j_c, sv_1l,
            ])
            self.assertEqual(p1.returncode, 0, p1.stdout + p1.stderr)
            with open(sv_1l, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(_rtl_1l("(c & d) ^ (c | d) ^ (c + d)"))
            pc = _run_lde_cmd([
                "--top", "top_1l", "--terminal-only", "--no-report",
                "--no-cache", "--format", "json", "-o", j_c, sv_1l,
            ])
            pi = _run_lde_cmd([
                "--top", "top_1l", "--terminal-only", "--no-report",
                "--cache", c_1l, "--format", "json", "-o", j_i, sv_1l,
            ])
            self.assertEqual(pc.returncode, 0, pc.stdout + pc.stderr)
            self.assertEqual(pi.returncode, 0, pi.stdout + pi.stderr)
            self.assertEqual(_read_bytes(j_i), _read_bytes(j_c))

            # KEEP-R2-1b: 3-level nested struct + 3rd independent root qc (3-run carry-forward).
            sv_d4 = os.path.join(td, "top_d4.sv")
            c_d4 = os.path.join(td, "top_d4.ldec")

            def _rtl_d4(p_expr, qc_expr):
                return (
                    "typedef struct packed { logic v; } l3_t;\n"
                    "typedef struct packed { l3_t l3; } l2_t;\n"
                    "typedef struct packed { l2_t l2; } l1_t;\n"
                    "module top_d4(input logic clk, input logic a, b, c, d,\n"
                    "              output logic qa, qb, qc);\n"
                    "  l1_t src, dst;\n"
                    f"  assign src.l2.l3.v = {p_expr};\n"
                    "  assign dst = src;\n"
                    "  logic mid;\n"
                    "  assign mid = dst.l2.l3.v;\n"
                    "  always_ff @(posedge clk) begin\n"
                    "    qa <= mid ^ (a ^ b);\n"
                    "    qb <= mid & d;\n"
                    f"    qc <= {qc_expr};\n"
                    "  end\n"
                    "endmodule\n"
                )

            with open(sv_d4, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(_rtl_d4("c ^ d", "a ^ b"))
            r1 = _run_lde_cmd([
                "--top", "top_d4", "--terminal-only", "--no-report",
                "--cache", c_d4, "--format", "json", "-o", j_c, sv_d4,
            ])
            self.assertEqual(r1.returncode, 0, r1.stdout + r1.stderr)

            # Run 2: edit only qc (qa/qb carried forward with root_dyn_edges & memo_dyn_edges).
            with open(sv_d4, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(_rtl_d4("c ^ d", "(a ^ b) | (a & b)"))
            r2c = _run_lde_cmd([
                "--top", "top_d4", "--terminal-only", "--no-report",
                "--no-cache", "--format", "json", "-o", j_c, sv_d4,
            ])
            r2i = _run_lde_cmd([
                "--top", "top_d4", "--terminal-only", "--no-report",
                "--cache", c_d4, "--format", "json", "-o", j_i, sv_d4,
            ])
            self.assertEqual(r2c.returncode, 0, r2c.stdout + r2c.stderr)
            self.assertEqual(r2i.returncode, 0, r2i.stdout + r2i.stderr)
            self.assertIn("Tier-3 incremental: recomputing 1/3 roots", r2i.stdout)
            self.assertEqual(_read_bytes(j_i), _read_bytes(j_c))

            # Run 3: edit src.l2.l3.v -> BOTH qa and qb must recompute; qc stays clean.
            with open(sv_d4, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(_rtl_d4("(c & d) ^ (c | d) ^ (c + d)", "(a ^ b) | (a & b)"))
            r3c = _run_lde_cmd([
                "--top", "top_d4", "--terminal-only", "--no-report",
                "--no-cache", "--format", "json", "-o", j_c, sv_d4,
            ])
            r3i = _run_lde_cmd([
                "--top", "top_d4", "--terminal-only", "--no-report",
                "--cache", c_d4, "--format", "json", "-o", j_i, sv_d4,
            ])
            self.assertEqual(r3c.returncode, 0, r3c.stdout + r3c.stderr)
            self.assertEqual(r3i.returncode, 0, r3i.stdout + r3i.stderr)
            self.assertIn("Tier-3 incremental: recomputing 2/3 roots", r3i.stdout)
            self.assertEqual(_read_bytes(j_i), _read_bytes(j_c))

            # KEEP-R2-1c: dynamic miss-then-add under memo hit.
            sv_ms = os.path.join(td, "top_ms.sv")
            c_ms = os.path.join(td, "top_ms.ldec")
            with open(sv_ms, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(
                    "typedef struct packed { logic v; } tm;\n"
                    "module top_ms(input logic clk, input logic a, b, c, d, output logic qa, qb);\n"
                    "  tm src, dst;\n"
                    "  assign dst = src;\n"
                    "  logic mid;\n"
                    "  assign mid = dst.v;\n"
                    "  always_ff @(posedge clk) begin\n"
                    "    qa <= mid ^ (a ^ b);\n"
                    "    qb <= mid & d;\n"
                    "  end\n"
                    "endmodule\n"
                )
            m1 = _run_lde_cmd([
                "--top", "top_ms", "--terminal-only", "--no-report",
                "--cache", c_ms, "--format", "json", "-o", j_c, sv_ms,
            ])
            self.assertEqual(m1.returncode, 0, m1.stdout + m1.stderr)
            with open(sv_ms, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(
                    "typedef struct packed { logic v; } tm;\n"
                    "module top_ms(input logic clk, input logic a, b, c, d, output logic qa, qb);\n"
                    "  tm src, dst;\n"
                    "  assign src.v = (c & d) ^ (c | d);\n"
                    "  assign dst = src;\n"
                    "  logic mid;\n"
                    "  assign mid = dst.v;\n"
                    "  always_ff @(posedge clk) begin\n"
                    "    qa <= mid ^ (a ^ b);\n"
                    "    qb <= mid & d;\n"
                    "  end\n"
                    "endmodule\n"
                )
            m2c = _run_lde_cmd([
                "--top", "top_ms", "--terminal-only", "--no-report",
                "--no-cache", "--format", "json", "-o", j_c, sv_ms,
            ])
            m2i = _run_lde_cmd([
                "--top", "top_ms", "--terminal-only", "--no-report",
                "--cache", c_ms, "--format", "json", "-o", j_i, sv_ms,
            ])
            self.assertEqual(m2c.returncode, 0, m2c.stdout + m2c.stderr)
            self.assertEqual(m2i.returncode, 0, m2i.stdout + m2i.stderr)
            self.assertEqual(_read_bytes(j_i), _read_bytes(j_c))

            # LazyMemoOverlay fails closed when dyn_tracker is active and memo_dyn_edges lacks key.
            csr = cache_store.CSRGraph.from_edges([("a", "b")])
            cp_untr = os.path.join(td, "untr.ldec")
            cache_store.write_cache_file(
                cp_untr,
                {"complete": True},
                {"top_name": "m", "temp_delays": {}},
                {"global_ctx_sha256": "0" * 64},
                csr,
                memo_entries={"m.k": [[1.0, [], [], [], [], 0]]},
            )
            with cache_store.CacheReader(cp_untr) as r:
                trk = incremental._TrackingSignalMap({})
                ov = incremental.LazyMemoOverlay(r, set(), old_memo_dyn_edges={}, dyn_tracker=trk)
                self.assertIsNone(ov.get("m.k"))

            # Round 2 NOTE 1: _validate_memo_entries rejects malformed stage dicts.
            for lbl, bad_st in (
                ("non_str_key", {1: "x"}),
                ("nan_delay", {"delay": float("nan")}),
                ("bool_delay", {"delay": True}),
                ("non_str_sig", {"signal": 123}),
            ):
                with self.assertRaises(cache_store.CacheCorruptError, msg=lbl):
                    incremental._validate_memo_entries([[1.0, [bad_st], [], [], [], 0]], key="m.k")

            # Round 2 NOTE 2: plan_tier3_incremental handles malformed cross_root_tainted and bool delay.
            pk = cache_contract.build_provenance_key((), "single-unit", "11.0.0")
            prov_ok = {"complete": True, "provenance_key": cache_contract.provenance_to_dict(pk)}
            gctx_ok = {
                "global_ctx_sha256": "0" * 64,
                "signal_digests": {"m.r1": "a" * 64, "m.r2": "b" * 64},
                "array_bases": {},
                "struct_children": {},
                "dpin_array_bases": [],
                "root_dyn_edges": {},
                "memo_dyn_edges": {},
            }
            cp_ct = os.path.join(td, "bad_ct.ldec")
            cache_store.write_cache_file(
                cp_ct, prov_ok,
                {"top_name": "m", "temp_delays": {"m.r1": [1.0, []], "m.r2": [1.0, []]}, "cross_root_tainted": 123},
                gctx_ok, csr,
            )
            self.assertIsNone(
                incremental.plan_tier3_incremental(
                    cp_ct, pk, "0" * 64,
                    {"m.r1": "c" * 64, "m.r2": "b" * 64},
                    {}, {}, [], csr, ["m.r1", "m.r2"], False, False, None,
                )
            )
            cp_bd = os.path.join(td, "bad_td_bool.ldec")
            cache_store.write_cache_file(
                cp_bd, prov_ok,
                {"top_name": "m", "temp_delays": {"m.r1": [1.0, []], "m.r2": [True, []]}, "cross_root_tainted": []},
                gctx_ok, csr,
            )
            # r2 has bool delay -> marked dirty too, so len(dirty_roots) == len(roots) -> returns None.
            self.assertIsNone(
                incremental.plan_tier3_incremental(
                    cp_bd, pk, "0" * 64,
                    {"m.r1": "c" * 64, "m.r2": "b" * 64},
                    {}, {}, [], csr, ["m.r1", "m.r2"], False, False, None,
                )
            )

            # Round 2 NOTE 3: CacheReader rejects zlib bomb whose expanded size exceeds raw_len.
            cp_zb = os.path.join(td, "zbomb.ldec")
            cache_store.write_cache_file(
                cp_zb, prov_ok, {"top_name": "m", "temp_delays": {}}, gctx_ok, csr,
            )
            raw_zb = _read_bytes(cp_zb)
            t_sz = cache_store.TRAILER_STRUCT.size
            dir_off, dir_len, _dir_crc, tmagic = cache_store.TRAILER_STRUCT.unpack(raw_zb[-t_sz:])
            dir_obj = json.loads(zlib.decompress(raw_zb[dir_off:dir_off + dir_len]).decode("utf-8"))
            bomb_comp = zlib.compress(b"A" * 4096, level=9)
            dir_obj["frames"]["results"] = {
                "offset": dir_off,
                "comp_len": len(bomb_comp),
                "raw_len": 16,
                "crc32": zlib.crc32(bomb_comp) & 0xFFFFFFFF,
            }
            new_dir_off = dir_off + len(bomb_comp)
            new_dir_comp = zlib.compress(
                json.dumps(dir_obj, sort_keys=True, separators=(",", ":")).encode("utf-8"),
                level=6,
            )
            new_trl = cache_store.TRAILER_STRUCT.pack(
                new_dir_off, len(new_dir_comp), zlib.crc32(new_dir_comp) & 0xFFFFFFFF, tmagic,
            )
            with open(cp_zb, "wb") as fh:
                fh.write(raw_zb[:dir_off] + bomb_comp + new_dir_comp + new_trl)
            with cache_store.CacheReader(cp_zb) as r:
                with self.assertRaises(cache_store.CacheCorruptError):
                    r.read_json_frame("results")

            # Round 2 NOTE 4: Subroutine returnType / formal arg width change triggers cold fallback.
            sv_fn = os.path.join(td, "fn.sv")
            c_fn = os.path.join(td, "fn.ldec")

            def _rtl_fn(fw):
                return (
                    "module m_fn(input logic clk, input logic [7:0] a, b, output logic [7:0] q);\n"
                    f"  function automatic logic [{fw-1}:0] f(input logic [{fw-1}:0] x);\n"
                    "    return x + 1'b1;\n"
                    "  endfunction\n"
                    "  always_ff @(posedge clk) q <= 8'(f(a[3:0])) + b;\n"
                    "endmodule\n"
                )

            with open(sv_fn, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(_rtl_fn(4))
            f1 = _run_lde_cmd([
                "--top", "m_fn", "--terminal-only", "--no-report",
                "--cache", c_fn, "--format", "json", "-o", j_c, sv_fn,
            ])
            self.assertEqual(f1.returncode, 0, f1.stdout + f1.stderr)
            with open(sv_fn, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(_rtl_fn(8))
            f2c = _run_lde_cmd([
                "--top", "m_fn", "--terminal-only", "--no-report",
                "--no-cache", "--format", "json", "-o", j_c, sv_fn,
            ])
            f2i = _run_lde_cmd([
                "--top", "m_fn", "--terminal-only", "--no-report",
                "--cache", c_fn, "--format", "json", "-o", j_i, sv_fn,
            ])
            self.assertEqual(f2c.returncode, 0, f2c.stdout + f2c.stderr)
            self.assertEqual(f2i.returncode, 0, f2i.stdout + f2i.stderr)
            self.assertIn("Tier-3 fallback to cold", f2i.stdout)
            self.assertEqual(_read_bytes(j_i), _read_bytes(j_c))

            # Round 2 NOTE 5: verify_include_resolutions rejects non-bool is_system and non-str including_file_abs.
            self.assertFalse(cache_contract.verify_include_resolutions([["a.svh", None, sv_fn, False]], ()))
            self.assertFalse(cache_contract.verify_include_resolutions([["a.svh", sv_fn, sv_fn, 1]], ()))


if __name__ == "__main__":
    unittest.main(verbosity=2)
