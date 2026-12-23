#!/usr/bin/env python3
"""Phase 1 determinism & invariance gates: double-run, hash seeds, memo-off, scancache, sharding, rename."""

import json
import os
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
LDE = os.path.join(SRC, "lde.py")
sys.path.insert(0, os.path.join(ROOT, "tests"))
from freeze_goldens import GOLDEN_DIR, run_case  # noqa: E402
from manifest import GOLDEN_CASES  # noqa: E402

CASE_MAP = {c["case_id"]: c for c in GOLDEN_CASES}


def _read_bytes(path):
    with open(path, "rb") as fh:
        return fh.read()


def _delay_multiset(json_path):
    with open(json_path, "r", encoding="utf-8") as fh:
        data = json.load(fh)
    return sorted(
        (
            round(p["total_fo4"], 6),
            round(p["comb_fo4"], 6),
            round(p["ff_overhead"], 6),
            len(p["stages"]),
        )
        for p in data["paths"]
    )


def _rename_sv_identifiers(text, rename_map):
    tokens = sorted(rename_map.keys(), key=len, reverse=True)
    pat = re.compile(r"(?<!')\b(" + "|".join(re.escape(t) for t in tokens) + r")\b")
    return pat.sub(lambda m: rename_map[m.group(1)], text)


class DeterminismTest(unittest.TestCase):
    def test_01_same_process_double_run_matches_golden(self):
        for cid in ("t07_prefix_dyn", "t05_packed_struct"):
            case = CASE_MAP[cid]
            gold_bytes = _read_bytes(os.path.join(GOLDEN_DIR, f"{cid}.json"))
            with tempfile.TemporaryDirectory(prefix=f"lde_dbl_{cid}_") as tmpdir:
                out1 = os.path.join(tmpdir, "run1.json")
                out2 = os.path.join(tmpdir, "run2.json")
                script = (
                    f"import sys; sys.path.insert(0, {SRC!r}); import cli\n"
                    f"base = ['lde.py', '--top', {case['top']!r}, '--terminal-only', "
                    f"'--max-paths', '200', '--format', 'json', '--no-report']\n"
                    f"for out in ({out1!r}, {out2!r}):\n"
                    f"    sys.argv = base + ['-o', out] + {case['files']!r}\n"
                    f"    cli.main()\n"
                )
                proc = subprocess.run(
                    [sys.executable, "-B", "-c", script],
                    cwd=ROOT,
                    capture_output=True,
                    text=True,
                )
                self.assertEqual(proc.returncode, 0, f"Double-run failed on {cid}:\n{proc.stderr[-1500:]}")
                b1 = _read_bytes(out1)
                b2 = _read_bytes(out2)
                self.assertEqual(b1, b2, f"Same-process double-run mismatch on {cid}")
                self.assertEqual(b1, gold_bytes, f"Same-process output drifted vs golden on {cid}")

    def test_02_cross_interpreter_pythonhashseed(self):
        for cid in ("t04_generate_hier", "t07_prefix_dyn", "wrap_cc_rr_arb8", "wrap_cc_ecc_enc32"):
            case = CASE_MAP[cid]
            gold_bytes = _read_bytes(os.path.join(GOLDEN_DIR, f"{cid}.json"))
            with tempfile.TemporaryDirectory(prefix=f"lde_seed_{cid}_") as tmpdir:
                for seed in ("1", "42", "999"):
                    out = os.path.join(tmpdir, f"seed_{seed}.json")
                    proc = run_case(case, out, env={"PYTHONHASHSEED": seed})
                    self.assertEqual(proc.returncode, 0, f"{cid} seed={seed} failed:\n{proc.stderr[-1500:]}")
                    self.assertEqual(
                        _read_bytes(out),
                        gold_bytes,
                        f"{cid} differed under PYTHONHASHSEED={seed}",
                    )

    def test_03_memo_off_equivalence(self):
        for cid in ("t01_basic_comb", "t05_packed_struct", "t09_reconv_loop"):
            case = CASE_MAP[cid]
            with tempfile.TemporaryDirectory(prefix=f"lde_memo_{cid}_") as tmpdir:
                on_out = os.path.join(tmpdir, "on.json")
                off_out = os.path.join(tmpdir, "off.json")
                p_on = run_case(case, on_out, env={"LDE_O1_MEMO": "1"})
                p_off = run_case(case, off_out, env={"LDE_O1_MEMO": "0"})
                self.assertEqual(p_on.returncode, 0, p_on.stderr[-1500:])
                self.assertEqual(p_off.returncode, 0, p_off.stderr[-1500:])
                self.assertEqual(
                    _read_bytes(on_out),
                    _read_bytes(off_out),
                    f"LDE_O1_MEMO=0 vs 1 mismatch on {cid}",
                )

    def test_04_scancache_equivalence(self):
        for cid in ("t04_generate_hier", "t07_prefix_dyn"):
            case = CASE_MAP[cid]
            with tempfile.TemporaryDirectory(prefix=f"lde_sc_{cid}_") as tmpdir:
                on_out = os.path.join(tmpdir, "on.json")
                off_out = os.path.join(tmpdir, "off.json")
                p_on = run_case(case, on_out)
                p_off = run_case(case, off_out, env={"LDE_SCANCACHE_OFF": "1"})
                self.assertEqual(p_on.returncode, 0, p_on.stderr[-1500:])
                self.assertEqual(p_off.returncode, 0, p_off.stderr[-1500:])
                self.assertEqual(
                    _read_bytes(on_out),
                    _read_bytes(off_out),
                    f"LDE_SCANCACHE_OFF=1 vs default mismatch on {cid}",
                )

    def test_05_single_vs_two_shard_equivalence(self):
        for cid in ("t07_prefix_dyn", "t09_reconv_loop"):
            case = CASE_MAP[cid]
            gold_bytes = _read_bytes(os.path.join(GOLDEN_DIR, f"{cid}.json"))
            with tempfile.TemporaryDirectory(prefix=f"lde_sh_{cid}_") as tmpdir:
                s1 = os.path.join(tmpdir, "s1.json")
                s2 = os.path.join(tmpdir, "s2.json")
                merged = os.path.join(tmpdir, "merged.json")
                env = os.environ.copy()
                env["PYTHONDONTWRITEBYTECODE"] = "1"
                base = [sys.executable, "-B", LDE, "--top", case["top"], "--terminal-only", "--no-report"]
                for idx, spath in ((1, s1), (2, s2)):
                    cmd = base + ["--shard", f"{idx}/2", "--shard-out", spath] + case["files"]
                    p = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True)
                    self.assertEqual(p.returncode, 0, f"{cid} shard {idx}/2 failed:\n{p.stderr[-1500:]}")
                mcmd = (
                    base
                    + ["--max-paths", "200", "--format", "json", "-o", merged, "--shard-merge", f"{s1},{s2}"]
                    + case["files"]
                )
                pm = subprocess.run(mcmd, cwd=ROOT, env=env, capture_output=True, text=True)
                self.assertEqual(pm.returncode, 0, f"{cid} shard-merge failed:\n{pm.stderr[-1500:]}")
                self.assertEqual(
                    _read_bytes(merged),
                    gold_bytes,
                    f"Shard-merged JSON differed from single-process golden on {cid}",
                )

    def test_06_identifier_rename_invariance(self):
        renames = {
            "t01_basic_comb": {
                "t01_basic_comb": "m_alpha_01",
                "clk": "c_k",
                "rst_n": "r_n",
                "in_a": "x_a0",
                "in_b": "x_b1",
                "shamt": "s_amt",
                "sel": "s_0",
                "out_comb": "y_c0",
                "out_reg": "y_r1",
                "out_red": "y_d2",
                "q_a": "f_0",
                "q_b": "f_1",
                "r_and": "w_a",
                "r_xor": "w_x",
                "r_shl": "w_s",
                "r_mix": "w_m",
                "d_reg": "n_r",
                "d_in2reg": "n_i",
                "red_or": "w_o",
            },
            "t02_mux_priority": {
                "t02_mux_priority": "m_beta_02",
                "clk": "c_k",
                "rst_n": "r_n",
                "req": "p_rq",
                "d0": "v_0",
                "d1": "v_1",
                "d2": "v_2",
                "d3": "v_3",
                "d4": "v_4",
                "d5": "v_5",
                "mode": "k_md",
                "out_prio": "y_p",
                "out_case": "y_c",
                "out_casez": "y_z",
                "out_onehot": "y_h",
                "prio_q": "q_0",
                "case_q": "q_1",
                "casez_q": "q_2",
                "oh_q": "q_3",
                "prio_d": "n_0",
                "case_d": "n_1",
                "casez_d": "n_2",
                "oh_d": "n_3",
                "if_d": "n_i",
            },
        }
        for cid, rmap in renames.items():
            case = CASE_MAP[cid]
            with open(os.path.join(ROOT, case["files"][0]), "r", encoding="utf-8") as fh:
                orig_sv = fh.read()
            renamed_sv = _rename_sv_identifiers(orig_sv, rmap)
            with tempfile.TemporaryDirectory(prefix=f"lde_ren_{cid}_") as tmpdir:
                rsv_path = os.path.join(tmpdir, "renamed.sv")
                out_json = os.path.join(tmpdir, "renamed.json")
                with open(rsv_path, "w", encoding="utf-8") as fh:
                    fh.write(renamed_sv)
                rcase = {
                    "case_id": f"{cid}_renamed",
                    "top": rmap[case["top"]],
                    "args": case["args"],
                    "files": [rsv_path],
                    "terminal_only": True,
                }
                proc = run_case(rcase, out_json)
                self.assertEqual(proc.returncode, 0, f"Renamed {cid} failed:\n{proc.stderr[-1500:]}")
                gold_ms = _delay_multiset(os.path.join(GOLDEN_DIR, f"{cid}.json"))
                ren_ms = _delay_multiset(out_json)
                self.assertEqual(ren_ms, gold_ms, f"Rename invariance broken on {cid}: {ren_ms} vs {gold_ms}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
