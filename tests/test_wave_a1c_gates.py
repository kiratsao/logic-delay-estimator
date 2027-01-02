#!/usr/bin/env python3
"""Wave A1c gates: typed synthetic IR contracts, C2 invariance, and Family 1 census."""

import ast
import copy
import json
import os
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
TESTS = os.path.dirname(os.path.abspath(__file__))
if SRC not in sys.path:
    sys.path.insert(0, SRC)
if TESTS not in sys.path:
    sys.path.insert(0, TESTS)


def _ident(name):
    return {"kind": "IdentifierName", "identifier": {"text": name}}


class WaveA1cGatesTest(unittest.TestCase):
    def test_01_synth_ir_slots_provenance_copy_rename_visitor_and_canonical_key(self):
        # Mutation caught: adding per-node __dict__, allowing undeclared magic keys,
        # defining slow hashable __eq__/__hash__, leaking _UNSET in copy.deepcopy,
        # demoting SynthNode in with_fields, dropping slots/provenance in copy/rename,
        # breaking typed SynthVisitor dispatch, or failing open in canonical_semantic_key.
        import synth_ir

        mut_globals = [
            n for n in dir(synth_ir)
            if not n.startswith("__") and isinstance(getattr(synth_ir, n), (dict, list, set))
        ]
        self.assertEqual(mut_globals, [], f"Mutable globals in synth_ir: {mut_globals}")
        self.assertEqual(len(synth_ir.SYNTH_CLASS_BY_KIND), 12)

        for kind, cls in synth_ir.SYNTH_CLASS_BY_KIND.items():
            self.assertFalse(issubclass(cls, dict), kind)
            self.assertIsNone(cls.__hash__, kind)
            inst = cls(provenance=synth_ir.Provenance.UNKNOWN)
            self.assertFalse(hasattr(inst, "__dict__"), kind)
            self.assertEqual(inst.kind, kind)
            self.assertEqual(inst["kind"], kind)
            self.assertEqual(list(inst.keys()), ["kind"])
            with self.assertRaises(KeyError):
                inst["__undeclared_magic"] = 1
            with self.assertRaises(KeyError):
                inst["kind"] = "OtherKind"
            with self.assertRaises(TypeError):
                cls(provenance="not-an-enum")

        pc = synth_ir.PortCrossing(
            provenance=synth_ir.Provenance.PORT_INPUT,
            port_name="din",
            expr=_ident("a"),
        )
        pc_deep = copy.deepcopy(pc)
        self.assertIsInstance(pc_deep, synth_ir.PortCrossing)
        self.assertIs(pc_deep.provenance, synth_ir.Provenance.PORT_INPUT)
        self.assertEqual(list(pc_deep.keys()), ["kind", "port_name", "expr"])
        self.assertIsNot(pc_deep["expr"], pc["expr"])

        pop = synth_ir.ArtificialPopcount(
            provenance=synth_ir.Provenance.LOOP_POPCOUNT,
            lhs_ref=_ident("sum"),
            operands=[_ident("x0"), _ident("x1")],
            acc_op="+",
            no_csa=True,
        )
        pop_copy = pop.copy(deep_lists=True)
        self.assertIs(pop_copy.provenance, synth_ir.Provenance.LOOP_POPCOUNT)
        self.assertEqual(pop_copy.acc_op, "+")
        self.assertTrue(pop_copy.no_csa)
        self.assertIsNot(pop_copy.operands, pop.operands)
        pop.operands.append(_ident("x2"))
        self.assertEqual(len(pop_copy.operands), 2)

        pop_mw = synth_ir.with_fields(pop_copy, {"__multi_write": True})
        self.assertIsInstance(pop_mw, synth_ir.ArtificialPopcount)
        self.assertTrue(pop_mw["__multi_write"])
        self.assertIs(pop_mw.provenance, synth_ir.Provenance.LOOP_POPCOUNT)
        plain_mw = synth_ir.with_fields({"kind": "IdentifierName"}, {"__multi_write": True})
        self.assertIs(type(plain_mw), dict)
        self.assertTrue(plain_mw["__multi_write"])

        dws = synth_ir.ArtificialDynWriteSel(
            provenance=synth_ir.Provenance.DYN_PART_WRITE,
            expr=_ident("v"),
            selectors=[_ident("i")],
            target_base="arr",
        )
        dws_ren = dws.rename(
            lambda n: _ident("p." + n["identifier"]["text"]) if n.get("kind") == "IdentifierName" else n,
            lambda s: "p." + s,
        )
        self.assertIsInstance(dws_ren, synth_ir.ArtificialDynWriteSel)
        self.assertIs(dws_ren.provenance, synth_ir.Provenance.DYN_PART_WRITE)
        self.assertEqual(dws_ren.target_base, "p.arr")
        self.assertEqual(dws_ren.expr["identifier"]["text"], "p.v")
        self.assertEqual(dws_ren.selectors[0]["identifier"]["text"], "p.i")

        seen_classes = []

        class _V(synth_ir.SynthVisitor):
            def visit_PortCrossing(self, node):
                seen_classes.append(("PortCrossing", node.port_name))
                return self.generic_visit(node)

            def visit_ArtificialPopcount(self, node):
                seen_classes.append(("ArtificialPopcount", node.acc_op))
                return self.generic_visit(node)

        _V().visit(pc)
        _V().visit(pop_copy)
        self.assertEqual(seen_classes, [("PortCrossing", "din"), ("ArtificialPopcount", "+")])

        k_a = synth_ir.canonical_semantic_key(pc, scope="top", bit_coords=(7, 0), type_coercion="u8")
        k_b = synth_ir.canonical_semantic_key(pc.to_dict(recursive=True), scope="top", bit_coords=(7, 0), type_coercion="u8")
        self.assertIsNotNone(k_a)
        self.assertEqual(k_a, k_b)
        self.assertNotEqual(k_a, synth_ir.canonical_semantic_key(pc, scope="sub", bit_coords=(7, 0), type_coercion="u8"))
        self.assertIsNone(synth_ir.canonical_semantic_key(pc, tainted=True))
        for flag in ("__capped", "__uninit_decl", "__w31um", "__multi_write"):
            bad = synth_ir.with_fields(pc, {flag: True})
            self.assertIsNone(synth_ir.canonical_semantic_key(bad), flag)
        mux_bad = synth_ir.ArtificialMux(
            provenance=synth_ir.Provenance.COND_BRANCH,
            branches=[],
            selects=[],
            reassigned_select=True,
        )
        self.assertIsNone(synth_ir.canonical_semantic_key(mux_bad), "__reassigned_select")
        self.assertIsNone(synth_ir.canonical_semantic_key(synth_ir.ArtificialSsaSlot(slot_tag=synth_ir.ArtificialTag(text="s0"))))
        self.assertIsNone(synth_ir.canonical_semantic_key(synth_ir.ArtificialSeqGraph(bindings=[], result=_ident("a"))))
        self.assertIsNone(synth_ir.canonical_semantic_key({"kind": "UnknownSyntheticKind"}))
        cyc = synth_ir.ArtificialCoverMax(arms=[])
        cyc.arms.append(cyc)
        self.assertIsNone(synth_ir.canonical_semantic_key(cyc))

    def test_02_family1_census_and_representation_invariance(self):
        # Mutation caught: leaving a legacy dict literal for ArtificialPopcount,
        # PortCrossing, or InlinedStructReturn in src/, changing digest_ast_node /
        # _canonical_ast / _ast_equal / prefix_identifiers / shard codec behavior
        # between SynthNode and legacy dict, or breaking C4 hand-constructed dicts.
        import pyslang
        import ast_extract
        import delay_calc
        import delay_walk
        import fo4_state
        import hierarchy
        import incremental
        import synth_ir
        import utils

        family1_kinds = {"ArtificialPopcount", "PortCrossing", "InlinedStructReturn"}

        # 1. Static AST census across all src/*.py.
        bad_sites = []
        for fn in sorted(os.listdir(SRC)):
            if not fn.endswith(".py"):
                continue
            path = os.path.join(SRC, fn)
            with open(path, "r", encoding="utf-8") as fh:
                tree = ast.parse(fh.read(), filename=path)
            for node in ast.walk(tree):
                if isinstance(node, ast.Dict):
                    for k, v in zip(node.keys, node.values):
                        if (isinstance(k, ast.Constant) and k.value == "kind"
                                and isinstance(v, ast.Constant) and v.value in family1_kinds):
                            bad_sites.append(f"{fn}:{node.lineno}: {v.value}")
        self.assertEqual(bad_sites, [], f"Legacy Family 1 dict constructors remain: {bad_sites}")

        # 2. C2 representation invariance across all 3 Family 1 node classes.
        samples = [
            synth_ir.ArtificialPopcount(
                provenance=synth_ir.Provenance.LOOP_POPCOUNT,
                lhs_ref=_ident("cnt"),
                operands=[_ident("b0"), _ident("b1")],
                acc_op="+",
            ),
            synth_ir.PortCrossing(
                provenance=synth_ir.Provenance.PORT_INPUT,
                port_name="p_in",
                expr=_ident("src_sig"),
            ),
            synth_ir.InlinedStructReturn(
                provenance=synth_ir.Provenance.FN_STRUCT_RETURN,
                base="res",
                fields={"f0": _ident("x"), "f1": _ident("y")},
                base_expr=_ident("res_b"),
            ),
        ]
        for sn in samples:
            plain = sn.to_dict(recursive=True)
            self.assertEqual(incremental.digest_ast_node(sn), incremental.digest_ast_node(plain), sn.kind)
            self.assertEqual(utils._canonical_ast(sn), utils._canonical_ast(plain), sn.kind)
            self.assertTrue(delay_walk._ast_equal(sn, plain), sn.kind)
            self.assertTrue(delay_walk._ast_equal(plain, sn), sn.kind)
            enc = fo4_state._shard_enc(sn)
            dec = fo4_state._shard_dec(json.loads(json.dumps(enc)))
            self.assertIs(type(dec), type(sn), sn.kind)
            self.assertIs(dec.provenance, sn.provenance, sn.kind)
            self.assertEqual(incremental.digest_ast_node(dec), incremental.digest_ast_node(plain), sn.kind)
            pref = utils.prefix_identifiers(sn, "u0")
            self.assertIs(type(pref), type(sn), sn.kind)
            self.assertIs(pref.provenance, sn.provenance, sn.kind)
            self.assertNotIn("top.", utils._canonical_ast(sn))

        pc_sample = samples[1]
        self.assertIn("src_sig", incremental.extract_rhs_deps("top.y", pc_sample))
        self.assertEqual(
            utils.prefix_identifiers(pc_sample, "u0")["expr"]["identifier"]["text"],
            "u0.src_sig",
        )

        # 3. Runtime census on real SV snippets for all 3 Family 1 kinds.
        import logging
        fo4_state.reset_global_state()
        sv_pop = (
            "module top(input logic [7:0] x, output logic [3:0] cnt);\n"
            "  always_comb begin\n"
            "    cnt = 4'd0;\n"
            "    for (int i = 0; i < 8; i++) begin\n"
            "      if (x[i]) cnt = cnt + 4'd1;\n"
            "    end\n"
            "  end\n"
            "endmodule\n"
        )
        doc_pop = json.loads(pyslang.syntax.SyntaxTree.fromText(sv_pop).root.to_json())
        lm_pop = {}
        ast_extract.walk_json_for_assignments(doc_pop, lm_pop, [], {}, {})
        pop_node = lm_pop.get("cnt")
        self.assertIsInstance(pop_node, synth_ir.ArtificialPopcount, pop_node)
        self.assertIs(pop_node.provenance, synth_ir.Provenance.LOOP_POPCOUNT)

        fo4_state.reset_global_state()
        sv_sr = (
            "module top(input logic a, b, output logic y);\n"
            "  typedef struct packed { logic f0; logic f1; } s_t;\n"
            "  function automatic s_t mk(input logic u, input logic v);\n"
            "    s_t r;\n"
            "    r.f0 = u & v;\n"
            "    r.f1 = u | v;\n"
            "    return r;\n"
            "  endfunction\n"
            "  s_t w;\n"
            "  assign w = mk(a, b);\n"
            "  assign y = w.f0 ^ w.f1;\n"
            "endmodule\n"
        )
        doc_sr = json.loads(pyslang.syntax.SyntaxTree.fromText(sv_sr).root.to_json())
        fmap_sr = ast_extract.extract_function_decls(doc_sr)
        inv_sr = None
        stk_sr = [doc_sr]
        while stk_sr and inv_sr is None:
            cur_sr = stk_sr.pop()
            if isinstance(cur_sr, dict):
                if cur_sr.get("kind") == "InvocationExpression":
                    inv_sr = cur_sr
                    break
                stk_sr.extend(cur_sr.values())
            elif isinstance(cur_sr, list):
                stk_sr.extend(cur_sr)
        self.assertIsNotNone(inv_sr)
        import ast_inline
        sr_node = ast_inline.inline_calls_in_tree(inv_sr, fmap_sr)
        self.assertIsInstance(sr_node, synth_ir.InlinedStructReturn, sr_node)
        self.assertIs(sr_node.provenance, synth_ir.Provenance.FN_STRUCT_RETURN)
        self.assertEqual(sorted(sr_node.fields.keys()), ["f0", "f1"])
        lm_sr = {}
        ast_extract.walk_json_for_assignments(doc_sr, lm_sr, [], fmap_sr, {})
        self.assertIn("w.f0", lm_sr)
        self.assertIn("w.f1", lm_sr)

        fo4_state.reset_global_state()
        sv_pc = (
            "module ch(input logic a, output logic y);\n"
            "  assign y = ~a;\n"
            "endmodule\n"
            "module top(input logic x, output logic z);\n"
            "  ch u0(.a(x), .y(z));\n"
            "endmodule\n"
        )
        tree_pc = pyslang.syntax.SyntaxTree.fromText(sv_pc)
        comp_pc = pyslang.ast.Compilation()
        comp_pc.addSyntaxTree(tree_pc)
        top_inst = comp_pc.getRoot().topInstances[0]
        module_map_pc = {
            "ch": {"y": {"kind": "UnaryPrefixExpression", "operatorToken": {"text": "~"}, "operand": _ident("a")}},
            "top": {},
        }
        port_map_pc = {
            "ch": {"a": "input", "y": "output"},
            "top": {"x": "input", "z": "output"},
        }
        inst_map_pc = {
            "ch": [],
            "top": [{
                "name": "u0",
                "type": "ch",
                "connections": [
                    {"port": "a", "expr": _ident("x")},
                    {"port": "y", "expr": _ident("z")},
                ],
            }],
        }
        gmap_pc = {}
        hierarchy.build_hybrid_hierarchy(
            "top", "top", module_map_pc, port_map_pc, inst_map_pc,
            gmap_pc, {}, top_inst.body, set(), logging.getLogger("test_a1c"),
        )
        pc_nodes = [v for v in gmap_pc.values() if isinstance(v, synth_ir.AST_NODE_TYPES) and v.get("kind") == "PortCrossing"]
        self.assertTrue(pc_nodes, gmap_pc)
        for pn in pc_nodes:
            self.assertIsInstance(pn, synth_ir.PortCrossing, pn)
            self.assertIn(pn.provenance, (synth_ir.Provenance.PORT_INPUT, synth_ir.Provenance.PORT_OUTPUT, synth_ir.Provenance.PORT_INOUT))

        # 4. C4 boundary compatibility: hand-constructed PortCrossing dict matches typed node.
        fo4_state.reset_global_state()
        typed_pc = synth_ir.PortCrossing(
            provenance=synth_ir.Provenance.PORT_INPUT,
            port_name="a",
            expr=_ident("top.x"),
        )
        dict_pc = typed_pc.to_dict(recursive=True)
        svcs = delay_calc.ElabServices(
            hierarchy._is_parameter_name,
            hierarchy.get_bit_width_from_elaborator,
            hierarchy._lazy_splice_for,
            hierarchy._inst_params,
            hierarchy._inst_all_params,
        )
        ctx_t = delay_calc.RunCtx({"top.x": _ident("top.in0")}, {}, delay_calc.DepSet(), set(), {}, services=svcs)
        ctx_d = delay_calc.RunCtx({"top.x": _ident("top.in0")}, {}, delay_calc.DepSet(), set(), {}, services=svcs)
        dt, st_t = delay_calc.calculate_tree_delay(typed_pc, ctx_t)
        dd, st_d = delay_calc.calculate_tree_delay(dict_pc, ctx_d)
        utils._materialize_stages(st_t)
        utils._materialize_stages(st_d)
        self.assertEqual(dt, dd)
        self.assertEqual(st_t, st_d)

        # 5. Regression: register_assignment must accept all Family 1 SynthNode classes.
        # Mutation caught: register_assignment checking isinstance(rhs_json, dict)
        # silently drops PortCrossing, ArtificialPopcount, and InlinedStructReturn.
        import ast_subst
        tmp_map = {}
        ast_subst.register_assignment("sig_pop", samples[0], tmp_map)
        ast_subst.register_assignment("sig_pc", typed_pc, tmp_map)
        ast_subst.register_assignment("sig_sr", samples[2], tmp_map)
        self.assertIs(tmp_map.get("sig_pop"), samples[0])
        self.assertIs(tmp_map.get("sig_pc"), typed_pc)
        self.assertTrue(
            any(k == "sig_sr" or k.startswith("sig_sr.") for k in tmp_map),
            f"InlinedStructReturn dropped by register_assignment: {sorted(tmp_map)}",
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
