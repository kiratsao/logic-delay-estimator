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
            hierarchy.is_parameter_name,
            hierarchy.get_bit_width_from_elaborator,
            hierarchy.lazy_splice_for,
            hierarchy.inst_params,
            hierarchy.inst_all_params,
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

    def test_03_family2_census_and_representation_invariance(self):
        # Mutation caught: reintroducing a legacy dict literal for ArtificialExprSelect,
        # ArtificialExprMember, or ArtificialDynWriteSel in src/, breaking C2 hash/canonical/
        # shard/deepcopy/prefix invariance (including target_base prefixing), dropping
        # provenance on runtime construction, or breaking C4 legacy-dict boundary parity
        # in calculate_tree_delay / delay_width._node_width.
        import pyslang
        import ast_extract
        import ast_subst
        import delay_calc
        import delay_walk
        import delay_width
        import fo4_state
        import hierarchy
        import incremental
        import synth_ir
        import utils

        family2_kinds = {
            "ArtificialExprSelect",
            "ArtificialExprMember",
            "ArtificialDynWriteSel",
        }

        # 1. Static AST census: zero legacy Family 2 dict constructors anywhere in src/.
        bad_sites = []
        src_dir = os.path.join(ROOT, "src")
        for fn in sorted(os.listdir(src_dir)):
            if not fn.endswith(".py"):
                continue
            path = os.path.join(src_dir, fn)
            with open(path, "r", encoding="ascii") as f:
                tree = ast.parse(f.read(), filename=path)
            for node in ast.walk(tree):
                if isinstance(node, ast.Dict):
                    for k, v in zip(node.keys, node.values):
                        if (isinstance(k, ast.Constant) and k.value == "kind"
                                and isinstance(v, ast.Constant) and v.value in family2_kinds):
                            bad_sites.append(f"{fn}:{node.lineno}: {v.value}")
        self.assertEqual(bad_sites, [], f"Legacy Family 2 dict constructors remain: {bad_sites}")

        # 2. C2 invariance across all 3 Family 2 node classes.
        bit_sel0 = [{
            "kind": "ElementSelect",
            "selector": {
                "kind": "BitSelect",
                "expr": {"kind": "IntegerLiteralExpression", "literal": {"text": "0"}},
            },
        }]
        dyn_sel = [_ident("idx")]
        samples = [
            synth_ir.ArtificialExprSelect(
                provenance=synth_ir.Provenance.EXPR_SELECT,
                expr={"kind": "BinaryExpression", "operatorToken": {"text": "+"},
                      "left": _ident("a"), "right": _ident("b")},
                selectors=bit_sel0,
            ),
            synth_ir.ArtificialExprMember(
                provenance=synth_ir.Provenance.EXPR_MEMBER,
                expr={"kind": "BinaryExpression", "operatorToken": {"text": "|"},
                      "left": _ident("a"), "right": _ident("b")},
                member_tag=synth_ir.ArtificialTag(provenance=synth_ir.Provenance.SYNTH_TAG, text="f0"),
            ),
            synth_ir.ArtificialDynWriteSel(
                provenance=synth_ir.Provenance.DYN_PART_WRITE,
                expr=_ident("d"),
                selectors=dyn_sel,
                target_base="arr",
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
            dc = copy.deepcopy(sn)
            self.assertIs(type(dc), type(sn), sn.kind)
            self.assertIs(dc.provenance, sn.provenance, sn.kind)
            self.assertEqual(set(dc.keys()), set(sn.keys()), sn.kind)
            pref = utils.prefix_identifiers(sn, "u0")
            self.assertIs(type(pref), type(sn), sn.kind)
            self.assertIs(pref.provenance, sn.provenance, sn.kind)
            if isinstance(sn, synth_ir.ArtificialDynWriteSel):
                self.assertEqual(pref["target_base"], "u0.arr")

        # 3. Runtime census on real SV snippets and ast_subst helpers.
        fo4_state.reset_global_state()
        sv_part = (
            "module top(input logic [7:0] d, input logic [1:0] idx, output logic [15:0] v);\n"
            "  always_comb begin\n"
            "    v = 16'd0;\n"
            "    v[idx +: 4] = d[3:0];\n"
            "  end\n"
            "endmodule\n"
        )
        doc_part = json.loads(pyslang.syntax.SyntaxTree.fromText(sv_part).root.to_json())
        lm_part = {}
        ast_extract.walk_json_for_assignments(doc_part, lm_part, [], {}, {})
        found_part = []
        for val in lm_part.values():
            stack = [val]
            while stack:
                cur = stack.pop()
                if isinstance(cur, synth_ir.AST_NODE_TYPES):
                    if cur.get("kind") == "ArtificialDynWriteSel":
                        found_part.append(cur)
                    stack.extend(cur.values())
                elif isinstance(cur, list):
                    stack.extend(cur)
        self.assertTrue(found_part, lm_part)
        self.assertTrue(
            any(isinstance(n, synth_ir.ArtificialDynWriteSel) and n.provenance is synth_ir.Provenance.DYN_PART_WRITE for n in found_part),
            found_part,
        )

        fo4_state.reset_global_state()
        sv_elem = (
            "module top(input logic d, input logic [1:0] idx, output logic [3:0][3:0] arr);\n"
            "  always_comb begin\n"
            "    arr = '0;\n"
            "    arr[idx][0] = d;\n"
            "  end\n"
            "endmodule\n"
        )
        doc_elem = json.loads(pyslang.syntax.SyntaxTree.fromText(sv_elem).root.to_json())
        lm_elem = {}
        ast_extract.walk_json_for_assignments(doc_elem, lm_elem, [], {}, {})
        found_elem = []
        for val in lm_elem.values():
            stack = [val]
            while stack:
                cur = stack.pop()
                if isinstance(cur, synth_ir.AST_NODE_TYPES):
                    if cur.get("kind") == "ArtificialDynWriteSel":
                        found_elem.append(cur)
                    stack.extend(cur.values())
                elif isinstance(cur, list):
                    stack.extend(cur)
        self.assertTrue(found_elem, lm_elem)
        self.assertTrue(
            any(isinstance(n, synth_ir.ArtificialDynWriteSel) and n.provenance is synth_ir.Provenance.DYN_ELEM_WRITE for n in found_elem),
            found_elem,
        )

        bin_expr = {
            "kind": "BinaryExpression",
            "operatorToken": {"text": "+"},
            "left": _ident("a"),
            "right": _ident("b"),
        }
        sel_res = ast_subst._apply_select_to_expr(bin_expr, bit_sel0, {}, share_refs=False)
        self.assertIsInstance(sel_res, synth_ir.ArtificialExprSelect)
        self.assertIs(sel_res.provenance, synth_ir.Provenance.EXPR_SELECT)
        mem_res = ast_subst._apply_member_to_expr(bin_expr, _ident("f0"), {}, share_refs=False)
        self.assertIsInstance(mem_res, synth_ir.ArtificialExprMember)
        self.assertIs(mem_res.provenance, synth_ir.Provenance.EXPR_MEMBER)

        # 4. C4 boundary compatibility: hand-constructed legacy dicts match typed nodes.
        fo4_state.reset_global_state()
        svcs = delay_calc.ElabServices(
            hierarchy.is_parameter_name,
            hierarchy.get_bit_width_from_elaborator,
            hierarchy.lazy_splice_for,
            hierarchy.inst_params,
            hierarchy.inst_all_params,
        )
        gmap = {
            "a": {"kind": "IntegerLiteralExpression", "literal": {"text": "8'd3"}},
            "b": {"kind": "IntegerLiteralExpression", "literal": {"text": "8'd4"}},
            "d": {"kind": "IntegerLiteralExpression", "literal": {"text": "8'd1"}},
            "idx": {"kind": "IntegerLiteralExpression", "literal": {"text": "2'd1"}},
        }
        for sn in samples:
            plain = sn.to_dict(recursive=True)
            ctx_t = delay_calc.RunCtx(gmap, {}, delay_calc.DepSet(), set(), {}, services=svcs)
            ctx_d = delay_calc.RunCtx(gmap, {}, delay_calc.DepSet(), set(), {}, services=svcs)
            dt, st_t = delay_calc.calculate_tree_delay(sn, ctx_t)
            dd, st_d = delay_calc.calculate_tree_delay(plain, ctx_d)
            utils._materialize_stages(st_t)
            utils._materialize_stages(st_d)
            self.assertEqual(dt, dd, sn.kind)
            self.assertEqual(st_t, st_d, sn.kind)
            import delay_memo
            with delay_memo._ServicesScope(svcs):
                self.assertEqual(
                    delay_width._node_width(sn, gmap, {}),
                    delay_width._node_width(plain, gmap, {}),
                    sn.kind,
                )

    def test_04_family3_census_and_representation_invariance(self):
        # Mutation caught: reintroducing a legacy dict literal for ArtificialTag,
        # ArtificialSsaBind, ArtificialSsaSlot, ArtificialSeqGraph, or ArtificialCoverMax
        # in src/, breaking C2 hash/canonical/shard/deepcopy/prefix invariance (including
        # NOT prefixing ArtificialTag.text), dropping provenance on runtime construction,
        # or breaking C4 legacy-dict boundary parity in calculate_tree_delay / _node_width.
        import pyslang
        import ast_extract
        import delay_calc
        import delay_memo
        import delay_walk
        import delay_width
        import fo4_state
        import hierarchy
        import incremental
        import synth_ir
        import utils

        family3_kinds = {
            "ArtificialTag",
            "ArtificialSsaBind",
            "ArtificialSsaSlot",
            "ArtificialSeqGraph",
            "ArtificialCoverMax",
        }

        # 1. Static AST census: zero legacy Family 3 dict constructors anywhere in src/.
        bad_sites = []
        src_dir = os.path.join(ROOT, "src")
        for fn in sorted(os.listdir(src_dir)):
            if not fn.endswith(".py"):
                continue
            path = os.path.join(src_dir, fn)
            with open(path, "r", encoding="ascii") as f:
                tree = ast.parse(f.read(), filename=path)
            for node in ast.walk(tree):
                if isinstance(node, ast.Dict):
                    for k, v in zip(node.keys, node.values):
                        if (isinstance(k, ast.Constant) and k.value == "kind"
                                and isinstance(v, ast.Constant) and v.value in family3_kinds):
                            bad_sites.append(f"{fn}:{node.lineno}: {v.value}")
        self.assertEqual(bad_sites, [], f"Legacy Family 3 dict constructors remain: {bad_sites}")

        # 2. C2 invariance across all 5 Family 3 node classes.
        tag = synth_ir.ArtificialTag(provenance=synth_ir.Provenance.SYNTH_TAG, text="s1")
        bind = synth_ir.ArtificialSsaBind(
            provenance=synth_ir.Provenance.SSA_CHECKPOINT,
            slot_tag=tag,
            expr=_ident("a"),
        )
        slot = synth_ir.ArtificialSsaSlot(
            provenance=synth_ir.Provenance.SSA_CHECKPOINT,
            slot_tag=tag,
        )
        seqg = synth_ir.ArtificialSeqGraph(
            provenance=synth_ir.Provenance.SSA_GRAPH,
            bindings=[bind],
            result={"kind": "BinaryExpression", "operatorToken": {"text": "+"},
                    "left": slot, "right": _ident("b")},
        )
        cov = synth_ir.ArtificialCoverMax(
            provenance=synth_ir.Provenance.COVER_LOOP_MERGE,
            arms=[_ident("a"), _ident("b")],
            slot_tag=synth_ir.ArtificialTag(provenance=synth_ir.Provenance.SYNTH_TAG, text="cov0"),
        )
        for sn in (tag, bind, slot, seqg, cov):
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
            dc = copy.deepcopy(sn)
            self.assertIs(type(dc), type(sn), sn.kind)
            self.assertIs(dc.provenance, sn.provenance, sn.kind)
            self.assertEqual(set(dc.keys()), set(sn.keys()), sn.kind)
            pref = utils.prefix_identifiers(sn, "u0")
            self.assertIs(type(pref), type(sn), sn.kind)
            self.assertIs(pref.provenance, sn.provenance, sn.kind)
            if isinstance(sn, synth_ir.ArtificialTag):
                self.assertEqual(pref["text"], "s1")
            elif isinstance(sn, (synth_ir.ArtificialSsaBind, synth_ir.ArtificialSsaSlot)):
                self.assertEqual(pref["slot_tag"]["text"], "s1")
            elif isinstance(sn, synth_ir.ArtificialCoverMax):
                self.assertEqual(pref["slot_tag"]["text"], "cov0")

        # 3. Runtime census on real SV snippets.
        def _collect_nodes(root, kinds):
            hits = []
            stack = [root]
            seen = set()
            while stack:
                cur = stack.pop()
                if id(cur) in seen:
                    continue
                seen.add(id(cur))
                if isinstance(cur, synth_ir.AST_NODE_TYPES):
                    if cur.get("kind") in kinds:
                        hits.append(cur)
                    stack.extend(cur.values())
                elif isinstance(cur, list):
                    stack.extend(cur)
            return hits

        # Deep-chain inlined function triggers SSA checkpointing (SeqGraph/Bind/Slot/Tag).
        fo4_state.reset_global_state()
        sv_ssa = (
            "module top(input logic [7:0] x, output logic [7:0] y);\n"
            "  function automatic logic [7:0] f(input logic [7:0] v);\n"
            "    logic [7:0] acc;\n"
            "    acc = v;\n"
            "    for (int i = 0; i < 200; i++) acc = (acc + v) ^ {7'd0, i[0]};\n"
            "    return acc;\n"
            "  endfunction\n"
            "  assign y = f(x);\n"
            "endmodule\n"
        )
        doc_ssa = json.loads(pyslang.syntax.SyntaxTree.fromText(sv_ssa).root.to_json())
        fmap_ssa = ast_extract.extract_function_decls(doc_ssa)
        lm_ssa = {}
        ast_extract.walk_json_for_assignments(doc_ssa, lm_ssa, [], fmap_ssa, {})
        ssa_hits = _collect_nodes(lm_ssa.get("y"), {"ArtificialSeqGraph", "ArtificialSsaBind", "ArtificialSsaSlot", "ArtificialTag"})
        by_cls = {type(n) for n in ssa_hits}
        self.assertIn(synth_ir.ArtificialSeqGraph, by_cls, by_cls)
        self.assertIn(synth_ir.ArtificialSsaBind, by_cls, by_cls)
        self.assertIn(synth_ir.ArtificialSsaSlot, by_cls, by_cls)
        self.assertIn(synth_ir.ArtificialTag, by_cls, by_cls)

        # Conditional merge / unresolved loop in function constructs typed ArtificialCoverMax.
        fo4_state.reset_global_state()
        sv_cov = (
            "module top(input logic sel, input logic [7:0] a, input logic [7:0] b, output logic [7:0] y);\n"
            "  function automatic logic [7:0] f(input logic [7:0] x, input logic [7:0] z);\n"
            "    logic [7:0] r;\n"
            "    r = x;\n"
            "    for (int i = 0; i < 4; i++) begin\n"
            "      if (sel) r = r + z;\n"
            "    end\n"
            "    return r;\n"
            "  endfunction\n"
            "  assign y = f(a, b);\n"
            "endmodule\n"
        )
        doc_cov = json.loads(pyslang.syntax.SyntaxTree.fromText(sv_cov).root.to_json())
        fmap_cov = ast_extract.extract_function_decls(doc_cov)
        lm_cov = {}
        ast_extract.walk_json_for_assignments(doc_cov, lm_cov, [], fmap_cov, {})
        # Exercise ArtificialCoverMax runtime path directly via ast_inline._merge_fn_snapshots
        # (guaranteed across all SV loop shapes) if snippet folded into ternary.
        import ast_inline
        cov_hits = _collect_nodes(lm_cov.get("y"), {"ArtificialCoverMax"})
        if not cov_hits:
            lv_m = {}
            ast_inline._merge_fn_snapshots(lv_m, [{"r": _ident("a")}, {"r": _ident("b")}], loop_conds=[_ident("sel")])
            cov_hits = _collect_nodes(lv_m.get("r"), {"ArtificialCoverMax"})
        self.assertTrue(cov_hits, cov_hits)
        self.assertTrue(all(isinstance(n, synth_ir.ArtificialCoverMax) for n in cov_hits), cov_hits)

        # 4. C4 boundary compatibility: hand-constructed legacy dicts match typed nodes.
        fo4_state.reset_global_state()
        svcs = delay_calc.ElabServices(
            hierarchy.is_parameter_name,
            hierarchy.get_bit_width_from_elaborator,
            hierarchy.lazy_splice_for,
            hierarchy.inst_params,
            hierarchy.inst_all_params,
        )
        gmap = {
            "a": {"kind": "IntegerLiteralExpression", "literal": {"text": "8'd3"}},
            "b": {"kind": "IntegerLiteralExpression", "literal": {"text": "8'd4"}},
        }
        for sn in (cov, seqg):
            plain = sn.to_dict(recursive=True)
            ctx_t = delay_calc.RunCtx(gmap, {}, delay_calc.DepSet(), set(), {}, services=svcs)
            ctx_d = delay_calc.RunCtx(gmap, {}, delay_calc.DepSet(), set(), {}, services=svcs)
            dt, st_t = delay_calc.calculate_tree_delay(sn, ctx_t)
            dd, st_d = delay_calc.calculate_tree_delay(plain, ctx_d)
            utils._materialize_stages(st_t)
            utils._materialize_stages(st_d)
            self.assertEqual(dt, dd, sn.kind)
            self.assertEqual(st_t, st_d, sn.kind)
            with delay_memo._ServicesScope(svcs):
                self.assertEqual(
                    delay_width._node_width(sn, gmap, {}),
                    delay_width._node_width(plain, gmap, {}),
                    sn.kind,
                )

    def test_05_family4_artificial_mux_and_global_zero_legacy_census(self):
        # Mutation caught: reintroducing ANY legacy dict literal for any of the 12
        # synthetic IR kinds in src/, breaking ArtificialMux C2 hash/canonical/shard/
        # deepcopy/prefix invariance (including __opt_hold_parent / __opt_is_hold_parent
        # prefixing), mutating frozen snapshot lists on unfreeze_copy/register_assignment,
        # dropping provenance on if/else or case lowering, or breaking C4 legacy-dict
        # boundary parity in calculate_tree_delay / delay_width._node_width.
        import pyslang
        import ast_extract
        import ast_loops
        import ast_subst
        import delay_calc
        import delay_memo
        import delay_walk
        import delay_width
        import fo4_state
        import hierarchy
        import incremental
        import synth_ir
        import utils

        # 1. Global static AST census across ALL src/*.py for ALL 12 synthetic IR kinds.
        all_synth_kinds = set(synth_ir.SYNTH_CLASS_BY_KIND.keys())
        self.assertEqual(len(all_synth_kinds), 12)
        bad_sites = []
        src_dir = os.path.join(ROOT, "src")
        for fn in sorted(os.listdir(src_dir)):
            if not fn.endswith(".py"):
                continue
            path = os.path.join(src_dir, fn)
            with open(path, "r", encoding="ascii") as f:
                tree = ast.parse(f.read(), filename=path)
            for node in ast.walk(tree):
                if isinstance(node, ast.Dict):
                    for k, v in zip(node.keys, node.values):
                        if (isinstance(k, ast.Constant) and k.value == "kind"
                                and isinstance(v, ast.Constant) and v.value in all_synth_kinds):
                            bad_sites.append(f"{fn}:{node.lineno}: {v.value}")
        self.assertEqual(bad_sites, [], f"Legacy synthetic dict constructors remain: {bad_sites}")

        # 2. C2 invariance across PROMOTE_MUX, COND_BRANCH, CASE_STMT.
        mux_samples = [
            synth_ir.ArtificialMux(
                provenance=synth_ir.Provenance.PROMOTE_MUX,
                branches=[_ident("a"), _ident("b")],
                selects=[_ident("sel")],
                branch_origins=["stmt", "stmt"],
                compound_op=None,
                seq_non_else=[1],
                key="y",
                opt_hold_parent="arr[0]",
                opt_is_hold_parent="arr[0]",
                loop_jump_conds=[_ident("brk")],
            ),
            synth_ir.ArtificialMux(
                provenance=synth_ir.Provenance.COND_BRANCH,
                branches=[_ident("a")],
                selects=[_ident("sel")],
                branch_origins=["stmt"],
                compound_op=None,
                opt_implicit_hold=True,
                key="arr[1:0]",
            ),
            synth_ir.ArtificialMux(
                provenance=synth_ir.Provenance.CASE_STMT,
                branches=[_ident("a"), _ident("b")],
                selects=[_ident("sel")],
                is_case=True,
                case_qualifier="",
            ),
        ]
        for sn in mux_samples:
            plain = sn.to_dict(recursive=True)
            self.assertEqual(incremental.digest_ast_node(sn), incremental.digest_ast_node(plain), sn.provenance)
            self.assertEqual(utils._canonical_ast(sn), utils._canonical_ast(plain), sn.provenance)
            self.assertTrue(delay_walk._ast_equal(sn, plain), sn.provenance)
            self.assertTrue(delay_walk._ast_equal(plain, sn), sn.provenance)
            enc = fo4_state._shard_enc(sn)
            dec = fo4_state._shard_dec(json.loads(json.dumps(enc)))
            self.assertIs(type(dec), synth_ir.ArtificialMux)
            self.assertIs(dec.provenance, sn.provenance)
            self.assertEqual(incremental.digest_ast_node(dec), incremental.digest_ast_node(plain), sn.provenance)
            dc = copy.deepcopy(sn)
            self.assertIs(type(dc), synth_ir.ArtificialMux)
            self.assertIs(dc.provenance, sn.provenance)
            self.assertEqual(set(dc.keys()), set(sn.keys()))
            pref = utils.prefix_identifiers(sn, "u0")
            self.assertIs(type(pref), synth_ir.ArtificialMux)
            self.assertIs(pref.provenance, sn.provenance)
            if "__opt_hold_parent" in sn:
                self.assertEqual(pref["__opt_hold_parent"], "u0.arr[0]")
                self.assertEqual(pref["__opt_is_hold_parent"], "u0.arr[0]")

        # unfreeze_copy() clears __snap_frozen and detaches list slots.
        frozen_src = mux_samples[0].copy(deep_lists=True)
        frozen_src.snap_frozen = True
        unfrozen = frozen_src.unfreeze_copy()
        self.assertIs(type(unfrozen), synth_ir.ArtificialMux)
        self.assertIs(unfrozen.provenance, synth_ir.Provenance.PROMOTE_MUX)
        self.assertNotIn("__snap_frozen", unfrozen)
        self.assertIsNot(unfrozen["branches"], frozen_src["branches"])
        self.assertIsNot(unfrozen["selects"], frozen_src["selects"])
        self.assertIsNot(unfrozen["branch_origins"], frozen_src["branch_origins"])
        self.assertIsNot(unfrozen["__loop_jump_conds"], frozen_src["__loop_jump_conds"])
        self.assertIsNot(unfrozen["__seq_non_else"], frozen_src["__seq_non_else"])

        # 3. Runtime census on real SV snippets (if/else, case, and freeze/unfreeze).
        fo4_state.reset_global_state()
        sv_if = (
            "module top(input logic sel, input logic [7:0] a, input logic [7:0] b, output logic [7:0] y);\n"
            "  always_comb begin\n"
            "    if (sel) y = a;\n"
            "    else y = b;\n"
            "  end\n"
            "endmodule\n"
        )
        doc_if = json.loads(pyslang.syntax.SyntaxTree.fromText(sv_if).root.to_json())
        lm_if = {}
        ast_extract.walk_json_for_assignments(doc_if, lm_if, [], {}, {})
        if_mux = lm_if.get("y")
        self.assertIsInstance(if_mux, synth_ir.ArtificialMux, if_mux)
        self.assertIn(if_mux.provenance, (synth_ir.Provenance.COND_BRANCH, synth_ir.Provenance.PROMOTE_MUX))

        snap = ast_loops._snapshot_mux_for_ssa(if_mux)
        self.assertIsInstance(snap, synth_ir.ArtificialMux)
        self.assertTrue(snap.get("__snap_frozen"))
        orig_br_len = len(snap["branches"])
        orig_sel_len = len(snap["selects"])
        lm_uf = {"y": snap}
        ast_subst.register_assignment("y", _ident("c"), lm_uf, [_ident("sel2")])
        self.assertIsInstance(lm_uf["y"], synth_ir.ArtificialMux)
        self.assertNotIn("__snap_frozen", lm_uf["y"])
        self.assertEqual(len(snap["branches"]), orig_br_len)
        self.assertEqual(len(snap["selects"]), orig_sel_len)
        self.assertEqual(len(lm_uf["y"]["branches"]), orig_br_len + 1)

        fo4_state.reset_global_state()
        sv_case = (
            "module top(input logic [1:0] sel, input logic [7:0] a, input logic [7:0] b, output logic [7:0] y);\n"
            "  always_comb begin\n"
            "    y = 8'd0;\n"
            "    case (sel)\n"
            "      2'd0: y = a;\n"
            "      default: y = b;\n"
            "    endcase\n"
            "  end\n"
            "endmodule\n"
        )
        doc_case = json.loads(pyslang.syntax.SyntaxTree.fromText(sv_case).root.to_json())
        lm_case = {}
        ast_extract.walk_json_for_assignments(doc_case, lm_case, [], {}, {})
        case_hits = []
        stack = [lm_case.get("y")]
        while stack:
            cur = stack.pop()
            if isinstance(cur, synth_ir.AST_NODE_TYPES):
                if cur.get("kind") == "ArtificialMux":
                    case_hits.append(cur)
                stack.extend(cur.values())
            elif isinstance(cur, list):
                stack.extend(cur)
        self.assertTrue(
            any(isinstance(n, synth_ir.ArtificialMux) and n.provenance is synth_ir.Provenance.CASE_STMT for n in case_hits),
            case_hits,
        )

        # 4. C4 boundary compatibility: hand-constructed legacy ArtificialMux dict matches typed node.
        fo4_state.reset_global_state()
        svcs = delay_calc.ElabServices(
            hierarchy.is_parameter_name,
            hierarchy.get_bit_width_from_elaborator,
            hierarchy.lazy_splice_for,
            hierarchy.inst_params,
            hierarchy.inst_all_params,
        )
        gmap = {
            "a": {"kind": "IntegerLiteralExpression", "literal": {"text": "8'd3"}},
            "b": {"kind": "IntegerLiteralExpression", "literal": {"text": "8'd4"}},
            "sel": {"kind": "IdentifierName", "identifier": {"text": "top.s_in"}},
        }
        for sn in (mux_samples[0], mux_samples[2]):
            plain = sn.to_dict(recursive=True)
            ctx_t = delay_calc.RunCtx(gmap, {}, delay_calc.DepSet(), set(), {}, services=svcs)
            ctx_d = delay_calc.RunCtx(gmap, {}, delay_calc.DepSet(), set(), {}, services=svcs)
            dt, st_t = delay_calc.calculate_tree_delay(sn, ctx_t)
            dd, st_d = delay_calc.calculate_tree_delay(plain, ctx_d)
            utils._materialize_stages(st_t)
            utils._materialize_stages(st_d)
            self.assertEqual(dt, dd, sn.provenance)
            self.assertEqual(st_t, st_d, sn.provenance)
            with delay_memo._ServicesScope(svcs):
                self.assertEqual(
                    delay_width._node_width(sn, gmap, {}),
                    delay_width._node_width(plain, gmap, {}),
                    sn.provenance,
                )


    def test_06_blind_review_c2_shard_demotion_clustering_census_and_pickle(self):
        # Mutation caught: reverting _shard_values_equal in fo4_state (breaks
        # --workers/--shard-out merge on SynthNode-bearing containers), restoring
        # dict(_old_d)/dict(_tb) demotions in ast_inline.py:1258/2934, reverting
        # parallel_fork._extract_shallow_refs to isinstance(cur, dict), reverting
        # fo4_state._census_ids_for_ref/_census_record_ref_node to isinstance(..., dict),
        # dropping __getstate__/__setstate__ (pickle protocols 0/1), shallow list
        # aliasing in SynthNode.rename, or with_fields copy-kwarg shadowing.
        import pickle
        import subprocess
        import tempfile
        import pyslang
        import ast_extract
        import ast_inline
        import fo4_state
        import parallel_fork
        import synth_ir

        fo4_state.reset_global_state()

        # 1. BLOCKING-1: shard capture/merge structural equality + CLI --workers 2.
        mux = synth_ir.ArtificialMux(
            provenance=synth_ir.Provenance.COND_BRANCH,
            branches=[_ident("a_sig"), _ident("b_sig")],
            selects=[_ident("sel_sig")],
            branch_origins=["stmt"],
            operands=[_ident("a_sig"), _ident("b_sig")],
        )
        m1 = fo4_state._shard_dec(fo4_state._shard_enc(mux))
        m2 = fo4_state._shard_dec(fo4_state._shard_enc(mux))
        self.assertIsNot(m1, m2)
        self.assertEqual(fo4_state._shard_diff_value({"k": [m1]}, {"k": [m2]}), (None, None))
        self.assertIsNone(fo4_state._shard_apply_value_scalar({"k": m1}, "k", m2))
        m_diff = synth_ir.ArtificialMux(
            provenance=synth_ir.Provenance.CASE_STMT,
            branches=[_ident("a_sig"), _ident("b_sig")],
            selects=[_ident("sel_sig")],
            branch_origins=["stmt"],
            operands=[_ident("a_sig"), _ident("b_sig")],
        )
        self.assertIsNotNone(fo4_state._shard_diff_value({"k": [m_diff]}, {"k": [m2]})[1])
        # A1c-NOTE-3: non-SynthNode scalars match Python == while list vs tuple stays distinct.
        self.assertTrue(fo4_state._shard_values_equal(True, 1))
        self.assertTrue(fo4_state._shard_values_equal({"k": [True]}, {"k": [1]}))
        self.assertFalse(fo4_state._shard_values_equal([1], (1,)))
        # End-to-end 2D array range-slice design under --workers 2.
        sv_2d = (
            "module top(\n"
            "  input  logic sel,\n"
            "  input  logic [3:0] a, b, c, d,\n"
            "  output logic [7:0] y0, y1\n"
            ");\n"
            "  logic [1:0][7:0] arr;\n"
            "  always_comb begin\n"
            "    arr = '0;\n"
            "    arr[0][3:0] = sel ? a : b;\n"
            "    arr[0][7:4] = sel ? c : d;\n"
            "    arr[1][3:0] = sel ? d : a;\n"
            "    arr[1][7:4] = sel ? b : c;\n"
            "    y0 = arr[0];\n"
            "    y1 = arr[1];\n"
            "  end\n"
            "endmodule\n"
        )
        with tempfile.TemporaryDirectory(prefix="lde_a1c_w2_") as td:
            sv_path = os.path.join(td, "arr2d.sv")
            out_path = os.path.join(td, "out.json")
            with open(sv_path, "w", encoding="ascii", newline="\n") as fh:
                fh.write(sv_2d)
            doc_2d = json.loads(pyslang.syntax.SyntaxTree.fromText(sv_2d).root.to_json())
            lm_2d = {}
            fo4_state.reset_global_state()
            ast_extract.walk_json_for_assignments(doc_2d, lm_2d, [], {}, {})
            self.assertTrue(
                bool(fo4_state._PENDING_2D_RANGE_MERGES),
                "expected 2D range fixture to populate _PENDING_2D_RANGE_MERGES",
            )
            env = dict(os.environ)
            env["PYTHONDONTWRITEBYTECODE"] = "1"
            proc = subprocess.run(
                [sys.executable, "-B", os.path.join(SRC, "lde.py"),
                 "--top", "top", "--workers", "2", "--no-report",
                 "--format", "json", "-o", out_path, sv_path],
                cwd=ROOT, env=env, capture_output=True, text=True,
            )
            combined = proc.stdout + proc.stderr
            self.assertEqual(proc.returncode, 0, combined)
            self.assertNotIn("unmergeable", combined)
            self.assertNotIn("[ERROR] [WORKERS]", combined)

        # 2. BLOCKING-2: no dict() demotion on union/array SSA checkpoint or template binding.
        fo4_state.reset_global_state()
        chain_expr = "x"
        for i in range(18):
            chain_expr = f"({chain_expr} ^ 8'd{i})"
        sv_union = (
            "module top(input logic [7:0] x, output logic [7:0] y);\n"
            "  typedef union packed {\n"
            "    logic [7:0] raw;\n"
            "    logic [1:0][3:0] nib;\n"
            "  } u_t;\n"
            "  function automatic logic [7:0] inner(input logic [7:0] a);\n"
            f"    return {chain_expr.replace('x', 'a')};\n"
            "  endfunction\n"
            "  function automatic logic [7:0] outer(input logic [7:0] a);\n"
            "    u_t u;\n"
            "    u = inner(a);\n"
            "    return u.raw;\n"
            "  endfunction\n"
            "  assign y = outer(x);\n"
            "endmodule\n"
        )
        doc_u = json.loads(pyslang.syntax.SyntaxTree.fromText(sv_union).root.to_json())
        lm_u = {}
        fmap_u = {}
        ast_extract.walk_json_for_assignments(doc_u, lm_u, [], fmap_u, {})
        ast_inline.inline_calls_in_tree(lm_u["y"], fmap_u)
        legacy_hits = []
        seen_ids = set()
        stack = [lm_u.get("y")]
        while stack:
            cur = stack.pop()
            if isinstance(cur, synth_ir.AST_NODE_TYPES):
                if id(cur) in seen_ids:
                    continue
                seen_ids.add(id(cur))
                if type(cur) is dict and cur.get("kind") in synth_ir.SYNTH_CLASS_BY_KIND:
                    legacy_hits.append(cur.get("kind"))
                stack.extend(cur.values())
            elif isinstance(cur, list):
                stack.extend(cur)
        self.assertEqual(legacy_hits, [], f"Legacy synthetic dicts leaked: {legacy_hits}")

        # 3. BLOCKING-3: parallel_fork._extract_shallow_refs matches dict form on ArtificialMux.
        mux_refs = synth_ir.ArtificialMux(
            provenance=synth_ir.Provenance.COND_BRANCH,
            branches=["a_sig", "b_sig"],
            selects=["sel_sig"],
            branch_origins=["stmt"],
            operands=["a_sig", "b_sig"],
        )
        refs_typed = parallel_fork._extract_shallow_refs(mux_refs)
        refs_plain = parallel_fork._extract_shallow_refs(mux_refs.to_dict(recursive=True))
        self.assertEqual(refs_typed, refs_plain)
        self.assertIn("a_sig", refs_typed)
        self.assertIn("sel_sig", refs_typed)
        self.assertEqual(
            parallel_fork._extract_shallow_refs(mux),
            parallel_fork._extract_shallow_refs(mux.to_dict(recursive=True)),
        )

        # 4. BLOCKING-4: fo4_state census helpers traverse SynthNode bounds.
        fo4_state.reset_global_state()
        expr_sel = synth_ir.ArtificialExprSelect(
            provenance=synth_ir.Provenance.EXPR_SELECT,
            expr=_ident("top.u0.PARAM_W"),
            selectors=[_ident("0")],
        )
        bin_typed = {
            "kind": "BinaryExpression",
            "left": expr_sel,
            "right": _ident("top.u0.OTHER_P"),
        }
        bin_plain = {
            "kind": "BinaryExpression",
            "left": expr_sel.to_dict(recursive=True),
            "right": _ident("top.u0.OTHER_P"),
        }
        ids_t = fo4_state._census_ids_for_ref(bin_typed)
        ids_p = fo4_state._census_ids_for_ref(bin_plain)
        self.assertEqual(ids_t, ids_p)
        self.assertIn((None, "PARAM_W"), ids_t)
        bucket_t = {}
        bucket_p = {}
        fo4_state._census_record_ref_node(bucket_t, "part-select", "m", expr_sel, True)
        fo4_state._census_record_ref_node(bucket_p, "part-select", "m", expr_sel.to_dict(recursive=True), True)
        self.assertEqual(bucket_t, bucket_p)
        self.assertIn(("m", "PARAM_W"), bucket_t)

        # 5. NIT-1/NIT-2/NIT-5: pickle protocols 0..5, rename deep_lists, with_fields edge cases.
        for kind, cls in synth_ir.SYNTH_CLASS_BY_KIND.items():
            inst = cls(provenance=synth_ir.Provenance.COMPAT_DICT)
            first_k, _first_s = cls._PRIMARY[0]
            inst[first_k] = "p_val"
            for proto in range(pickle.HIGHEST_PROTOCOL + 1):
                rt = pickle.loads(pickle.dumps(inst, protocol=proto))
                self.assertIs(type(rt), cls, (kind, proto))
                self.assertIs(rt.provenance, synth_ir.Provenance.COMPAT_DICT, (kind, proto))
                self.assertEqual(rt.items(), inst.items(), (kind, proto))
        mux_ren = mux.rename(lambda n: n)
        self.assertIsNot(mux_ren.branch_origins, mux.branch_origins)
        self.assertEqual(mux_ren.branch_origins, mux.branch_origins)
        same_k = synth_ir.with_fields(mux, {"kind": "ArtificialMux"})
        self.assertIsInstance(same_k, synth_ir.ArtificialMux)
        with self.assertRaises(KeyError):
            synth_ir.with_fields(mux, {"deep_lists": True})

        fo4_state.reset_global_state()


    def test_07_keep1_slot_table_insertion_order_and_k3_repro(self):
        # Mutation caught: reverting SynthNode._order insertion-order tracking
        # (A1c-KEEP-1), changing any class's declared slot set or order (e.g.
        # dropping __array_dims from ArtificialCoverMax), miscomputing a bitmask
        # in any specialized get() fast path, reordering ArtificialPopcount
        # fields, or regressing k3.sv [SEL-MISS] printed key order.
        import pickle
        import subprocess
        import tempfile
        import fo4_state
        import synth_ir

        meta_keys = (
            "__capped",
            "__decl_width",
            "__decl_type",
            "__decl_is_union",
            "__decl_dims",
            "__decl_elem_type",
            "__decl_signed",
            "__uninit_decl",
            "__w31lp",
            "__w31um",
            "__snap_frozen",
            "__orig_src",
            "__folded_sym",
            "__compound_op",
            "__concat_lhs",
            "__multi_write",
        )
        expected_table = (
            (synth_ir.ArtificialPopcount, ("operands", "acc_op", "lhs_ref", "no_csa", "serial_acc", "guard_conds") + meta_keys),
            (synth_ir.PortCrossing, ("port_name", "expr") + meta_keys),
            (synth_ir.InlinedStructReturn, ("base", "fields", "base_expr") + meta_keys),
            (synth_ir.ArtificialExprSelect, ("expr", "selectors", "slot_tag", "__mux_width", "__array_dims") + meta_keys),
            (synth_ir.ArtificialExprMember, ("expr", "member_tag", "selectors", "__mux_width", "__array_dims") + meta_keys),
            (synth_ir.ArtificialDynWriteSel, ("expr", "selectors", "target_base", "__mux_width", "__dyn_elem_decode") + meta_keys),
            (synth_ir.ArtificialCoverMax, ("arms", "loop_conds", "slot_tag", "__mux_width", "__array_dims") + meta_keys),
            (synth_ir.ArtificialMux, (
                "branches", "selects", "branch_origins", "is_case", "case_qualifier",
                "compound_op", "operands", "__opt_implicit_hold", "__opt_hold_parent",
                "__opt_is_hold_parent", "__seq_non_else", "__loop_jump_conds",
                "__no_csa", "__serial_acc", "__reassigned_select", "__key",
                "__trace_key", "__trace_mod", "__trace_psig", "__mux_width",
                "__array_dims",
            ) + meta_keys),
            (synth_ir.ArtificialTag, ("text",) + meta_keys),
            (synth_ir.ArtificialSsaBind, ("slot_tag", "expr") + meta_keys),
            (synth_ir.ArtificialSsaSlot, ("slot_tag",) + meta_keys),
            (synth_ir.ArtificialSeqGraph, ("bindings", "result", "__mux_width", "__array_dims") + meta_keys),
        )
        self.assertEqual(
            {cls.kind for cls, _ks in expected_table},
            set(synth_ir.SYNTH_CLASS_BY_KIND.keys()),
        )

        # 1. Exact slot set/order table + specialized get() exhaustive set/unset check.
        sentinel = object()
        for cls, exp_keys in expected_table:
            self.assertEqual(tuple(cls._FIELD_MAP.keys()), exp_keys, cls.__name__)
            empty = cls(provenance=synth_ir.Provenance.UNKNOWN)
            self.assertEqual(empty.get("kind", sentinel), cls.kind, cls.__name__)
            self.assertIs(empty.get("__unknown_key", sentinel), sentinel, cls.__name__)
            for k in exp_keys:
                self.assertIs(empty.get(k, sentinel), sentinel, (cls.__name__, k))
                self.assertNotIn(k, empty, (cls.__name__, k))
                val = f"v_{k}"
                inst = cls(provenance=synth_ir.Provenance.UNKNOWN)
                inst[k] = val
                self.assertEqual(inst.get(k, sentinel), val, (cls.__name__, k))
                self.assertIn(k, inst, (cls.__name__, k))
                self.assertEqual(inst[k], val, (cls.__name__, k))
                self.assertEqual(list(inst.keys()), ["kind", k], (cls.__name__, k))
                self.assertIs(inst.get("__unknown_key", sentinel), sentinel, (cls.__name__, k))
                for other in exp_keys:
                    if other != k:
                        self.assertIs(inst.get(other, sentinel), sentinel, (cls.__name__, k, other))
                        self.assertNotIn(other, inst, (cls.__name__, k, other))

        # 2. Late-stamped keys preserve insertion order on ArtificialExprSelect & ArtificialCoverMax.
        es = synth_ir.ArtificialExprSelect(
            provenance=synth_ir.Provenance.EXPR_SELECT,
            expr=_ident("v"),
            selectors=[_ident("idx")],
        )
        es["__decl_width"] = 8
        es["__mux_width"] = 3
        es["__array_dims"] = (4,)
        exp_es = ["kind", "expr", "selectors", "__decl_width", "__mux_width", "__array_dims"]
        self.assertEqual(list(es.keys()), exp_es)
        self.assertEqual(list(iter(es)), exp_es)
        self.assertEqual([k for k, _v in es.items()], exp_es)
        self.assertEqual(es.values(), ["ArtificialExprSelect", es["expr"], es["selectors"], 8, 3, (4,)])

        # _SlotProp descriptor assignment and deletion keep _order synchronized.
        es.orig_src = "p0"
        self.assertEqual(list(es.keys()), exp_es + ["__orig_src"])
        self.assertEqual(es.orig_src, "p0")
        del es.orig_src
        self.assertEqual(list(es.keys()), exp_es)
        self.assertIs(es.orig_src, synth_ir._UNSET)

        cm = synth_ir.ArtificialCoverMax(
            provenance=synth_ir.Provenance.COVER_SUBKEYS,
            arms=[_ident("a")],
        )
        cm["__decl_width"] = 4
        cm["__mux_width"] = 4
        cm["__array_dims"] = (2,)
        self.assertEqual(
            list(cm.keys()),
            ["kind", "arms", "__decl_width", "__mux_width", "__array_dims"],
        )

        # Overwrite keeps position; del/pop + re-insert moves to end; unfreeze_copy drops __snap_frozen only.
        es["__decl_width"] = 16
        self.assertEqual(list(es.keys()), exp_es)
        del es["__decl_width"]
        es["__decl_width"] = 32
        self.assertEqual(
            list(es.keys()),
            ["kind", "expr", "selectors", "__mux_width", "__array_dims", "__decl_width"],
        )
        popped = es.pop("__mux_width")
        self.assertEqual(popped, 3)
        es["__mux_width"] = 5
        self.assertEqual(
            list(es.keys()),
            ["kind", "expr", "selectors", "__array_dims", "__decl_width", "__mux_width"],
        )

        mux = synth_ir.ArtificialMux(
            provenance=synth_ir.Provenance.COND_BRANCH,
            branches=[_ident("a")],
            selects=[_ident("s")],
        )
        mux["__decl_width"] = 8
        mux["__snap_frozen"] = True
        mux["__mux_width"] = 8
        mux_uf = mux.unfreeze_copy()
        self.assertEqual(
            list(mux_uf.keys()),
            ["kind", "branches", "selects", "__decl_width", "__mux_width"],
        )

        # copy, deep_lists, overrides, deepcopy, pickle 0..5, shard codec, from_dict/to_dict preserve order.
        for dup in (
            es.copy(),
            es.copy(deep_lists=True),
            copy.deepcopy(es),
            fo4_state._shard_dec(fo4_state._shard_enc(es)),
            synth_ir.from_dict(es.to_dict()),
        ):
            self.assertEqual(list(dup.keys()), list(es.keys()))
        es_ov = es.copy(__orig_src="src0", __decl_width=64)
        self.assertEqual(list(es_ov.keys()), list(es.keys()) + ["__orig_src"])
        for proto in range(pickle.HIGHEST_PROTOCOL + 1):
            rt = pickle.loads(pickle.dumps(es, protocol=proto))
            self.assertEqual(list(rt.keys()), list(es.keys()), proto)

        # ArtificialPopcount preserves constructor literal insertion order.
        pop_dw = synth_ir.ArtificialPopcount(
            provenance=synth_ir.Provenance.ACC_REMODEL,
            operands=[_ident("a")],
            acc_op="+",
            lhs_ref=_ident("s"),
        )
        self.assertEqual(list(pop_dw.keys()), ["kind", "operands", "acc_op", "lhs_ref"])
        pop_aw = synth_ir.ArtificialPopcount(
            provenance=synth_ir.Provenance.LOOP_POPCOUNT,
            lhs_ref=_ident("s"),
            operands=[_ident("a")],
        )
        self.assertEqual(list(pop_aw.keys()), ["kind", "lhs_ref", "operands"])

        # A1c-NOTE-7 / A1c-NOTE-8: update()/with_fields(), setdefault(), repr(),
        # assignment to _UNSET, and explicit 63-slot ValueError guard (even under -O).
        es_upd = synth_ir.ArtificialExprSelect(
            provenance=synth_ir.Provenance.EXPR_SELECT,
            expr=_ident("u"),
            selectors=[_ident("i")],
        )
        es_upd.update({"__decl_width": 8, "__mux_width": 3, "__array_dims": (2,)})
        self.assertEqual(
            list(es_upd.keys()),
            ["kind", "expr", "selectors", "__decl_width", "__mux_width", "__array_dims"],
        )
        es_wf = synth_ir.with_fields(
            synth_ir.ArtificialExprSelect(
                provenance=synth_ir.Provenance.EXPR_SELECT,
                expr=_ident("u"),
                selectors=[_ident("i")],
            ),
            {"__decl_width": 8, "__mux_width": 3, "__array_dims": (2,)},
        )
        self.assertEqual(
            list(es_wf.keys()),
            ["kind", "expr", "selectors", "__decl_width", "__mux_width", "__array_dims"],
        )
        es_sd = synth_ir.ArtificialExprSelect(
            provenance=synth_ir.Provenance.EXPR_SELECT,
            expr=_ident("s"),
            selectors=[_ident("j")],
        )
        self.assertEqual(es_sd.setdefault("__decl_width", 8), 8)
        self.assertEqual(es_sd.setdefault("__mux_width", 4), 4)
        self.assertEqual(es_sd.setdefault("__decl_width", 99), 8)
        self.assertEqual(
            list(es_sd.keys()),
            ["kind", "expr", "selectors", "__decl_width", "__mux_width"],
        )
        es_rep = repr(es_upd)
        self.assertLess(es_rep.index("__decl_width="), es_rep.index("__mux_width="))
        self.assertLess(es_rep.index("__mux_width="), es_rep.index("__array_dims="))
        es_upd["__decl_width"] = synth_ir._UNSET
        self.assertNotIn("__decl_width", es_upd)
        self.assertEqual(
            list(es_upd.keys()),
            ["kind", "expr", "selectors", "__mux_width", "__array_dims"],
        )
        es_upd["__decl_width"] = 16
        self.assertEqual(
            list(es_upd.keys()),
            ["kind", "expr", "selectors", "__mux_width", "__array_dims", "__decl_width"],
        )
        # 63-slot limit (A1d-NOTE-5): 47 primary + 16 meta = 63 accepted;
        # 48 primary + 16 meta = 64 must raise ValueError even under -O.
        n_meta = len(synth_ir._META_ITEMS)
        self.assertEqual(n_meta, 16)
        ok_primary = tuple((f"f{i}", f"f{i}") for i in range(63 - n_meta))
        cls63 = type(
            "_Exact63Slots",
            (synth_ir.SynthNode,),
            {
                "kind": "_Exact63Slots",
                "_PRIMARY": ok_primary,
                "__slots__": synth_ir._raw_slots(ok_primary),
            },
        )
        inst63 = cls63(provenance=synth_ir.Provenance.UNKNOWN, f0="a", f46="b")
        self.assertEqual(inst63["f46"], "b")
        self.assertEqual(list(inst63.keys()), ["kind", "f0", "f46"])
        inst63["f46"] = "c"
        self.assertEqual(inst63.f46, "c")

        many_primary = tuple((f"f{i}", f"f{i}") for i in range(64 - n_meta))
        with self.assertRaises(ValueError):
            type(
                "_TooManySlots64",
                (synth_ir.SynthNode,),
                {
                    "kind": "_TooManySlots64",
                    "_PRIMARY": many_primary,
                    "__slots__": synth_ir._raw_slots(many_primary),
                },
            )
        opt_probe = (
            "import sys; sys.path.insert(0, %r); import synth_ir\n"
            "p = tuple((f'f{i}', f'f{i}') for i in range(64 - len(synth_ir._META_ITEMS)))\n"
            "try:\n"
            "    type('_TooManyOpt64', (synth_ir.SynthNode,), {'kind': '_TooManyOpt64', '_PRIMARY': p, '__slots__': synth_ir._raw_slots(p)})\n"
            "except ValueError:\n"
            "    sys.exit(0)\n"
            "sys.exit(1)\n"
        ) % (SRC,)
        opt_env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
        opt_res = subprocess.run(
            [sys.executable, "-O", "-B", "-c", opt_probe],
            cwd=ROOT, env=opt_env, capture_output=True, text=True,
        )
        self.assertEqual(opt_res.returncode, 0, opt_res.stdout + opt_res.stderr)

        # 3. End-to-end k3.sv repro from PR #6 Round 1 review (8298726612).
        k3_sv = (
            "module top(input logic [7:0] a, input logic [1:0] s, input logic [2:0] p0, p1, output logic y);\n"
            "  function automatic logic f(input logic [7:0] v, input logic [1:0] t, input logic [2:0] q0, q1);\n"
            "    logic [3:0][2:0] lut;\n"
            "    lut[0] = q0; lut[1] = q1; lut[2] = q0 ^ q1; lut[3] = q0;\n"
            "    f = v[lut[t]];\n"
            "  endfunction\n"
            "  assign y = f(a, s, p0, p1);\n"
            "endmodule\n"
        )
        with tempfile.TemporaryDirectory(prefix="lde_a1c_k3_") as td:
            sv_path = os.path.join(td, "k3.sv")
            out_path = os.path.join(td, "o.json")
            with open(sv_path, "w", encoding="ascii", newline="\n") as fh:
                fh.write(k3_sv)
            env = dict(os.environ)
            env["PYTHONDONTWRITEBYTECODE"] = "1"
            proc = subprocess.run(
                [sys.executable, "-B", os.path.join(SRC, "lde.py"),
                 "-v", "--no-report", "--top", "top", "--max-paths", "100000",
                 "--format", "json", "-o", out_path, sv_path],
                cwd=ROOT, env=env, capture_output=True, text=True,
            )
            combined = proc.stdout + proc.stderr
            self.assertEqual(proc.returncode, 0, combined)
            sel_lines = [ln for ln in combined.splitlines() if "[SEL-MISS]" in ln]
            exp_needle = "kind='ArtificialExprSelect' keys=['kind', 'expr', 'selectors', '__decl_width', '__mux_width', '__array_dims']"
            es_lines = [ln for ln in sel_lines if "ArtificialExprSelect" in ln]
            self.assertEqual(len(es_lines), 3, sel_lines)
            for ln in es_lines:
                self.assertIn(exp_needle, ln, ln)


if __name__ == "__main__":
    unittest.main(verbosity=2)
