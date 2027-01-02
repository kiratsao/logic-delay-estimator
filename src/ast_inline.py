"""Move-only split from src/ast_extract.py (Wave A1a)."""

import logging
import copy
import fo4_state
import synth_ir
import ast_decl
import ast_loops
import ast_subst
from utils import (
    _canonical_ast, _psig_warn_once, extract_signals, extract_single_name, get_text_safe,
)
from const_eval import _eval_const_int, _extract_invocation_args, _extract_sys_name

def _call_may_mutate_arg_bases(inv_node, func_map=None):
    """Return base ident names from call args when a call may mutate caller locals."""
    left = inv_node.get("left")
    sys_nm = _extract_sys_name(left)
    if sys_nm:
        if sys_nm == "$cast":
            args = _extract_invocation_args(inv_node)
            if args:
                a0 = args[0].get("expr") if isinstance(args[0], synth_ir.AST_NODE_TYPES) and args[0].get("kind") == "NamedArgument" else args[0]
                return ast_loops._collect_all_idents(a0) if isinstance(a0, synth_ir.AST_NODE_TYPES) else set()
        return set()
    if func_map is not None and isinstance(left, synth_ir.AST_NODE_TYPES) and left.get("kind") == "IdentifierName":
        fname = _extract_call_fname(inv_node)
        frec = func_map.get(fname) if fname else None
        if frec is not None and not frec.get("has_mut_port", True):
            return set()
    out = set()
    for _arg in _extract_invocation_args(inv_node):
        if isinstance(_arg, synth_ir.AST_NODE_TYPES) and _arg.get("kind") == "NamedArgument":
            _arg = _arg.get("expr")
        if isinstance(_arg, synth_ir.AST_NODE_TYPES):
            out.update(ast_loops._collect_all_idents(_arg))
    return out


def _poison_modified_scalars(node, scalar_env, func_map=None):
    """Mark any tracked scalar modified inside an unresolvable branch as None (fail-closed)."""
    if (not scalar_env or node is None
            or not any(isinstance(v, int) and not isinstance(v, bool) for v in scalar_env.values())):
        return
    stack = [node]
    while stack:
        cur = stack.pop()
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            k = cur.get("kind", "")
            if k in ast_subst._SUBST_LEAF_KINDS or "text" in cur:
                continue
            if k in ast_subst._CONST_FOR_INC_DEC_KINDS:
                base_nm = ast_subst._scalar_base_name(extract_single_name(cur.get("operand")))
                if base_nm in scalar_env:
                    scalar_env[base_nm] = None
            elif (k in ("AssignmentExpression", "NonblockingAssignmentExpression")
                  or k in ast_subst._COMPOUND_ASSIGN_OPS):
                for base_nm in ast_subst._lhs_written_bases(cur.get("left")):
                    if base_nm in scalar_env:
                        scalar_env[base_nm] = None
            elif k == "InvocationExpression":
                for base_nm in _call_may_mutate_arg_bases(cur, func_map):
                    if base_nm in scalar_env:
                        scalar_env[base_nm] = None
            for kk, v in cur.items():
                if kk not in ast_subst._POISON_SKIP_KEYS and isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(v)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)


def _collect_proc_written_bases(node, func_map=None):
    """Collect base names written by assignment/compound/inc-dec/mutating calls in `node`."""
    out = set()
    stack = [node]
    while stack:
        cur = stack.pop()
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            k = cur.get("kind", "")
            if k in ast_subst._SUBST_LEAF_KINDS or "text" in cur:
                continue
            if k in ast_subst._CONST_FOR_INC_DEC_KINDS:
                bn = ast_subst._scalar_base_name(extract_single_name(cur.get("operand")))
                if bn:
                    out.add(bn)
            elif (k in ("AssignmentExpression", "NonblockingAssignmentExpression")
                  or k in ast_subst._COMPOUND_ASSIGN_OPS):
                for bn in ast_subst._lhs_written_bases(cur.get("left")):
                    out.add(bn)
            elif k == "InvocationExpression":
                out.update(_call_may_mutate_arg_bases(cur, func_map))
            for kk, v in cur.items():
                if kk not in ast_subst._POISON_SKIP_KEYS and isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(v)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
    return out


def _poison_proc_const(node, proc_const, func_map=None):
    """Mark all base names written inside `node` as unknown (None) in `proc_const`."""
    if proc_const is None or node is None:
        return
    for bn in _collect_proc_written_bases(node, func_map=func_map):
        proc_const[bn] = None


def _while_fb_counter_vars(lbody, wcond, break_conds, wlv, pre_snap, const_map,
                           step_stmts=None, init_const_names=None):
    """Return const-seeded condition/break/selector vars written only by pure constant steps in `lbody`/`step_stmts`."""
    _scan_roots = [lbody] + list(step_stmts or ())
    cands = set()
    if wlv:
        cands.add(wlv)
    if isinstance(wcond, synth_ir.AST_NODE_TYPES):
        cands.update(ast_loops._collect_all_idents(wcond))
    for bc in (break_conds or ()):
        if isinstance(bc, synth_ir.AST_NODE_TYPES):
            cands.update(ast_loops._collect_all_idents(bc))
    for _sr in _scan_roots:
        cands.update(ast_loops._collect_selector_idents(_sr))
    def _seed_is_const_int(seed):
        if not isinstance(seed, synth_ir.AST_NODE_TYPES):
            return False
        if _eval_const_int(seed, const_map) is not None:
            return True
        if seed.get("kind") == "ArtificialMux":
            brs = seed.get("branches") or ()
            return bool(brs) and all(
                isinstance(b, synth_ir.AST_NODE_TYPES) and _eval_const_int(b, const_map) is not None
                for b in brs
            )
        return False

    counters = set()
    for v in cands:
        seed = pre_snap.get(v)
        _has_const_seed = (
            _seed_is_const_int(seed)
            or (init_const_names is not None and v in init_const_names)
        )
        if not _has_const_seed:
            continue
        step_hits = 0
        bad_write = False
        stack = list(_scan_roots)
        seen = set()
        while stack and not bad_write:
            cur = stack.pop()
            if isinstance(cur, list):
                for it in cur:
                    if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                        stack.append(it)
                continue
            if not isinstance(cur, synth_ir.AST_NODE_TYPES):
                continue
            cid = id(cur)
            if cid in seen:
                continue
            seen.add(cid)
            ck = cur.get("kind", "")
            if ck == "FunctionDeclaration":
                continue
            is_write_node = (
                ck in ("AssignmentExpression", "NonblockingAssignmentExpression")
                or ck in ast_subst._COMPOUND_ASSIGN_OPS
                or ck in ("PostincrementExpression", "UnaryPreincrementExpression",
                          "PostdecrementExpression", "UnaryPredecrementExpression")
            )
            if is_write_node and ast_loops._stmt_writes_var(cur, v):
                if ck == "NonblockingAssignmentExpression":
                    bad_write = True
                    break
                if ast_loops._extract_while_step(cur, v, const_map) is None:
                    bad_write = True
                    break
                step_hits += 1
                continue
            for kk, vv in cur.items():
                if kk not in ("trivia", "operatorToken", "identifier", "literal") and isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(vv)
        if not bad_write and step_hits >= 1:
            counters.add(v)
    if counters:
        written = set()
        for _sr in _scan_roots:
            written.update(_collect_proc_written_bases(_sr))
        if written and written <= counters:
            return set()
    return counters


def _negate_any_guard(guards, dag_budget=None, ssa_bindings=None,
                      nonfold_ids=None, no_inv_ids=None):
    """Return !(g0 || g1 || ...) checkpointed into ssa_bindings, or None if guards is empty."""
    if not guards:
        return None
    acc = guards[0]
    for g in guards[1:]:
        acc = {
            "kind": "BinaryExpression",
            "left": acc,
            "operatorToken": {"kind": "Punct", "text": "||"},
            "right": g,
        }
        if dag_budget is not None and dag_budget[2] is None:
            _dag_budget_account(acc, dag_budget)
    node = {"kind": "UnaryLogicalNotExpression", "operand": acc}
    if dag_budget is not None and dag_budget[2] is None:
        _dag_budget_account(node, dag_budget)
    return _maybe_checkpoint_ssa(
        node, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
    )


def _combine_jump_guard(outer_p, inner_p, dag_budget=None, ssa_bindings=None,
                        nonfold_ids=None, no_inv_ids=None):
    """Combine outer branch predicate with inner jump exit guard."""
    node = {
        "kind": "BinaryExpression",
        "left": outer_p,
        "operatorToken": {"kind": "Punct", "text": "&&"},
        "right": inner_p,
    }
    if dag_budget is not None and dag_budget[2] is None:
        _dag_budget_account(node, dag_budget)
    return _maybe_checkpoint_ssa(
        node, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
    )


def _mux_jump_snaps(cur_vars, exits, skip_names, lhs_bases, decl_meta=None,
                    dag_budget=None, ssa_bindings=None, nonfold_ids=None, no_inv_ids=None):
    """Overlay guarded (guard_expr, snap_vars) jump snapshots onto cur_vars in reverse priority order."""
    zero = {"kind": "IntegerLiteralExpression",
            "literal": {"kind": "IntegerLiteral", "text": "0"}}
    for guard_expr, snap_vars in reversed(exits):
        cand_keys = set()
        for nm, sv in snap_vars.items():
            if nm in skip_names:
                continue
            if lhs_bases is not None and nm.split("[", 1)[0].split(".", 1)[0] not in lhs_bases:
                continue
            if cur_vars.get(nm) is not sv:
                cand_keys.add(nm)
        for nm in cur_vars:
            if nm in skip_names or nm in snap_vars:
                continue
            if lhs_bases is not None and nm.split("[", 1)[0].split(".", 1)[0] not in lhs_bases:
                continue
            cand_keys.add(nm)
        for nm in sorted(cand_keys):
            s_val = snap_vars.get(nm, zero)
            c_val = cur_vars.get(nm, zero)
            if s_val is c_val:
                continue
            cond_node = {
                "kind": "ConditionalExpression",
                "predicate": guard_expr,
                "left": s_val,
                "right": c_val,
            }
            if decl_meta is not None and nm in decl_meta:
                cond_node = ast_subst._stamp_decl_meta_on_node(
                    cond_node, decl_meta[nm],
                    nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, dag_budget=dag_budget,
                )
            if dag_budget is not None and dag_budget[2] is None and _dag_budget_account(cond_node, dag_budget):
                _dag_budget_trip(dag_budget, nm, [nm], cur_vars, nonfold_ids, no_inv_ids)
            if dag_budget is not None and dag_budget[2] is not None:
                return False
            cur_vars[nm] = _maybe_checkpoint_ssa(
                cond_node, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
            )
    return True


def _apply_inline_iter_jumps(cur_vars, iter_jctx, all_brk_exits, skip_names, decl_meta,
                             dag_budget, ssa_bindings, nonfold_ids, no_inv_ids):
    """Apply per-iteration break/continue exits for exact-unrolled loops.

    Returns (ok, stop_loop).
    """
    cont_exits = iter_jctx["cont"]
    brk_exits = iter_jctx["brk"]
    stopped = iter_jctx["stopped"]
    stop_emitted = bool(iter_jctx.get("stop_emitted"))
    if stopped == "brk":
        if cont_exits:
            all_brk_exits.extend(brk_exits)
            cur_vars.clear()
            cur_vars.update(cont_exits[-1][1])
            if len(cont_exits) > 1:
                if not _mux_jump_snaps(
                    cur_vars, cont_exits[:-1], skip_names, None,
                    decl_meta=decl_meta, dag_budget=dag_budget,
                    ssa_bindings=ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                ):
                    return False, False
            return True, False
        if stop_emitted and brk_exits:
            cur_vars.clear()
            cur_vars.update(brk_exits[-1][1])
            all_brk_exits.extend(brk_exits[:-1])
        else:
            all_brk_exits.extend(brk_exits)
        return True, True
    if brk_exits:
        all_brk_exits.extend(brk_exits)
    if stopped == "cont" and stop_emitted and cont_exits:
        cur_vars.clear()
        cur_vars.update(cont_exits[-1][1])
        if len(cont_exits) > 1:
            if not _mux_jump_snaps(
                cur_vars, cont_exits[:-1], skip_names, None,
                decl_meta=decl_meta, dag_budget=dag_budget,
                ssa_bindings=ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
            ):
                return False, False
    elif cont_exits:
        if not _mux_jump_snaps(
            cur_vars, cont_exits, skip_names, None,
            decl_meta=decl_meta, dag_budget=dag_budget,
            ssa_bindings=ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
        ):
            return False, False
    return True, False


def _unroll_while_via_ssa(iter_stmts, local_map, active_conds, func_map, const_map,
                          param_types, unroll_const_map, fn_const_map, fn_param_types,
                          fn_unroll_const_map, body_decls, loop_var=None,
                          wrap_conds=None, force_overwrite_scalars=False,
                          extra_skip_names=None, step_stmts=None):
    """Unroll bounded while/do-while/repeat iterations via _process_stmt_inline + _wrap_ssa_graph.

    Returns True on success, or False to fail closed to the multi-driver loop walker.
    """
    if not iter_stmts:
        return True
    _skip_names = set(body_decls or ())
    if loop_var:
        _skip_names.add(loop_var)
    if extra_skip_names:
        _skip_names.update(extra_skip_names)
    _all_stmts = list(iter_stmts) + list(step_stmts or ())
    _lhs_bases = {
        _nm.split("[", 1)[0].split(".", 1)[0]
        for _s in _all_stmts
        for _nm in ast_loops._loop_body_lhs_names(_s)
    }
    for _s in _all_stmts:
        _lhs_bases.update(_collect_proc_written_bases(_s))
    _lhs_bases -= _skip_names
    _scope = [dict(const_map or {}), dict(param_types or {}), unroll_const_map]
    _size_memo = {}
    _nonfold_ids = {}
    _no_inv_ids = {}
    _nonconst_memo = {}
    _dag_budget = _make_dag_budget()
    _ssa_bindings = []
    _decl_meta = ast_loops._while_ssa_decl_meta(_lhs_bases)
    _trivial_seed_kinds = (
        "IdentifierName", "IntegerLiteralExpression", "IntegerVectorExpression", "ArtificialSsaSlot",
    )
    ssa_vars = {}
    _init_slots = {}
    seeded_scalars = set()
    _snap_memo = {}
    for _k, _v in local_map.items():
        if not isinstance(_v, synth_ir.AST_NODE_TYPES) or _k in _skip_names or _v.get("__uninit_decl"):
            continue
        if _k.split("[", 1)[0].split(".", 1)[0] in _lhs_bases:
            _sv = ast_loops._snapshot_mux_for_ssa(_v, _snap_memo)
            if _sv.get("kind", "") not in _trivial_seed_kinds:
                fo4_state._SSA_NEXT_ID[0] += 1
                _sid = f"s{fo4_state._SSA_NEXT_ID[0]}"
                _bind_rec = ast_subst._copy_dunders(_sv, synth_ir.ArtificialSsaBind(
                    provenance=synth_ir.Provenance.SSA_CHECKPOINT,
                    slot_tag=synth_ir.ArtificialTag(
                        provenance=synth_ir.Provenance.SYNTH_TAG,
                        text=_sid,
                    ),
                    expr=_sv,
                ))
                _ssa_bindings.append(_bind_rec)
                _slot = ast_subst._copy_dunders(_sv, synth_ir.ArtificialSsaSlot(
                    provenance=synth_ir.Provenance.SSA_CHECKPOINT,
                    slot_tag=synth_ir.ArtificialTag(
                        provenance=synth_ir.Provenance.SYNTH_TAG,
                        text=_sid,
                    ),
                ))
                _nonfold_ids[id(_slot)] = _slot
                _no_inv_ids[id(_slot)] = _slot
                _dag_budget[4][id(_slot)] = (_slot, 0, 0)
                ssa_vars[_k] = _slot
                _init_slots[_k] = _slot
            else:
                ssa_vars[_k] = _sv
                _init_slots[_k] = _sv
            if not active_conds and fo4_state._COND_ELSE_DEPTH[0] == 0 and "[" not in _k and "." not in _k:
                seeded_scalars.add(_k)
    _before_ids = {_k: id(_v) for _k, _v in ssa_vars.items()}
    _all_brk_exits = []
    for _istmt in iter_stmts:
        _folded = ast_subst._fold_const_selects(_istmt, _scope[0], _scope[1])
        _iter_jctx = {"cont": [], "brk": [], "stopped": None}
        _process_stmt_inline(
            _folded, ssa_vars, func_map, depth=1,
            fn_const_map=fn_const_map, fn_param_types=fn_param_types,
            fn_unroll_const_map=fn_unroll_const_map, scope=_scope,
            size_memo=_size_memo, nonfold_ids=_nonfold_ids,
            no_inv_ids=_no_inv_ids, nonconst_memo=_nonconst_memo,
            dag_budget=_dag_budget, ssa_bindings=_ssa_bindings,
            decl_meta=_decl_meta, jump_ctx=_iter_jctx,
        )
        if _dag_budget[2] is not None:
            return False
        if _iter_jctx["stopped"] == "brk" and _iter_jctx["cont"]:
            return False
        if _iter_jctx["cont"]:
            if not _mux_jump_snaps(
                ssa_vars, _iter_jctx["cont"], _skip_names, _lhs_bases,
                decl_meta=_decl_meta, dag_budget=_dag_budget,
                ssa_bindings=_ssa_bindings, nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids,
            ):
                return False
        if _iter_jctx["brk"]:
            _all_brk_exits.extend(_iter_jctx["brk"])
        if _iter_jctx["stopped"] == "brk":
            break
        if step_stmts:
            for _ss in step_stmts:
                _process_stmt_inline(
                    ast_subst._fold_const_selects(_ss, _scope[0], _scope[1]), ssa_vars, func_map, depth=1,
                    fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                    fn_unroll_const_map=fn_unroll_const_map, scope=_scope,
                    size_memo=_size_memo, nonfold_ids=_nonfold_ids,
                    no_inv_ids=_no_inv_ids, nonconst_memo=_nonconst_memo,
                    dag_budget=_dag_budget, ssa_bindings=_ssa_bindings,
                    decl_meta=_decl_meta, jump_ctx=None,
                )
                if _dag_budget[2] is not None:
                    return False
    if _all_brk_exits:
        if not _mux_jump_snaps(
            ssa_vars, _all_brk_exits, _skip_names, _lhs_bases,
            decl_meta=_decl_meta, dag_budget=_dag_budget,
            ssa_bindings=_ssa_bindings, nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids,
        ):
            return False
    _changed = [
        (_k, _v) for _k, _v in ssa_vars.items()
        if (isinstance(_v, synth_ir.AST_NODE_TYPES)
            and id(_v) != _before_ids.get(_k)
            and _k not in _skip_names
            and not _v.get("__uninit_decl"))
    ]
    if not _changed:
        return False
    _slot_memo = {}
    for _k, _v in _changed:
        _res_v = _v
        if wrap_conds and _k in _init_slots:
            _init_v = _init_slots[_k]
            for _wc in wrap_conds:
                _res_v = {
                    "kind": "ConditionalExpression",
                    "predicate": _wc,
                    "left": _res_v,
                    "right": _init_v,
                }
                if _k in _decl_meta:
                    _res_v = ast_subst._stamp_decl_meta_on_node(
                        _res_v, _decl_meta[_k],
                        nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids, dag_budget=_dag_budget,
                    )
                _res_v = _maybe_checkpoint_ssa(
                    _res_v, _dag_budget, _ssa_bindings,
                    nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids,
                )
        _wrapped = _wrap_ssa_graph(_res_v, _ssa_bindings, _slot_memo=_slot_memo)
        if isinstance(_wrapped, synth_ir.AST_NODE_TYPES) and _wrapped.get("kind") == "ArtificialSeqGraph":
            _wrapped["__snap_frozen"] = True
        _prev_v = local_map.get(_k)
        _mark_mw = (
            fo4_state._FOR_LOOP_DEPTH[0] > 0
            or (isinstance(_prev_v, synth_ir.AST_NODE_TYPES) and not _prev_v.get("__uninit_decl"))
        )
        _store_v = (
            synth_ir.with_fields(_wrapped, {"__multi_write": True})
            if (_mark_mw and isinstance(_wrapped, synth_ir.AST_NODE_TYPES))
            else _wrapped
        )
        if (force_overwrite_scalars and fo4_state._COND_ELSE_DEPTH[0] == 0
                and "[" not in _k and "." not in _k
                and _k in _init_slots and not ast_subst._is_loop_local_name(_k)):
            ast_subst._mark_proc_dirty(_k)
            local_map[_k] = _store_v
        elif (not active_conds and fo4_state._COND_ELSE_DEPTH[0] == 0
                and _k in seeded_scalars and not ast_subst._is_loop_local_name(_k)):
            ast_subst._mark_proc_dirty(_k)
            local_map[_k] = _store_v
        else:
            ast_subst.register_assignment(_k, _wrapped, local_map, wrap_conds if (wrap_conds and _k not in _init_slots) else active_conds)
    return True


_FN_INLINE_DAG_CAP = 32768


_FN_INLINE_DAG_DEPTH_CAP = 384


_FN_INLINE_CALL_CAP = 512


_SSA_CHUNK_DEPTH = 48


_SSA_RAW_DEPTH = 1536


_DAG_DEPTH_SKIP_KEYS = frozenset((
    "trivia", "operatorToken", "identifier", "literal",
    "openBrace", "closeBrace", "comma", "member_tag", "slot_tag",
))


def _make_dag_budget(cap=_FN_INLINE_DAG_CAP, depth_cap=_FN_INLINE_DAG_DEPTH_CAP):
    """Per-inline DAG budget: [seen_dicts, seen_lists, cons_mode, cap, depth_memo, depth_cap, trip_info, call_cnt, is_loop, inner_trips]."""
    return [{}, set(), None, cap, {}, depth_cap, None, 0, False, 0]


def _fork_loop_budget(parent_budget):
    """Fresh per-loop budget so one tripping loop does not taint sibling or outer loops."""
    cap = parent_budget[3] if parent_budget is not None else _FN_INLINE_DAG_CAP
    depth_cap = parent_budget[5] if parent_budget is not None else _FN_INLINE_DAG_DEPTH_CAP
    return [{}, set(), None, cap, {}, depth_cap, None, 0, True, 0]


def _make_conservative_budget(parent_budget, trip_kind="fn-inline-cons", cap=None, share_depth_memo=False):
    """Conservative child budget forcing nested loops to single-walk without argument covers."""
    c = (parent_budget[3] if parent_budget is not None else _FN_INLINE_DAG_CAP) if cap is None else cap
    dc = parent_budget[5] if parent_budget is not None else _FN_INLINE_DAG_DEPTH_CAP
    dm = dict(parent_budget[4]) if (share_depth_memo and parent_budget is not None) else {}
    ti = parent_budget[6] if parent_budget is not None else None
    return [{}, set(), (trip_kind, c), c, dm, dc, ti, 0, False, 0]


def _is_cons_budget(dag_budget):
    """True iff already inside a conservative single-walk budget."""
    return (
        dag_budget is not None
        and dag_budget[2] is not None
        and dag_budget[2][0] == "fn-inline-cons"
    )


def _dag_node_op(node):
    if not isinstance(node, synth_ir.AST_NODE_TYPES):
        return ""
    ot = node.get("operatorToken")
    return (ot.get("text", "") if isinstance(ot, dict) else "") or (node.get("operator", "") or "")


def _dag_depths(node, dag_budget):
    """Return `(non_flat_depth, raw_depth)` for `node` with identity-validated caching in `dag_budget[4]`."""
    if not isinstance(node, synth_ir.AST_CONTAINER_TYPES):
        return (0, 0)
    if isinstance(node, synth_ir.AST_NODE_TYPES) and node.get("kind") == "ArtificialSsaSlot":
        return (0, 0)
    depth_memo = dag_budget[4] if dag_budget is not None else {}
    memo_ent = depth_memo.get(id(node))
    if memo_ent is not None and memo_ent[0] is node:
        return (memo_ent[1], memo_ent[2])
    _ADD_SUB = ("+", "-")
    _SAME_FLAT = ("&&", "||", "&", "|", "^")
    in_progress = set()
    frames = [(0, node)]
    val_stack = []
    cycle_flags = []
    while frames:
        st, cur = frames.pop()
        if st == 0:
            if not isinstance(cur, synth_ir.AST_CONTAINER_TYPES):
                val_stack.append((0, 0))
                continue
            if isinstance(cur, synth_ir.AST_NODE_TYPES) and cur.get("kind") == "ArtificialSsaSlot":
                val_stack.append((0, 0))
                continue
            cid = id(cur)
            if cid in in_progress:
                val_stack.append((0, 0))
                if cycle_flags:
                    cycle_flags[-1] = True
                continue
            ent = depth_memo.get(cid)
            if ent is not None and ent[0] is cur:
                val_stack.append((ent[1], ent[2]))
                continue
            if isinstance(cur, synth_ir.AST_NODE_TYPES):
                l = cur.get("left")
                r = cur.get("right")
                op = _dag_node_op(cur)
                if isinstance(l, synth_ir.AST_NODE_TYPES) and isinstance(r, synth_ir.AST_NODE_TYPES) and op in _ADD_SUB:
                    l_op = _dag_node_op(l)
                    r_op = _dag_node_op(r)
                    children = [l, r]
                    costs = [
                        0 if (l_op in _ADD_SUB and l.get("left") and l.get("right")) else 1,
                        0 if (r_op in _ADD_SUB and r.get("left") and r.get("right")) else 1,
                    ]
                elif isinstance(l, synth_ir.AST_NODE_TYPES) and isinstance(r, synth_ir.AST_NODE_TYPES) and op in _SAME_FLAT:
                    children = [l, r]
                    costs = [0 if _dag_node_op(l) == op else 1, 0 if _dag_node_op(r) == op else 1]
                else:
                    children = []
                    costs = []
                    for kk, vv in cur.items():
                        if kk in _DAG_DEPTH_SKIP_KEYS:
                            continue
                        if isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                            children.append(vv)
                            costs.append(1)
                if not children:
                    depth_memo[cid] = (cur, 0, 0)
                    val_stack.append((0, 0))
                    continue
                in_progress.add(cid)
                cycle_flags.append(False)
                frames.append((1, (cid, cur, True, costs, len(children))))
                for ch in reversed(children):
                    frames.append((0, ch))
            else:
                children = [it for it in cur if isinstance(it, synth_ir.AST_CONTAINER_TYPES)]
                if not children:
                    depth_memo[cid] = (cur, 0, 0)
                    val_stack.append((0, 0))
                    continue
                in_progress.add(cid)
                cycle_flags.append(False)
                frames.append((1, (cid, cur, False, None, len(children))))
                for ch in reversed(children):
                    frames.append((0, ch))
        else:
            cid, cur, is_dict, costs, n_ch = cur
            in_progress.discard(cid)
            hit_cycle = cycle_flags.pop()
            if hit_cycle and cycle_flags:
                cycle_flags[-1] = True
            vals = val_stack[len(val_stack) - n_ch:]
            del val_stack[len(val_stack) - n_ch:]
            if is_dict:
                best_nf = 0
                best_raw = 0
                for (cn, cr), cost in zip(vals, costs):
                    if cn + cost > best_nf:
                        best_nf = cn + cost
                    if cr + 1 > best_raw:
                        best_raw = cr + 1
            else:
                best_nf = max(cn for cn, _ in vals)
                best_raw = max(cr for _, cr in vals)
            if not hit_cycle:
                depth_memo[cid] = (cur, best_nf, best_raw)
            val_stack.append((best_nf, best_raw))
    return val_stack[-1] if val_stack else (0, 0)


def _maybe_checkpoint_ssa(node, dag_budget, ssa_bindings, nonfold_ids=None, no_inv_ids=None):
    """Bind deep AST chunks into `ssa_bindings` and return a shallow `ArtificialSsaSlot`."""
    if ssa_bindings is None or not isinstance(node, synth_ir.AST_NODE_TYPES):
        return node
    if node.get("kind") == "ArtificialSsaSlot":
        return node
    nf_d, raw_d = _dag_depths(node, dag_budget)
    if nf_d < _SSA_CHUNK_DEPTH and raw_d < _SSA_RAW_DEPTH:
        return node
    fo4_state._SSA_NEXT_ID[0] += 1
    sid = f"s{fo4_state._SSA_NEXT_ID[0]}"
    bind_rec = ast_subst._copy_dunders(node, synth_ir.ArtificialSsaBind(
        provenance=synth_ir.Provenance.SSA_CHECKPOINT,
        slot_tag=synth_ir.ArtificialTag(
            provenance=synth_ir.Provenance.SYNTH_TAG,
            text=sid,
        ),
        expr=node,
    ))
    ssa_bindings.append(bind_rec)
    slot = ast_subst._copy_dunders(node, synth_ir.ArtificialSsaSlot(
        provenance=synth_ir.Provenance.SSA_CHECKPOINT,
        slot_tag=synth_ir.ArtificialTag(
            provenance=synth_ir.Provenance.SYNTH_TAG,
            text=sid,
        ),
    ))
    if nonfold_ids is not None:
        nonfold_ids[id(slot)] = slot
    if no_inv_ids is not None:
        no_inv_ids[id(slot)] = slot
    if dag_budget is not None:
        dag_budget[4][id(slot)] = (slot, 0, 0)
    return slot


def _collect_ssa_slot_ids(node, out_ids, seen):
    """Iterative DFS collecting all ArtificialSsaSlot tag strings reachable from `node`."""
    if not isinstance(node, synth_ir.AST_CONTAINER_TYPES):
        return
    stack = [node]
    while stack:
        cur = stack.pop()
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            if cur.get("kind") == "ArtificialSsaSlot":
                sid = (cur.get("slot_tag") or {}).get("text", "")
                if sid:
                    out_ids.add(sid)
                continue
            for kk, vv in cur.items():
                if kk in _DAG_DEPTH_SKIP_KEYS:
                    continue
                if isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(vv)
        else:
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)


def _wrap_ssa_graph(expr, ssa_bindings, _slot_memo=None):
    """Wrap `expr` with reachable bindings from `ssa_bindings` in an `ArtificialSeqGraph`."""
    if not ssa_bindings or not isinstance(expr, synth_ir.AST_NODE_TYPES):
        return expr
    by_id = {}
    for b in ssa_bindings:
        sid = (b.get("slot_tag") or {}).get("text", "")
        if sid:
            by_id[sid] = b
    needed = set()
    seen = set()
    _collect_ssa_slot_ids(expr, needed, seen)
    if not (needed & by_id.keys()):
        return expr
    work = [sid for sid in needed if sid in by_id]
    keep = set(work)
    while work:
        sid = work.pop()
        b_expr = by_id[sid].get("expr")
        if _slot_memo is not None and isinstance(b_expr, synth_ir.AST_NODE_TYPES):
            bid = id(b_expr)
            ent = _slot_memo.get(bid)
            if ent is not None and ent[0] is b_expr:
                sub = ent[1]
            else:
                tmp = set()
                _collect_ssa_slot_ids(b_expr, tmp, set())
                sub = frozenset(tmp)
                _slot_memo[bid] = (b_expr, sub)
        else:
            sub = set()
            _collect_ssa_slot_ids(b_expr, sub, seen)
        for dep in sub:
            if dep in by_id and dep not in keep:
                keep.add(dep)
                work.append(dep)
    ordered = [b for b in ssa_bindings if (b.get("slot_tag") or {}).get("text", "") in keep]
    if not ordered:
        return expr
    return ast_subst._copy_dunders(expr, synth_ir.ArtificialSeqGraph(
        provenance=synth_ir.Provenance.SSA_GRAPH,
        bindings=ordered,
        result=expr,
    ))


def _cached_dag_depth(node, dag_budget):
    """Cached shared-DAG non-flat depth for `node`, returning 0 when unknown."""
    if not isinstance(node, synth_ir.AST_CONTAINER_TYPES) or dag_budget is None:
        return 0
    ent = dag_budget[4].get(id(node))
    if ent is not None and ent[0] is node:
        return ent[1]
    return 0


def _ensure_cached_depth(node, dag_budget):
    """Ensure dict `node` has an up-to-date depth entry in `dag_budget[4]`."""
    if dag_budget is None or not isinstance(node, synth_ir.AST_NODE_TYPES):
        return 0
    return _dag_depths(node, dag_budget)[0]


def _eval_cond_expr_inline(raw_expr, local_vars, func_map, scope,
                           fn_const_map, fn_param_types, fn_unroll_const_map,
                           size_memo, nonfold_ids, no_inv_ids, nonconst_memo,
                           dag_budget, var_label="cond", ssa_bindings=None):
    """Evaluate a conditional predicate or case selector with SSA checkpointing."""
    _was_tripped = dag_budget[2] is not None
    res = inline_calls_in_tree(
        ast_subst._substitute_idents(raw_expr, local_vars, share_refs=True, nonfold_ids=nonfold_ids),
        func_map,
        caller_cm=scope[0], caller_pt=scope[1],
        fn_const_map=fn_const_map, fn_param_types=fn_param_types,
        caller_ucm=scope[2], fn_unroll_const_map=fn_unroll_const_map,
        size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
        nonconst_memo=nonconst_memo, dag_budget=dag_budget,
    )
    if (not _was_tripped and dag_budget[2] is not None) or (
        dag_budget[2] is None and _dag_budget_account(res, dag_budget)
    ):
        _dag_budget_trip(dag_budget, var_label, [], local_vars, nonfold_ids, no_inv_ids)
    res = _maybe_checkpoint_ssa(
        res, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
    )
    return res, []


def _dag_budget_account(node, dag_budget, depth_only=False):
    """Account unique dict/list nodes against `cap`. Returns True iff node cap is exceeded."""
    if dag_budget is None or depth_only or not isinstance(node, synth_ir.AST_CONTAINER_TYPES):
        return False
    seen_d, seen_l, _, cap, _, _, _, _, _, _ = dag_budget
    stack = [node]
    while stack:
        cur = stack.pop()
        if not isinstance(cur, synth_ir.AST_CONTAINER_TYPES):
            continue
        cid = id(cur)
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            if cur.get("kind") == "ArtificialSsaSlot":
                continue
            if cid in seen_d:
                continue
            seen_d[cid] = cur
            if len(seen_d) > cap:
                dag_budget[6] = ("fn-inline-size", cap)
                return True
            for kk, vv in cur.items():
                if kk in _DAG_DEPTH_SKIP_KEYS:
                    continue
                if isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(vv)
        else:
            if cid in seen_l:
                continue
            seen_l.add(cid)
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
    return False


def _stamp_var_dict(local_vars, nm, site, nonfold_ids=None, no_inv_ids=None):
    """Non-mutatingly stamp `__capped=site` on `local_vars[nm]` preserving memo sets."""
    cur = local_vars.get(nm)
    if isinstance(cur, synth_ir.AST_NODE_TYPES):
        prev_id = id(cur)
        stamped = synth_ir.with_fields(cur, {"__capped": site})
        if nonfold_ids is not None and prev_id in nonfold_ids:
            nonfold_ids[id(stamped)] = stamped
        if no_inv_ids is not None and prev_id in no_inv_ids:
            no_inv_ids[id(stamped)] = stamped
        local_vars[nm] = stamped


def _stamp_lhs_family(local_vars, lhs_names, site, nonfold_ids=None, no_inv_ids=None):
    """Stamp `site` on all local_vars keys matching `lhs_names` or their sub-fields/elements."""
    bases = set()
    for nm in lhs_names:
        bases.add(nm)
        bases.add(ast_subst._base_ident(nm))
    for k in list(local_vars.keys()):
        if k in lhs_names or ast_subst._base_ident(k) in bases:
            _stamp_var_dict(local_vars, k, site, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids)


def _dag_budget_trip(dag_budget, var_label, lhs_names, local_vars=None,
                     nonfold_ids=None, no_inv_ids=None, loop_info=None):
    """Record first DAG-budget trip as conservative mode (warning only, rc=0)."""
    if dag_budget[2] is None:
        trip = dag_budget[6]
        if trip is not None:
            trip_kind, trip_cap = trip
        else:
            trip_kind, trip_cap = "fn-inline-size", dag_budget[3]
        if loop_info is not None:
            _, loop_var, _, _, _, _, _, _ = loop_info
            warn_var = loop_var or "?"
        else:
            warn_var = var_label or "?"
        dag_budget[2] = (trip_kind, trip_cap)
        if trip_kind == "fn-inline-size":
            _psig_warn_once(
                ("unroll-cap", "fn-inline-size", warn_var),
                "function-inline hit DAG-node cap (%d nodes, kind=fn-inline-size, cap=%d) "
                "-- switching remaining loops to conservative single walk"
                % (trip_cap, trip_cap),
            )
        else:
            _psig_warn_once(
                ("unroll-cap", trip_kind, warn_var),
                "function-inline hit cap (kind=%s, cap=%d) "
                "-- switching remaining loops to conservative single walk"
                % (trip_kind, trip_cap),
            )
    return dag_budget[2]


def _clear_sub_keys(var_map, base_name):
    """Remove stale field/element sub-keys when a local variable or prefix is overwritten."""
    p_dot = base_name + "."
    p_brk = base_name + "["
    for dk in [k for k in var_map if k.startswith(p_dot) or k.startswith(p_brk)]:
        var_map.pop(dk, None)


def _branch_var_val(branch_vars, nm, prior, zero):
    """Resolve branch value for `nm`, checking enclosing initialized prefixes before `prior`/`zero`."""
    if nm in branch_vars:
        return branch_vars[nm]
    for p_nm in ast_decl._parent_prefixes(nm):
        p_val = branch_vars.get(p_nm)
        if isinstance(p_val, synth_ir.AST_NODE_TYPES) and not p_val.get("__uninit_decl"):
            suf = nm[len(p_nm):]
            if suf.startswith(".") and "[" not in suf[1:]:
                return ast_subst._project_dotted_member(p_val, suf[1:], share_refs=True)
            return p_val
    if nm in prior:
        return prior[nm]
    return zero


def _extract_for_header_exprs(stmt):
    """Extract initializer RHS and step expressions from a ForLoopStatement."""
    out = []
    if not isinstance(stmt, synth_ir.AST_NODE_TYPES):
        return out
    for init in (stmt.get("initializers") or ()):
        if not isinstance(init, dict) or init.get("kind") == "Comma":
            continue
        if init.get("kind") == "ForVariableDeclaration":
            decl = init.get("declarator") or init.get("declarators")
            decls = decl if isinstance(decl, list) else [decl] if isinstance(decl, synth_ir.AST_NODE_TYPES) else []
            for d in decls:
                if isinstance(d, synth_ir.AST_NODE_TYPES):
                    ev = d.get("initializer")
                    ex = ev.get("expr") if isinstance(ev, dict) and ev.get("kind") == "EqualsValueClause" else ev
                    if isinstance(ex, synth_ir.AST_NODE_TYPES) and ex.get("kind") != "EmptyExpression":
                        out.append(ex)
        elif init.get("kind") != "EmptyExpression":
            out.append(init)
    for st in (stmt.get("steps") or ()):
        if not isinstance(st, dict) or st.get("kind") in ("Comma", "EmptyExpression"):
            continue
        out.append(st)
    return out


def _collect_inline_loop_conds(cond_expr, body_stmt, pre_vars, skip_lvars=(), nonfold_ids=None, extra_exprs=(), post_vars=None):
    """Collect and substitute loop control/break/header conditions for inline ArtificialCoverMax."""
    raw_conds = []
    if isinstance(cond_expr, synth_ir.AST_NODE_TYPES) and cond_expr and cond_expr.get("kind") != "EmptyExpression":
        raw_conds.append(cond_expr)
    for _ex in (extra_exprs or ()):
        if isinstance(_ex, synth_ir.AST_NODE_TYPES) and _ex and _ex.get("kind") != "EmptyExpression":
            raw_conds.append(_ex)
    for _bc in ast_loops._collect_while_break_conds(body_stmt):
        if isinstance(_bc, synth_ir.AST_NODE_TYPES) and _bc and _bc.get("kind") != "EmptyExpression":
            raw_conds.append(_bc)
    if not raw_conds:
        return []
    skip_set = {_lv for _lv in skip_lvars if _lv}
    sub_map = dict(pre_vars or ())
    for _lv in skip_set:
        sub_map[_lv] = {"kind": "IdentifierName", "identifier": {"text": _lv}}
    res = [
        ast_subst._substitute_idents(_ce, sub_map, share_refs=True, nonfold_ids=nonfold_ids)
        for _ce in raw_conds
    ]
    if post_vars:
        changed = {
            k for k, v in post_vars.items()
            if k not in skip_set and v is not (pre_vars or {}).get(k)
        }
        if changed:
            post_map = dict(post_vars)
            for _lv in skip_set:
                post_map[_lv] = {"kind": "IdentifierName", "identifier": {"text": _lv}}
            for _ce in raw_conds:
                if any(s.split("[", 1)[0].split(".", 1)[0] in changed for s in extract_signals(_ce)):
                    res.append(ast_subst._substitute_idents(_ce, post_map, share_refs=True, nonfold_ids=nonfold_ids))
    return res


def _merge_fn_snapshots(local_vars, snapshots, skip_names=(), size_memo=None, decl_meta=None, loop_conds=None):
    """Merge multiple post-loop function local_vars snapshots using ArtificialCoverMax."""
    skip = set(skip_names)
    keys = []
    seen_k = set()
    for snap in snapshots:
        for nm in snap:
            if nm not in skip and nm not in seen_k:
                seen_k.add(nm)
                keys.append(nm)
    for nm in keys:
        vals = []
        seen_ids = set()
        for snap in snapshots:
            if nm not in snap:
                continue
            v = snap[nm]
            vid = id(v)
            if vid not in seen_ids:
                seen_ids.add(vid)
                vals.append(v)
        if len(vals) == 1:
            local_vars[nm] = vals[0]
        elif len(vals) > 1:
            _cov = synth_ir.ArtificialCoverMax(
                provenance=synth_ir.Provenance.COVER_LOOP_MERGE,
                arms=vals,
            )
            if loop_conds:
                _cov.loop_conds = list(loop_conds)
            if decl_meta is not None and nm in decl_meta:
                _cov = ast_subst._stamp_decl_meta_on_node(_cov, decl_meta[nm])
            local_vars[nm] = _cov


def _inline_single_walk_loop(body_stmt, local_vars, func_map, depth, scope,
                             fn_const_map, fn_param_types, fn_unroll_const_map,
                             size_memo, warn_key, warn_msg, loop_vars=(),
                             nonfold_ids=None, no_inv_ids=None, nonconst_memo=None,
                             dag_budget=None, ssa_bindings=None, decl_meta=None,
                             loop_cond_expr=None, loop_extra_exprs=()):
    """Conservatively walk an unresolved or non-for loop body once and merge via ArtificialCoverMax."""
    _psig_warn_once(warn_key, warn_msg)
    lvars = tuple(lv for lv in loop_vars if lv)
    saved = {lv: (lv in local_vars, local_vars.get(lv)) for lv in lvars}
    try:
        pre_vars = dict(local_vars)
        once_vars = dict(local_vars)
        for lv in lvars:
            once_vars[lv] = {"kind": "IdentifierName", "identifier": {"text": lv}}
        body_scope = [
            ast_decl._strip_shadow(scope[0], lvars) or {},
            ast_decl._strip_shadow(scope[1], lvars) or {},
            ast_subst._strip_shadow_unroll(scope[2], lvars),
        ]
        cons_budget = _make_conservative_budget(dag_budget, share_depth_memo=True)
        _process_stmt_inline(body_stmt, once_vars, func_map, depth,
                             fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                             fn_unroll_const_map=fn_unroll_const_map, scope=body_scope,
                             size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                             nonconst_memo=nonconst_memo, dag_budget=cons_budget,
                             ssa_bindings=ssa_bindings,
                             decl_meta=(dict(decl_meta) if decl_meta is not None else None))
        _lconds = _collect_inline_loop_conds(
            loop_cond_expr, body_stmt, pre_vars, lvars,
            nonfold_ids=nonfold_ids, extra_exprs=loop_extra_exprs, post_vars=once_vars,
        )
        _merge_fn_snapshots(local_vars, (pre_vars, once_vars), skip_names=lvars,
                            size_memo=size_memo, decl_meta=decl_meta, loop_conds=_lconds)
    finally:
        for lv, (had, prev_v) in saved.items():
            if had:
                local_vars[lv] = prev_v
            else:
                local_vars.pop(lv, None)


def _stamp_fn_loop_cap(local_vars, body_stmt, kind_tag, loop_var, init_val, stop_expr,
                       bound, cmp_op, step, done_iters, size_capped, warn_key, warn_msg,
                       nonfold_ids=None, no_inv_ids=None, cap_val=None):
    """Report a loop cap hit and stamp `__capped` non-mutatingly on touched locals."""
    lhs_names = ast_loops._loop_body_lhs_names(body_stmt)
    site = ast_loops._report_unroll_cap(kind_tag, loop_var, init_val, stop_expr,
                              bound, cmp_op, step, done_iters, lhs_names,
                              cap_val=cap_val)
    _stamp_lhs_family(local_vars, lhs_names, site,
                      nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids)
    _psig_warn_once(warn_key, warn_msg)


def _scope_update_param_decl(stmt, scope):
    """Evaluate ParameterDeclarationStatement declarators into mutable inline scope."""
    pd = stmt.get("parameter")
    if not isinstance(pd, dict) or pd.get("kind") != "ParameterDeclaration":
        return
    ptype_node = pd.get("type")
    decls = pd.get("declarators") or ()
    cur_cm, cur_pt, cur_ucm = scope
    for d in decls:
        if not isinstance(d, dict) or d.get("kind") == "Comma":
            continue
        nm = get_text_safe(d.get("name"))
        if not nm:
            continue
        init = d.get("initializer")
        if isinstance(init, dict) and init.get("kind") == "EqualsValueClause":
            init = init.get("expr")
        pt_info = ast_decl._param_decl_type_info(ptype_node, cur_cm)
        val = None
        if isinstance(init, synth_ir.AST_NODE_TYPES):
            raw_v = ast_decl._eval_select_index(init, cur_cm, cur_pt)
            val = ast_decl._apply_param_decl_type(raw_v, ptype_node, cur_cm)
        if val is not None:
            cur_cm[nm] = val
            if pt_info is not None:
                cur_pt[nm] = pt_info
            else:
                cur_pt.pop(nm, None)
        else:
            cur_cm.pop(nm, None)
            cur_pt.pop(nm, None)
        if cur_ucm is not None:
            is_single = isinstance(cur_ucm, dict)
            cands = (cur_ucm,) if is_single else cur_ucm
            new_cands = []
            for cm in cands:
                if cm is None:
                    new_cands.append(None)
                    continue
                nxt = ast_decl._strip_shadow(cm, (nm,)) or {}
                if isinstance(init, synth_ir.AST_NODE_TYPES):
                    rv = ast_decl._eval_select_index(init, cm, None)
                    tv = ast_decl._apply_param_decl_type(rv, ptype_node, cm)
                    if tv is not None:
                        nxt[nm] = tv
                new_cands.append(nxt)
            cur_ucm = new_cands[0] if is_single else tuple(new_cands)
            scope[2] = cur_ucm


def _process_stmt_inline(stmt, local_vars, func_map, depth=0, fn_const_map=None, fn_param_types=None,
                         fn_unroll_const_map=None, scope=None, size_memo=None,
                         nonfold_ids=None, no_inv_ids=None, nonconst_memo=None,
                         dag_budget=None, ssa_bindings=None, decl_meta=None,
                         jump_ctx=None):
    if depth > 32: return
    if not isinstance(stmt, synth_ir.AST_NODE_TYPES): return
    if scope is None:
        scope = [dict(fn_const_map or {}), dict(fn_param_types or {}), fn_unroll_const_map]
    if size_memo is None:
        size_memo = {}
    if nonfold_ids is None:
        nonfold_ids = {}
    if no_inv_ids is None:
        no_inv_ids = {}
    if nonconst_memo is None:
        nonconst_memo = {}
    if dag_budget is None:
        dag_budget = _make_dag_budget()
    k = stmt.get("kind", "")
    if jump_ctx is not None:
        _jk = ast_loops._jump_stmt_kind(stmt)
        if _jk is not None:
            jump_ctx["stopped"] = _jk
            return
    if k == "DataDeclaration":
        _decl_type_node = stmt.get("type") or stmt.get("dataType")
        for d in stmt.get("declarators", []):
            if isinstance(d, synth_ir.AST_NODE_TYPES):
                name = get_text_safe(d.get("name"))
                init = d.get("initializer")
                if isinstance(init, dict) and init.get("kind") == "EqualsValueClause":
                    init = init.get("expr", {})
                if name:
                    _clear_sub_keys(local_vars, name)
                    _decl_dims = []
                    for _dim in (d.get("dimensions") or ()):
                        if not isinstance(_dim, dict) or _dim.get("kind") != "VariableDimension":
                            continue
                        _spec = _dim.get("specifier")
                        if not isinstance(_spec, dict) or _spec.get("kind") != "RangeDimensionSpecifier":
                            continue
                        _sel = _spec.get("selector")
                        _dv = None
                        if isinstance(_sel, synth_ir.AST_NODE_TYPES):
                            _sk = _sel.get("kind", "")
                            if _sk == "BitSelect":
                                _dv = ast_decl._eval_select_index(_sel.get("expr"), scope[0], scope[1])
                            elif _sk in ("SimpleRangeSelect", "RangeSelect"):
                                _lv = ast_decl._eval_select_index(_sel.get("left"), scope[0], scope[1])
                                _rv = ast_decl._eval_select_index(_sel.get("right"), scope[0], scope[1])
                                if isinstance(_lv, int) and isinstance(_rv, int):
                                    _dv = abs(_lv - _rv) + 1
                        _decl_dims.append(_dv if (isinstance(_dv, int) and _dv > 0) else None)
                    _dmeta = None
                    _is_decl_union = False
                    _decl_elem_type = None
                    if isinstance(_decl_type_node, synth_ir.AST_NODE_TYPES):
                        _dtk = _decl_type_node.get("kind", "")
                        if _dtk == "UnionType":
                            _is_decl_union = True
                        elif _decl_dims and _dtk == "NamedType":
                            _tn_u = ast_decl._r3_type_name(_decl_type_node)
                            if _tn_u:
                                _cand_ut = (fo4_state._CUR_MODULE[0] or "", _tn_u, 1)
                                _is_decl_union = ast_subst._r3_type_is_union(_cand_ut)
                                if _is_decl_union:
                                    _decl_elem_type = _cand_ut
                    if not _decl_dims:
                        _dm_cand = ast_subst._extract_decl_packed_meta(_decl_type_node, scope[0])
                        if _dm_cand[0] is not None or _dm_cand[1] is not None:
                            _dmeta = _dm_cand
                            if decl_meta is not None:
                                decl_meta[name] = _dmeta
                        elif isinstance(_decl_type_node, dict) and _decl_type_node.get("kind") in ("StructType", "UnionType"):
                            _cur_mod = fo4_state._CUR_MODULE[0] or ""
                            _anon_key = f"<anon:{_cur_mod}.{name}>"
                            if _anon_key in fo4_state._R3_TYPES.get(_cur_mod, {}):
                                _amult = ast_subst._packed_dims_product(_decl_type_node.get("dimensions") or [], scope[0]) or 1
                                _dmeta = (None, (_cur_mod, _anon_key, _amult))
                                if decl_meta is not None:
                                    decl_meta[name] = _dmeta
                            elif decl_meta is not None:
                                decl_meta.pop(name, None)
                        elif decl_meta is not None:
                            decl_meta.pop(name, None)
                        if _dmeta is not None and not _is_decl_union and ast_subst._r3_type_is_union(_dmeta[1]):
                            _is_decl_union = True
                    elif decl_meta is not None:
                        decl_meta.pop(name, None)
                    if isinstance(init, synth_ir.AST_NODE_TYPES):
                        _was_tripped_d = dag_budget[2] is not None
                        _new_d = inline_calls_in_tree(
                            ast_subst._substitute_idents(init, local_vars, share_refs=True, nonfold_ids=nonfold_ids), func_map,
                            caller_cm=scope[0], caller_pt=scope[1],
                            fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                            caller_ucm=scope[2], fn_unroll_const_map=fn_unroll_const_map,
                            size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                            nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                        )
                        _just_tripped_d = (not _was_tripped_d and dag_budget[2] is not None)
                        if _just_tripped_d or (dag_budget[2] is None and _dag_budget_account(_new_d, dag_budget)):
                            _dag_budget_trip(dag_budget, name, [name], local_vars, nonfold_ids, no_inv_ids)
                        if _dmeta is not None:
                            _new_d = ast_subst._stamp_decl_meta_on_node(
                                _new_d, _dmeta,
                                nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, dag_budget=dag_budget,
                            )
                        _new_d = _maybe_checkpoint_ssa(
                            _new_d, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
                        )
                        if (_decl_dims or _is_decl_union) and isinstance(_new_d, synth_ir.AST_NODE_TYPES):
                            _old_d = _new_d
                            _new_d = synth_ir.shallow_copy(_old_d)
                            if _decl_dims:
                                _new_d["__decl_dims"] = tuple(_decl_dims)
                            if _is_decl_union:
                                _new_d["__decl_is_union"] = True
                            if _decl_elem_type is not None:
                                _new_d["__decl_elem_type"] = _decl_elem_type
                            _old_id = id(_old_d)
                            if _old_id in nonfold_ids:
                                nonfold_ids[id(_new_d)] = _new_d
                            if _old_id in no_inv_ids:
                                no_inv_ids[id(_new_d)] = _new_d
                            _old_dm = dag_budget[4].get(_old_id)
                            if _old_dm is not None and _old_dm[0] is _old_d:
                                dag_budget[4][id(_new_d)] = (_new_d, _old_dm[1], _old_dm[2])
                        local_vars[name] = _new_d
                    else:
                        _uninit_d = {
                            "kind": "IntegerLiteralExpression",
                            "literal": {"kind": "IntegerLiteral", "text": "0"},
                            "__uninit_decl": True,
                        }
                        if _dmeta is not None:
                            _uninit_d = ast_subst._stamp_decl_meta_on_node(
                                _uninit_d, _dmeta,
                                nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, dag_budget=dag_budget,
                            )
                        if _decl_dims:
                            _uninit_d["__decl_dims"] = tuple(_decl_dims)
                        if _is_decl_union:
                            _uninit_d["__decl_is_union"] = True
                        if _decl_elem_type is not None:
                            _uninit_d["__decl_elem_type"] = _decl_elem_type
                        local_vars[name] = _uninit_d
        _dn = ast_decl._direct_block_decl_names(stmt)
        if _dn:
            scope[0] = ast_decl._strip_shadow(scope[0], _dn) or {}
            scope[1] = ast_decl._strip_shadow(scope[1], _dn) or {}
            scope[2] = ast_subst._strip_shadow_unroll(scope[2], _dn)
    elif k == "ParameterDeclarationStatement":
        _scope_update_param_decl(stmt, scope)
    elif k in ("TypedefDeclaration", "PackageImportDeclaration"):
        _dn = ast_decl._direct_block_decl_names(stmt)
        if _dn:
            scope[0] = ast_decl._strip_shadow(scope[0], _dn) or {}
            scope[1] = ast_decl._strip_shadow(scope[1], _dn) or {}
            scope[2] = ast_subst._strip_shadow_unroll(scope[2], _dn)
    elif k == "ExpressionStatement":
        expr = stmt.get("expr", {})
        ek = expr.get("kind", "") if isinstance(expr, synth_ir.AST_NODE_TYPES) else ""
        if ek == "AssignmentExpression":
            lhs = expr.get("left", {})
            rhs = expr.get("right", {})
            lhs_sub = ast_subst._resolve_lhs_target(lhs, local_vars, share_refs=True, nonfold_ids=nonfold_ids)
            lhs_names = ast_subst._extract_lhs_targets(lhs_sub)
            if lhs_names:
                _was_tripped_a = dag_budget[2] is not None
                new_rhs = inline_calls_in_tree(
                    ast_subst._substitute_idents(rhs, local_vars, share_refs=True, nonfold_ids=nonfold_ids), func_map,
                    caller_cm=scope[0], caller_pt=scope[1],
                    fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                    caller_ucm=scope[2], fn_unroll_const_map=fn_unroll_const_map,
                    size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                    nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                )
                _just_tripped_a = (not _was_tripped_a and dag_budget[2] is not None)
                if _just_tripped_a or (dag_budget[2] is None and _dag_budget_account(new_rhs, dag_budget)):
                    _dag_budget_trip(dag_budget, lhs_names[0], lhs_names, local_vars, nonfold_ids, no_inv_ids)
                if len(lhs_names) == 1:
                    _tgt0 = lhs_names[0]
                    _clear_sub_keys(local_vars, _tgt0)
                    if decl_meta is not None and _tgt0 in decl_meta:
                        new_rhs = ast_subst._stamp_decl_meta_on_node(
                            new_rhs, decl_meta[_tgt0],
                            nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, dag_budget=dag_budget,
                        )
                    local_vars[_tgt0] = _maybe_checkpoint_ssa(
                        new_rhs, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
                    )
                else:
                    new_rhs = _maybe_checkpoint_ssa(
                        new_rhs, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
                    )
                    for _slot_idx, _tgt in enumerate(lhs_names):
                        _clear_sub_keys(local_vars, _tgt)
                        _slot_n = synth_ir.ArtificialExprSelect(
                            provenance=synth_ir.Provenance.EXPR_SELECT,
                            expr=new_rhs,
                            selectors=[],
                            slot_tag=synth_ir.ArtificialTag(
                                provenance=synth_ir.Provenance.SYNTH_TAG,
                                text=str(_slot_idx),
                            ),
                        )
                        if decl_meta is not None and _tgt in decl_meta:
                            _slot_n = ast_subst._stamp_decl_meta_on_node(
                                _slot_n, decl_meta[_tgt],
                                nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, dag_budget=dag_budget,
                            )
                        local_vars[_tgt] = _slot_n
        elif ek in ast_subst._COMPOUND_ASSIGN_OPS:
            bin_op = ast_subst._COMPOUND_ASSIGN_OPS[ek]
            lhs = expr.get("left", {})
            rhs = expr.get("right", {})
            lhs_sub = ast_subst._resolve_lhs_target(lhs, local_vars, share_refs=True, nonfold_ids=nonfold_ids)
            lhs_name = extract_single_name(lhs_sub)
            if lhs_name:
                synth_rhs = {
                    "kind": "BinaryExpression",
                    "left": lhs_sub,
                    "operatorToken": {"kind": "Punct", "text": bin_op},
                    "right": rhs,
                    "__compound_op": bin_op,
                }
                _was_tripped_c = dag_budget[2] is not None
                new_rhs = inline_calls_in_tree(
                    ast_subst._substitute_idents(synth_rhs, local_vars, share_refs=True, nonfold_ids=nonfold_ids), func_map,
                    caller_cm=scope[0], caller_pt=scope[1],
                    fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                    caller_ucm=scope[2], fn_unroll_const_map=fn_unroll_const_map,
                    size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                    nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                )
                _just_tripped_c = (not _was_tripped_c and dag_budget[2] is not None)
                if _just_tripped_c or (dag_budget[2] is None and _dag_budget_account(new_rhs, dag_budget)):
                    _dag_budget_trip(dag_budget, lhs_name, [lhs_name], local_vars, nonfold_ids, no_inv_ids)
                _clear_sub_keys(local_vars, lhs_name)
                if decl_meta is not None and lhs_name in decl_meta:
                    new_rhs = ast_subst._stamp_decl_meta_on_node(
                        new_rhs, decl_meta[lhs_name],
                        nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, dag_budget=dag_budget,
                    )
                local_vars[lhs_name] = _maybe_checkpoint_ssa(
                    new_rhs, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
                )
        elif ek in ("PostincrementExpression", "UnaryPreincrementExpression",
                    "PostdecrementExpression", "UnaryPredecrementExpression"):
            bin_op = "+" if "increment" in ek else "-"
            lhs = expr.get("operand", {})
            lhs_sub = ast_subst._resolve_lhs_target(lhs, local_vars, share_refs=True, nonfold_ids=nonfold_ids)
            lhs_name = extract_single_name(lhs_sub)
            if lhs_name:
                synth_rhs = {
                    "kind": "BinaryExpression",
                    "left": lhs_sub,
                    "operatorToken": {"kind": "Punct", "text": bin_op},
                    "right": ast_decl._int_literal_node(1),
                    "__compound_op": bin_op,
                }
                _was_tripped_c = dag_budget[2] is not None
                new_rhs = inline_calls_in_tree(
                    ast_subst._substitute_idents(synth_rhs, local_vars, share_refs=True, nonfold_ids=nonfold_ids), func_map,
                    caller_cm=scope[0], caller_pt=scope[1],
                    fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                    caller_ucm=scope[2], fn_unroll_const_map=fn_unroll_const_map,
                    size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                    nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                )
                _just_tripped_c = (not _was_tripped_c and dag_budget[2] is not None)
                if _just_tripped_c or (dag_budget[2] is None and _dag_budget_account(new_rhs, dag_budget)):
                    _dag_budget_trip(dag_budget, lhs_name, [lhs_name], local_vars, nonfold_ids, no_inv_ids)
                _clear_sub_keys(local_vars, lhs_name)
                if decl_meta is not None and lhs_name in decl_meta:
                    new_rhs = ast_subst._stamp_decl_meta_on_node(
                        new_rhs, decl_meta[lhs_name],
                        nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, dag_budget=dag_budget,
                    )
                local_vars[lhs_name] = _maybe_checkpoint_ssa(
                    new_rhs, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
                )
    elif k == "SequentialBlockStatement":
        _blk_scope = [dict(scope[0]), dict(scope[1]), scope[2]]
        _blk_decl_meta = dict(decl_meta) if decl_meta is not None else None
        for it in stmt.get("items", []):
            if jump_ctx is not None and (jump_ctx["cont"] or jump_ctx["brk"]):
                _it_jctx = {"cont": [], "brk": [], "stopped": None}
                _process_stmt_inline(it, local_vars, func_map, depth + 1,
                                     fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                     fn_unroll_const_map=fn_unroll_const_map, scope=_blk_scope,
                                     size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                     nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                                     ssa_bindings=ssa_bindings, decl_meta=_blk_decl_meta,
                                     jump_ctx=_it_jctx)
                if _it_jctx["cont"] or _it_jctx["brk"] or _it_jctx["stopped"] is not None:
                    _prev_gs = [_g for _g, _ in jump_ctx["cont"]] + [_g for _g, _ in jump_ctx["brk"]]
                    _not_prev = _negate_any_guard(
                        _prev_gs, dag_budget, ssa_bindings, nonfold_ids, no_inv_ids
                    )
                    for _jk_key in ("cont", "brk"):
                        for _g, _sn in _it_jctx[_jk_key]:
                            _cg = _combine_jump_guard(
                                _not_prev, _g, dag_budget, ssa_bindings, nonfold_ids, no_inv_ids
                            )
                            jump_ctx[_jk_key].append((_cg, _sn))
                    if _it_jctx["stopped"] is not None:
                        if not _it_jctx.get("stop_emitted"):
                            jump_ctx[_it_jctx["stopped"]].append((_not_prev, dict(local_vars)))
                        jump_ctx["stopped"] = _it_jctx["stopped"]
                        jump_ctx["stop_emitted"] = True
            else:
                _process_stmt_inline(it, local_vars, func_map, depth + 1,
                                     fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                     fn_unroll_const_map=fn_unroll_const_map, scope=_blk_scope,
                                     size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                     nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                                     ssa_bindings=ssa_bindings, decl_meta=_blk_decl_meta,
                                     jump_ctx=jump_ctx)
            if (dag_budget[8] and dag_budget[2] is not None) or (
                jump_ctx is not None and jump_ctx["stopped"] is not None
            ):
                break
    elif k == "ElseClause":
        _inner = stmt.get("clause") or stmt.get("statement")
        if isinstance(_inner, synth_ir.AST_NODE_TYPES):
            _process_stmt_inline(_inner, local_vars, func_map, depth,
                                 fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                 fn_unroll_const_map=fn_unroll_const_map, scope=scope,
                                 size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                 nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                                 ssa_bindings=ssa_bindings, decl_meta=decl_meta,
                                 jump_ctx=jump_ctx)
    elif k == "ForLoopStatement":
        _hdr_decls = ast_subst._for_header_decl_names(stmt)
        hdr_cm = ast_decl._strip_shadow(scope[0], _hdr_decls) or {}
        hdr_pt = ast_decl._strip_shadow(scope[1], _hdr_decls) or {}
        hdr_ucm = ast_subst._strip_shadow_unroll(scope[2], _hdr_decls)
        loop_var, init_val, bound, cmp_op, step, _lf_reason, _ov_iters, _opt_info = ast_subst._resolve_covering_loop_iters(
            ast_loops._extract_for_bounds, stmt, hdr_cm, hdr_ucm
        )
        if (loop_var is not None and init_val is not None and bound is not None
                and _lf_reason is not None):
            ast_loops._warn_loopform_unrecognised("fn-inline-for", loop_var, stmt, _lf_reason)
        body_stmt = stmt.get("statement", {})
        _sw_lvars = tuple(_hdr_decls) + ((loop_var,) if loop_var and loop_var not in _hdr_decls else ())
        if _is_cons_budget(dag_budget):
            _inline_single_walk_loop(
                body_stmt, local_vars, func_map, depth + 1, scope,
                fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
                ("fn-inline-loop", loop_var or "for"),
                "function-inline for-loop in conservative mode -- using single walk",
                loop_vars=_sw_lvars,
                nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
                dag_budget=dag_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
                loop_cond_expr=stmt.get("stopExpr"),
                loop_extra_exprs=_extract_for_header_exprs(stmt),
            )
            return
        _saved_hdr = {dn: (dn in local_vars, local_vars.get(dn)) for dn in _hdr_decls}
        loop_entry_vars = dict(local_vars)
        loop_budget = _fork_loop_budget(dag_budget)
        try:
            if (loop_var is None or init_val is None or bound is None
                    or cmp_op is None or step is None):
                if _lf_reason is None:
                    _psig_warn_once(
                        ("fn-inline-for-unres", loop_var or "?"),
                        "function-inline for-loop bound unresolved -- using conservative single walk",
                    )
                pre_vars = dict(local_vars)
                once_vars = dict(local_vars)
                if loop_var and loop_var in _hdr_decls:
                    once_vars[loop_var] = {"kind": "IdentifierName", "identifier": {"text": loop_var}}
                body_scope = [dict(hdr_cm), dict(hdr_pt), hdr_ucm]
                _unres_b = _make_conservative_budget(loop_budget, share_depth_memo=True)
                _process_stmt_inline(body_stmt, once_vars, func_map, depth + 1,
                                     fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                     fn_unroll_const_map=fn_unroll_const_map, scope=body_scope,
                                     size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                     nonconst_memo=nonconst_memo, dag_budget=_unres_b,
                                     ssa_bindings=ssa_bindings,
                                     decl_meta=(dict(decl_meta) if decl_meta is not None else None))
                _lconds = _collect_inline_loop_conds(
                    stmt.get("stopExpr"), body_stmt, pre_vars, _sw_lvars,
                    nonfold_ids=nonfold_ids, extra_exprs=_extract_for_header_exprs(stmt),
                    post_vars=once_vars,
                )
                _merge_fn_snapshots(local_vars, (pre_vars, once_vars), skip_names=_hdr_decls,
                                    size_memo=size_memo, decl_meta=decl_meta, loop_conds=_lconds)
                return

            max_iter = fo4_state._UNROLL_CAP
            if _ov_iters is not None:
                _run_vals, _run_capped = _ov_iters
            else:
                _run_vals = []
                _tmp_i = init_val
                _tmp_n = 0
                while _tmp_n < max_iter and ast_decl._loop_continues(_tmp_i, bound, cmp_op):
                    _run_vals.append(_tmp_i)
                    _tmp_i += step
                    _tmp_n += 1
                _run_capped = bool(_tmp_n >= max_iter and ast_decl._loop_continues(_tmp_i, bound, cmp_op))

            distinct_cands = []
            if _opt_info is not None:
                _seen_c = set()
                for _vs in _opt_info[1]:
                    if _vs not in _seen_c:
                        _seen_c.add(_vs)
                        distinct_cands.append(_vs)

            _size_capped = False
            _done_iters = 0
            _has_jumps = bool(ast_loops._stmt_jump_kinds(body_stmt))
            _all_brk_exits = []
            _brk_stopped = False
            if len(distinct_cands) > 1:
                run_tuple = tuple(_run_vals)
                if all(vs == run_tuple[:len(vs)] for vs in distinct_cands):
                    snap_lens = {len(vs) for vs in distinct_cands}
                    snapshots = []
                    if 0 in snap_lens:
                        snapshots.append(dict(local_vars))
                    for idx_n, i in enumerate(_run_vals, 1):
                        pre_iter_vars = dict(local_vars)
                        local_vars[loop_var] = ast_decl._int_literal_node(i)
                        iter_scope = [
                            {**hdr_cm, loop_var: i},
                            dict(hdr_pt),
                            ast_subst._bind_unroll_var(hdr_ucm, loop_var, i),
                        ]
                        _iter_jctx = {"cont": [], "brk": [], "stopped": None} if _has_jumps else None
                        _process_stmt_inline(body_stmt, local_vars, func_map, depth + 1,
                                             fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                             fn_unroll_const_map=fn_unroll_const_map, scope=iter_scope,
                                             size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                             nonconst_memo=nonconst_memo, dag_budget=loop_budget,
                                             ssa_bindings=ssa_bindings,
                                             decl_meta=(dict(decl_meta) if decl_meta is not None else None),
                                             jump_ctx=_iter_jctx)
                        if loop_budget[2] is None and loop_budget[7] > _FN_INLINE_CALL_CAP:
                            loop_budget[6] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
                            loop_budget[2] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
                        elif loop_budget[2] is None and loop_budget[9] > 16:
                            loop_budget[6] = ("fn-inline-size", loop_budget[3])
                            loop_budget[2] = ("fn-inline-size", loop_budget[3])
                        if loop_budget[2] is not None:
                            if _done_iters > 0:
                                local_vars.clear()
                                local_vars.update(pre_iter_vars)
                            _size_capped = True
                            break
                        _jstop = False
                        if _has_jumps:
                            _jok, _jstop = _apply_inline_iter_jumps(
                                local_vars, _iter_jctx, _all_brk_exits, _hdr_decls, decl_meta,
                                loop_budget, ssa_bindings, nonfold_ids, no_inv_ids,
                            )
                            if not _jok:
                                if _done_iters > 0:
                                    local_vars.clear()
                                    local_vars.update(pre_iter_vars)
                                _size_capped = True
                                break
                        if idx_n in snap_lens or (_jstop and any(sl >= idx_n for sl in snap_lens)):
                            _snap_c = dict(local_vars)
                            if _has_jumps and _all_brk_exits:
                                if not _mux_jump_snaps(
                                    _snap_c, _all_brk_exits, _hdr_decls, None,
                                    decl_meta=decl_meta, dag_budget=loop_budget,
                                    ssa_bindings=ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                ):
                                    if _done_iters > 0:
                                        local_vars.clear()
                                        local_vars.update(pre_iter_vars)
                                    _size_capped = True
                                    break
                            snapshots.append(_snap_c)
                        _done_iters = idx_n
                        if _jstop:
                            _brk_stopped = True
                            _run_capped = False
                            break
                    if not (_size_capped and _done_iters == 0):
                        if _size_capped or not snapshots:
                            snapshots.append(dict(local_vars))
                        _merge_fn_snapshots(local_vars, snapshots, skip_names=_hdr_decls,
                                            size_memo=size_memo, decl_meta=decl_meta)
                else:
                    if len(distinct_cands) > 16:
                        min_c = min(distinct_cands, key=len)
                        max_c = max(distinct_cands, key=len)
                        trimmed = [min_c]
                        for vs in distinct_cands:
                            if vs != min_c and vs != max_c:
                                trimmed.append(vs)
                                if len(trimmed) >= 15:
                                    break
                        if max_c != min_c:
                            trimmed.append(max_c)
                        distinct_cands = trimmed
                    snapshots = []
                    for vs in distinct_cands:
                        cand_vars = dict(local_vars)
                        cand_done = 0
                        _cand_brk = []
                        for i in vs:
                            pre_iter_vars = dict(cand_vars)
                            cand_vars[loop_var] = ast_decl._int_literal_node(i)
                            iter_scope = [
                                {**hdr_cm, loop_var: i},
                                dict(hdr_pt),
                                ast_subst._bind_unroll_var(hdr_ucm, loop_var, i),
                            ]
                            _iter_jctx = {"cont": [], "brk": [], "stopped": None} if _has_jumps else None
                            _process_stmt_inline(body_stmt, cand_vars, func_map, depth + 1,
                                                 fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                                 fn_unroll_const_map=fn_unroll_const_map, scope=iter_scope,
                                                 size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                                 nonconst_memo=nonconst_memo, dag_budget=loop_budget,
                                                 ssa_bindings=ssa_bindings,
                                                 decl_meta=(dict(decl_meta) if decl_meta is not None else None),
                                                 jump_ctx=_iter_jctx)
                            if loop_budget[2] is None and loop_budget[7] > _FN_INLINE_CALL_CAP:
                                loop_budget[6] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
                                loop_budget[2] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
                            elif loop_budget[2] is None and loop_budget[9] > 16:
                                loop_budget[6] = ("fn-inline-size", loop_budget[3])
                                loop_budget[2] = ("fn-inline-size", loop_budget[3])
                            if loop_budget[2] is not None:
                                cand_vars = pre_iter_vars
                                _size_capped = True
                                break
                            _jstop = False
                            if _has_jumps:
                                _jok, _jstop = _apply_inline_iter_jumps(
                                    cand_vars, _iter_jctx, _cand_brk, _hdr_decls, decl_meta,
                                    loop_budget, ssa_bindings, nonfold_ids, no_inv_ids,
                                )
                                if not _jok:
                                    cand_vars = pre_iter_vars
                                    _size_capped = True
                                    break
                            cand_done += 1
                            if _jstop:
                                break
                        if _has_jumps and _cand_brk and not _size_capped:
                            if not _mux_jump_snaps(
                                cand_vars, _cand_brk, _hdr_decls, None,
                                decl_meta=decl_meta, dag_budget=loop_budget,
                                ssa_bindings=ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                            ):
                                _size_capped = True
                        if cand_done > _done_iters:
                            _done_iters = cand_done
                        snapshots.append(cand_vars)
                        if _size_capped:
                            break
                    if not (_size_capped and _done_iters == 0):
                        _merge_fn_snapshots(local_vars, snapshots, skip_names=_hdr_decls,
                                            size_memo=size_memo, decl_meta=decl_meta)
            else:
                for idx_n, i in enumerate(_run_vals, 1):
                    pre_iter_vars = dict(local_vars)
                    local_vars[loop_var] = ast_decl._int_literal_node(i)
                    iter_scope = [
                        {**hdr_cm, loop_var: i},
                        dict(hdr_pt),
                        ast_subst._bind_unroll_var(hdr_ucm, loop_var, i),
                    ]
                    _iter_jctx = {"cont": [], "brk": [], "stopped": None} if _has_jumps else None
                    _process_stmt_inline(body_stmt, local_vars, func_map, depth + 1,
                                         fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                         fn_unroll_const_map=fn_unroll_const_map, scope=iter_scope,
                                         size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                         nonconst_memo=nonconst_memo, dag_budget=loop_budget,
                                         ssa_bindings=ssa_bindings,
                                         decl_meta=(dict(decl_meta) if decl_meta is not None else None),
                                         jump_ctx=_iter_jctx)
                    if loop_budget[2] is None and loop_budget[7] > _FN_INLINE_CALL_CAP:
                        loop_budget[6] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
                        loop_budget[2] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
                    elif loop_budget[2] is None and loop_budget[9] > 16:
                        loop_budget[6] = ("fn-inline-size", loop_budget[3])
                        loop_budget[2] = ("fn-inline-size", loop_budget[3])
                    if loop_budget[2] is not None:
                        if _done_iters > 0:
                            local_vars.clear()
                            local_vars.update(pre_iter_vars)
                        _size_capped = True
                        break
                    _jstop = False
                    if _has_jumps:
                        _jok, _jstop = _apply_inline_iter_jumps(
                            local_vars, _iter_jctx, _all_brk_exits, _hdr_decls, decl_meta,
                            loop_budget, ssa_bindings, nonfold_ids, no_inv_ids,
                        )
                        if not _jok:
                            if _done_iters > 0:
                                local_vars.clear()
                                local_vars.update(pre_iter_vars)
                            _size_capped = True
                            break
                    _done_iters = idx_n
                    if _jstop:
                        _brk_stopped = True
                        _run_capped = False
                        break
                if _has_jumps and _all_brk_exits and not _size_capped:
                    if not _mux_jump_snaps(
                        local_vars, _all_brk_exits, _hdr_decls, None,
                        decl_meta=decl_meta, dag_budget=loop_budget,
                        ssa_bindings=ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                    ):
                        _size_capped = True
            if _size_capped:
                _dag_budget_trip(
                    loop_budget, loop_var or "?", ast_loops._loop_body_lhs_names(body_stmt),
                    local_vars=local_vars, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                    loop_info=("fn-inline-size", loop_var, init_val,
                               stmt.get("stopExpr", {}).get("right"),
                               bound, cmp_op, step, _done_iters),
                )
                if _done_iters == 0:
                    local_vars.clear()
                    local_vars.update(loop_entry_vars)
                    _sw_msg = "function-inline for-loop tripped budget on first iter -- using single walk"
                else:
                    _sw_msg = "function-inline for-loop tripped budget -- trailing conservative single walk"
                _inline_single_walk_loop(
                    body_stmt, local_vars, func_map, depth + 1, scope,
                    fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
                    ("fn-inline-loop", loop_var or "for"),
                    _sw_msg,
                    loop_vars=_sw_lvars,
                    nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
                    dag_budget=loop_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
                    loop_cond_expr=stmt.get("stopExpr"),
                    loop_extra_exprs=_extract_for_header_exprs(stmt),
                )
            elif _run_capped:
                _inline_single_walk_loop(
                    body_stmt, local_vars, func_map, depth + 1, scope,
                    fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
                    ("unroll-cap", "fn-inline-for", loop_var),
                    "function-inline for-loop hit the %d cap -- trailing conservative single walk"
                    % fo4_state._UNROLL_CAP,
                    loop_vars=_sw_lvars,
                    nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
                    dag_budget=loop_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
                    loop_cond_expr=stmt.get("stopExpr"),
                    loop_extra_exprs=_extract_for_header_exprs(stmt),
                )
        finally:
            if dag_budget[8]:
                dag_budget[7] += loop_budget[7]
                dag_budget[9] += loop_budget[9] + (1 if loop_budget[2] is not None else 0)
            for _dn, (_had, _prev_v) in _saved_hdr.items():
                if _had:
                    local_vars[_dn] = _prev_v
                else:
                    local_vars.pop(_dn, None)
    elif k == "LoopStatement":
        row_tok = stmt.get("repeatOrWhile")
        row_txt = (row_tok.get("text", "") if isinstance(row_tok, dict) else "").lower()
        body_stmt = stmt.get("statement", {})
        if row_txt == "repeat":
            if _is_cons_budget(dag_budget):
                _inline_single_walk_loop(
                    body_stmt, local_vars, func_map, depth + 1, scope,
                    fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
                    ("fn-inline-loop", "repeat-cons"),
                    "function-inline repeat-loop in conservative mode -- using single walk",
                    nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
                    dag_budget=dag_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
                    loop_cond_expr=stmt.get("expr"),
                )
                return
            cnt_expr = stmt.get("expr")
            cnt_val = ast_decl._eval_select_index(cnt_expr, scope[0], scope[1]) if isinstance(cnt_expr, synth_ir.AST_NODE_TYPES) else None
            ucm = scope[2]
            _has_none_ucm = isinstance(ucm, tuple) and any(cm is None for cm in ucm)
            _run_counts = None
            if cnt_val is not None and cnt_val >= 0:
                _run_counts = (cnt_val,)
            elif isinstance(ucm, tuple) and ucm and not _has_none_ucm and isinstance(cnt_expr, synth_ir.AST_NODE_TYPES):
                _cands = []
                _all_ok = True
                for _cm in ucm:
                    _cv = ast_decl._eval_select_index(cnt_expr, _cm, None)
                    if _cv is None or _cv < 0:
                        _all_ok = False
                        break
                    _cands.append(_cv)
                if _all_ok and _cands:
                    _run_counts = tuple(sorted(set(_cands)))
            if _run_counts is None:
                _inline_single_walk_loop(
                    body_stmt, local_vars, func_map, depth + 1, scope,
                    fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
                    ("fn-inline-loop", "repeat-unres"),
                    "function-inline repeat-loop count unresolved -- using conservative single walk",
                    nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
                    dag_budget=dag_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
                    loop_cond_expr=stmt.get("expr"),
                )
                return
            max_iter = fo4_state._UNROLL_CAP
            _max_c = _run_counts[-1]
            _limit = min(_max_c, max_iter)
            _run_capped = _max_c > max_iter
            _size_capped = False
            _done_iters = 0
            _has_jumps = bool(ast_loops._stmt_jump_kinds(body_stmt))
            _all_brk_exits = []
            _brk_stopped = False
            loop_entry_vars = dict(local_vars)
            loop_budget = _fork_loop_budget(dag_budget)
            try:
                if len(_run_counts) > 1:
                    snap_set = {c for c in _run_counts if c <= _limit}
                    snapshots = []
                    if 0 in snap_set:
                        snapshots.append(dict(local_vars))
                    for idx_n in range(1, _limit + 1):
                        pre_iter_vars = dict(local_vars)
                        iter_scope = [dict(scope[0]), dict(scope[1]), scope[2]]
                        _iter_jctx = {"cont": [], "brk": [], "stopped": None} if _has_jumps else None
                        _process_stmt_inline(body_stmt, local_vars, func_map, depth + 1,
                                             fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                             fn_unroll_const_map=fn_unroll_const_map, scope=iter_scope,
                                             size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                             nonconst_memo=nonconst_memo, dag_budget=loop_budget,
                                             ssa_bindings=ssa_bindings,
                                             decl_meta=(dict(decl_meta) if decl_meta is not None else None),
                                             jump_ctx=_iter_jctx)
                        if loop_budget[2] is None and loop_budget[7] > _FN_INLINE_CALL_CAP:
                            loop_budget[6] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
                            loop_budget[2] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
                        elif loop_budget[2] is None and loop_budget[9] > 16:
                            loop_budget[6] = ("fn-inline-size", loop_budget[3])
                            loop_budget[2] = ("fn-inline-size", loop_budget[3])
                        if loop_budget[2] is not None:
                            if _done_iters > 0:
                                local_vars.clear()
                                local_vars.update(pre_iter_vars)
                            _size_capped = True
                            break
                        _jstop = False
                        if _has_jumps:
                            _jok, _jstop = _apply_inline_iter_jumps(
                                local_vars, _iter_jctx, _all_brk_exits, (), decl_meta,
                                loop_budget, ssa_bindings, nonfold_ids, no_inv_ids,
                            )
                            if not _jok:
                                if _done_iters > 0:
                                    local_vars.clear()
                                    local_vars.update(pre_iter_vars)
                                _size_capped = True
                                break
                        if idx_n in snap_set or (_jstop and any(sl >= idx_n for sl in snap_set)):
                            _snap_c = dict(local_vars)
                            if _has_jumps and _all_brk_exits:
                                if not _mux_jump_snaps(
                                    _snap_c, _all_brk_exits, (), None,
                                    decl_meta=decl_meta, dag_budget=loop_budget,
                                    ssa_bindings=ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                ):
                                    if _done_iters > 0:
                                        local_vars.clear()
                                        local_vars.update(pre_iter_vars)
                                    _size_capped = True
                                    break
                            snapshots.append(_snap_c)
                        _done_iters = idx_n
                        if _jstop:
                            _brk_stopped = True
                            _run_capped = False
                            break
                    if not (_size_capped and _done_iters == 0):
                        if _size_capped or not snapshots:
                            snapshots.append(dict(local_vars))
                        _merge_fn_snapshots(local_vars, snapshots, size_memo=size_memo, decl_meta=decl_meta)
                else:
                    for idx_n in range(1, _limit + 1):
                        pre_iter_vars = dict(local_vars)
                        iter_scope = [dict(scope[0]), dict(scope[1]), scope[2]]
                        _iter_jctx = {"cont": [], "brk": [], "stopped": None} if _has_jumps else None
                        _process_stmt_inline(body_stmt, local_vars, func_map, depth + 1,
                                             fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                             fn_unroll_const_map=fn_unroll_const_map, scope=iter_scope,
                                             size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                             nonconst_memo=nonconst_memo, dag_budget=loop_budget,
                                             ssa_bindings=ssa_bindings,
                                             decl_meta=(dict(decl_meta) if decl_meta is not None else None),
                                             jump_ctx=_iter_jctx)
                        if loop_budget[2] is None and loop_budget[7] > _FN_INLINE_CALL_CAP:
                            loop_budget[6] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
                            loop_budget[2] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
                        elif loop_budget[2] is None and loop_budget[9] > 16:
                            loop_budget[6] = ("fn-inline-size", loop_budget[3])
                            loop_budget[2] = ("fn-inline-size", loop_budget[3])
                        if loop_budget[2] is not None:
                            if _done_iters > 0:
                                local_vars.clear()
                                local_vars.update(pre_iter_vars)
                            _size_capped = True
                            break
                        _jstop = False
                        if _has_jumps:
                            _jok, _jstop = _apply_inline_iter_jumps(
                                local_vars, _iter_jctx, _all_brk_exits, (), decl_meta,
                                loop_budget, ssa_bindings, nonfold_ids, no_inv_ids,
                            )
                            if not _jok:
                                if _done_iters > 0:
                                    local_vars.clear()
                                    local_vars.update(pre_iter_vars)
                                _size_capped = True
                                break
                        _done_iters = idx_n
                        if _jstop:
                            _brk_stopped = True
                            _run_capped = False
                            break
                    if _has_jumps and _all_brk_exits and not _size_capped:
                        if not _mux_jump_snaps(
                            local_vars, _all_brk_exits, (), None,
                            decl_meta=decl_meta, dag_budget=loop_budget,
                            ssa_bindings=ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                        ):
                            _size_capped = True
                if _size_capped:
                    _dag_budget_trip(
                        loop_budget, "repeat", ast_loops._loop_body_lhs_names(body_stmt),
                        local_vars=local_vars, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                        loop_info=("fn-inline-size", "repeat", 0, cnt_expr,
                                   _max_c, "<", 1, _done_iters),
                    )
                    if _done_iters == 0:
                        local_vars.clear()
                        local_vars.update(loop_entry_vars)
                        _sw_msg = "function-inline repeat-loop tripped budget on first iter -- using single walk"
                    else:
                        _sw_msg = "function-inline repeat-loop tripped budget -- trailing conservative single walk"
                    _inline_single_walk_loop(
                        body_stmt, local_vars, func_map, depth + 1, scope,
                        fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
                        ("fn-inline-loop", "repeat-cons"),
                        _sw_msg,
                        nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
                        dag_budget=loop_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
                        loop_cond_expr=stmt.get("expr"),
                    )
                elif _run_capped:
                    _inline_single_walk_loop(
                        body_stmt, local_vars, func_map, depth + 1, scope,
                        fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
                        ("unroll-cap", "fn-inline-repeat", "repeat"),
                        "function-inline repeat-loop hit the %d cap -- trailing conservative single walk"
                        % fo4_state._UNROLL_CAP,
                        nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
                        dag_budget=loop_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
                        loop_cond_expr=stmt.get("expr"),
                    )
            finally:
                if dag_budget[8]:
                    dag_budget[7] += loop_budget[7]
                    dag_budget[9] += loop_budget[9] + (1 if loop_budget[2] is not None else 0)
        else:
            _inline_single_walk_loop(
                body_stmt, local_vars, func_map, depth + 1, scope,
                fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
                ("fn-inline-loop", "while"),
                "function-inline while-loop -- using conservative single walk",
                nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
                dag_budget=dag_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
                loop_cond_expr=stmt.get("expr"),
            )
    elif k == "DoWhileStatement":
        _inline_single_walk_loop(
            stmt.get("statement", {}), local_vars, func_map, depth + 1, scope,
            fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
            ("fn-inline-loop", "do-while"),
            "function-inline do-while loop -- using conservative single walk",
            nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
            dag_budget=dag_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
            loop_cond_expr=stmt.get("expr"),
        )
    elif k == "ForeachLoopStatement":
        _fe_vars = [
            get_text_safe(lv.get("identifier"))
            for lv in ((stmt.get("loopList") or {}).get("loopVariables") or ())
            if isinstance(lv, synth_ir.AST_NODE_TYPES) and lv.get("kind") == "IdentifierName"
        ]
        _inline_single_walk_loop(
            stmt.get("statement", {}), local_vars, func_map, depth + 1, scope,
            fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
            ("fn-inline-loop", "foreach"),
            "function-inline foreach-loop -- using conservative single walk",
            loop_vars=_fe_vars,
            nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
            dag_budget=dag_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
        )
    elif k == "ForeverStatement":
        _inline_single_walk_loop(
            stmt.get("statement", {}), local_vars, func_map, depth + 1, scope,
            fn_const_map, fn_param_types, fn_unroll_const_map, size_memo,
            ("fn-inline-loop", "forever"),
            "function-inline forever-loop -- using conservative single walk",
            nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, nonconst_memo=nonconst_memo,
            dag_budget=dag_budget, ssa_bindings=ssa_bindings, decl_meta=decl_meta,
        )
    elif k == "ConditionalStatement":
        # `if (p) lhs = e1; [else lhs = e2;]` inside a function body. Without
        # this branch the inliner used to silently drop the conditional --
        # the local kept its initial value and the whole function call
        # collapsed to a Const/Param. Real-world hit: hazard-detect funcs
        # of the form `h = 0; if (cond[i]) h = 1; return h;` resolved
        # to literal 0 and the entire combinational chain disappeared.
        # Build a ConditionalExpression for every local that either branch
        # touched so calculate_tree_delay walks both arms as a Mux2:1.
        pred_expr = ast_loops._extract_predicate_expr(stmt.get("predicate"))
        if pred_expr is None: return
        # Substitute formals -> actuals in the predicate NOW. The final
        # _substitute_idents pass in inline_function_call only walks the
        # return expression tree once and does NOT recurse through the
        # bodies of values pulled out of local_vars (it deep-copies and
        # returns), so any formal-name reference left raw here would leak
        # out unresolved -- the walker would silently fold the comparator
        # tree to a Startpoint chain.
        pred_expr, _ = _eval_cond_expr_inline(
            pred_expr, local_vars, func_map, scope,
            fn_const_map, fn_param_types, fn_unroll_const_map,
            size_memo, nonfold_ids, no_inv_ids, nonconst_memo,
            dag_budget, var_label="if-pred", ssa_bindings=ssa_bindings,
        )
        if dag_budget[8] and dag_budget[2] is not None:
            return
        then_branch = stmt.get("statement")
        else_branch = stmt.get("elseClause")
        if jump_ctx is not None:
            _pcv = _eval_const_int(pred_expr, scope[0])
            if _pcv is not None:
                _taken = then_branch if _pcv != 0 else else_branch
                if isinstance(_taken, synth_ir.AST_NODE_TYPES):
                    _tscope = [dict(scope[0]), dict(scope[1]), scope[2]]
                    _process_stmt_inline(_taken, local_vars, func_map, depth + 1,
                                         fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                         fn_unroll_const_map=fn_unroll_const_map, scope=_tscope,
                                         size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                         nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                                         ssa_bindings=ssa_bindings,
                                         decl_meta=(dict(decl_meta) if decl_meta is not None else None),
                                         jump_ctx=jump_ctx)
                return
        prior = dict(local_vars)
        then_vars = dict(local_vars)
        then_jctx = {"cont": [], "brk": [], "stopped": None} if jump_ctx is not None else None
        if isinstance(then_branch, synth_ir.AST_NODE_TYPES):
            then_scope = [dict(scope[0]), dict(scope[1]), scope[2]]
            _process_stmt_inline(then_branch, then_vars, func_map, depth + 1,
                                 fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                 fn_unroll_const_map=fn_unroll_const_map, scope=then_scope,
                                 size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                 nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                                 ssa_bindings=ssa_bindings,
                                 decl_meta=(dict(decl_meta) if decl_meta is not None else None),
                                 jump_ctx=then_jctx)
            if dag_budget[8] and dag_budget[2] is not None:
                return
        else_vars = dict(local_vars)
        else_jctx = {"cont": [], "brk": [], "stopped": None} if jump_ctx is not None else None
        if isinstance(else_branch, synth_ir.AST_NODE_TYPES):
            else_scope = [dict(scope[0]), dict(scope[1]), scope[2]]
            _process_stmt_inline(else_branch, else_vars, func_map, depth + 1,
                                 fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                 fn_unroll_const_map=fn_unroll_const_map, scope=else_scope,
                                 size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                 nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                                 ssa_bindings=ssa_bindings,
                                 decl_meta=(dict(decl_meta) if decl_meta is not None else None),
                                 jump_ctx=else_jctx)
            if dag_budget[8] and dag_budget[2] is not None:
                return
        _if_set_stop = None
        if jump_ctx is not None:
            _neg_pred = {"kind": "UnaryLogicalNotExpression", "operand": pred_expr}
            for _jk_key in ("cont", "brk"):
                for _g, _sn in then_jctx[_jk_key]:
                    _cg = _combine_jump_guard(pred_expr, _g, dag_budget, ssa_bindings, nonfold_ids, no_inv_ids)
                    jump_ctx[_jk_key].append((_cg, _sn))
                for _g, _sn in else_jctx[_jk_key]:
                    _cg = _combine_jump_guard(_neg_pred, _g, dag_budget, ssa_bindings, nonfold_ids, no_inv_ids)
                    jump_ctx[_jk_key].append((_cg, _sn))
            _t_stop = then_jctx["stopped"]
            _e_stop = else_jctx["stopped"]
            if _t_stop is not None and _e_stop is None:
                if not then_jctx.get("stop_emitted"):
                    jump_ctx[_t_stop].append((pred_expr, dict(then_vars)))
                local_vars.clear()
                local_vars.update(else_vars)
                return
            if _t_stop is None and _e_stop is not None:
                if not else_jctx.get("stop_emitted"):
                    jump_ctx[_e_stop].append((_neg_pred, dict(else_vars)))
                local_vars.clear()
                local_vars.update(then_vars)
                return
            if _t_stop is not None and _e_stop is not None:
                if _t_stop == _e_stop:
                    if then_jctx.get("stop_emitted") or else_jctx.get("stop_emitted"):
                        if not then_jctx.get("stop_emitted"):
                            jump_ctx[_t_stop].append((pred_expr, dict(then_vars)))
                        if not else_jctx.get("stop_emitted"):
                            jump_ctx[_e_stop].append((_neg_pred, dict(else_vars)))
                        jump_ctx["stopped"] = _t_stop
                        jump_ctx["stop_emitted"] = True
                        return
                    _if_set_stop = _t_stop
                elif _t_stop == "brk":
                    if not then_jctx.get("stop_emitted"):
                        jump_ctx["brk"].append((pred_expr, dict(then_vars)))
                    if not else_jctx.get("stop_emitted"):
                        jump_ctx["cont"].append((_neg_pred, dict(else_vars)))
                    jump_ctx["stopped"] = "cont"
                    jump_ctx["stop_emitted"] = True
                    return
                else:
                    if not else_jctx.get("stop_emitted"):
                        jump_ctx["brk"].append((_neg_pred, dict(else_vars)))
                    if not then_jctx.get("stop_emitted"):
                        jump_ctx["cont"].append((pred_expr, dict(then_vars)))
                    jump_ctx["stopped"] = "cont"
                    jump_ctx["stop_emitted"] = True
                    return
        # Find names whose value changed in either branch relative to
        # `prior`, then mux them. `is` identity-compare is enough because
        # _process_stmt_inline always rebinds via fresh dict entries.
        touched: set[str] = set()
        for nm, v in then_vars.items():
            if prior.get(nm) is not v: touched.add(nm)
        for nm, v in else_vars.items():
            if prior.get(nm) is not v: touched.add(nm)
        for nm in prior:
            if nm not in then_vars or nm not in else_vars:
                touched.add(nm)
        zero = {"kind": "IntegerLiteralExpression",
                "literal": {"kind": "IntegerLiteral", "text": "0"}}
        touched_sorted = sorted(touched)
        for nm in touched_sorted:
            t_val = _branch_var_val(then_vars, nm, prior, zero)
            e_val = _branch_var_val(else_vars, nm, prior, zero)
            cond_node = {
                "kind": "ConditionalExpression",
                "predicate": pred_expr,
                "left": t_val,
                "right": e_val,
            }
            if (no_inv_ids is not None and id(pred_expr) in no_inv_ids
                    and id(t_val) in no_inv_ids and id(e_val) in no_inv_ids):
                no_inv_ids[id(cond_node)] = cond_node
            if decl_meta is not None and nm in decl_meta:
                cond_node = ast_subst._stamp_decl_meta_on_node(
                    cond_node, decl_meta[nm],
                    nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, dag_budget=dag_budget,
                )
            if dag_budget[2] is None and _dag_budget_account(cond_node, dag_budget):
                _dag_budget_trip(dag_budget, nm, touched_sorted, local_vars, nonfold_ids, no_inv_ids)
            local_vars[nm] = _maybe_checkpoint_ssa(
                cond_node, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
            )
        if _if_set_stop is not None:
            jump_ctx["stopped"] = _if_set_stop
    elif k == "CaseStatement":
        # case (sel) v1: lhs = e1; v2: lhs = e2; default: lhs = ed;
        # Same shape as if/else chains. Build a nested ConditionalExpression
        # using sel==v_i as each predicate -- the walker treats nested
        # ternaries as a priority Mux which matches synthesis behaviour.
        sel_expr = stmt.get("expr") or stmt.get("expression")
        if not isinstance(sel_expr, synth_ir.AST_NODE_TYPES): return
        sel_expr, _ = _eval_cond_expr_inline(
            sel_expr, local_vars, func_map, scope,
            fn_const_map, fn_param_types, fn_unroll_const_map,
            size_memo, nonfold_ids, no_inv_ids, nonconst_memo,
            dag_budget, var_label="case-sel", ssa_bindings=ssa_bindings,
        )
        if dag_budget[8] and dag_budget[2] is not None:
            return
        prior = dict(local_vars)
        # Process the default arm first as the fallback; then iterate the
        # explicit arms in REVERSE so each iteration wraps the previous in
        # `sel==v_i ? arm_i : prev`. The result is `arm_0 ? : arm_1 ? : ... : default`.
        default_vars = dict(local_vars)
        default_jctx = {"cont": [], "brk": [], "stopped": None} if jump_ctx is not None else None
        has_default = False
        arms: list[tuple[dict, dict]] = []  # [(sel_value_expr, post_vars), ...]
        arm_jctxs = []
        for it in stmt.get("items", []) or []:
            if dag_budget[8] and dag_budget[2] is not None:
                return
            if not isinstance(it, synth_ir.AST_NODE_TYPES): continue
            ik = it.get("kind", "")
            body = it.get("clause") or it.get("statement") or it.get("body")
            if ik == "DefaultCaseItem":
                has_default = True
                if isinstance(body, synth_ir.AST_NODE_TYPES):
                    def_scope = [dict(scope[0]), dict(scope[1]), scope[2]]
                    _process_stmt_inline(body, default_vars, func_map, depth + 1,
                                         fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                         fn_unroll_const_map=fn_unroll_const_map, scope=def_scope,
                                         size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                         nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                                         ssa_bindings=ssa_bindings,
                                         decl_meta=(dict(decl_meta) if decl_meta is not None else None),
                                         jump_ctx=default_jctx)
            else:
                # StandardCaseItem-style: extract the first selector value
                # for the equality test. Multi-value items get folded under
                # the first selector (good enough for delay estimation; the
                # walker treats it as a Mux either way).
                sel_vals = it.get("expressions") or it.get("expressionList") or []
                if isinstance(sel_vals, synth_ir.AST_NODE_TYPES): sel_vals = [sel_vals]
                first_sel = None
                for v in sel_vals:
                    if isinstance(v, synth_ir.AST_NODE_TYPES):
                        first_sel = v
                        break
                if first_sel is None or not isinstance(body, synth_ir.AST_NODE_TYPES): continue
                first_sel, _ = _eval_cond_expr_inline(
                    first_sel, local_vars, func_map, scope,
                    fn_const_map, fn_param_types, fn_unroll_const_map,
                    size_memo, nonfold_ids, no_inv_ids, nonconst_memo,
                    dag_budget, var_label="case-item", ssa_bindings=ssa_bindings,
                )
                if dag_budget[8] and dag_budget[2] is not None:
                    return
                arm_vars = dict(local_vars)
                arm_jctx = {"cont": [], "brk": [], "stopped": None} if jump_ctx is not None else None
                arm_scope = [dict(scope[0]), dict(scope[1]), scope[2]]
                _process_stmt_inline(body, arm_vars, func_map, depth + 1,
                                     fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                     fn_unroll_const_map=fn_unroll_const_map, scope=arm_scope,
                                     size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                                     nonconst_memo=nonconst_memo, dag_budget=dag_budget,
                                     ssa_bindings=ssa_bindings,
                                     decl_meta=(dict(decl_meta) if decl_meta is not None else None),
                                     jump_ctx=arm_jctx)
                arms.append((first_sel, arm_vars))
                if jump_ctx is not None:
                    arm_jctxs.append(arm_jctx)
        if dag_budget[8] and dag_budget[2] is not None:
            return
        _case_set_stop = None
        _merge_arms = arms
        _merge_default = default_vars
        if jump_ctx is not None:
            _eq_nodes = [
                {
                    "kind": "EqualityExpression",
                    "left": sel_expr,
                    "right": sv,
                    "operatorToken": {"kind": "DoubleEquals", "text": "=="},
                }
                for sv, _ in arms
            ]
            for _eq_n, _aj in zip(_eq_nodes, arm_jctxs):
                for _jk_key in ("cont", "brk"):
                    for _g, _sn in _aj[_jk_key]:
                        _cg = _combine_jump_guard(_eq_n, _g, dag_budget, ssa_bindings, nonfold_ids, no_inv_ids)
                        jump_ctx[_jk_key].append((_cg, _sn))
            if _eq_nodes:
                _any_eq = _eq_nodes[0]
                for _eq_n in _eq_nodes[1:]:
                    _any_eq = {
                        "kind": "BinaryExpression",
                        "left": _any_eq,
                        "operatorToken": {"kind": "Punct", "text": "||"},
                        "right": _eq_n,
                    }
                _def_guard = _maybe_checkpoint_ssa(
                    {"kind": "UnaryLogicalNotExpression", "operand": _any_eq},
                    dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                )
            else:
                _def_guard = ast_decl._int_literal_node(1)
            for _jk_key in ("cont", "brk"):
                for _g, _sn in default_jctx[_jk_key]:
                    _cg = _combine_jump_guard(_def_guard, _g, dag_budget, ssa_bindings, nonfold_ids, no_inv_ids)
                    jump_ctx[_jk_key].append((_cg, _sn))
            _any_stopped = any(_aj["stopped"] is not None for _aj in arm_jctxs) or (
                default_jctx["stopped"] is not None
            )
            if _any_stopped:
                _surv_arms = []
                for (_sv, _av), _eq_n, _aj in zip(arms, _eq_nodes, arm_jctxs):
                    if _aj["stopped"] is not None:
                        if not _aj.get("stop_emitted"):
                            jump_ctx[_aj["stopped"]].append((_eq_n, dict(_av)))
                    else:
                        _surv_arms.append((_sv, _av))
                _def_stopped = default_jctx["stopped"] is not None
                if _def_stopped and not default_jctx.get("stop_emitted"):
                    jump_ctx[default_jctx["stopped"]].append((_def_guard, dict(default_vars)))
                if not _surv_arms and _def_stopped:
                    _stops = {_aj["stopped"] for _aj in arm_jctxs} | {default_jctx["stopped"]}
                    jump_ctx["stopped"] = next(iter(_stops)) if len(_stops) == 1 else "cont"
                    jump_ctx["stop_emitted"] = True
                    return
                _merge_arms = _surv_arms
                if _def_stopped and _surv_arms:
                    _merge_default = _surv_arms[-1][1]
                    _merge_arms = _surv_arms[:-1]
        touched = set()
        for _, av in _merge_arms:
            for nm, v in av.items():
                if prior.get(nm) is not v: touched.add(nm)
        for nm, v in _merge_default.items():
            if prior.get(nm) is not v: touched.add(nm)
        for nm in prior:
            if nm not in _merge_default or any(nm not in av for _, av in _merge_arms):
                touched.add(nm)
        zero = {"kind": "IntegerLiteralExpression",
                "literal": {"kind": "IntegerLiteral", "text": "0"}}
        touched_sorted = sorted(touched)
        for nm in touched_sorted:
            def_val = _branch_var_val(_merge_default, nm, prior, zero)
            cur = def_val
            for sel_val, av in reversed(_merge_arms):
                arm_v = _branch_var_val(av, nm, prior, zero)
                eq_pred = {
                    "kind": "EqualityExpression",
                    "left": sel_expr,
                    "right": sel_val,
                    "operatorToken": {"kind": "DoubleEquals", "text": "=="},
                }
                cur = {
                    "kind": "ConditionalExpression",
                    "predicate": eq_pred,
                    "left": arm_v,
                    "right": cur,
                }
            if decl_meta is not None and nm in decl_meta:
                cur = ast_subst._stamp_decl_meta_on_node(
                    cur, decl_meta[nm],
                    nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids, dag_budget=dag_budget,
                )
            if dag_budget[2] is None and _dag_budget_account(cur, dag_budget):
                _dag_budget_trip(dag_budget, nm, touched_sorted, local_vars, nonfold_ids, no_inv_ids)
            local_vars[nm] = _maybe_checkpoint_ssa(
                cur, dag_budget, ssa_bindings, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids
            )
        if _case_set_stop is not None:
            jump_ctx["stopped"] = _case_set_stop


    # ReturnStatement is handled at the caller level (inline_function_call
    # breaks on the first ReturnStatement and uses its returnValue).



def _extract_call_fname(invocation):
    """Return the function name from an InvocationExpression's `left`.

    Handles:
      * `foo(...)`                -> IdentifierName(foo)
      * `pkg::foo(...)`           -> ScopedName(left=pkg, right=foo)
      * `outer::pkg::foo(...)`    -> nested ScopedName; rightmost wins
      * `cls#(...)::foo(...)`     -> ClassScopedName (same shape as ScopedName)

    The per-module func_map is keyed by bare function name only (`foo`),
    so we always return the rightmost identifier text. Returns "" when
    no name can be extracted -- the caller logs a bounded diagnostic.
    """
    if not isinstance(invocation, synth_ir.AST_NODE_TYPES): return ""
    left = invocation.get("left", {})
    if not isinstance(left, synth_ir.AST_NODE_TYPES): return ""

    def _leaf(n, depth=0):
        if not isinstance(n, synth_ir.AST_NODE_TYPES) or depth > 6: return ""
        k = n.get("kind", "")
        if k == "IdentifierName":
            ident = n.get("identifier", {})
            return ident.get("text", "") if isinstance(ident, dict) else ""
        if k in ("ScopedName", "ClassScopedName"):
            # Rightmost segment is the actual function name; recurse so
            # nested scopes (a::b::c) still resolve to `c`.
            return _leaf(n.get("right", {}), depth + 1)
        if k == "MemberAccessExpression":
            # obj.method() -- method name is in `name`/`member`.
            for key in ("name", "member"):
                v = n.get(key)
                if isinstance(v, synth_ir.AST_NODE_TYPES):
                    nm = _leaf(v, depth + 1)
                    if nm: return nm
                if isinstance(v, str): return v
            return ""
        return ""

    return _leaf(left)


def _body_has_return_stmt(items):
    """Read-only: True if a ReturnStatement appears anywhere in the function
    body (descending into block wrappers). Diagnostic helper only."""
    found = [False]
    def walk(n):
        if found[0]: return
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            k = n.get("kind", "")
            if k == "ReturnStatement": found[0] = True; return
            if k == "FunctionDeclaration": return  # skip a nested function's return
            for v in n.values(): walk(v)
        elif isinstance(n, list):
            for it in n: walk(it)
    walk(items)
    return found[0]


def _body_assigns_func_name(items, fname):
    """Read-only: True if the body assigns to the function name (the
    SystemVerilog `funcname = expr;` return idiom), descending into block
    wrappers. Diagnostic helper only."""
    found = [False]
    def walk(n):
        if found[0]: return
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            k = n.get("kind", "")
            if k == "FunctionDeclaration": return
            expr = n.get("expr") if k == "ExpressionStatement" else (n if k == "AssignmentExpression" else None)
            if isinstance(expr, synth_ir.AST_NODE_TYPES) and expr.get("kind") == "AssignmentExpression":
                if extract_single_name(expr.get("left", {})) == fname:
                    found[0] = True; return
            for v in n.values(): walk(v)
        elif isinstance(n, list):
            for it in n: walk(it)
    walk(items)
    return found[0]


def _func_has_loop(items):
    """Iterative read-only check for loop statements in a function body."""
    if not items:
        return False
    stack = list(items)
    seen = set()
    while stack:
        cur = stack.pop()
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            k = cur.get("kind", "")
            if k == "FunctionDeclaration":
                continue
            if k in ast_loops._LOOP_STMT_KINDS:
                return True
            for v in cur.values():
                if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(v)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
    return False


_SCALAR_FORMAL_KINDS = frozenset((
    "LogicType", "BitType", "RegType", "ImplicitType",
    "IntType", "IntegerType", "ShortIntType", "LongIntType", "ByteType",
))


_DISALLOWED_TPL_ACTUAL_KINDS = frozenset((
    "InlinedStructReturn", "ArtificialCoverMax",
    "IntegerLiteralExpression", "IntegerVectorExpression",
    "UnbasedUnsizedLiteralExpression", "RealLiteralExpression",
))


def inline_function_call(invocation, func_map, depth=0, caller_cm=None, caller_pt=None,
                         fn_const_map=None, fn_param_types=None,
                         caller_ucm=None, fn_unroll_const_map=None,
                         size_memo=None, nonfold_ids=None, no_inv_ids=None,
                         nonconst_memo=None, dag_budget=None):
    if depth > 8: return None
    if not isinstance(invocation, synth_ir.AST_NODE_TYPES): return None
    fname = _extract_call_fname(invocation)
    if not fname:
        # SV system functions ($clog2, $bits, $signed, $cast, ...) appear
        # as SystemName / SystemSubroutineName. They aren't in the user
        # function map by design, so suppress them from the diag counter
        # -- otherwise they swamp it on any sizeable RTL.
        left = invocation.get("left", {}) if isinstance(invocation, synth_ir.AST_NODE_TYPES) else {}
        left_kind = left.get("kind") if isinstance(left, synth_ir.AST_NODE_TYPES) else None
        if left_kind in ("SystemName", "SystemSubroutineName"):
            return None
        # Bounded diagnostic: capture the first 5 misses so the operator
        # can grep [INLINE-DIAG] in logs to see what shapes are slipping
        # through. Cap is hard-coded -- 500+ calls on a real design would
        # otherwise blow the log size.
        if fo4_state._INLINE_DIAG["name_misses"] < 5:
            left = invocation.get("left", {}) if isinstance(invocation, synth_ir.AST_NODE_TYPES) else {}
            left_kind = left.get("kind") if isinstance(left, synth_ir.AST_NODE_TYPES) else None
            fo4_state._INLINE_DIAG["samples"].append({
                "stage": "name_extract",
                "call_kind": invocation.get("kind"),
                "left_kind": left_kind,
                "left_keys": list(left.keys())[:6] if isinstance(left, synth_ir.AST_NODE_TYPES) else [],
            })
        fo4_state._INLINE_DIAG["name_misses"] += 1
        return None
    if fname not in func_map:
        if fo4_state._INLINE_DIAG["lookup_misses"] < 5:
            fo4_state._INLINE_DIAG["samples"].append({
                "stage": "func_map_lookup",
                "fname": fname,
                "known_funcs_sample": list(func_map.keys())[:6],
            })
        # Bounded INFO diagnostic (max 10): a call name was extracted but the
        # function isn't in func_map -- e.g. defined in a package/scope that
        # wasn't collected. Surfaces fname + a sample of known function names.
        if fo4_state._INLINE_DIAG["funcmap_miss"] < 10:
            fo4_state._INLINE_DIAG["funcmap_miss"] += 1
            logging.getLogger(__name__).info(
                "[FUNC-MAP-MISS] fname=%s known_funcs=%s",
                fname, list(func_map.keys())[:5])
        fo4_state._INLINE_DIAG["lookup_misses"] += 1
        return None
    func = func_map[fname]
    formals = func["formals"]
    return_expr = func["return_expr"]
    if return_expr is None:
        # Bounded diagnostic (max 20): a function reached inlining but no return
        # expression was extracted. Distinguish "has a ReturnStatement we
        # failed to read" from "uses the `funcname = expr` return idiom (no
        # ReturnStatement at all)". Logic-free -- the bail below is unchanged.
        if fo4_state._INLINE_DIAG["return_miss"] < 20:
            fo4_state._INLINE_DIAG["return_miss"] += 1
            _items = func.get("items", []) or []
            logging.getLogger(__name__).debug(
                "[RETURN-MISS] fname=%s body_stmts=%d has_ReturnStatement=%s "
                "has_func_name_assign=%s",
                fname, len(_items), _body_has_return_stmt(_items),
                _body_assigns_func_name(_items, fname))
        return None

    # Extract actual args. slang's `ArgumentList.parameters` interleaves
    # OrderedArgument / NamedArgument entries with `Comma` separator
    # tokens (`[OrderedArg, Comma, OrderedArg, Comma, OrderedArg]`).
    # Filter to argument-bearing kinds only -- otherwise the second
    # formal binds to a Comma node, the third formal grabs what should
    # have been the second actual, and the last actual is lost, which
    # silently breaks every multi-arg function inline.
    # W19 item 2 (ruled): NAMED arguments bind BY NAME -- slang carries
    # the formal's name on every NamedArgument/NamedPortConnection node
    # and the old flat `zip(formals, actuals)` ignored it, so
    # `f(.b(x), .a(y))` bound a<-x / b<-y (measured mis-bind, review leg
    # 3, 42.9.5a). Positional actuals still bind in declaration order;
    # legal SV puts positionals before named and they never overlap.
    positional = []
    named = {}
    args_node = invocation.get("arguments", {})
    if isinstance(args_node, synth_ir.AST_NODE_TYPES):
        for key in ("parameters", "arguments"):
            found_any = False
            for p in args_node.get(key, []) or []:
                if not isinstance(p, synth_ir.AST_NODE_TYPES): continue
                pk = p.get("kind", "")
                if pk in ("NamedArgument", "NamedPortConnection"):
                    _nm = p.get("name", {})
                    _nm = _nm.get("text", "") if isinstance(_nm, dict) else ""
                    _ex = ast_decl._unwrap_prop_seq(p.get("expr", p))
                    if _nm:
                        named[_nm] = _ex
                    else:
                        positional.append(_ex)   # nameless: keep old order
                    found_any = True
                elif pk in ("OrderedArgument", "OrderedPortConnection"):
                    positional.append(ast_decl._unwrap_prop_seq(p.get("expr", p)))
                    found_any = True
                elif pk and pk not in ("Comma", "Token"):
                    # Unknown wrapper -- still try to extract an expression.
                    inner = p.get("expr")
                    if isinstance(inner, synth_ir.AST_NODE_TYPES):
                        positional.append(ast_decl._unwrap_prop_seq(inner))
                        found_any = True
            if found_any: break

    _base_cm = func["scope_cm"] if "scope_cm" in func else fn_const_map
    _base_pt = func.get("scope_pt") if "scope_cm" in func else fn_param_types
    _base_ucm = None if "scope_cm" in func else fn_unroll_const_map
    _fn_bound = set(formals)
    if fname:
        _fn_bound.add(fname)
    _def_base_cm = ast_decl._strip_shadow(_base_cm, _fn_bound) or {}
    _def_base_pt = ast_decl._strip_shadow(_base_pt, _fn_bound)
    _callee_cm = dict(_def_base_cm)
    _callee_pt = dict(_def_base_pt or {})
    _callee_ucm = ast_subst._strip_shadow_unroll(_base_ucm, _fn_bound)
    _formal_types = func.get("formal_types") or {}
    _fn_written_bases = _collect_proc_written_bases(func["items"], func_map=func_map)

    _size_memo = size_memo if size_memo is not None else {}
    _nonfold_ids = nonfold_ids if nonfold_ids is not None else {}
    _no_inv_ids = no_inv_ids if no_inv_ids is not None else {}
    _nonconst_memo = nonconst_memo if nonconst_memo is not None else {}
    _dag_budget = dag_budget if dag_budget is not None else _make_dag_budget()
    local_vars = {}
    _ssa_bindings = []
    _decl_meta = {}
    for _fm_n in formals:
        if _fm_n in _formal_types:
            _fm_meta = ast_subst._extract_decl_packed_meta(_formal_types[_fm_n], _base_cm)
            if _fm_meta[0] is not None or _fm_meta[1] is not None:
                _decl_meta[_fm_n] = _fm_meta
    _pos_idx = 0
    _defaults = func.get("defaults", {}) or {}
    for f in formals:
        if f in named or _pos_idx < len(positional):
            if f in named:
                _raw_act = named[f]
            else:
                _raw_act = positional[_pos_idx]
                _pos_idx += 1
            _act = inline_calls_in_tree(
                _raw_act, func_map,
                caller_cm=caller_cm, caller_pt=caller_pt,
                fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                caller_ucm=caller_ucm, fn_unroll_const_map=fn_unroll_const_map,
                size_memo=_size_memo, nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids,
                nonconst_memo=_nonconst_memo, dag_budget=_dag_budget,
            )
            local_vars[f] = (
                ast_subst._stamp_decl_meta_on_node(
                    _act, _decl_meta[f],
                    nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids, dag_budget=_dag_budget,
                )
                if f in _decl_meta else _act
            )
            if f not in _fn_written_bases and f in _formal_types:
                _ft_info = ast_decl._param_decl_type_info(_formal_types[f], _base_cm)
                if _ft_info is not None:
                    _same_act = (_act is _raw_act)
                    _ev_cm, _ev_pt = (caller_cm, caller_pt) if _same_act else (None, None)
                    _ev_keys = frozenset(_ev_cm.keys()) if isinstance(_ev_cm, dict) and _ev_cm else frozenset()
                    if len(_nonconst_memo) > 32 and _ev_keys not in _nonconst_memo:
                        _nonconst_memo.clear()
                    _nc_set = _nonconst_memo.setdefault(_ev_keys, {})
                    if ast_subst._expr_proven_nonconst(_act, _ev_keys, _nc_set):
                        _av = None
                    else:
                        _av = ast_decl._eval_select_index(_act, _ev_cm, _ev_pt)
                    _tv = ast_decl._apply_param_decl_type(_av, _formal_types[f], _base_cm)
                    if _tv is not None:
                        _callee_cm[f] = _tv
                        _callee_pt[f] = _ft_info
                        _callee_ucm = ast_subst._merge_unroll_dict(_callee_ucm, {f: _tv})
                    elif caller_ucm is not None and _same_act:
                        _c_list = (caller_ucm,) if isinstance(caller_ucm, dict) else tuple(caller_ucm)
                        _ucm_keys = frozenset().union(*(cm.keys() for cm in _c_list if isinstance(cm, synth_ir.AST_NODE_TYPES)))
                        if len(_nonconst_memo) > 32 and _ucm_keys not in _nonconst_memo:
                            _nonconst_memo.clear()
                        _unc_set = _nonconst_memo.setdefault(_ucm_keys, {})
                        if ast_subst._expr_proven_nonconst(_raw_act, _ucm_keys, _unc_set):
                            _cand_vals = ()
                        else:
                            _cand_vals = [
                                ast_decl._apply_param_decl_type(
                                    ast_decl._eval_select_index(_raw_act, _cm, None),
                                    _formal_types[f], _base_cm,
                                ) if isinstance(_cm, dict) else None
                                for _cm in _c_list
                            ]
                        if any(_cv is not None for _cv in _cand_vals):
                            if _callee_ucm is None:
                                _callee_ucm = tuple(None if _cv is None else {**_def_base_cm, f: _cv} for _cv in _cand_vals)
                            elif isinstance(_callee_ucm, dict):
                                _callee_ucm = tuple(None if _cv is None else {**_callee_ucm, f: _cv} for _cv in _cand_vals)
                            elif len(_callee_ucm) == len(_cand_vals):
                                _callee_ucm = tuple(
                                    None if (_uc is None or _cv is None) else {**_uc, f: _cv}
                                    for _uc, _cv in zip(_callee_ucm, _cand_vals)
                                )
                            else:
                                _callee_ucm = tuple(None if _cv is None else {**_def_base_cm, f: _cv} for _cv in _cand_vals)
        elif f in _defaults:
            # W19 review fix (MAJOR): an omitted defaulted formal binds
            # to its DECLARATION DEFAULT -- SV semantics; leaving it
            # unbound fabricated a phantom startpoint billed at the
            # declared width (measured: +4.5 on |16'h0).
            _def_expr = ast_subst._fold_const_selects(copy.deepcopy(_defaults[f]), _def_base_cm, _def_base_pt)
            local_vars[f] = (
                ast_subst._stamp_decl_meta_on_node(
                    _def_expr, _decl_meta[f],
                    nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids, dag_budget=_dag_budget,
                )
                if f in _decl_meta else _def_expr
            )
            if f not in _fn_written_bases and f in _formal_types:
                _ft_info = ast_decl._param_decl_type_info(_formal_types[f], _base_cm)
                if _ft_info is not None:
                    _av = ast_decl._eval_select_index(_def_expr, _def_base_cm, _def_base_pt)
                    _tv = ast_decl._apply_param_decl_type(_av, _formal_types[f], _base_cm)
                    if _tv is not None:
                        _callee_cm[f] = _tv
                        _callee_pt[f] = _ft_info
                        _callee_ucm = ast_subst._merge_unroll_dict(_callee_ucm, {f: _tv})

    _dag_budget[7] += 1
    if _dag_budget[7] > _FN_INLINE_CALL_CAP:
        _psig_warn_once(
            ("unroll-cap", "fn-inline-calls", fname),
            "function-inline hit nested call cap (%d calls) -- switching enclosing loop to conservative mode"
            % _FN_INLINE_CALL_CAP,
        )
        if _dag_budget[2] is None:
            _dag_budget[6] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
            _dag_budget[2] = ("fn-inline-calls", _FN_INLINE_CALL_CAP)
        if depth <= 16:
            _dag_budget = _make_conservative_budget(_dag_budget, share_depth_memo=True)
        else:
            _args_list = [
                local_vars[f] for f in formals
                if f in local_vars and isinstance(local_vars[f], synth_ir.AST_NODE_TYPES)
            ]
            if len(_args_list) == 1:
                return synth_ir.shallow_copy(_args_list[0])
            elif _args_list:
                return synth_ir.ArtificialCoverMax(
                    provenance=synth_ir.Provenance.COVER_FALLBACK,
                    arms=_args_list,
                )
            return {"kind": "IntegerLiteralExpression", "literal": {"kind": "IntegerLiteral", "text": "0"}}

    # Call #2+ SSA template reuse for loop-bearing scalar-argument functions.
    # Keeps Call #1 on the normal path and skips aliased/constant/struct/mutated
    # calls so GF(2) cancellation and const-folding stay exact.
    if (not _dag_budget[8]
            and formals
            and _base_ucm is None
            and _callee_ucm is None
            and not func.get("has_mut_port")
            and _func_has_loop(func["items"])):
        _tpl_ok = True
        for _f in formals:
            _lv = local_vars.get(_f)
            if not isinstance(_lv, synth_ir.AST_NODE_TYPES):
                _tpl_ok = False
                break
            if _f in _callee_cm:
                _tpl_ok = False
                break
            _ft = _formal_types.get(_f)
            if not isinstance(_ft, synth_ir.AST_NODE_TYPES) or _ft.get("kind") not in _SCALAR_FORMAL_KINDS:
                _tpl_ok = False
                break
            _dm = _decl_meta.get(_f)
            if not _dm or _dm[0] is None or _dm[0] <= 0 or _dm[1] is not None:
                _tpl_ok = False
                break
            if _lv.get("kind") in _DISALLOWED_TPL_ACTUAL_KINDS:
                _tpl_ok = False
                break
            if ast_decl._eval_select_index(_lv, None, None) is not None:
                _tpl_ok = False
                break
        if _tpl_ok and len(formals) >= 2:
            _seen_act_ck = set()
            for _f in formals:
                _ack = _canonical_ast(local_vars[_f], _memo=fo4_state._NODE_CANON_CACHE)
                if _ack in _seen_act_ck:
                    _tpl_ok = False
                    break
                _seen_act_ck.add(_ack)
        _tpl_key = None
        if _tpl_ok:
            try:
                _cm_items = tuple(sorted(_def_base_cm.items()))
                _pt_items = tuple(sorted((_def_base_pt or {}).items()))
                _tpl_key = (fo4_state._CUR_MODULE[0] or "", fname, id(func), id(func_map), _cm_items, _pt_items)
                hash(_tpl_key)
            except TypeError:
                _tpl_key = None
        if _tpl_key is not None:
            _tpl_cnt = fo4_state._FN_INLINE_CALL_COUNTS.get(_tpl_key, 0) + 1
            fo4_state._FN_INLINE_CALL_COUNTS[_tpl_key] = _tpl_cnt
            if _tpl_cnt >= 2:
                _tpl_ent = fo4_state._FN_INLINE_TEMPLATE_CACHE.get(_tpl_key)
                if _tpl_ent is None or _tpl_ent[0] is not func or _tpl_ent[1] is not func_map:
                    fo4_state._SSA_NEXT_ID[0] += 1
                    _tpl_uid = fo4_state._SSA_NEXT_ID[0]
                    _arg_spec = []
                    _tpl_local_vars = {}
                    for _j, _f in enumerate(formals):
                        _tag = f"__fnarg_{_tpl_uid}_{_j}"
                        _wj = _decl_meta[_f][0]
                        _arg_spec.append((_f, _tag, _wj))
                        _slot_d = synth_ir.ArtificialSsaSlot(
                            provenance=synth_ir.Provenance.SSA_ARG_BIND,
                            slot_tag={"kind": "Identifier", "text": _tag},
                            decl_width=_wj,
                        )
                        _ft_info = ast_decl._param_decl_type_info(_formal_types.get(_f), _def_base_cm)
                        if _ft_info is not None:
                            _slot_d.decl_signed = bool(_ft_info[1])
                        _tpl_local_vars[_f] = _slot_d
                    _tpl_budget = _make_dag_budget()
                    _tpl_ssa_bindings = []
                    _tpl_size_memo = {}
                    _tpl_nonfold_ids = {}
                    _tpl_no_inv_ids = {}
                    _tpl_nonconst_memo = {}
                    _tpl_folded_items = []
                    _tcm = _def_base_cm
                    _tpt = _def_base_pt
                    for _fit in func["items"]:
                        if isinstance(_fit, synth_ir.AST_NODE_TYPES):
                            _dn = ast_decl._direct_block_decl_names(_fit)
                            if _dn:
                                _tcm = ast_decl._strip_shadow(_tcm, _dn) or {}
                                _tpt = ast_decl._strip_shadow(_tpt, _dn)
                        _tpl_folded_items.append(ast_subst._fold_const_selects(_fit, _tcm, _tpt))
                    _tpl_folded_ret = ast_subst._find_func_return(_tpl_folded_items, fname)
                    if _tpl_folded_ret is None:
                        _tpl_folded_ret = ast_subst._fold_const_selects(return_expr, _tcm, _tpt)
                    _tpl_scope = [dict(_def_base_cm), dict(_def_base_pt or {}), None]
                    for _it in _tpl_folded_items:
                        if isinstance(_it, synth_ir.AST_NODE_TYPES) and _it.get("kind") == "ReturnStatement":
                            break
                        _process_stmt_inline(
                            _it, _tpl_local_vars, func_map, depth + 1,
                            fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                            fn_unroll_const_map=fn_unroll_const_map, scope=_tpl_scope,
                            size_memo=_tpl_size_memo, nonfold_ids=_tpl_nonfold_ids,
                            no_inv_ids=_tpl_no_inv_ids, nonconst_memo=_tpl_nonconst_memo,
                            dag_budget=_tpl_budget, ssa_bindings=_tpl_ssa_bindings,
                            decl_meta=_decl_meta,
                        )
                        if _tpl_budget[8] and _tpl_budget[2] is not None:
                            break
                    if not _body_has_return_stmt(_tpl_folded_items) and fname in _tpl_local_vars:
                        _tpl_subst_ret = _tpl_local_vars[fname]
                    else:
                        _tpl_subst_ret = ast_subst._substitute_idents(
                            _tpl_folded_ret, _tpl_local_vars,
                            share_refs=True, nonfold_ids=_tpl_nonfold_ids,
                        )
                    _tpl_ret_base = ""
                    if isinstance(return_expr, synth_ir.AST_NODE_TYPES) and return_expr.get("kind") == "IdentifierName":
                        _tri = return_expr.get("identifier", {})
                        _tpl_ret_base = _tri.get("text", "") if isinstance(_tri, dict) else ""
                    _tpl_is_struct_ret = bool(
                        _tpl_ret_base
                        and any(
                            _k != _tpl_ret_base
                            and (_k.startswith(_tpl_ret_base + ".") or _k.startswith(_tpl_ret_base + "["))
                            for _k in _tpl_local_vars
                        )
                    )
                    _tpl_data = None
                    if (not _tpl_is_struct_ret
                            and _tpl_budget[2] is None
                            and isinstance(_tpl_subst_ret, synth_ir.AST_NODE_TYPES)
                            and _tpl_subst_ret.get("kind") != "InlinedStructReturn"):
                        _tpl_inlined_ret = inline_calls_in_tree(
                            _tpl_subst_ret, func_map,
                            fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                            fn_unroll_const_map=fn_unroll_const_map,
                            size_memo=_tpl_size_memo, nonfold_ids=_tpl_nonfold_ids,
                            no_inv_ids=_tpl_no_inv_ids, nonconst_memo=_tpl_nonconst_memo,
                            dag_budget=_tpl_budget,
                        )
                        _tpl_inlined_bindings = []
                        for _tb in _tpl_ssa_bindings:
                            _tbe = _tb.get("expr")
                            _tbe_new = inline_calls_in_tree(
                                _tbe, func_map,
                                fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                                fn_unroll_const_map=fn_unroll_const_map,
                                size_memo=_tpl_size_memo, nonfold_ids=_tpl_nonfold_ids,
                                no_inv_ids=_tpl_no_inv_ids, nonconst_memo=_tpl_nonconst_memo,
                                dag_budget=_tpl_budget,
                            )
                            if _tbe_new is not _tbe:
                                _tb = synth_ir.shallow_copy(_tb)
                                _tb["expr"] = _tbe_new
                            _tpl_inlined_bindings.append(_tb)
                        if (_tpl_budget[2] is None
                                and isinstance(_tpl_inlined_ret, synth_ir.AST_NODE_TYPES)
                                and _tpl_inlined_ret.get("kind") != "InlinedStructReturn"):
                            _wrapped = _wrap_ssa_graph(_tpl_inlined_ret, _tpl_inlined_bindings)
                            if isinstance(_wrapped, synth_ir.AST_NODE_TYPES) and _wrapped.get("kind") == "ArtificialSeqGraph":
                                _tpl_inner_bindings = tuple(_wrapped.get("bindings") or ())
                                _tpl_result = _wrapped.get("result")
                            else:
                                _tpl_inner_bindings = ()
                                _tpl_result = _wrapped
                            _used_tags = set()
                            _seen_u = set()
                            _collect_ssa_slot_ids(_tpl_result, _used_tags, _seen_u)
                            for _tb in _tpl_inner_bindings:
                                _collect_ssa_slot_ids(_tb.get("expr"), _used_tags, _seen_u)
                            _used_arg_spec = tuple(
                                _sp for _sp in _arg_spec if _sp[1] in _used_tags
                            )
                            _ret_dunders = {
                                _dk: _dv for _dk, _dv in _wrapped.items()
                                if isinstance(_dk, str) and _dk.startswith("__")
                            }
                            _tpl_data = (_used_arg_spec, _tpl_inner_bindings, _tpl_result, _ret_dunders)
                    _tpl_ent = (func, func_map, _tpl_data)
                    fo4_state._FN_INLINE_TEMPLATE_CACHE[_tpl_key] = _tpl_ent
                _tpl_data = _tpl_ent[2]
                if _tpl_data is not None:
                    _used_arg_spec, _tpl_inner_bindings, _tpl_result, _ret_dunders = _tpl_data
                    _arg_bindings = [
                        synth_ir.ArtificialSsaBind(
                            provenance=synth_ir.Provenance.SSA_ARG_BIND,
                            slot_tag={"kind": "Identifier", "text": _tag_j},
                            expr=local_vars[_fj],
                            decl_width=_wj,
                        )
                        for _fj, _tag_j, _wj in _used_arg_spec
                    ]
                    _all_bindings = _arg_bindings + list(_tpl_inner_bindings)
                    if _all_bindings:
                        _out_sg = synth_ir.ArtificialSeqGraph(
                            provenance=synth_ir.Provenance.SSA_GRAPH,
                            bindings=_all_bindings,
                            result=_tpl_result,
                        )
                    else:
                        _out_sg = synth_ir.shallow_copy(_tpl_result)
                    for _dk, _dv in _ret_dunders.items():
                        _out_sg[_dk] = _dv
                    if _dag_budget[2] is None and _dag_budget_account(_out_sg, _dag_budget):
                        _dag_budget_trip(_dag_budget, fname, [fname])
                    if (_no_inv_ids is not None
                            and not _tree_has_invocation(_out_sg, no_inv_ids=_no_inv_ids, func_map=func_map)):
                        _no_inv_ids[id(_out_sg)] = _out_sg
                    return _out_sg

    # Stage A: fold callee body in its own declaration scope BEFORE substituting
    # caller actual arguments so caller locals/loop vars never leak into callee.
    _folded_items = []
    _cur_cm = _callee_cm
    _cur_pt = _callee_pt
    for _fit in func["items"]:
        if isinstance(_fit, synth_ir.AST_NODE_TYPES):
            _dn = ast_decl._direct_block_decl_names(_fit)
            if _dn:
                _cur_cm = ast_decl._strip_shadow(_cur_cm, _dn) or {}
                _cur_pt = ast_decl._strip_shadow(_cur_pt, _dn)
        _folded_items.append(ast_subst._fold_const_selects(_fit, _cur_cm, _cur_pt))
    _folded_ret = ast_subst._find_func_return(_folded_items, fname)
    if _folded_ret is None:
        _folded_ret = ast_subst._fold_const_selects(return_expr, _cur_cm, _cur_pt)

    # Stage B: process statements and substitute formals/locals.
    _body_scope = [dict(_callee_cm), dict(_callee_pt), _callee_ucm]
    for it in _folded_items:
        if isinstance(it, synth_ir.AST_NODE_TYPES) and it.get("kind") == "ReturnStatement": break
        _process_stmt_inline(it, local_vars, func_map, depth + 1,
                             fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                             fn_unroll_const_map=fn_unroll_const_map, scope=_body_scope,
                             size_memo=_size_memo, nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids,
                             nonconst_memo=_nonconst_memo, dag_budget=_dag_budget,
                             ssa_bindings=_ssa_bindings, decl_meta=_decl_meta)
        if _dag_budget[8] and _dag_budget[2] is not None:
            break

    if not _body_has_return_stmt(_folded_items) and fname in local_vars:
        subst_return = local_vars[fname]
    else:
        subst_return = ast_subst._substitute_idents(_folded_ret, local_vars, share_refs=True, nonfold_ids=_nonfold_ids)
    if isinstance(subst_return, synth_ir.AST_NODE_TYPES):
        _orig_ret = subst_return
        _prev_ret_id = id(_orig_ret)
        _prev_dm = _dag_budget[4].get(_prev_ret_id)
        subst_return = synth_ir.shallow_copy(_orig_ret)
        if _prev_dm is not None and _prev_dm[0] is _orig_ret:
            _dag_budget[4][id(subst_return)] = (subst_return, _prev_dm[1], _prev_dm[2])
        if _prev_ret_id in _nonfold_ids:
            _nonfold_ids[id(subst_return)] = subst_return
        if _prev_ret_id in _no_inv_ids:
            _no_inv_ids[id(subst_return)] = subst_return
        if _dag_budget[2] is None and _dag_budget_account(subst_return, _dag_budget):
            _dag_budget_trip(_dag_budget, fname, [fname])
        if dag_budget is not None and _dag_budget is not dag_budget:
            _ret_dm = _dag_budget[4].get(id(subst_return))
            if _ret_dm is not None and _ret_dm[0] is subst_return:
                dag_budget[4][id(subst_return)] = _ret_dm

    # Bounded diagnostic (max 3 hits): trace the body / local / return shape of
    # the hazard / queue-check helpers under investigation. Logic-free -- it
    # only observes the same `subst_return` that is returned below.
    if (("check_queue" in fname or "check_lsq" in fname or "has_hazard" in fname)
            and fo4_state._INLINE_DIAG["fn_probe_hits"] < 3):
        fo4_state._INLINE_DIAG["fn_probe_hits"] += 1
        _ret_kind = subst_return.get("kind") if isinstance(subst_return, synth_ir.AST_NODE_TYPES) else None
        _ret_is_const = _ret_kind in (
            "IntegerLiteral", "IntegerLiteralExpression",
            "UnbasedUnsizedLiteralExpression")
        logging.getLogger(__name__).debug(
            "[FN-PROBE] fn=%s body_stmts=%d local_vars=%d return_kind=%s "
            "return_is_const=%s",
            fname, len(_folded_items), len(local_vars), _ret_kind, _ret_is_const)

    # (B) struct field-return idiom: `localstruct.field = X; return localstruct`
    # (struct-patching helper shape). The field writes were stored in local_vars
    # under dotted/bracketed keys `<base>.<suffix>` by _process_stmt_inline,
    # but the bare-struct return doesn't carry them -- _substitute_idents finds
    # no entry for the bare base name, so a caller's `result.field` read can't
    # reconnect and the field value (e.g. payload_dat) vanishes. When the return
    # value is a bare struct identifier that has field entries in local_vars,
    # package them into an InlinedStructReturn node so the caller's field reads
    # resolve to the field RHS (handled in register-assignment expansion +
    # calculate_tree_delay). Extends the parked P1 RETURN-MISS fix; the
    # implicit `funcname.field=expr` (no `return`) form is untouched -- it bails
    # earlier with return_expr=None and stays RETURN-MISS, as before.
    _ret_base = ""
    if isinstance(return_expr, synth_ir.AST_NODE_TYPES) and return_expr.get("kind") == "IdentifierName":
        _ri = return_expr.get("identifier", {})
        _ret_base = _ri.get("text", "") if isinstance(_ri, dict) else ""
    if _ret_base:
        # Collect field entries `<base>.<suffix>` regardless of whether the
        # bare base also has a local_vars entry -- a struct var declared with
        # no initializer registers `<base> = '0` (a placeholder) in
        # _process_stmt_inline, which must NOT block the field reconstruction
        # (else the return folds to that 0 and the whole struct vanishes).
        _fields = {}
        _wrap_slot_memo = {}
        for _k, _v in local_vars.items():
            if _k == _ret_base:
                continue
            if _k.startswith(_ret_base + ".") or _k.startswith(_ret_base + "["):
                _suffix = _k[len(_ret_base):].lstrip(".")
                if _suffix:
                    _fields[_suffix] = _wrap_ssa_graph(
                        inline_calls_in_tree(
                            _v, func_map,
                            fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                            fn_unroll_const_map=fn_unroll_const_map,
                            size_memo=_size_memo, nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids,
                            nonconst_memo=_nonconst_memo, dag_budget=_dag_budget,
                        ),
                        _ssa_bindings,
                        _slot_memo=_wrap_slot_memo,
                    )
        if _fields:
            _isr = synth_ir.InlinedStructReturn(
                provenance=synth_ir.Provenance.FN_STRUCT_RETURN,
                base=_ret_base,
                fields=_fields,
            )
            _bv = local_vars.get(_ret_base)
            if (isinstance(_bv, synth_ir.AST_NODE_TYPES) and not _bv.get("__uninit_decl")
                    and _bv.get("kind") not in ("IntegerLiteralExpression", "UnbasedUnsizedLiteralExpression")):
                _isr["base_expr"] = _wrap_ssa_graph(
                    inline_calls_in_tree(
                        _bv, func_map,
                        fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                        fn_unroll_const_map=fn_unroll_const_map,
                        size_memo=_size_memo, nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids,
                        nonconst_memo=_nonconst_memo, dag_budget=_dag_budget,
                    ),
                    _ssa_bindings,
                    _slot_memo=_wrap_slot_memo,
                )
            if isinstance(_bv, synth_ir.AST_NODE_TYPES):
                _isr = ast_subst._copy_dunders(_bv, _isr)
            return _isr

    return _wrap_ssa_graph(
        inline_calls_in_tree(
            subst_return, func_map,
            fn_const_map=fn_const_map, fn_param_types=fn_param_types,
            fn_unroll_const_map=fn_unroll_const_map,
            size_memo=_size_memo, nonfold_ids=_nonfold_ids, no_inv_ids=_no_inv_ids,
            nonconst_memo=_nonconst_memo, dag_budget=_dag_budget,
        ),
        _ssa_bindings,
    )


def _tree_has_invocation(node, no_inv_ids=None, func_map=None):
    """Iterative cycle-safe check for any non-system InvocationExpression in `node`."""
    if not isinstance(node, synth_ir.AST_CONTAINER_TYPES):
        return False
    stack = [node]
    seen = set()
    seen_dicts = {} if no_inv_ids is not None else None
    while stack:
        cur = stack.pop()
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            if no_inv_ids is not None and cid in no_inv_ids:
                continue
            if seen_dicts is not None:
                seen_dicts[cid] = cur
            if cur.get("kind") == "InvocationExpression":
                left = cur.get("left")
                left_kind = left.get("kind") if isinstance(left, synth_ir.AST_NODE_TYPES) else None
                if left_kind not in ("SystemName", "SystemSubroutineName"):
                    if func_map is None or _extract_call_fname(cur) in func_map:
                        return True
            for v in cur.values():
                if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(v)
        else:
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
    if seen_dicts:
        no_inv_ids.update(seen_dicts)
    return False


def inline_calls_in_tree(node, func_map, caller_cm=None, caller_pt=None,
                         fn_const_map=None, fn_param_types=None,
                         caller_ucm=None, fn_unroll_const_map=None,
                         size_memo=None, nonfold_ids=None, no_inv_ids=None,
                         nonconst_memo=None, dag_budget=None, _walk_memo=None):
    if not func_map: return node
    if not isinstance(node, synth_ir.AST_NODE_TYPES): return node
    nid = id(node)
    if no_inv_ids is not None and nid in no_inv_ids:
        return node
    if _walk_memo is not None and nid in _walk_memo and _walk_memo[nid][0] is node:
        return _walk_memo[nid][1]
    if _walk_memo is None:
        _walk_memo = {}
    if not _tree_has_invocation(node, no_inv_ids=no_inv_ids, func_map=func_map):
        if no_inv_ids is not None:
            no_inv_ids[nid] = node
        _walk_memo[nid] = (node, node)
        return node
    if node.get("kind") == "InvocationExpression":
        _call_budget = dag_budget if dag_budget is not None else _make_dag_budget()
        inlined = inline_function_call(
            node, func_map,
            caller_cm=caller_cm, caller_pt=caller_pt,
            fn_const_map=fn_const_map, fn_param_types=fn_param_types,
            caller_ucm=caller_ucm, fn_unroll_const_map=fn_unroll_const_map,
            size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
            nonconst_memo=nonconst_memo, dag_budget=_call_budget,
        )
        if inlined is not None:
            res = inline_calls_in_tree(
                inlined, func_map,
                fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                fn_unroll_const_map=fn_unroll_const_map,
                size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                nonconst_memo=nonconst_memo, dag_budget=_call_budget,
            )
            _walk_memo[nid] = (node, res)
            return res
        _walk_memo[nid] = (node, node)
        return node
    changed = False
    out = {}
    for k, v in node.items():
        if isinstance(v, synth_ir.AST_NODE_TYPES):
            nv = inline_calls_in_tree(
                v, func_map,
                caller_cm=caller_cm, caller_pt=caller_pt,
                fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                caller_ucm=caller_ucm, fn_unroll_const_map=fn_unroll_const_map,
                size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                nonconst_memo=nonconst_memo, dag_budget=dag_budget, _walk_memo=_walk_memo,
            )
            if nv is not v:
                changed = True
            out[k] = nv
        elif isinstance(v, list):
            nlist = None
            for idx, i in enumerate(v):
                if isinstance(i, synth_ir.AST_NODE_TYPES):
                    ni = inline_calls_in_tree(
                        i, func_map,
                        caller_cm=caller_cm, caller_pt=caller_pt,
                        fn_const_map=fn_const_map, fn_param_types=fn_param_types,
                        caller_ucm=caller_ucm, fn_unroll_const_map=fn_unroll_const_map,
                        size_memo=size_memo, nonfold_ids=nonfold_ids, no_inv_ids=no_inv_ids,
                        nonconst_memo=nonconst_memo, dag_budget=dag_budget, _walk_memo=_walk_memo,
                    )
                    if ni is not i:
                        if nlist is None:
                            nlist = list(v[:idx])
                        changed = True
                    if nlist is not None:
                        nlist.append(ni)
                elif nlist is not None:
                    nlist.append(i)
            out[k] = nlist if nlist is not None else v
        else:
            out[k] = v
    res = out if changed else node
    if no_inv_ids is not None and not _tree_has_invocation(res, no_inv_ids=no_inv_ids, func_map=func_map):
        no_inv_ids[id(res)] = res
    _walk_memo[nid] = (node, res)
    return res
