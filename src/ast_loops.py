"""Move-only split from src/ast_extract.py (Wave A1a)."""

import re
import logging
import fo4_state
import synth_ir
import ast_decl
import ast_subst
from utils import (
    _syntax_text, extract_signals, extract_single_name, get_base_name, get_text_safe,
)
from const_eval import _eval_const_int, _extract_invocation_args, _extract_sys_name, _trunc_div

def _eval_block_lps_unroll(ucm, members, lps, direct_sh, extra_cm=None):
    """Evaluate block-local localparams per unroll candidate without touching const_map."""
    if ucm is None or not lps:
        return ucm
    typed_lps = ast_decl._w31_scope_lps_typed(members)
    block_tds = ast_decl._collect_block_typedefs(members)
    lp_names = {nm for nm, _ in lps}
    base_sh = direct_sh | lp_names
    is_single = isinstance(ucm, dict)
    cands = (ucm,) if is_single else ucm
    out = []
    for cm in cands:
        if cm is None:
            out.append(None)
            continue
        eval_cm = dict(ast_decl._strip_shadow(_w31_scope_cm(lps, cm), direct_sh) or {})
        if extra_cm:
            eval_cm.update(extra_cm)
        vals, _ = ast_decl._eval_block_lps_with_bits(typed_lps, block_tds, eval_cm)
        nxt = dict(ast_decl._strip_shadow(cm, base_sh) or {})
        if extra_cm:
            nxt.update(extra_cm)
        if vals:
            nxt.update(vals)
        out.append(nxt)
    return out[0] if is_single else tuple(out)


def _compute_block_const_lp_env(prev_env, members, lps, direct_sh, const_map, resolved_in_cm=None, extra_cm=None):
    """Compute lexically scoped constant-localparam env for a GenerateBlock/LoopGenerate."""
    lp_names = {nm for nm, _ in (lps or ())}
    kill = set(direct_sh or ()) | lp_names | set(resolved_in_cm or ())
    base_env = ast_decl._strip_shadow(prev_env, kill) or {}
    if not lps:
        return base_env
    probe_cm = dict(ast_decl._strip_shadow(_w31_scope_cm(lps, const_map), direct_sh) or {})
    if extra_cm:
        probe_cm.update(extra_cm)
    if base_env:
        probe_cm.update(base_env)
    const_vals, _ = ast_decl._eval_block_lps_with_bits(
        ast_decl._w31_scope_lps_typed(members), ast_decl._collect_block_typedefs(members), probe_cm,
    )
    if const_vals:
        for nm, val in const_vals.items():
            if resolved_in_cm and nm in resolved_in_cm:
                continue
            base_env[nm] = val
    return base_env


def _collect_proc_block_info(node):
    """Return (reassigned_bases, has_task_call, needs_proc_const) for a procedural block."""
    counts = {}
    has_task_call = False
    needs_proc_const = False
    _pc_loop_kinds = ("LoopStatement", "DoWhileStatement", "WhileLoopStatement", "DoWhileLoopStatement")
    _loop_kinds = (
        "ForLoopStatement",
        "LoopStatement",
        "DoWhileStatement",
        "WhileLoopStatement",
        "DoWhileLoopStatement",
        "RepeatLoopStatement",
        "ForeachLoopStatement",
    )
    stack = [(node, False)]
    while stack:
        cur, in_loop = stack.pop()
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            k = cur.get("kind", "")
            if k in ast_subst._SUBST_LEAF_KINDS or "text" in cur:
                continue
            if not needs_proc_const and (
                k in _pc_loop_kinds
                or (k == "ForLoopStatement" and not cur.get("steps"))
            ):
                needs_proc_const = True
            weight = 2 if in_loop else 1
            if k in ("ExpressionStatement", "VoidCastedCallStatement"):
                inner = cur.get("expr")
                while isinstance(inner, synth_ir.AST_NODE_TYPES) and inner.get("kind") in (
                    "ParenthesizedExpression", "VoidCastExpression",
                ):
                    inner = inner.get("expression") or inner.get("expr") or inner.get("right")
                if isinstance(inner, synth_ir.AST_NODE_TYPES):
                    ik = inner.get("kind", "")
                    if ik == "InvocationExpression":
                        if not _extract_sys_name(inner.get("left")):
                            has_task_call = True
                    elif ik in ("IdentifierName", "ScopedName", "ClassScopedName", "MemberAccessExpression"):
                        if not _extract_sys_name(inner):
                            has_task_call = True
            if k == "InvocationExpression":
                if not _extract_sys_name(cur.get("left")):
                    for _arg in _extract_invocation_args(cur):
                        if isinstance(_arg, synth_ir.AST_NODE_TYPES) and _arg.get("kind") == "NamedArgument":
                            _arg = _arg.get("expr")
                        if isinstance(_arg, synth_ir.AST_NODE_TYPES):
                            for _bn in _collect_all_idents(_arg):
                                if _bn:
                                    counts[_bn] = counts.get(_bn, 0) + 2
                            stack.append((_arg, in_loop))
                    continue
            if k in ast_subst._CONST_FOR_INC_DEC_KINDS:
                bn = ast_subst._scalar_base_name(extract_single_name(cur.get("operand")))
                if bn:
                    counts[bn] = counts.get(bn, 0) + weight
                continue
            if (k in ("AssignmentExpression", "NonblockingAssignmentExpression")
                    or k in ast_subst._COMPOUND_ASSIGN_OPS):
                for bn in ast_subst._lhs_written_bases(cur.get("left")):
                    counts[bn] = counts.get(bn, 0) + weight
                if isinstance(cur.get("right"), synth_ir.AST_CONTAINER_TYPES):
                    stack.append((cur["right"], in_loop))
                continue
            if k == "DataDeclaration":
                for d in cur.get("declarators") or ():
                    if not isinstance(d, synth_ir.AST_NODE_TYPES) or d.get("kind") not in ("Declarator", "VariableDeclarator"):
                        continue
                    if d.get("initializer") is not None:
                        bn = ast_subst._scalar_base_name(get_text_safe(d.get("name")))
                        if bn:
                            counts[bn] = counts.get(bn, 0) + weight
                        init = d.get("initializer")
                        if isinstance(init, synth_ir.AST_CONTAINER_TYPES):
                            stack.append((init, in_loop))
                continue
            child_loop = in_loop or (k in _loop_kinds)
            for kk, v in cur.items():
                if kk in ("kind", "attributes", "type") or kk in ast_subst._SUBST_SKIP_KEYS:
                    continue
                if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    stack.append((v, child_loop))
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append((it, in_loop))
    return {bn for bn, c in counts.items() if c >= 2}, has_task_call, needs_proc_const


def _collect_proc_reassignment_info(node):
    """Return (reassigned_bases, has_task_call) for a procedural block."""
    reassigned, has_task_call, _ = _collect_proc_block_info(node)
    return reassigned, has_task_call


def _collect_proc_reassigned_bases(node):
    """Return base signal names with >=2 procedural write sites in a procedural block."""
    return _collect_proc_reassignment_info(node)[0]


def _loop_body_lhs_names(body_json, limit=256):
    """W23-LOOPFORM: LHS names assigned anywhere in a (pre-substitution)
    for-loop/generate body, in first-appearance order, capped at `limit`
    (a generous ceiling, not the 6-name DISPLAY cap -- every name here gets
    the `__capped` ArtificialMux stamp, so truncating this list would leave
    later signals' report rows untagged even though they came from the same
    capped loop). Diagnostic only -- never consulted for billing.
    `_report_unroll_cap` truncates to 6 names for the printed [UNROLL-CAP]
    line, per the field-log format; the caller stamps/registers the FULL
    list this function returns."""
    out = []
    seen = set()
    def walk(n):
        if len(out) >= limit: return
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            k = n.get("kind", "")
            if k in ("AssignmentExpression", "NonblockingAssignmentExpression") or k in ast_subst._COMPOUND_ASSIGN_OPS:
                for nm in extract_signals(n.get("left", {})):
                    if nm not in seen:
                        seen.add(nm); out.append(nm)
                        if len(out) >= limit: return
            for v in n.values():
                if len(out) >= limit: return
                walk(v)
        elif isinstance(n, list):
            for it in n:
                if len(out) >= limit: return
                walk(it)
    walk(body_json)
    return out


# P-2 (ledger 50.36): cli hands the run's syntax trees here before the
# module walks; the AST JSON carries no source locations, so a dropped
# generate-for body is located on the syntax tree, only when one occurs.
_GEN_NOBLOCK_TREES = fo4_state.external_state_var("ast_loops", "_GEN_NOBLOCK_TREES", lambda: [()], "reset_per_run", "transient_scaffold", "frontend")


_GEN_NOBLOCK_QUIET = fo4_state.external_state_var("ast_loops", "_GEN_NOBLOCK_QUIET", lambda: [False], "reset_per_run", "transient_scaffold", "frontend")


def _gen_noblock_sites(module, gv):
    """file:line of every generate-for over `gv` in module `module` whose
    body is not a begin/end block (the syntax trees, one visit each)."""
    try:
        from pyslang.syntax import SyntaxKind
    except Exception:
        return []
    out = []
    for tree in _GEN_NOBLOCK_TREES[0]:
        sm = tree.sourceManager

        def _on_lg(n):
            try:
                if (n.identifier.valueText != gv
                        or n.block.kind in (SyntaxKind.GenerateBlock,
                                            SyntaxKind.HierarchyInstantiation)):
                    return
                p = n.parent
                while p is not None and p.kind != SyntaxKind.ModuleDeclaration:
                    p = p.parent
                if p is not None and p.header.name.valueText == module:
                    loc = n.sourceRange.start
                    out.append("%s:%d" % (sm.getFullPath(loc.buffer),
                                          sm.getLineNumber(loc)))
            except Exception:
                return
        tree.root.visit(lookup_table={SyntaxKind.LoopGenerate: _on_lg})
    return out


def _gen_noblock_warn(gv):
    """One ERROR line per dropped site (the module's walks are deduped; a
    --shard-out worker records the site but leaves the line to the merge)."""
    mod = ast_decl._cur_module_name()
    if (mod, gv) in fo4_state._GEN_NOBLOCK_SEEN:
        return
    fo4_state._GEN_NOBLOCK_SEEN.add((mod, gv))
    for loc in _gen_noblock_sites(mod, gv) or ["<location unknown>"]:
        fo4_state._DIAG_GEN_NOBLOCK.append((mod, gv, loc))
        if _GEN_NOBLOCK_QUIET[0]:
            continue
        logging.getLogger(__name__).error(
            "[GEN-NOBLOCK] module=%s loop=%s %s -- generate-for body without "
            "begin/end is NOT extracted (bills 0; ledger 50.36 P-2)", mod, gv, loc)


# W31-UNDER item (b), D-LOOPLOCALPARAM (ledger 50.40 (b)): a generate-for
# whose bound is a localparam declared in an enclosing generate scope never
# resolved -- the module walks substitute only the genvar, and no walk ever
# evaluated a generate-scope localparam -- so the loop was walked ONCE,
# symbolically. Now each generate scope's own localparams are evaluated in
# declaration order (per iteration inside a generate-for, with the genvar's
# value) by a separate constant evaluator ($clog2, **, SV truncating
# division -- _eval_const_int is deliberately left untouched: it feeds the
# mux classifier) and substituted as literals into the scope's members, a
# nested scope that redeclares a name keeping its own (the shadow guard).
# The keys such a walk registers are stamped `__w31lp` (the walk tags their
# readers "<W31-LOOPLP>"). A bound that STILL does not resolve is recorded
# for the LOUD [GEN-BOUND-UNRESOLVED] line (cli.py, consumed sites only).
_W31_SYM_BODIES = fo4_state.external_state_var("ast_loops", "_W31_SYM_BODIES", set, "clear_per_run", "worker_private", "frontend")     # ids of loop bodies walked symbolically now


def _w31_shadows(node, names):
    """True iff a generate scope inside `node` redeclares one of `names`."""
    stack = [node]
    while stack:
        n = stack.pop()
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            if n.get("kind") == "GenerateBlock" and any(
                    nm in names for nm, _i in ast_decl._w31_scope_lps(n.get("members"))):
                return True
            stack.extend(v for v in n.values() if isinstance(v, synth_ir.AST_CONTAINER_TYPES))
        elif isinstance(n, list):
            stack.extend(v for v in n if isinstance(v, synth_ir.AST_CONTAINER_TYPES))
    return False


def _w31_subst(node, subst, lpn, local_names=frozenset(), nonfold_ids=None, cow=False,
               has_lp_shadow=None, has_loc_shadow=None, target_ids=None):
    """_substitute_idents with the shadow guard: inside a nested generate
    scope that redeclares a substituted localparam (a name of `lpn`) or a
    generate-local signal (`local_names`), that name keeps the scope's own
    declaration."""
    if cow and target_ids is not None and isinstance(node, synth_ir.AST_NODE_TYPES) and id(node) not in target_ids:
        return node
    if isinstance(node, list):
        if cow:
            out_l = None
            for idx, i in enumerate(node):
                if isinstance(i, synth_ir.AST_CONTAINER_TYPES):
                    ni = _w31_subst(i, subst, lpn, local_names, nonfold_ids=nonfold_ids, cow=True, target_ids=target_ids)
                    if ni is not i:
                        if out_l is None:
                            out_l = list(node[:idx])
                        out_l.append(ni)
                    elif out_l is not None:
                        out_l.append(i)
                elif out_l is not None:
                    out_l.append(i)
            return node if out_l is None else out_l
        return [_w31_subst(i, subst, lpn, local_names, nonfold_ids=nonfold_ids, cow=False) if isinstance(i, synth_ir.AST_CONTAINER_TYPES) else i
                for i in node]
    if has_lp_shadow is None:
        has_lp_shadow = bool(lpn and _w31_shadows(node, lpn))
    if has_loc_shadow is None:
        has_loc_shadow = bool(local_names and ast_subst._gen_shadows_locals(node, local_names))
    if not has_lp_shadow and not has_loc_shadow:
        return ast_subst._substitute_idents(node, subst, nonfold_ids=nonfold_ids, _has_brk_keys=False, cow=cow, target_ids=target_ids)
    if node.get("kind") == "GenerateBlock":
        mems = node.get("members")
        own_lp = ({nm for nm, _i in ast_decl._w31_scope_lps(mems)} & lpn) if lpn else set()
        own_loc = (ast_decl._gen_direct_decl_names(mems) & local_names) if local_names else set()
        own = own_lp | own_loc
        if own:
            subst = {k: v for k, v in subst.items() if k not in own}
            if own_lp:
                lpn = lpn - own_lp
            if own_loc:
                local_names = local_names - own_loc
    if cow:
        out = None
        for k, v in node.items():
            if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                nv = _w31_subst(v, subst, lpn, local_names, nonfold_ids=nonfold_ids, cow=True, target_ids=target_ids)
                if nv is not v:
                    if out is None:
                        out = synth_ir.shallow_copy(node)
                    out[k] = nv
        return node if out is None else out
    out = node.copy() if isinstance(node, synth_ir.SynthNode) else {}
    for k, v in node.items():
        if isinstance(node, synth_ir.SynthNode) and k == "kind":
            continue
        out[k] = (_w31_subst(v, subst, lpn, local_names, nonfold_ids=nonfold_ids, cow=False)
                  if isinstance(v, synth_ir.AST_CONTAINER_TYPES) else v)
    return out


def _w31_needs_lps(members, lps, const_map):
    """Item (b)'s scope rule (ledger 50.43: loop bounds, not every member of
    every generate scope): a generate scope acts only when a generate-for
    nested in its members has a bound (or initial value) that does NOT
    resolve today and names one of the scope's localparams -- the charter's
    defect A. A bound that resolves today (even through a shadowed outer
    name) is left exactly as today."""
    names = {nm for nm, _i in lps}
    stack = [members]
    while stack:
        n = stack.pop()
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            if n.get("kind") == "LoopGenerate":
                stop = n.get("stopExpr")
                right = stop.get("right") if isinstance(stop, synth_ir.AST_NODE_TYPES) else None
                for e in (right, n.get("initialExpr")):
                    if (isinstance(e, synth_ir.AST_NODE_TYPES) and _eval_const_int(e, const_map) is None
                            and set(_W31_IDENT_TXT.findall(_syntax_text(e))) & names):
                        return True
            stack.extend(v for v in n.values() if isinstance(v, synth_ir.AST_CONTAINER_TYPES))
        elif isinstance(n, list):
            stack.extend(v for v in n if isinstance(v, synth_ir.AST_CONTAINER_TYPES))
    return False


_W31_IDENT_TXT = re.compile(r"[A-Za-z_][A-Za-z0-9_$]*")


def _w31_merge_base(lhs_name):
    """The base register_assignment would merge for `lhs_name` (a write
    whose first select is not 'simple'), else None -- its own rule."""
    if '[' not in lhs_name:
        return None
    b_open = lhs_name.index('[')
    depth, b_close = 0, -1
    for i in range(b_open, len(lhs_name)):
        if lhs_name[i] == '[':
            depth += 1
        elif lhs_name[i] == ']':
            depth -= 1
            if depth == 0:
                b_close = i
                break
    if b_close >= 0:
        base = lhs_name[:b_open] + lhs_name[b_close + 1:]
        content = lhs_name[b_open + 1:b_close].strip()
    else:
        base, content = lhs_name[:b_open], lhs_name[b_open + 1:].strip()
    simple = (not content or bool(ast_subst._SIMPLE_INDEX_RE1.match(content))
              or bool(ast_subst._SIMPLE_INDEX_RE2.match(content))
              or bool(ast_subst._SIMPLE_INDEX_RE3.match(content)))
    return None if simple else base


# The localparam names an enclosing acting walk put into the const map (one
# frozenset per _w31_lp_walk on the stack): a nested scope that redeclares
# one must not see the outer value -- through the const map, a bound that
# names it would resolve to the OUTER scope's localparam (the shadow guard
# keeps it out of the substituted text; this keeps it out of the map).
_W31_INJECTED = fo4_state.external_state_var("ast_loops", "_W31_INJECTED", list, "clear_per_run", "transient_scaffold", "frontend")


def _w31_scope_cm(lps, const_map):
    """`const_map` for a generate scope declaring `lps`: without the names it
    redeclares that an enclosing acting walk injected (today's module-scope
    names are left exactly as today)."""
    if not _W31_INJECTED or not const_map:
        return const_map
    inj = frozenset().union(*_W31_INJECTED)
    shadow = {nm for nm, _i in lps if nm in inj}
    if not shadow:
        return const_map
    return {k: v for k, v in const_map.items() if k not in shadow}


def _w31_stamp(before, local_map, site, unmerged=()):
    """Stamp `__w31lp` on every key an acting walk wrote (new, or a new
    value object), `__w31um` on those of an un-merged base, and count the
    site for [W31-LOOPLP]."""
    stamped = 0
    for k, v in local_map.items():
        if before.get(k) is not v and isinstance(v, synth_ir.AST_NODE_TYPES):
            nv = synth_ir.shallow_copy(v)
            nv["__w31lp"] = True
            if unmerged and k.split('[', 1)[0] in unmerged:
                nv["__w31um"] = True
            ast_subst._mark_proc_dirty(k)
            local_map[k] = nv
            stamped += 1
    s = fo4_state._DIAG_W31["looplp_sites"]
    s[site] = max(s.get(site, 0), stamped)


def _w31_bound_unresolved(json_node, gv):
    """Item (b)'s LOUD line, recorded: a generate-for bound that still does
    not resolve (module, genvar, the bound's text, the walk -- per-psig or
    per-def -- and file:line; cli.py prints the consumed ones)."""
    mod = ast_decl._cur_module_name()
    stop = json_node.get("stopExpr", {}) if isinstance(json_node, synth_ir.AST_NODE_TYPES) else {}
    btxt = _syntax_text(stop.get("right") if isinstance(stop, synth_ir.AST_NODE_TYPES) else None)
    key = (mod, gv or "?", btxt)
    rec = fo4_state._DIAG_GEN_BOUND.get(key)
    if rec is None:
        rec = fo4_state._DIAG_GEN_BOUND[key] = {
            "modes": set(), "locs": _w31_bound_sites(mod, gv, btxt)}
    rec["modes"].add("per-psig" if fo4_state._PSIG_CTX[0] is not None
                     else "per-def")


def _w31_bound_sites(module, gv, btxt):
    """file:line of the generate-fors over `gv` in `module` whose bound text
    is `btxt` (whitespace-blind), on the run's syntax trees."""
    try:
        from pyslang.syntax import SyntaxKind
    except Exception:
        return []
    want = "".join(btxt.split())
    out = []
    for tree in _GEN_NOBLOCK_TREES[0]:
        sm = tree.sourceManager

        def _on_lg(n):
            try:
                if n.identifier.valueText != gv:
                    return
                rt = "".join(str(n.stopExpr.right).split())
                if rt != want:
                    return
                q = n.parent
                while q is not None and q.kind != SyntaxKind.ModuleDeclaration:
                    q = q.parent
                if q is not None and q.header.name.valueText == module:
                    loc = n.sourceRange.start
                    out.append("%s:%d" % (sm.getFullPath(loc.buffer),
                                          sm.getLineNumber(loc)))
            except Exception:
                return
        tree.root.visit(lookup_table={SyntaxKind.LoopGenerate: _on_lg})
    return out


def _warn_loopform_unrecognised(kind_name, loop_var, stmt, reason, step_field="steps"):
    """W23-LOOPFORM section A + verifier fix V1b/V1c: PER-SITE, NO DEDUP
    (the exact dedup-by-(kind,var) defect B fixed for the cap -- a second
    module reusing the same induction-variable name must not swallow its
    own warning). `reason` is one of: unrecognised-step, unrecognised-cmp,
    step-zero, wrong-direction, unreachable-bound, empty-step. Every hit is
    both logged AND registered into fo4_state._LOOPFORM_DECLINED (consumed
    by the end-of-run [LOOPFORM-CENSUS] line). `step_field` is "steps" for
    a ForLoopStatement (list) or "iterationExpr" for a LoopGenerate (single
    node). empty-step is NOT a decline (the legacy +1 is kept, V1c) -- the
    tail wording reflects that; every other reason means the caller falls
    back to the generic symbolic walk EXCEPT for kind_name="fn-inline-for",
    where there is no symbolic walk to fall back to -- the inliner simply
    stops descending into the loop body, so every local the loop would
    have written keeps its PRE-LOOP value (round-3 fix: the tail wording
    says so explicitly instead of the generic, and here inaccurate,
    'symbolic walk')."""
    mod = ast_decl._cur_module_name()
    stop = stmt.get("stopExpr", {}) if isinstance(stmt, synth_ir.AST_NODE_TYPES) else {}
    cmp_kind = stop.get("kind", "?") if isinstance(stop, synth_ir.AST_NODE_TYPES) else "?"
    raw_steps = stmt.get(step_field) if isinstance(stmt, synth_ir.AST_NODE_TYPES) else None
    if isinstance(raw_steps, list):
        step_kind = ",".join(s.get("kind", "?") for s in raw_steps if isinstance(s, synth_ir.AST_NODE_TYPES)) or "-"
    elif isinstance(raw_steps, synth_ir.AST_NODE_TYPES):
        step_kind = raw_steps.get("kind", "?")
    else:
        step_kind = "-"
    fo4_state._LOOPFORM_DECLINED.append(
        {"module": mod, "kind": kind_name, "var": loop_var, "reason": reason})
    if reason == "empty-step":
        tail = "legacy +1 kept (never a silent default, V1c)"
    elif kind_name == "fn-inline-for":
        tail = "conservative single walk by the inliner (loop form unrecognised)"
    else:
        tail = "NOT unrolled (symbolic walk)"
    logging.getLogger(__name__).warning(
        "[LOOPFORM] kind=%s module=%s var=%s reason=%s cmp-kind=%s "
        "step-kind=%s -- %s",
        kind_name, mod, loop_var, reason, cmp_kind, step_kind, tail)


def _report_unroll_cap(kind, loop_var, init_val, bound_node, bound, cmp_op, step,
                       minted, lhs_names, cap_val=None):
    """W23-LOOPFORM section B: fire once per SITE HIT (no dedup) at every
    unroll-cap trip across all four unrollers. Logs the full-field
    [UNROLL-CAP] line at WARNING (lhs= truncated to the first 6 names, the
    field-log format) and registers the site in fo4_state._CAPPED_LOOPS
    (module/kind/var/bound/init/step/lhs, lhs UNTRUNCATED) for the
    end-of-run census + reported-path attribution. Returns the site id
    ("module:var") for stamping onto any ArtificialMux the loop fed --
    callers must stamp using their OWN full `lhs_names`, not this
    function's truncated log display. Callers additionally keep their OWN
    legacy deduped [PSIG] ('unroll-cap', kind, var) line unchanged (the
    runner's `unroll_cap` health-field grep)."""
    mod = ast_decl._cur_module_name()
    site_id = "%s:%s" % (mod, loop_var)
    bound_text = _syntax_text(bound_node) or "?"
    lhs_names = list(lhs_names)
    _eff_cap = fo4_state._UNROLL_CAP if cap_val is None else cap_val
    fo4_state._CAPPED_LOOPS.append({
        "module": mod, "kind": kind, "var": loop_var, "bound_text": bound_text,
        "resolved": bound, "init": init_val, "step": step, "lhs": lhs_names,
        "minted": minted,
    })
    _step_s = (
        f"{step:+d}" if isinstance(step, int)
        else (f"{step[1]:+d}" if isinstance(step, tuple) and len(step) == 2 and step[0] == "+" and isinstance(step[1], int)
              else str(step))
    )
    logging.getLogger(__name__).warning(
        "[UNROLL-CAP] kind=%s module=%s var=%s init=%s bound=%s resolved=%s "
        "cmp=%s step=%s minted=%d cap=%d lhs=%s -- iterations beyond the "
        "cap DROPPED (under-count)",
        kind, mod, loop_var,
        init_val if init_val is not None else "UNRESOLVED", bound_text,
        bound if bound is not None else "UNRESOLVED", cmp_op, _step_s, minted,
        _eff_cap,
        (",".join(str(x) for x in lhs_names[:6])
         + (",..." if len(lhs_names) > 6 else "")) or "-")
    return site_id


def _extract_for_bounds(stmt, const_map=None, record_census=True):
    """Extract (loop_var_name, init_int, bound_int, cmp_op, step, reason)
    from a ForLoopStatement. cmp_op is one of '<','<=','>','>=','!=' or None
    when the comparison kind is unrecognised (NEVER a silent '<' default --
    W23-LOOPFORM); step is the signed per-iteration delta (see
    _extract_loop_step/_extract_step_value) or None when the step is
    unrecognised, zero, or its sign/divisibility cannot reach `bound` under
    `cmp_op` (_resolve_step_and_reason/_step_reaches_bound). `reason` names
    WHY (see _resolve_step_and_reason) or is None when fully valid; a
    resolved-but-empty step clause (`for(;cond;)`) reports reason=
    "empty-step" while KEEPING step=1 (legacy, V1c -- not a decline).
    Returns (None, None, None, None, None, None) when the init/bound are
    not statically resolvable. `const_map` resolves IdentifierName
    references (typically module parameters)."""
    loop_var, init_val = None, None
    for ini in stmt.get("initializers", []) or []:
        if not isinstance(ini, synth_ir.AST_NODE_TYPES): continue
        ik = ini.get("kind", "")
        if ik == "ForVariableDeclaration":
            decl = ini.get("declarator") or ini.get("declarators")
            decls = decl if isinstance(decl, list) else [decl] if isinstance(decl, synth_ir.AST_NODE_TYPES) else []
            for d in decls:
                if isinstance(d, synth_ir.AST_NODE_TYPES):
                    loop_var = get_text_safe(d.get("name"))
                    ival = d.get("initializer")
                    if isinstance(ival, dict) and ival.get("kind") == "EqualsValueClause":
                        ival = ival.get("expr", {})
                    init_val = _eval_const_int(ival, const_map)
                    if loop_var: break
        elif ik == "AssignmentExpression":
            loop_var = extract_single_name(ini.get("left", {}))
            init_val = _eval_const_int(ini.get("right"), const_map)
        if loop_var: break
    stop = stmt.get("stopExpr", {})
    bound = None
    cmp_op = None
    if isinstance(stop, synth_ir.AST_NODE_TYPES):
        sk = stop.get("kind", "")
        if "LessThanEqual" in sk: cmp_op = "<="
        elif "Less" in sk: cmp_op = "<"
        elif "GreaterThanEqual" in sk: cmp_op = ">="
        elif "Greater" in sk: cmp_op = ">"
        elif "Inequality" in sk: cmp_op = "!="
        bound = _eval_const_int(stop.get("right"), const_map)
        # W25-C (ledger 47.2 part C): record the loop-bound reference --
        # this site has no compensating layer downstream (unlike the
        # decl-dim width site), so a genuine census survivor referenced
        # here always also fails the fold here.
        if record_census:
            fo4_state._census_record_ref(
                fo4_state._PARAM_REF_LOOP, "loop-bound", ast_decl._cur_module_name(),
                _syntax_text(stop.get("right")), bound is None)
    step, reason = None, None
    if loop_var:
        step, reason = ast_decl._resolve_step_and_reason(
            stmt.get("steps"), loop_var, const_map, init_val, bound, cmp_op)
    # W21b: record the induction NAME even when bounds are unresolvable --
    # the symbolic-walk fallback is exactly the path that leaks the index
    # into composed RHS trees (the field top-of-ranking pollution).
    if loop_var and record_census:
        fo4_state._LOOPVAR_LEAVES.add(loop_var)
    return loop_var, init_val, bound, cmp_op, step, reason


def _stmt_writes_var(node, var_name):
    """True iff AST subtree `node` mutates identifier `var_name` (assign, compound-assign, ++/--)."""
    if not isinstance(node, synth_ir.AST_CONTAINER_TYPES) or not var_name:
        return False
    stack = [node]
    while stack:
        cur = stack.pop()
        if isinstance(cur, list):
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
            continue
        if not isinstance(cur, synth_ir.AST_NODE_TYPES):
            continue
        ck = cur.get("kind", "")
        if ck in ("AssignmentExpression", "NonblockingAssignmentExpression") or ck in ast_subst._COMPOUND_ASSIGN_OPS:
            lhs = cur.get("left")
            if isinstance(lhs, synth_ir.AST_NODE_TYPES):
                base_nm = ast_subst._scalar_base_name(extract_single_name(lhs))
                if base_nm == var_name or any(ast_subst._scalar_base_name(s) == var_name for s in extract_signals(lhs)):
                    return True
        elif ck in (
            "PostincrementExpression", "UnaryPreincrementExpression",
            "PostdecrementExpression", "UnaryPredecrementExpression",
        ):
            op = cur.get("operand")
            if isinstance(op, synth_ir.AST_NODE_TYPES) and get_base_name(op) == var_name:
                return True
        for kk, vv in cur.items():
            if kk not in ("trivia", "operatorToken", "identifier", "literal") and isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                stack.append(vv)
    return False


def _merge_proc_const(dst, branch_pcs):
    """Intersect per-branch `proc_const` maps into `dst`; disagreements become None."""
    if dst is None or not branch_pcs:
        return
    keys = set(dst.keys())
    for bp in branch_pcs:
        keys.update(bp.keys())
    for k in keys:
        vals = []
        ok = True
        for bp in branch_pcs:
            if k not in bp:
                ok = False
                break
            v = bp[k]
            if not isinstance(v, int) or isinstance(v, bool):
                ok = False
                break
            vals.append(v)
        if ok and vals and all(v == vals[0] for v in vals[1:]):
            dst[k] = vals[0]
        else:
            dst[k] = None


def _snapshot_mux_for_ssa(root, _memo=None):
    """Iterative post-order clone of ArtificialMux nodes and ancestor spine to avoid cycles."""
    if not isinstance(root, synth_ir.AST_CONTAINER_TYPES):
        return root
    if _memo is None:
        _memo = {}
    in_progress = set()
    cycle_flags = []
    frames = [(0, root)]
    results = []
    while frames:
        st, cur = frames.pop()
        if st == 0:
            if not isinstance(cur, synth_ir.AST_CONTAINER_TYPES):
                results.append((cur, False))
                continue
            if isinstance(cur, synth_ir.AST_NODE_TYPES) and cur.get("__snap_frozen"):
                results.append((cur, False))
                continue
            cid = id(cur)
            if cid in _memo:
                results.append(_memo[cid])
                continue
            if cid in in_progress:
                if cycle_flags:
                    cycle_flags[-1] = True
                results.append((cur, False))
                continue
            in_progress.add(cid)
            cycle_flags.append(False)
            if isinstance(cur, synth_ir.AST_NODE_TYPES):
                items = [(k, v) for k, v in cur.items() if isinstance(v, synth_ir.AST_CONTAINER_TYPES)]
                frames.append((1, (cid, cur, items, True)))
                for _k, v in reversed(items):
                    frames.append((0, v))
            else:
                items = [(i, v) for i, v in enumerate(cur) if isinstance(v, synth_ir.AST_CONTAINER_TYPES)]
                frames.append((1, (cid, cur, items, False)))
                for _i, v in reversed(items):
                    frames.append((0, v))
        else:
            cid, cur, items, is_dict = cur
            in_progress.discard(cid)
            hit_cycle = cycle_flags.pop()
            if hit_cycle and cycle_flags:
                cycle_flags[-1] = True
            n = len(items)
            child_res = results[len(results) - n:]
            if n:
                del results[len(results) - n:]
            any_chg = any(chg for _nv, chg in child_res)
            if is_dict:
                is_mux = cur.get("kind") == "ArtificialMux"
                if is_mux and isinstance(cur, synth_ir.ArtificialMux):
                    nd = cur.copy(deep_lists=True)
                    for (k, _ov), (nv, chg) in zip(items, child_res):
                        if chg:
                            nd[k] = nv
                    if not hit_cycle:
                        nd.snap_frozen = True
                    res = (nd, True)
                elif is_mux or any_chg:
                    nd = synth_ir.shallow_copy(cur)
                    for (k, _ov), (nv, chg) in zip(items, child_res):
                        if chg:
                            nd[k] = nv
                    if is_mux:
                        for lk in ("branches", "selects", "branch_origins", "__loop_jump_conds", "__seq_non_else"):
                            if isinstance(nd.get(lk), list):
                                nd[lk] = list(nd[lk])
                    if not hit_cycle:
                        nd["__snap_frozen"] = True
                    res = (nd, True)
                else:
                    res = (cur, False)
            else:
                if any_chg:
                    nl = list(cur)
                    for (idx, _ov), (nv, chg) in zip(items, child_res):
                        if chg:
                            nl[idx] = nv
                    res = (nl, True)
                else:
                    res = (cur, False)
            if not hit_cycle:
                _memo[cid] = res
            results.append(res)
    return results[-1][0] if results else root


def _extract_while_step(step_node, loop_var, const_map=None):
    """Extract an additive, multiplicative, shift, or division step tuple (op, k) for `loop_var`."""
    if not isinstance(step_node, synth_ir.AST_NODE_TYPES):
        return None
    add_v = ast_decl._extract_step_value(step_node, loop_var, const_map)
    if add_v is not None:
        return ("+", add_v) if add_v != 0 else None
    sk = step_node.get("kind", "")
    if get_base_name(step_node.get("left", {})) != loop_var:
        return None
    rhs = step_node.get("right")
    while isinstance(rhs, synth_ir.AST_NODE_TYPES) and rhs.get("kind") == "ParenthesizedExpression":
        nxt = rhs.get("expression") or rhs.get("expr")
        if not isinstance(nxt, synth_ir.AST_NODE_TYPES):
            break
        rhs = nxt
    if not isinstance(rhs, synth_ir.AST_NODE_TYPES):
        return None
    if sk == "MultiplyAssignmentExpression":
        k = _eval_const_int(rhs, const_map)
        return ("*", k) if isinstance(k, int) and not isinstance(k, bool) and k >= 2 else None
    if sk in ("LogicalLeftShiftAssignmentExpression", "ArithmeticLeftShiftAssignmentExpression"):
        k = _eval_const_int(rhs, const_map)
        return ("<<", k) if isinstance(k, int) and not isinstance(k, bool) and 1 <= k <= 62 else None
    if sk == "DivideAssignmentExpression":
        k = _eval_const_int(rhs, const_map)
        return ("/", k) if isinstance(k, int) and not isinstance(k, bool) and k >= 2 else None
    if sk in ("LogicalRightShiftAssignmentExpression", "ArithmeticRightShiftAssignmentExpression"):
        k = _eval_const_int(rhs, const_map)
        return (">>", k) if isinstance(k, int) and not isinstance(k, bool) and 1 <= k <= 62 else None
    if sk == "AssignmentExpression":
        rk = rhs.get("kind", "")
        rleft = rhs.get("left")
        rright = rhs.get("right")
        while isinstance(rleft, synth_ir.AST_NODE_TYPES) and rleft.get("kind") == "ParenthesizedExpression":
            nxt = rleft.get("expression") or rleft.get("expr")
            if not isinstance(nxt, synth_ir.AST_NODE_TYPES):
                break
            rleft = nxt
        while isinstance(rright, synth_ir.AST_NODE_TYPES) and rright.get("kind") == "ParenthesizedExpression":
            nxt = rright.get("expression") or rright.get("expr")
            if not isinstance(nxt, synth_ir.AST_NODE_TYPES):
                break
            rright = nxt
        if not isinstance(rleft, synth_ir.AST_NODE_TYPES) or not isinstance(rright, synth_ir.AST_NODE_TYPES):
            return None
        if rk == "AddExpression" and get_base_name(rright) == loop_var:
            k = _eval_const_int(rleft, const_map)
            return ("+", k) if isinstance(k, int) and not isinstance(k, bool) and k != 0 else None
        if rk == "MultiplyExpression":
            if get_base_name(rleft) == loop_var:
                k = _eval_const_int(rright, const_map)
                return ("*", k) if isinstance(k, int) and not isinstance(k, bool) and k >= 2 else None
            if get_base_name(rright) == loop_var:
                k = _eval_const_int(rleft, const_map)
                return ("*", k) if isinstance(k, int) and not isinstance(k, bool) and k >= 2 else None
        if rk in ("LogicalShiftLeftExpression", "ArithmeticShiftLeftExpression") and get_base_name(rleft) == loop_var:
            k = _eval_const_int(rright, const_map)
            return ("<<", k) if isinstance(k, int) and not isinstance(k, bool) and 1 <= k <= 62 else None
        if rk == "DivideExpression" and get_base_name(rleft) == loop_var:
            k = _eval_const_int(rright, const_map)
            return ("/", k) if isinstance(k, int) and not isinstance(k, bool) and k >= 2 else None
        if rk in ("LogicalShiftRightExpression", "ArithmeticShiftRightExpression") and get_base_name(rleft) == loop_var:
            k = _eval_const_int(rright, const_map)
            return (">>", k) if isinstance(k, int) and not isinstance(k, bool) and 1 <= k <= 62 else None
    return None


def _advance_while_step(cur_i, step):
    """Advance induction variable `cur_i` by an int or (op, k) while-step."""
    if isinstance(step, int):
        return cur_i + step
    op, k = step
    if op == "+":
        return cur_i + k
    if op == "*":
        return cur_i * k
    if op == "<<":
        return cur_i << k
    if op == "/":
        return _trunc_div(cur_i, k)
    if op == ">>":
        return cur_i >> k
    raise ValueError(f"unsupported while step: {step!r}")


def _while_step_reaches_bound(step, init_val, bound, cmp_op):
    """Validate that a while-step (int or (op, k)) terminates toward `bound` under `cmp_op`."""
    if isinstance(step, int):
        return ast_decl._step_reaches_bound(step, init_val, bound, cmp_op)
    if not isinstance(step, tuple) or len(step) != 2:
        return "unrecognised-step"
    op, k = step
    if op == "+":
        return ast_decl._step_reaches_bound(k, init_val, bound, cmp_op)
    if cmp_op is None:
        return "unrecognised-cmp"
    if not ast_decl._loop_continues(init_val, bound, cmp_op):
        return None
    if op in ("*", "<<"):
        if init_val == 0 or k < 2 and op == "*" or k < 1 and op == "<<":
            return "wrong-direction"
        if init_val > 0:
            if cmp_op in ("<", "<="):
                return None
            if cmp_op == "!=":
                cur = init_val
                for _ in range(fo4_state._UNROLL_CAP):
                    if cur == bound:
                        return None
                    if cur > bound:
                        return "unreachable-bound"
                    cur = _advance_while_step(cur, step)
                return None if cur <= bound else "unreachable-bound"
            return "wrong-direction"
        # init_val < 0
        if cmp_op in (">", ">="):
            return None
        if cmp_op == "!=":
            cur = init_val
            for _ in range(fo4_state._UNROLL_CAP):
                if cur == bound:
                    return None
                if cur < bound:
                    return "unreachable-bound"
                cur = _advance_while_step(cur, step)
            return None if cur >= bound else "unreachable-bound"
        return "wrong-direction"
    if op in ("/", ">>"):
        if init_val <= 0:
            return "wrong-direction"
        if cmp_op == ">" and bound >= 0:
            return None
        if cmp_op == ">=" and bound >= 1:
            return None
        if cmp_op == "!=":
            if bound < 0:
                return "wrong-direction"
            cur = init_val
            for _ in range(fo4_state._UNROLL_CAP):
                if cur == bound:
                    return None
                if cur < bound or cur == 0:
                    return "unreachable-bound"
                cur = _advance_while_step(cur, step)
            return None if cur >= bound else "unreachable-bound"
        return "wrong-direction"
    return "unrecognised-step"


def _extract_while_bounds(stmt, init_lookup, const_map=None, record_census=True, is_do_while=False):
    """Extract (loop_var, init_val, bound, cmp_op, step, step_idx, reason) for a bounded while/do-while loop."""
    if not isinstance(stmt, synth_ir.AST_NODE_TYPES):
        return (None, None, None, None, None, None, None)
    cond = stmt.get("expr")
    while isinstance(cond, synth_ir.AST_NODE_TYPES) and cond.get("kind") == "ParenthesizedExpression":
        nxt = cond.get("expression") or cond.get("expr")
        if not isinstance(nxt, synth_ir.AST_NODE_TYPES):
            break
        cond = nxt
    if not isinstance(cond, synth_ir.AST_NODE_TYPES):
        return (None, None, None, None, None, None, None)
    ck = cond.get("kind", "")
    cmp_op = None
    if "LessThanEqual" in ck:
        cmp_op = "<="
    elif "Less" in ck:
        cmp_op = "<"
    elif "GreaterThanEqual" in ck:
        cmp_op = ">="
    elif "Greater" in ck:
        cmp_op = ">"
    elif "Inequality" in ck:
        cmp_op = "!="
    if cmp_op is None:
        return (None, None, None, None, None, None, None)
    left = cond.get("left")
    right = cond.get("right")
    while isinstance(left, synth_ir.AST_NODE_TYPES) and left.get("kind") == "ParenthesizedExpression":
        left = left.get("expression") or left.get("expr")
    while isinstance(right, synth_ir.AST_NODE_TYPES) and right.get("kind") == "ParenthesizedExpression":
        right = right.get("expression") or right.get("expr")
    _flip = {"<": ">", "<=": ">=", ">": "<", ">=": "<=", "!=": "!="}
    loop_var = get_base_name(left) if isinstance(left, synth_ir.AST_NODE_TYPES) else None
    if loop_var and _eval_const_int(left, const_map) is not None and _eval_const_int(right, const_map) is None:
        loop_var = None
    bound_node = right
    if not loop_var:
        r_var = get_base_name(right) if isinstance(right, synth_ir.AST_NODE_TYPES) else None
        if r_var and _eval_const_int(left, const_map) is not None:
            loop_var = r_var
            bound_node = left
            cmp_op = _flip[cmp_op]
    if not loop_var:
        return (None, None, None, None, None, None, None)
    if record_census:
        fo4_state._LOOPVAR_LEAVES.add(loop_var)
    bound = _eval_const_int(bound_node, const_map)
    if bound is None:
        return (loop_var, None, None, cmp_op, None, None, None)
    init_val = init_lookup(loop_var) if callable(init_lookup) else None
    if init_val is None or not isinstance(init_val, int) or isinstance(init_val, bool):
        return (loop_var, None, bound, cmp_op, None, None, None)
    body = stmt.get("statement", {})
    if not isinstance(body, synth_ir.AST_NODE_TYPES):
        return (loop_var, init_val, bound, cmp_op, None, None, None)
    items = body.get("items") or () if body.get("kind") == "SequentialBlockStatement" else (body,)
    step_hits = []
    for idx, it in enumerate(items):
        if not isinstance(it, synth_ir.AST_NODE_TYPES):
            continue
        if it.get("kind") == "ExpressionStatement" and isinstance(it.get("expr"), synth_ir.AST_NODE_TYPES):
            ex = it["expr"]
            if _stmt_writes_var(ex, loop_var):
                sv = _extract_while_step(ex, loop_var, const_map)
                if sv is None:
                    return (loop_var, init_val, bound, cmp_op, None, None, "unrecognised-step")
                step_hits.append((idx, sv))
        elif _stmt_writes_var(it, loop_var):
            return (loop_var, init_val, bound, cmp_op, None, None, "unrecognised-step")
    if len(step_hits) != 1:
        return (loop_var, init_val, bound, cmp_op, None, None, "unrecognised-step")
    step_idx, step = step_hits[0]
    if is_do_while:
        nxt_i = _advance_while_step(init_val, step)
        if ast_decl._loop_continues(nxt_i, bound, cmp_op):
            reason = _while_step_reaches_bound(step, nxt_i, bound, cmp_op)
        else:
            reason = None
    else:
        reason = _while_step_reaches_bound(step, init_val, bound, cmp_op)
    if reason is not None:
        return (loop_var, init_val, bound, cmp_op, None, None, reason)
    return (loop_var, init_val, bound, cmp_op, step, step_idx, None)


def _build_while_iter_stmt(body, loop_var, i_val, step, step_idx, lv_type=None):
    """Build one unrolled while/do-while iteration substituting loop_var before/after step_idx."""
    if not isinstance(body, synth_ir.AST_NODE_TYPES):
        return body
    lit_before = ast_decl._typed_int_literal_node(i_val, lv_type)
    next_i = _advance_while_step(i_val, step)
    lit_after = ast_decl._typed_int_literal_node(next_i, lv_type)
    if body.get("kind") == "SequentialBlockStatement":
        new_items = []
        for idx, it in enumerate(body.get("items") or ()):
            if idx == step_idx:
                continue
            if idx < step_idx:
                new_items.append(ast_subst._substitute_idents(it, {loop_var: lit_before}))
            else:
                new_items.append(ast_subst._substitute_idents(it, {loop_var: lit_after}))
        return {"kind": "SequentialBlockStatement", "items": new_items}
    return {"kind": "SequentialBlockStatement", "items": []}


def _compute_while_run_vals(init_val, bound, cmp_op, step, max_iter, is_do_while=False):
    """Return (run_vals, run_capped, final_i) for a validated while/do-while loop."""
    vals = []
    cur_i = init_val
    n = 0
    if is_do_while:
        while n < max_iter:
            vals.append(cur_i)
            cur_i = _advance_while_step(cur_i, step)
            n += 1
            if not ast_decl._loop_continues(cur_i, bound, cmp_op):
                break
        capped = bool(n >= max_iter and ast_decl._loop_continues(cur_i, bound, cmp_op))
    else:
        while n < max_iter and ast_decl._loop_continues(cur_i, bound, cmp_op):
            vals.append(cur_i)
            cur_i = _advance_while_step(cur_i, step)
            n += 1
        capped = bool(n >= max_iter and ast_decl._loop_continues(cur_i, bound, cmp_op))
    return vals, capped, cur_i


_WHILE_SSA_BLOCKER_KINDS = frozenset((
    "ReturnStatement",
    "NonblockingAssignmentExpression", "LoopStatement", "DoWhileStatement",
    "ForeachLoopStatement", "ForeverStatement",
))


def _jump_stmt_kind(stmt):
    """Return 'brk', 'cont', or None for a direct break/continue jump statement."""
    if not isinstance(stmt, synth_ir.AST_NODE_TYPES):
        return None
    ck = stmt.get("kind", "")
    if ck == "BreakStatement":
        return "brk"
    if ck == "ContinueStatement":
        return "cont"
    if ck == "JumpStatement":
        boc = stmt.get("breakOrContinue")
        btxt = (boc.get("text", "") if isinstance(boc, dict) else "").strip().lower()
        if btxt == "break":
            return "brk"
        if btxt == "continue":
            return "cont"
    return None


_WHILE_DECL_ONLY_KINDS = frozenset((
    "DataDeclaration", "ParameterDeclarationStatement",
    "TypedefDeclaration", "PackageImportDeclaration", "EmptyStatement",
))


_WHILE_FB_HARD_BLOCKER_KINDS = frozenset((
    "ReturnStatement", "NonblockingAssignmentExpression",
))


def _unwrap_while_expr(node):
    cur = node
    while isinstance(cur, synth_ir.AST_NODE_TYPES):
        cur = ast_decl._unwrap_prop_seq(cur)
        if isinstance(cur, synth_ir.AST_NODE_TYPES) and cur.get("kind") == "ParenthesizedExpression":
            nxt = cur.get("expression") or cur.get("expr")
            if isinstance(nxt, synth_ir.AST_NODE_TYPES):
                cur = nxt
                continue
        break
    return cur


def _invert_while_exit_cond(cond_node):
    """Invert a simple exit guard from `if (<exit>) break;` into a while condition."""
    cur = _unwrap_while_expr(cond_node)
    if not isinstance(cur, synth_ir.AST_NODE_TYPES):
        return None
    ck = cur.get("kind", "")
    if ck == "UnaryLogicalNotExpression":
        opnd = cur.get("operand") or cur.get("expr")
        return _unwrap_while_expr(opnd) if isinstance(opnd, synth_ir.AST_NODE_TYPES) else None
    inv_map = {
        "GreaterThanEqualExpression": ("LessThanExpression", "<"),
        "GreaterThanExpression": ("LessThanEqualExpression", "<="),
        "LessThanEqualExpression": ("GreaterThanExpression", ">"),
        "LessThanExpression": ("GreaterThanEqualExpression", ">="),
        "EqualityExpression": ("InequalityExpression", "!="),
    }
    inv = inv_map.get(ck)
    if inv is None:
        return None
    inv_kind, inv_txt = inv
    left = cur.get("left")
    right = cur.get("right")
    if not isinstance(left, synth_ir.AST_NODE_TYPES) or not isinstance(right, synth_ir.AST_NODE_TYPES):
        return None
    return {
        "kind": inv_kind,
        "left": left,
        "operatorToken": {"kind": "Punct", "text": inv_txt},
        "right": right,
    }


def _is_pure_break_stmt(st):
    cur = st
    while isinstance(cur, synth_ir.AST_NODE_TYPES) and cur.get("kind") == "SequentialBlockStatement":
        non_empty = [
            it for it in (cur.get("items") or ())
            if isinstance(it, synth_ir.AST_NODE_TYPES) and it.get("kind") != "EmptyStatement"
        ]
        if len(non_empty) != 1:
            return False
        cur = non_empty[0]
    if not isinstance(cur, synth_ir.AST_NODE_TYPES):
        return False
    ck = cur.get("kind", "")
    if ck == "BreakStatement":
        return True
    if ck == "JumpStatement":
        boc = cur.get("breakOrContinue")
        btxt = (boc.get("text", "") if isinstance(boc, dict) else "").strip().lower()
        return btxt == "break"
    return False


def _extract_while1_leading_break(body):
    """For `while (1) begin if (exit_cond) break; ... end`, return (idx, exit_cond, stripped_body)."""
    if not isinstance(body, synth_ir.AST_NODE_TYPES) or body.get("kind") != "SequentialBlockStatement":
        return (None, None, None)
    items = body.get("items") or ()
    first_idx = None
    for idx, it in enumerate(items):
        if not isinstance(it, synth_ir.AST_NODE_TYPES):
            continue
        if it.get("kind", "") in _WHILE_DECL_ONLY_KINDS:
            continue
        first_idx = idx
        break
    if first_idx is None:
        return (None, None, None)
    head = items[first_idx]
    if head.get("kind") != "ConditionalStatement" or head.get("elseClause"):
        return (None, None, None)
    if not _is_pure_break_stmt(head.get("statement")):
        return (None, None, None)
    conds = (head.get("predicate") or {}).get("conditions") or ()
    if len(conds) != 1 or not isinstance(conds[0], synth_ir.AST_NODE_TYPES):
        return (None, None, None)
    exit_cond = conds[0].get("expr")
    if not isinstance(exit_cond, synth_ir.AST_NODE_TYPES):
        return (None, None, None)
    for idx, it in enumerate(items):
        if idx == first_idx or not isinstance(it, synth_ir.AST_NODE_TYPES):
            continue
        if _stmt_jump_kinds(it):
            return (None, None, None)
    stripped = {
        "kind": "SequentialBlockStatement",
        "items": [it for idx, it in enumerate(items) if idx != first_idx],
    }
    return (first_idx, exit_cond, stripped)


def _collect_while_break_conds(body):
    """Collect guard expressions from direct `if (cond) break/continue;` statements in `body`."""
    out = []
    if not isinstance(body, synth_ir.AST_NODE_TYPES):
        return out
    stack = [body]
    seen = set()
    while stack:
        cur = stack.pop()
        if not isinstance(cur, synth_ir.AST_NODE_TYPES):
            continue
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        ck = cur.get("kind", "")
        if ck in _LOOP_STMT_KINDS or ck == "FunctionDeclaration":
            continue
        if ck == "ConditionalStatement":
            if _stmt_jump_kinds(cur.get("statement")) or _stmt_jump_kinds(cur.get("elseClause")):
                for c in ((cur.get("predicate") or {}).get("conditions") or ()):
                    if isinstance(c, synth_ir.AST_NODE_TYPES) and isinstance(c.get("expr"), synth_ir.AST_NODE_TYPES):
                        out.append(c["expr"])
            if isinstance(cur.get("statement"), synth_ir.AST_NODE_TYPES):
                stack.append(cur["statement"])
            if isinstance(cur.get("elseClause"), synth_ir.AST_NODE_TYPES):
                stack.append(cur["elseClause"])
        elif ck == "ElseClause":
            inner = cur.get("clause") or cur.get("statement")
            if isinstance(inner, synth_ir.AST_NODE_TYPES):
                stack.append(inner)
        elif ck == "SequentialBlockStatement":
            for it in (cur.get("items") or ()):
                if isinstance(it, synth_ir.AST_NODE_TYPES):
                    stack.append(it)
        elif ck == "CaseStatement":
            for it in (cur.get("items") or ()):
                if isinstance(it, synth_ir.AST_NODE_TYPES):
                    b = it.get("clause") or it.get("statement") or it.get("body")
                    if isinstance(b, synth_ir.AST_NODE_TYPES):
                        stack.append(b)
    return out


def _body_has_fb_hard_blocker(body):
    """True iff `body` has nonblocking assigns, return, or task-call statements."""
    if not isinstance(body, synth_ir.AST_NODE_TYPES):
        return True
    stack = [body]
    seen = set()
    while stack:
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
        if ck in _WHILE_FB_HARD_BLOCKER_KINDS:
            return True
        if ck == "ExpressionStatement":
            ex = cur.get("expr")
            if isinstance(ex, synth_ir.AST_NODE_TYPES) and ex.get("kind") == "InvocationExpression":
                return True
        for kk, vv in cur.items():
            if kk not in ("trivia", "operatorToken", "identifier", "literal") and isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                stack.append(vv)
    return False


def _strip_jumps_for_fb(body):
    """Shallow-copy `body` replacing direct break/continue jumps with EmptyStatement."""
    if not isinstance(body, synth_ir.AST_NODE_TYPES):
        return body

    def _rw(n):
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            nk = n.get("kind", "")
            if nk in _LOOP_STMT_KINDS or nk == "FunctionDeclaration":
                return n
            if nk in ("BreakStatement", "ContinueStatement"):
                return {"kind": "EmptyStatement"}
            if nk == "JumpStatement":
                boc = n.get("breakOrContinue")
                btxt = (boc.get("text", "") if isinstance(boc, dict) else "").strip().lower()
                if btxt in ("break", "continue"):
                    return {"kind": "EmptyStatement"}
                return n
            changed = False
            out = {}
            for k, v in n.items():
                if k in ("trivia", "operatorToken", "identifier", "literal"):
                    out[k] = v
                elif isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    nv = _rw(v)
                    if nv is not v:
                        changed = True
                    out[k] = nv
                else:
                    out[k] = v
            return out if changed else n
        if isinstance(n, list):
            changed = False
            out = []
            for it in n:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    nit = _rw(it)
                    if nit is not it:
                        changed = True
                    out.append(nit)
                else:
                    out.append(it)
            return out if changed else n
        return n

    return _rw(body)


def _collect_selector_idents(body):
    """Collect identifier names referenced inside array/part-select expressions in `body`."""
    out = set()
    if not isinstance(body, synth_ir.AST_NODE_TYPES):
        return out
    stack = [body]
    seen = set()
    while stack:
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
        if ck in ("IdentifierSelectName", "ArtificialExprSelect"):
            for sel in (cur.get("selectors") or ()):
                if isinstance(sel, synth_ir.AST_NODE_TYPES):
                    out.update(_collect_all_idents(sel))
            continue
        if ck in ("ElementSelectExpression", "ElementSelect"):
            sel = cur.get("select") or cur.get("selector")
            if isinstance(sel, synth_ir.AST_NODE_TYPES):
                out.update(_collect_all_idents(sel))
        if ck in ("SimpleRangeSelect", "RangeSelect", "AscendingRangeSelect", "DescendingRangeSelect"):
            out.update(_collect_all_idents(cur))
            continue
        for kk, vv in cur.items():
            if kk not in ("trivia", "operatorToken", "identifier", "literal") and isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                stack.append(vv)
    return out


def _static_bound_bitwidth(expr, const_map=None):
    """Return statically known bit-width of a loop-bound signal/slice expression, or None."""
    cur = _unwrap_while_expr(expr)
    if not isinstance(cur, synth_ir.AST_NODE_TYPES):
        return None
    ck = cur.get("kind", "")
    sels = None
    if ck in ("IdentifierSelectName", "ArtificialExprSelect"):
        sels = cur.get("selectors") or ()
    elif ck == "ElementSelectExpression":
        s = cur.get("select") or cur.get("selector")
        sels = (s,) if isinstance(s, synth_ir.AST_NODE_TYPES) else ()
    if sels:
        last = sels[-1]
        if isinstance(last, synth_ir.AST_NODE_TYPES):
            inner = last.get("selector", last) if last.get("kind") == "ElementSelect" else last
            if isinstance(inner, synth_ir.AST_NODE_TYPES):
                ik = inner.get("kind", "")
                if ik in ("SimpleRangeSelect", "RangeSelect"):
                    l = _eval_const_int(inner.get("left"), const_map)
                    r = _eval_const_int(inner.get("right"), const_map)
                    if l is not None and r is not None:
                        return abs(l - r) + 1
                elif ik in ("AscendingRangeSelect", "DescendingRangeSelect"):
                    w = _eval_const_int(inner.get("right"), const_map)
                    if w is not None and w > 0:
                        return w
                elif ik == "BitSelect":
                    return 1
        return None
    if ck == "IdentifierName":
        nm = get_text_safe(cur.get("identifier"))
        cur_mod = fo4_state._CUR_MODULE[0] or ""
        ent = (fo4_state._R3_DECL.get(cur_mod) or {}).get(nm) if (cur_mod and nm) else None
        if isinstance(ent, tuple) and len(ent) == 3:
            dims, upd, _tname = ent
            if upd == 0 and dims:
                prod = 1
                for dm in dims:
                    if not isinstance(dm, int) or dm <= 0:
                        return None
                    prod *= dm
                return prod
    return None


def _body_has_nested_loop(body):
    """True iff `body` contains a nested procedural loop statement."""
    if not isinstance(body, synth_ir.AST_NODE_TYPES):
        return False
    stack = [body]
    seen = set()
    while stack:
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
        if ck in ("ForLoopStatement", "LoopStatement", "DoWhileStatement",
                  "ForeachLoopStatement", "ForeverStatement"):
            return True
        for kk, vv in cur.items():
            if kk not in ("trivia", "operatorToken", "identifier", "literal") and isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                stack.append(vv)
    return False


def _extract_bound_expr(wcond, wl_cm=None, is_repeat=False):
    if is_repeat:
        return wcond
    cur = _unwrap_while_expr(wcond)
    if not isinstance(cur, synth_ir.AST_NODE_TYPES):
        return None
    ck = cur.get("kind", "")
    if "Less" in ck or "Greater" in ck or "Inequality" in ck:
        left = _unwrap_while_expr(cur.get("left"))
        right = _unwrap_while_expr(cur.get("right"))
        if isinstance(left, synth_ir.AST_NODE_TYPES) and left.get("kind") == "IdentifierName" and _eval_const_int(right, wl_cm) is None:
            return right
        if isinstance(right, synth_ir.AST_NODE_TYPES) and right.get("kind") == "IdentifierName" and _eval_const_int(left, wl_cm) is None:
            return left
    return None


def _unresolved_loop_fb_iters(wcond, lbody, wl_cm=None, is_repeat=False):
    """Return conservative fallback iteration count (2 default; 4 nested/3-bit-jump; 8 non-nested >=4-bit)."""
    if fo4_state._WHILE_FB_DEPTH[0] == 0 and fo4_state._FOR_LOOP_DEPTH[0] == 0:
        bexpr = _extract_bound_expr(wcond, wl_cm, is_repeat=is_repeat)
        bw = _static_bound_bitwidth(bexpr, wl_cm)
        has_nested = _body_has_nested_loop(lbody)
        if bw is not None and bw >= 4:
            return 4 if has_nested else 8
        if bw == 3 and (bool(_stmt_jump_kinds(lbody)) or has_nested):
            return 4
    return 2


def _strip_var_writes(stmt, var):
    """Shallow-copy `stmt` replacing direct ExpressionStatement writes to `var` with EmptyStatement."""
    if not isinstance(stmt, synth_ir.AST_NODE_TYPES) or not var:
        return stmt

    def _is_var_write_expr(ex):
        if not isinstance(ex, synth_ir.AST_NODE_TYPES):
            return False
        ek = ex.get("kind", "")
        if (ek in ("AssignmentExpression", "NonblockingAssignmentExpression")
                or ek in ast_subst._COMPOUND_ASSIGN_OPS
                or ek in ("PostincrementExpression", "UnaryPreincrementExpression",
                          "PostdecrementExpression", "UnaryPredecrementExpression")):
            return _stmt_writes_var(ex, var)
        return False

    def _rw(n):
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            nk = n.get("kind", "")
            if nk in _LOOP_STMT_KINDS or nk == "FunctionDeclaration":
                return n
            if nk == "ExpressionStatement" and _is_var_write_expr(n.get("expr")):
                return {"kind": "EmptyStatement"}
            changed = False
            out = {}
            for k, v in n.items():
                if k in ("trivia", "operatorToken", "identifier", "literal"):
                    out[k] = v
                elif isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    nv = _rw(v)
                    if nv is not v:
                        changed = True
                    out[k] = nv
                else:
                    out[k] = v
            return out if changed else n
        if isinstance(n, list):
            changed = False
            out = []
            for it in n:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    nit = _rw(it)
                    if nit is not it:
                        changed = True
                    out.append(nit)
                else:
                    out.append(it)
            return out if changed else n
        return n

    return _rw(stmt)


def _stmt_must_step_var(stmt, var):
    """True iff every non-breaking control-flow path through `stmt` steps `var`."""
    if not isinstance(stmt, synth_ir.AST_NODE_TYPES):
        return False
    sk = stmt.get("kind", "")
    if sk == "SequentialBlockStatement":
        return any(_stmt_must_step_var(it, var) for it in (stmt.get("items") or ()))
    if sk == "ElseClause":
        inner = stmt.get("clause") or stmt.get("statement")
        return _stmt_must_step_var(inner, var)
    if sk == "ExpressionStatement":
        ex = stmt.get("expr")
        return isinstance(ex, synth_ir.AST_NODE_TYPES) and _stmt_writes_var(ex, var)
    if sk == "ConditionalStatement":
        t_st = stmt.get("statement")
        e_st = stmt.get("elseClause")
        if not isinstance(e_st, synth_ir.AST_NODE_TYPES):
            return False
        e_inner = (e_st.get("clause") or e_st.get("statement")) if e_st.get("kind") == "ElseClause" else e_st
        t_ok = _stmt_must_step_var(t_st, var) or _is_pure_break_stmt(t_st)
        e_ok = _stmt_must_step_var(e_st, var) or _is_pure_break_stmt(e_inner)
        return t_ok and e_ok and (_stmt_must_step_var(t_st, var) or _stmt_must_step_var(e_st, var))
    if sk == "CaseStatement":
        items = stmt.get("items") or ()
        has_def = False
        any_step = False
        for it in items:
            if not isinstance(it, synth_ir.AST_NODE_TYPES):
                return False
            if it.get("kind") == "DefaultCaseItem":
                has_def = True
            body = it.get("clause") or it.get("statement") or it.get("body")
            b_step = _stmt_must_step_var(body, var)
            if not (b_step or _is_pure_break_stmt(body)):
                return False
            if b_step:
                any_step = True
        return has_def and any_step
    return False


def _extract_while_bounded_multistep(stmt, init_lookup, const_map=None, is_do_while=False):
    """For bounded while/do-while whose counter steps in every arm, return (loop_var, init, bound, cmp, worst_trips)."""
    wlv, winit, wbnd, wcmp, _wstep, _wsi, wrsn = _extract_while_bounds(
        stmt, init_lookup, const_map, record_census=False, is_do_while=is_do_while,
    )
    if wrsn != "unrecognised-step" or wlv is None or winit is None or wbnd is None or wcmp is None:
        return None
    body = stmt.get("statement", {})
    if not isinstance(body, synth_ir.AST_NODE_TYPES) or not _stmt_must_step_var(body, wlv):
        return None
    steps = []
    stack = [body]
    seen = set()
    while stack:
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
        if ck in _LOOP_STMT_KINDS or ck == "FunctionDeclaration":
            continue
        is_write = (
            ck in ("AssignmentExpression", "NonblockingAssignmentExpression")
            or ck in ast_subst._COMPOUND_ASSIGN_OPS
            or ck in ("PostincrementExpression", "UnaryPreincrementExpression",
                      "PostdecrementExpression", "UnaryPredecrementExpression")
        )
        if is_write and _stmt_writes_var(cur, wlv):
            if ck == "NonblockingAssignmentExpression":
                return None
            sv = _extract_while_step(cur, wlv, const_map)
            if sv is None:
                return None
            if is_do_while:
                nxt_i = _advance_while_step(winit, sv)
                if ast_decl._loop_continues(nxt_i, wbnd, wcmp) and _while_step_reaches_bound(sv, nxt_i, wbnd, wcmp) is not None:
                    return None
            elif _while_step_reaches_bound(sv, winit, wbnd, wcmp) is not None:
                return None
            steps.append(sv)
            continue
        for kk, vv in cur.items():
            if kk not in ("trivia", "operatorToken", "identifier", "literal") and isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                stack.append(vv)
    if not steps:
        return None
    worst_trips = 0
    for sv in steps:
        vals, capped, _ = _compute_while_run_vals(
            winit, wbnd, wcmp, sv, fo4_state._UNROLL_CAP, is_do_while=is_do_while,
        )
        if capped:
            return None
        if len(vals) > worst_trips:
            worst_trips = len(vals)
    if worst_trips < 1 or worst_trips > fo4_state._UNROLL_CAP:
        return None
    return (wlv, winit, wbnd, wcmp, worst_trips)


def _stmt_can_use_while_ssa(body):
    """Iterative check: True iff loop body is safe for loop-carried SSA unrolling."""
    if not isinstance(body, synth_ir.AST_NODE_TYPES):
        return False
    stack = [body]
    seen = set()
    while stack:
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
        if ck in _WHILE_SSA_BLOCKER_KINDS:
            return False
        if ck == "ForLoopStatement" and _stmt_jump_kinds(cur.get("statement")):
            return False
        if ck == "ExpressionStatement":
            ex = cur.get("expr")
            if isinstance(ex, synth_ir.AST_NODE_TYPES) and ex.get("kind") == "InvocationExpression":
                return False
        for kk, vv in cur.items():
            if kk not in ("trivia", "operatorToken", "identifier", "literal") and isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                stack.append(vv)
    return True


def _while_ssa_decl_meta(lhs_bases):
    """Build decl_meta dict from module-level _R3_DECL entries for `lhs_bases`."""
    cur_mod = fo4_state._CUR_MODULE[0] or ""
    r3_tab = fo4_state._R3_DECL.get(cur_mod, {}) if cur_mod else {}
    out = {}
    for bn in lhs_bases:
        ent = r3_tab.get(bn)
        if not (isinstance(ent, tuple) and len(ent) == 3):
            continue
        dims, upd, tname = ent
        if upd != 0 or dims is None:
            continue
        prod = 1
        ok = True
        for dm in dims:
            if not (isinstance(dm, int) and dm > 0):
                ok = False
                break
            prod *= dm
        if not ok:
            continue
        if tname:
            out[bn] = (None, (cur_mod, tname, prod))
        elif dims:
            out[bn] = (prod, None)
    return out


_LOOP_STMT_KINDS = frozenset((
    "ForLoopStatement", "LoopStatement", "DoWhileStatement",
    "ForeachLoopStatement", "ForeverStatement", "FunctionDeclaration",
))


def _stmt_jump_kinds(stmt):
    """Return subset of {'continue', 'break'} reachable in stmt without entering nested loops."""
    if not isinstance(stmt, synth_ir.AST_NODE_TYPES):
        return set()
    found = set()
    stack = [stmt]
    while stack:
        cur = stack.pop()
        if not isinstance(cur, synth_ir.AST_NODE_TYPES):
            continue
        ck = cur.get("kind", "")
        if ck in _LOOP_STMT_KINDS:
            continue
        if ck == "ContinueStatement":
            found.add("continue")
            continue
        if ck == "BreakStatement":
            found.add("break")
            continue
        if ck == "JumpStatement":
            boc = cur.get("breakOrContinue")
            btxt = (boc.get("text", "") if isinstance(boc, dict) else "").strip().lower()
            if btxt in ("continue", "break"):
                found.add(btxt)
            continue
        if ck == "SequentialBlockStatement":
            for it in (cur.get("items") or ()):
                if isinstance(it, synth_ir.AST_NODE_TYPES):
                    stack.append(it)
        elif ck == "ConditionalStatement":
            if isinstance(cur.get("statement"), synth_ir.AST_NODE_TYPES):
                stack.append(cur["statement"])
            if isinstance(cur.get("elseClause"), synth_ir.AST_NODE_TYPES):
                stack.append(cur["elseClause"])
        elif ck == "ElseClause":
            inner = cur.get("clause") or cur.get("statement")
            if isinstance(inner, synth_ir.AST_NODE_TYPES):
                stack.append(inner)
        elif ck == "CaseStatement":
            for it in (cur.get("items") or ()):
                if isinstance(it, synth_ir.AST_NODE_TYPES):
                    body = it.get("clause") or it.get("statement") or it.get("body")
                    if isinstance(body, synth_ir.AST_NODE_TYPES):
                        stack.append(body)
    return found


def _extract_jump_preds(stmt, eff_cm, eff_pt):
    """Return (cont_preds, brk_preds) for runtime ConditionalStatement/CaseStatement loop jumps."""
    if not isinstance(stmt, synth_ir.AST_NODE_TYPES):
        return ((), ())
    cont_preds = []
    brk_preds = []
    seen_c = set()
    seen_b = set()

    def _emit(expr, jumps):
        if not isinstance(expr, synth_ir.AST_NODE_TYPES) or not jumps:
            return
        if _eval_const_int(expr, eff_cm) is not None:
            return
        fe = ast_subst._fold_const_selects(expr, eff_cm, eff_pt)
        if not isinstance(fe, synth_ir.AST_NODE_TYPES):
            return
        fid = id(fe)
        if "continue" in jumps and fid not in seen_c:
            seen_c.add(fid)
            cont_preds.append(fe)
        if "break" in jumps and fid not in seen_b:
            seen_b.add(fid)
            brk_preds.append(fe)

    def _walk(node):
        if not isinstance(node, synth_ir.AST_NODE_TYPES):
            return
        nk = node.get("kind", "")
        if nk in _LOOP_STMT_KINDS or nk == "FunctionDeclaration":
            return
        if nk == "SequentialBlockStatement":
            for it in (node.get("items") or ()):
                _walk(it)
            return
        if nk == "ElseClause":
            _walk(node.get("clause") or node.get("statement"))
            return
        if nk == "ConditionalStatement":
            then_st = node.get("statement")
            else_st = node.get("elseClause")
            cv = ast_subst._eval_const_cond_stmt(node, eff_cm, eff_pt)
            if cv == 1:
                _walk(then_st)
                return
            if cv == 0:
                _walk(else_st)
                return
            then_j = _stmt_jump_kinds(then_st)
            else_j = _stmt_jump_kinds(else_st)
            all_j = then_j | else_j
            if all_j:
                _emit(_extract_predicate_expr(node.get("predicate")), all_j)
            if then_j:
                _walk(then_st)
            if else_j:
                _walk(else_st)
            return
        if nk == "CaseStatement":
            sel = node.get("expr") or node.get("expression")
            kw = ((node.get("caseKeyword") or {}).get("text", "") or "").strip().lower()
            items = node.get("items") or ()
            if kw == "case" and not node.get("matchesOrInside") and isinstance(sel, synth_ir.AST_NODE_TYPES):
                sel_cv = _eval_const_int(sel, eff_cm)
                if sel_cv is not None and sel_cv >= 0:
                    default_body = None
                    matched_body = None
                    all_const = True
                    for it in items:
                        if not isinstance(it, synth_ir.AST_NODE_TYPES):
                            continue
                        body = it.get("clause") or it.get("statement") or it.get("body")
                        if it.get("kind") == "DefaultCaseItem":
                            if default_body is None:
                                default_body = body
                            continue
                        exprs = [
                            ex for ex in (it.get("expressions") or ())
                            if isinstance(ex, dict) and ex.get("kind") != "Comma"
                        ]
                        if not exprs:
                            all_const = False
                            break
                        for ex in exprs:
                            ecv = _eval_const_int(ex, eff_cm)
                            if ecv is None or ecv < 0:
                                all_const = False
                                break
                            if matched_body is None and ecv == sel_cv:
                                matched_body = body
                        if not all_const:
                            break
                    if all_const:
                        _walk(matched_body if matched_body is not None else default_body)
                        return
            arm_info = []
            case_jumps = set()
            default_jumps = set()
            for it in items:
                if not isinstance(it, synth_ir.AST_NODE_TYPES):
                    continue
                is_def = it.get("kind") == "DefaultCaseItem"
                body = it.get("clause") or it.get("statement") or it.get("body")
                arm_j = _stmt_jump_kinds(body)
                arm_info.append((it, is_def, body, arm_j))
                if arm_j:
                    case_jumps |= arm_j
                    if is_def:
                        default_jumps |= arm_j
            if case_jumps:
                _emit(sel, case_jumps)
                arm_gate = [set() for _ in arm_info]
                later_explicit = set()
                for idx in range(len(arm_info) - 1, -1, -1):
                    _, is_def, _, arm_j = arm_info[idx]
                    if not is_def:
                        arm_gate[idx] = arm_j | later_explicit | default_jumps
                        if arm_j:
                            later_explicit |= arm_j
                for idx, (it, _, body, arm_j) in enumerate(arm_info):
                    if arm_gate[idx]:
                        for ex in (it.get("expressions") or ()):
                            if isinstance(ex, dict) and ex.get("kind") != "Comma":
                                _emit(ex, arm_gate[idx])
                    if arm_j:
                        _walk(body)

    _walk(stmt)
    return (cont_preds, brk_preds)


_ACC_BINOP_KINDS = frozenset((
    "BinaryExpression",
    "AddExpression", "SubtractExpression", "MultiplyExpression",
    "BinaryOrExpression", "BinaryAndExpression", "BinaryXorExpression",
))


def _analyze_loop_body_accum(body_stmt):
    """Return (all_accs, observed_accs, reader_accs) for a behavioral loop body."""
    arith_accs = set()
    bit_accs = set()
    stmts = []
    cond_exprs = []
    stack = [body_stmt]
    while stack:
        cur = stack.pop()
        if not isinstance(cur, synth_ir.AST_NODE_TYPES):
            continue
        ck = cur.get("kind", "")
        if ck == "FunctionDeclaration":
            continue
        if ck in ("AssignmentExpression", "NonblockingAssignmentExpression") or ck in ast_subst._COMPOUND_ASSIGN_OPS:
            stmts.append(cur)
            continue
        if ck == "ConditionalStatement":
            p = _extract_predicate_expr(cur.get("predicate"))
            if isinstance(p, synth_ir.AST_NODE_TYPES):
                cond_exprs.append(p)
            if isinstance(cur.get("statement"), synth_ir.AST_NODE_TYPES):
                stack.append(cur["statement"])
            if isinstance(cur.get("elseClause"), synth_ir.AST_NODE_TYPES):
                stack.append(cur["elseClause"])
            continue
        if ck == "CaseStatement":
            sel = cur.get("expr") or cur.get("expression")
            if isinstance(sel, synth_ir.AST_NODE_TYPES):
                cond_exprs.append(sel)
            for it in (cur.get("items") or ()):
                if isinstance(it, synth_ir.AST_NODE_TYPES):
                    body = it.get("clause") or it.get("statement") or it.get("body")
                    if isinstance(body, synth_ir.AST_NODE_TYPES):
                        stack.append(body)
            continue
        if ck == "ExpressionStatement":
            ex = cur.get("expr")
            if isinstance(ex, synth_ir.AST_NODE_TYPES):
                stack.append(ex)
            continue
        for v in cur.values():
            if isinstance(v, synth_ir.AST_NODE_TYPES):
                stack.append(v)
            elif isinstance(v, list):
                for it in v:
                    if isinstance(it, synth_ir.AST_NODE_TYPES):
                        stack.append(it)

    def _lhs_base_name(lhs_node):
        nm = extract_single_name(lhs_node)
        if not nm:
            return ""
        return nm.split("[", 1)[0].split(".", 1)[0]

    def _self_acc_info(stmt):
        sk = stmt.get("kind", "")
        lhs = stmt.get("left")
        rhs = stmt.get("right")
        if not isinstance(lhs, synth_ir.AST_NODE_TYPES) or not isinstance(rhs, synth_ir.AST_NODE_TYPES):
            return ("", "", None)
        lbase = _lhs_base_name(lhs)
        if not lbase:
            return ("", "", None)
        if sk in ast_subst._COMPOUND_ASSIGN_OPS:
            bop = ast_subst._COMPOUND_ASSIGN_OPS[sk]
            if bop in ("+", "-", "*", "|", "&", "^"):
                return (lbase, bop, rhs)
            return ("", "", None)
        ru = ast_decl._unwrap_prop_seq(rhs)
        while isinstance(ru, synth_ir.AST_NODE_TYPES) and ru.get("kind") == "ParenthesizedExpression":
            nxt = ru.get("expression") or ru.get("expr")
            if isinstance(nxt, synth_ir.AST_NODE_TYPES):
                ru = ast_decl._unwrap_prop_seq(nxt)
            else:
                break
        if isinstance(ru, synth_ir.AST_NODE_TYPES) and ru.get("kind") in _ACC_BINOP_KINDS:
            ot = ru.get("operatorToken")
            bop = ((ot.get("text", "") if isinstance(ot, dict) else "") or (ru.get("operator", "") or "")).strip()
            if bop in ("+", "-", "*", "|", "&", "^"):
                for sd, ot_k in (("left", "right"), ("right", "left")):
                    sn = ast_decl._unwrap_prop_seq(ru.get(sd))
                    while isinstance(sn, synth_ir.AST_NODE_TYPES) and sn.get("kind") == "ParenthesizedExpression":
                        nxt = sn.get("expression") or sn.get("expr")
                        if isinstance(nxt, synth_ir.AST_NODE_TYPES):
                            sn = ast_decl._unwrap_prop_seq(nxt)
                        else:
                            break
                    if (isinstance(sn, synth_ir.AST_NODE_TYPES)
                            and sn.get("kind") in ("IdentifierName", "MemberAccessExpression", "ScopedName")
                            and _lhs_base_name(sn) == lbase):
                        return (lbase, bop, ru.get(ot_k))
        return ("", "", None)

    parsed = []
    for st in stmts:
        lb, bop, side = _self_acc_info(st)
        parsed.append((st, lb, bop, side))
        if lb:
            if bop in ("+", "-", "*"):
                arith_accs.add(lb)
            else:
                bit_accs.add(lb)
    all_accs = arith_accs | bit_accs
    observed_accs = set()
    reader_accs = set()
    if arith_accs:
        for ce in cond_exprs:
            for r in _collect_all_idents(ce):
                rb = r.split("[", 1)[0].split(".", 1)[0]
                if rb in arith_accs:
                    observed_accs.add(rb)
        for st, lb, bop, side in parsed:
            stmt_lbase = _lhs_base_name(st.get("left"))
            if lb and bop in ("+", "-", "*"):
                read_nodes = [side]
            else:
                read_nodes = [st.get("right")]
            lhs_n = st.get("left")
            if isinstance(lhs_n, synth_ir.AST_NODE_TYPES) and lhs_n.get("selectors"):
                for sel in lhs_n["selectors"]:
                    if isinstance(sel, synth_ir.AST_NODE_TYPES):
                        read_nodes.append(sel)
            for rn in read_nodes:
                if not isinstance(rn, synth_ir.AST_NODE_TYPES):
                    continue
                for r in _collect_all_idents(rn):
                    rb = r.split("[", 1)[0].split(".", 1)[0]
                    if rb in arith_accs:
                        observed_accs.add(rb)
                        if stmt_lbase in arith_accs and stmt_lbase != rb:
                            reader_accs.add(stmt_lbase)
    return (frozenset(all_accs), frozenset(observed_accs), frozenset(reader_accs))


def _detect_popcount_for(stmt):
    """Recognise the popcount-accumulator pattern in a behavioural for-loop:
        for (int i = LO; i < HI; i++) begin
            if (cond_expr_using_i)
                ACC = ACC + CONST;
        end
    Returns dict {acc_name, pred_template, const_val} or None.
    The body may be wrapped in SequentialBlockStatement / ExpressionStatement;
    we strip those. Pattern is matched on a SINGLE conditional inside the loop."""
    body = stmt.get("statement", {})
    if not isinstance(body, synth_ir.AST_NODE_TYPES): return None
    # unwrap SequentialBlockStatement with one statement
    if body.get("kind") == "SequentialBlockStatement":
        items = [it for it in body.get("items", []) or [] if isinstance(it, synth_ir.AST_NODE_TYPES)]
        if len(items) != 1: return None
        body = items[0]
    if body.get("kind") != "ConditionalStatement": return None

    pred = body.get("predicate", {})
    pred_expr = None
    if isinstance(pred, synth_ir.AST_NODE_TYPES):
        if pred.get("kind") == "ConditionalPredicate":
            conds = pred.get("conditions", []) or []
            if not conds or not isinstance(conds[0], synth_ir.AST_NODE_TYPES): return None
            pred_expr = conds[0].get("expr")
        else:
            pred_expr = pred
    if not isinstance(pred_expr, synth_ir.AST_NODE_TYPES): return None
    if _has_side_effect_expr(pred_expr): return None

    then_stmt = body.get("statement", {})
    if not isinstance(then_stmt, synth_ir.AST_NODE_TYPES): return None
    if then_stmt.get("kind") == "SequentialBlockStatement":
        items = [it for it in then_stmt.get("items", []) or [] if isinstance(it, synth_ir.AST_NODE_TYPES)]
        if len(items) != 1: return None
        then_stmt = items[0]
    if then_stmt.get("kind") == "ExpressionStatement":
        then_stmt = then_stmt.get("expr", {})
    if not isinstance(then_stmt, synth_ir.AST_NODE_TYPES): return None
    if then_stmt.get("kind") != "AssignmentExpression": return None

    lhs = then_stmt.get("left", {})
    rhs = then_stmt.get("right", {})
    lhs_name = extract_single_name(lhs)
    if not lhs_name: return None
    _acc_base = ast_subst._scalar_base_name(lhs_name)
    if _acc_base and _acc_base in _collect_all_idents(pred_expr):
        return None
    if not isinstance(rhs, synth_ir.AST_NODE_TYPES) or rhs.get("kind") != "AddExpression": return None

    rhs_l = rhs.get("left", {}); rhs_r = rhs.get("right", {})
    l_name = extract_single_name(rhs_l)
    r_name = extract_single_name(rhs_r)
    l_c = _eval_const_int(rhs_l)
    r_c = _eval_const_int(rhs_r)
    if l_name == lhs_name and r_c is not None:
        const_val = r_c
    elif r_name == lhs_name and l_c is not None:
        const_val = l_c
    else:
        return None

    # also reject elseClause -- pattern requires a bare 'if' (no else)
    if isinstance(body.get("elseClause"), synth_ir.AST_NODE_TYPES):
        return None

    return {"acc_name": lhs_name, "pred_template": pred_expr, "const_val": const_val}


def _unwrap_parens_expr(node):
    cur = node
    while isinstance(cur, synth_ir.AST_NODE_TYPES) and cur.get("kind") == "ParenthesizedExpression":
        inner = cur.get("expression") or cur.get("expr")
        if not isinstance(inner, synth_ir.AST_NODE_TYPES):
            break
        cur = inner
    return cur


def _is_bare_const_int(node, target_val, const_map=None):
    if not isinstance(node, synth_ir.AST_NODE_TYPES) or node.get("kind") == "ArtificialMux":
        return False
    if extract_signals(node) or _has_side_effect_expr(node):
        return False
    return _eval_const_int(node, const_map) == target_val


def _is_bare_any_const_int(node, const_map=None):
    if not isinstance(node, synth_ir.AST_NODE_TYPES) or node.get("kind") == "ArtificialMux":
        return False
    if extract_signals(node) or _has_side_effect_expr(node):
        return False
    return _eval_const_int(node, const_map) is not None


def _strict_bare_ident(node):
    if not isinstance(node, synth_ir.AST_NODE_TYPES) or node.get("kind") != "IdentifierName":
        return ""
    return get_text_safe(node.get("identifier", ""))


def _bare_ident_name(node):
    cur = _unwrap_parens_expr(node)
    if not isinstance(cur, synth_ir.AST_NODE_TYPES) or cur.get("kind") != "IdentifierName":
        return ""
    return get_text_safe(cur.get("identifier", ""))


def _extract_logical_zero_ident(node, const_map=None):
    """Return bare identifier name iff node is `!flag` or `flag == 0` / `0 == flag`."""
    cur = _unwrap_parens_expr(node)
    if not isinstance(cur, synth_ir.AST_NODE_TYPES):
        return ""
    ck = cur.get("kind", "")
    op_tok = cur.get("operatorToken", {})
    op_txt = (op_tok.get("text", "") if isinstance(op_tok, dict) else "").strip()
    if ck == "UnaryLogicalNotExpression" or (op_txt == "!" and cur.get("operand") is not None):
        return _bare_ident_name(cur.get("operand"))
    if ck == "EqualityExpression" or (op_txt == "==" and cur.get("left") is not None and cur.get("right") is not None):
        lhs = cur.get("left")
        rhs = cur.get("right")
        ln = _bare_ident_name(lhs)
        if ln and _is_bare_const_int(rhs, 0, const_map):
            return ln
        rn = _bare_ident_name(rhs)
        if rn and _is_bare_const_int(lhs, 0, const_map):
            return rn
    return ""


def _flatten_logical_and(node):
    cur = _unwrap_parens_expr(node)
    if not isinstance(cur, synth_ir.AST_NODE_TYPES):
        return []
    ck = cur.get("kind", "")
    op_tok = cur.get("operatorToken", {})
    op_txt = (op_tok.get("text", "") if isinstance(op_tok, dict) else "").strip()
    if ck == "LogicalAndExpression" or (ck == "BinaryExpression" and op_txt == "&&"):
        left = cur.get("left")
        right = cur.get("right")
        if isinstance(left, synth_ir.AST_NODE_TYPES) and isinstance(right, synth_ir.AST_NODE_TYPES):
            return _flatten_logical_and(left) + _flatten_logical_and(right)
    return [cur]


def _rebuild_logical_and(parts):
    if not parts:
        return None
    cur = parts[0]
    for nxt in parts[1:]:
        cur = {
            "kind": "LogicalAndExpression",
            "left": cur,
            "right": nxt,
            "operatorToken": {"kind": "DoubleAmpersand", "text": "&&"},
        }
    return cur


def _contains_ast_kind(root, target_kinds):
    visited = set()
    stack = [root]
    while stack:
        cur = stack.pop()
        cid = id(cur)
        if cid in visited:
            continue
        visited.add(cid)
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            if cur.get("kind", "") in target_kinds:
                return True
            for vv in cur.values():
                if isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(vv)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
    return False


def _collect_all_idents(root):
    """Collect every identifier/base name referenced anywhere in an AST subtree."""
    out = set()
    if root is None:
        return out
    visited = set()
    stack = [root]
    while stack:
        cur = stack.pop()
        cid = id(cur)
        if cid in visited:
            continue
        visited.add(cid)
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            ck = cur.get("kind", "")
            if ck in ast_subst._SUBST_LEAF_KINDS or "text" in cur:
                continue
            if ck in ("IdentifierName", "IdentifierSelectName"):
                nm = get_text_safe(cur.get("identifier", ""))
                if nm:
                    out.add(nm)
            if ck == "ScopedName":
                left_nm = _bare_ident_name(cur.get("left"))
                if left_nm:
                    out.add(left_nm)
            for kk, vv in cur.items():
                if kk in ast_subst._SUBST_SKIP_KEYS:
                    continue
                if isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(vv)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
    for sig in extract_signals(root) if isinstance(root, synth_ir.AST_NODE_TYPES) else ():
        base = sig.split("[", 1)[0].split(".", 1)[0]
        if base:
            out.add(base)
    return out


def _ast_mentions_any_ident(root, target_set):
    """Return True as soon as any identifier or ScopedName base in subtree is in target_set."""
    if root is None or not target_set:
        return False
    visited = set()
    stack = [root]
    while stack:
        cur = stack.pop()
        cid = id(cur)
        if cid in visited:
            continue
        visited.add(cid)
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            ck = cur.get("kind", "")
            if ck in ast_subst._SUBST_LEAF_KINDS or not ck or "text" in cur:
                continue
            if ck in ("IdentifierName", "IdentifierSelectName"):
                nm = get_text_safe(cur.get("identifier", ""))
                if nm in target_set:
                    return True
            elif ck == "ScopedName":
                left_nm = _bare_ident_name(cur.get("left"))
                if left_nm in target_set:
                    return True
            for kk, vv in cur.items():
                if kk in ast_subst._SUBST_SKIP_KEYS:
                    continue
                if isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(vv)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
    return False


_SIDE_EFFECT_KINDS = frozenset((
    "InvocationExpression",
    "PostincrementExpression",
    "UnaryPreincrementExpression",
    "PostdecrementExpression",
    "UnaryPredecrementExpression",
))


def _has_side_effect_expr(root):
    """True iff subtree contains any assignment, compound-assign, inc/dec, or call."""
    if root is None:
        return False
    visited = set()
    stack = [root]
    while stack:
        cur = stack.pop()
        cid = id(cur)
        if cid in visited:
            continue
        visited.add(cid)
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            ck = cur.get("kind", "")
            if not ck or ck == "IdentifierName" or ck in ast_subst._SUBST_LEAF_KINDS or "text" in cur:
                continue
            if ck in _SIDE_EFFECT_KINDS or ck.endswith("AssignmentExpression"):
                return True
            for kk, vv in cur.items():
                if kk in ast_subst._SUBST_SKIP_KEYS:
                    continue
                if isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(vv)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
    return False


def _extract_single_plain_predicate(pred):
    """Return bare expr only for a single plain ConditionalPattern (rejects &&& / matches)."""
    if not isinstance(pred, synth_ir.AST_NODE_TYPES):
        return None
    if pred.get("kind") == "ConditionalPredicate":
        conds = pred.get("conditions") or []
        if len(conds) != 1 or not isinstance(conds[0], synth_ir.AST_NODE_TYPES):
            return None
        c0 = conds[0]
        if c0.get("kind") != "ConditionalPattern":
            return None
        if c0.get("matchesClause") is not None or not (set(c0.keys()) <= {"kind", "expr"}):
            return None
        inner = c0.get("expr")
        return inner if isinstance(inner, synth_ir.AST_NODE_TYPES) else None
    return pred


def _detect_sticky_first_hit_for(stmt, local_map, loop_var, active_conds=None, const_map=None):
    """Strictly fail-closed detector for pure sticky-flag first-hit priority loops.

    Recognises only:
      Shape A: for (...) if (!flag && P) { flag = 1; payload = expr; ... }
      Shape B: for (...) if (!flag) if (P) { flag = 1; payload = expr; ... }
    (where `!flag` may also be `flag == 0` / `0 == flag`). Rejects bitwise `~`/`&`,
    multi-init/multi-step/empty-step/foreign-stopExpr headers, `&&&` / `matches` predicates,
    loop-varying LHS, carried payload dependencies, expression-level assignments,
    compound assigns, inc/dec, function calls, break/continue/return/case/nested-loops,
    and uninitialized/non-zero flags.
    Returns {"flag_name": str, "inner_pred": dict, "body_stmt": dict} or None.
    """
    # KEEP-2 & NOTE-2: strictly validate for-loop header (single init, single non-empty step,
    # and stopExpr.left == bare loop_var, with no side-effecting expressions in header).
    inits = stmt.get("initializers")
    if not isinstance(inits, list) or len(inits) != 1 or not isinstance(inits[0], synth_ir.AST_NODE_TYPES):
        return None
    init0 = inits[0]
    ik0 = init0.get("kind", "")
    if ik0 == "AssignmentExpression":
        op_tok = init0.get("operatorToken", {})
        op_txt = (op_tok.get("text", "") if isinstance(op_tok, dict) else "").strip()
        if op_txt not in ("", "="):
            return None
        if _strict_bare_ident(init0.get("left")) != loop_var:
            return None
        if _has_side_effect_expr(init0.get("right")):
            return None
        if _eval_const_int(init0.get("right"), const_map) is None:
            return None
    elif ik0 == "ForVariableDeclaration":
        if isinstance(init0.get("declarators"), list) and len(init0["declarators"]) != 1:
            return None
        decl0 = init0.get("declarator")
        if decl0 is None and isinstance(init0.get("declarators"), list):
            decl0 = init0["declarators"][0]
        if not isinstance(decl0, synth_ir.AST_NODE_TYPES) or get_text_safe(decl0.get("name", "")) != loop_var:
            return None
        ival = decl0.get("initializer")
        if _has_side_effect_expr(ival):
            return None
        ival_expr = ival.get("expr") if isinstance(ival, dict) and ival.get("kind") == "EqualsValueClause" else ival
        if _eval_const_int(ival_expr, const_map) is None:
            return None
    else:
        return None

    stop_expr = stmt.get("stopExpr")
    if not isinstance(stop_expr, synth_ir.AST_NODE_TYPES):
        return None
    if stop_expr.get("kind") not in (
        "LessThanExpression",
        "LessThanEqualExpression",
        "GreaterThanExpression",
        "GreaterThanEqualExpression",
        "InequalityExpression",
    ):
        return None
    if _bare_ident_name(stop_expr.get("left")) != loop_var:
        return None
    if _has_side_effect_expr(stop_expr):
        return None
    if _eval_const_int(stop_expr.get("right"), const_map) is None:
        return None

    steps = stmt.get("steps")
    if not isinstance(steps, list) or len(steps) != 1 or not isinstance(steps[0], synth_ir.AST_NODE_TYPES):
        return None
    step0 = steps[0]
    sk0 = step0.get("kind", "")
    if sk0 in (
        "PostincrementExpression",
        "UnaryPreincrementExpression",
        "PostdecrementExpression",
        "UnaryPredecrementExpression",
    ):
        if _strict_bare_ident(step0.get("operand")) != loop_var:
            return None
    elif sk0 in ("AddAssignmentExpression", "SubtractAssignmentExpression"):
        if _strict_bare_ident(step0.get("left")) != loop_var:
            return None
        if _has_side_effect_expr(step0.get("right")):
            return None
    elif sk0 == "AssignmentExpression":
        op_tok = step0.get("operatorToken", {})
        op_txt = (op_tok.get("text", "") if isinstance(op_tok, dict) else "").strip()
        if op_txt not in ("", "="):
            return None
        if _strict_bare_ident(step0.get("left")) != loop_var:
            return None
        rhs = step0.get("right")
        if not isinstance(rhs, synth_ir.AST_NODE_TYPES) or rhs.get("kind") not in ("AddExpression", "SubtractExpression"):
            return None
        if _strict_bare_ident(rhs.get("left")) != loop_var:
            return None
        if _has_side_effect_expr(rhs):
            return None
    else:
        return None
    if ast_decl._extract_step_value(step0, loop_var, const_map) in (None, 0):
        return None

    body = stmt.get("statement", {})
    if not isinstance(body, synth_ir.AST_NODE_TYPES):
        return None
    forbidden_body_kinds = frozenset((
        "BreakStatement", "ContinueStatement", "ReturnStatement",
        "ForLoopStatement", "CaseStatement", "NonblockingAssignmentExpression",
        "DataDeclaration", "Declarator", "VariableDeclarator",
    ))
    if _contains_ast_kind(body, forbidden_body_kinds):
        return None

    def _unwrap_single_stmt(node):
        cur = node
        while isinstance(cur, synth_ir.AST_NODE_TYPES) and cur.get("kind") == "SequentialBlockStatement":
            items = [it for it in (cur.get("items") or []) if isinstance(it, synth_ir.AST_NODE_TYPES)]
            if len(items) != 1:
                return None
            cur = items[0]
        return cur if isinstance(cur, synth_ir.AST_NODE_TYPES) else None

    outer_cond = _unwrap_single_stmt(body)
    if outer_cond is None or outer_cond.get("kind") != "ConditionalStatement":
        return None
    if isinstance(outer_cond.get("elseClause"), synth_ir.AST_NODE_TYPES):
        return None
    outer_pred = _extract_single_plain_predicate(outer_cond.get("predicate"))
    if not isinstance(outer_pred, synth_ir.AST_NODE_TYPES) or _has_side_effect_expr(outer_pred):
        return None

    candidates = []
    # Shape A: top-level logical && conjunction containing !flag / flag == 0.
    conj = _flatten_logical_and(outer_pred)
    if len(conj) >= 2:
        for idx, part in enumerate(conj):
            nm = _extract_logical_zero_ident(part, const_map)
            if nm and nm != loop_var and _is_bare_const_int(local_map.get(nm), 0, const_map):
                rest = conj[:idx] + conj[idx + 1:]
                inner_p = _rebuild_logical_and(rest)
                if inner_p is not None:
                    candidates.append((nm, inner_p, outer_cond.get("statement")))

    # Shape B: nested `if (!flag) if (P) { ... }` with no else on either if.
    outer_flag = _extract_logical_zero_ident(outer_pred, const_map)
    if (outer_flag and outer_flag != loop_var
            and _is_bare_const_int(local_map.get(outer_flag), 0, const_map)):
        inner_cond = _unwrap_single_stmt(outer_cond.get("statement"))
        if (inner_cond is not None
                and inner_cond.get("kind") == "ConditionalStatement"
                and not isinstance(inner_cond.get("elseClause"), synth_ir.AST_NODE_TYPES)):
            inner_p = _extract_single_plain_predicate(inner_cond.get("predicate"))
            if isinstance(inner_p, synth_ir.AST_NODE_TYPES):
                candidates.append((outer_flag, inner_p, inner_cond.get("statement")))

    if not candidates:
        return None

    active_idents = set()
    for ac in (active_conds or ()):
        active_idents.update(_collect_all_idents(ac))

    def _collect_assigns(bnode):
        if not isinstance(bnode, synth_ir.AST_NODE_TYPES):
            return None
        bk = bnode.get("kind", "")
        if bk == "ExpressionStatement":
            raw_items = [bnode]
        elif bk == "SequentialBlockStatement":
            raw_items = [it for it in (bnode.get("items") or []) if isinstance(it, synth_ir.AST_NODE_TYPES)]
        else:
            return None
        if not raw_items:
            return None
        out = []
        for it in raw_items:
            if it.get("kind") != "ExpressionStatement":
                return None
            ex = it.get("expr")
            if not isinstance(ex, synth_ir.AST_NODE_TYPES) or ex.get("kind") != "AssignmentExpression":
                return None
            op_tok = ex.get("operatorToken", {})
            op_txt = (op_tok.get("text", "") if isinstance(op_tok, dict) else "").strip()
            if op_txt not in ("", "="):
                return None
            lhs = ex.get("left")
            rhs = ex.get("right")
            if not isinstance(lhs, synth_ir.AST_NODE_TYPES) or not isinstance(rhs, synth_ir.AST_NODE_TYPES):
                return None
            out.append((lhs, rhs))
        return out

    def _lhs_selector_nodes(lhs_node):
        if not isinstance(lhs_node, synth_ir.AST_NODE_TYPES):
            return []
        if lhs_node.get("kind") == "IdentifierName":
            return []
        sels = []
        for kk, vv in lhs_node.items():
            if kk in ("kind", "identifier", "operator", "operatorToken", "type", "attributes"):
                continue
            if isinstance(vv, synth_ir.AST_CONTAINER_TYPES):
                sels.append(vv)
        return sels

    qualifying = []
    seen_flags = set()
    for flag_name, inner_pred, raw_body in candidates:
        if flag_name in seen_flags:
            continue
        if flag_name in active_idents:
            continue
        if any(k.startswith(flag_name + "[") or k.startswith(flag_name + ".") for k in local_map):
            continue
        assigns = _collect_assigns(raw_body)
        if not assigns:
            continue

        seen_lhs = set()
        written_bases = set()
        read_idents = _collect_all_idents(inner_pred)
        if _has_side_effect_expr(inner_pred):
            continue
        flag_set_seen = False
        ok = True
        for lhs, rhs in assigns:
            if lhs.get("kind") not in ("IdentifierName", "IdentifierSelectName"):
                ok = False
                break
            lhs_sigs = extract_signals(lhs)
            if len(lhs_sigs) != 1:
                ok = False
                break
            lhs_key = lhs_sigs[0]
            if lhs_key in seen_lhs:
                ok = False
                break
            seen_lhs.add(lhs_key)
            lhs_base = lhs_key.split("[", 1)[0].split(".", 1)[0]
            if not lhs_base:
                ok = False
                break
            if lhs_base in written_bases:
                ok = False
                break
            # Reject loop-varying LHS (e.g. out[i] = d[i]).
            if loop_var in _collect_all_idents(lhs):
                ok = False
                break
            if lhs_base == flag_name:
                if _bare_ident_name(lhs) != flag_name or not _is_bare_const_int(rhs, 1, const_map):
                    ok = False
                    break
                flag_set_seen = True
            written_bases.add(lhs_base)
            if _has_side_effect_expr(rhs):
                ok = False
                break
            read_idents.update(_collect_all_idents(rhs))
            for sel_node in _lhs_selector_nodes(lhs):
                if _has_side_effect_expr(sel_node):
                    ok = False
                    break
                read_idents.update(_collect_all_idents(sel_node))
            if not ok:
                break

        if not ok or not flag_set_seen:
            continue
        if read_idents & written_bases:
            continue
        seen_flags.add(flag_name)
        qualifying.append({
            "flag_name": flag_name,
            "inner_pred": inner_pred,
            "body_stmt": raw_body,
        })

    if len(qualifying) != 1:
        return None
    return qualifying[0]


def _extract_predicate_expr(pred):
    """Return the bare predicate expression from a ConditionalStatement's
    `predicate` field. Slang wraps it in a `ConditionalPredicate` whose
    `conditions[0].expr` carries the actual test; bare expressions are
    returned untouched. Returns None when neither shape matches."""
    if not isinstance(pred, synth_ir.AST_NODE_TYPES): return None
    if pred.get("kind") == "ConditionalPredicate":
        conds = pred.get("conditions", []) or []
        if conds and isinstance(conds[0], synth_ir.AST_NODE_TYPES):
            inner = conds[0].get("expr") or conds[0]
            return inner if isinstance(inner, synth_ir.AST_NODE_TYPES) else None
        return None
    return pred


_LOOP_STMT_KINDS = frozenset((
    "ForLoopStatement", "LoopStatement", "ForeachLoopStatement",
    "RepeatLoopStatement", "DoWhileLoopStatement",
))
