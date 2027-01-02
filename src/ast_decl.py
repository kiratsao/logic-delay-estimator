"""Move-only split from src/ast_extract.py (Wave A1a)."""

import re
import fo4_state
import synth_ir
from utils import _psig_warn_once, _syntax_text, get_base_name, get_text_safe
from const_eval import (
    _eval_const_int, _extract_invocation_args, _extract_sys_name, _r3_eval, _r3_expr_text,
    eval_const_sv_cond, infer_const_expr_type,
)

def _collect_enum_member_names(type_node):
    """Collect enumerator constant names from EnumType (including nested in structs/unions)."""
    names = set()
    if not isinstance(type_node, synth_ir.AST_NODE_TYPES):
        return names
    stack = [type_node]
    while stack:
        cur = stack.pop()
        if not isinstance(cur, synth_ir.AST_NODE_TYPES):
            continue
        ck = cur.get("kind", "")
        if ck == "EnumType":
            for em in (cur.get("members") or ()):
                if isinstance(em, dict) and em.get("kind") != "Comma":
                    nm = get_text_safe(em.get("name"))
                    if nm:
                        names.add(nm)
        elif ck in ("StructType", "UnionType", "StructUnionType"):
            for sm in (cur.get("members") or ()):
                if isinstance(sm, synth_ir.AST_NODE_TYPES):
                    sty = sm.get("type")
                    if isinstance(sty, synth_ir.AST_NODE_TYPES):
                        stack.append(sty)
    return names


def _collect_pkg_import_names(node):
    """Collect imported item names (or '*' for unknown wildcard) from PackageImportDeclaration."""
    names = set()
    if not isinstance(node, synth_ir.AST_NODE_TYPES):
        return names
    for item in (node.get("items") or ()):
        if not isinstance(item, dict) or item.get("kind") != "PackageImportItem":
            continue
        it = item.get("item")
        if isinstance(it, synth_ir.AST_NODE_TYPES):
            if it.get("kind") == "Star" or get_text_safe(it) == "*":
                pkg_nm = get_text_safe(item.get("package"))
                pkg_syms = fo4_state._PKG_EXPORT_NAMES.get(pkg_nm) if pkg_nm else None
                if pkg_syms is not None:
                    names.update(pkg_syms)
                else:
                    names.add("*")
            else:
                nm = get_text_safe(it)
                if nm:
                    names.add(nm)
    return names


def _gen_direct_decl_names(members):
    """Return direct declaration and enum-member names introduced in `members`."""
    names = set()
    for m in (members if isinstance(members, list) else ()):
        if not isinstance(m, synth_ir.AST_NODE_TYPES):
            continue
        mk = m.get("kind", "")
        if mk in ("DataDeclaration", "NetDeclaration"):
            for d in (m.get("declarators") or ()):
                if isinstance(d, dict) and d.get("kind") != "Comma":
                    nm = get_text_safe(d.get("name"))
                    if nm:
                        names.add(nm)
            names.update(_collect_enum_member_names(m.get("type")))
        elif mk == "TypedefDeclaration":
            nm = get_text_safe(m.get("name"))
            if nm:
                names.add(nm)
            names.update(_collect_enum_member_names(m.get("type")))
        elif mk == "ParameterDeclarationStatement":
            pd = m.get("parameter")
            if isinstance(pd, dict) and pd.get("kind") == "ParameterDeclaration":
                names.update(_collect_enum_member_names(pd.get("type")))
        elif mk == "GenvarDeclaration":
            for ident in (m.get("identifiers") or ()):
                if isinstance(ident, dict) and ident.get("kind") != "Comma":
                    nm = get_base_name(ident)
                    if nm:
                        names.add(nm)
        elif mk == "PackageImportDeclaration":
            names.update(_collect_pkg_import_names(m))
    return names


def _eval_select_index(expr, const_map=None, param_types=None):
    """Evaluate a constant select/range endpoint using SV width/signedness rules first."""
    val = eval_const_sv_cond(expr, const_map, param_types)
    if val is not None:
        return val
    if not const_map:
        return None
    return _eval_const_int(expr, const_map)


_RANGE_SELECT_KINDS = (
    "SimpleRangeSelect",
    "RangeSelect",
    "AscendingRangeSelect",
    "DescendingRangeSelect",
)


def _is_canon_int_lit(expr):
    """True iff expr is already a canonical decimal IntegerLiteralExpression without __orig_src."""
    if expr.get("kind") != "IntegerLiteralExpression" or "__orig_src" in expr or expr.get("__uninit_decl"):
        return False
    lit = expr.get("literal")
    txt = lit.get("text", "") if isinstance(lit, dict) else ""
    return bool(txt) and (txt == "0" or (txt.isdigit() and not txt.startswith("0")))


_ONE_BIT_LOGICAL_KINDS = frozenset((
    "LogicalAndExpression", "LogicalOrExpression", "UnaryLogicalNotExpression",
    "EqualityExpression", "InequalityExpression",
    "LessThanExpression", "GreaterThanExpression",
    "LessThanEqualExpression", "GreaterThanEqualExpression",
    "CaseEqualityExpression", "CaseInequalityExpression",
))


def _fast_plain_lit_info(node):
    """Return (val, width, is_signed) for plain decimal or <w>'d/<w>'sd literals without full SV eval."""
    if not isinstance(node, synth_ir.AST_NODE_TYPES) or node.get("__uninit_decl"):
        return None
    k = node.get("kind", "")
    if k == "IntegerLiteralExpression":
        lit = node.get("literal")
        raw = lit.get("text", "") if isinstance(lit, dict) else ""
        if not raw:
            return None
        if raw.isascii() and raw.isdigit():
            return (int(raw), 32, True)
        ap = raw.find("'")
        if ap > 0 and raw[:ap].isascii() and raw[:ap].isdigit():
            rest = raw[ap + 1:]
            if len(rest) >= 2 and rest[0] == "d" and rest[1:].isascii() and rest[1:].isdigit():
                sw = int(raw[:ap])
                if 0 < sw <= 1024:
                    return (int(rest[1:]) & ((1 << sw) - 1), sw, False)
            if len(rest) >= 3 and rest[0] == "s" and rest[1] == "d" and rest[2:].isascii() and rest[2:].isdigit():
                sw = int(raw[:ap])
                if 0 < sw <= 1024:
                    v = int(rest[2:]) & ((1 << sw) - 1)
                    if v >= (1 << (sw - 1)):
                        v -= (1 << sw)
                    return (v, sw, True)
        return None
    if k == "IntegerVectorExpression":
        base_n = node.get("base")
        val_n = node.get("value")
        sz_n = node.get("size")
        base_t = (base_n.get("text", "") if isinstance(base_n, dict) else "").strip().lower()
        val_t = (val_n.get("text", "") if isinstance(val_n, dict) else "").strip()
        sz_t = (sz_n.get("text", "") if isinstance(sz_n, dict) else "").strip()
        if base_t in ("'d", "d") and val_t.isascii() and val_t.isdigit():
            v = int(val_t)
            if not sz_t:
                return (v, max(32, v.bit_length()), False)
            if sz_t.isascii() and sz_t.isdigit():
                sw = int(sz_t)
                if 0 < sw <= 1024:
                    return (v & ((1 << sw) - 1), sw, False)
        return None
    return None


def _strip_shadow(mapping, names):
    """Return mapping without shadowed names (preserving None/empty)."""
    if not mapping or not names:
        return mapping
    if "*" in names:
        return {}
    return {
        kk: vv for kk, vv in mapping.items()
        if kk not in names and not (kk.startswith("__bits__") and kk[8:] in names)
    }


def _direct_block_decl_names(stmt):
    """Return direct declaration and enum-member names from a block statement."""
    names = set()
    if not isinstance(stmt, synth_ir.AST_NODE_TYPES):
        return names
    sk = stmt.get("kind", "")
    decls = None
    if sk in ("DataDeclaration", "NetDeclaration"):
        decls = stmt.get("declarators")
        names.update(_collect_enum_member_names(stmt.get("type")))
    elif sk == "ParameterDeclarationStatement":
        pd = stmt.get("parameter")
        if isinstance(pd, dict) and pd.get("kind") == "ParameterDeclaration":
            decls = pd.get("declarators")
            names.update(_collect_enum_member_names(pd.get("type")))
    elif sk == "TypedefDeclaration":
        nm = get_text_safe(stmt.get("name"))
        if nm:
            names.add(nm)
        names.update(_collect_enum_member_names(stmt.get("type")))
    elif sk == "PackageImportDeclaration":
        names.update(_collect_pkg_import_names(stmt))
    for d in (decls or ()):
        if isinstance(d, dict) and d.get("kind") != "Comma":
            nm = get_text_safe(d.get("name"))
            if nm:
                names.add(nm)
    return names


def _param_unresolved_reason(init):
    """W23-C (ledger 45.0 part C): short, greppable classifier for WHY
    _eval_const_int could not fold a parameter initializer -- feeds the
    end-of-run [PARAM-UNRESOLVED-CENSUS] survivor lines. Best-effort text
    classification only; never influences billing or resolution."""
    txt = _syntax_text(init)
    m = re.search(r'\$[A-Za-z_]\w*', txt)
    if m:
        return f"sysfunc:{m.group(0)}"
    if "::" in txt:
        return "package-scoped-ref"
    if isinstance(init, synth_ir.AST_NODE_TYPES) and init.get("kind") == "InvocationExpression":
        return "function-call"
    return "unresolvable-expression"


def _param_decl_type_info(type_node, const_map=None):
    """Return (bit_width, is_signed) for a parameter/localparam/int scalar type node, else None."""
    if not isinstance(type_node, synth_ir.AST_NODE_TYPES):
        return None
    tk = type_node.get("kind", "")
    dims = type_node.get("dimensions") or []
    builtin_widths = {
        "IntType": (32, True),
        "IntegerType": (32, True),
        "ShortIntType": (16, True),
        "LongIntType": (64, True),
        "ByteType": (8, True),
    }
    if tk in builtin_widths:
        if dims:
            return None
        bw, def_signed = builtin_widths[tk]
        signing = type_node.get("signing", {})
        stxt = (signing.get("text", "") if isinstance(signing, dict) else str(signing)).strip().lower()
        is_signed = (stxt == "signed") if stxt in ("signed", "unsigned") else def_signed
        return (bw, is_signed)
    if tk in ("LogicType", "BitType", "RegType", "ImplicitType"):
        if tk == "ImplicitType" and not dims:
            return None
        signing = type_node.get("signing", {})
        stxt = (signing.get("text", "") if isinstance(signing, dict) else str(signing)).strip().lower()
        is_signed = (stxt == "signed")
        if not dims:
            bw = 1
        elif len(dims) == 1 and isinstance(dims[0], synth_ir.AST_NODE_TYPES):
            spec = dims[0].get("specifier")
            sel = spec.get("selector") if isinstance(spec, dict) and spec.get("kind") == "RangeDimensionSpecifier" else None
            if not isinstance(sel, dict) or sel.get("kind") != "SimpleRangeSelect":
                return None
            hi = _eval_const_int(sel.get("left"), const_map)
            lo = _eval_const_int(sel.get("right"), const_map)
            if hi is None or lo is None:
                return None
            bw = abs(hi - lo) + 1
        else:
            return None
        if bw <= 0 or bw > 1024:
            return None
        return (bw, is_signed)
    return None


def _apply_param_decl_type(val, type_node, const_map=None):
    """Apply IEEE 1800-2017 sec. 6.20.2 declared parameter type truncation, else fail closed (None)."""
    if val is None:
        return None
    if not isinstance(type_node, synth_ir.AST_NODE_TYPES):
        return val
    tk = type_node.get("kind", "")
    dims = type_node.get("dimensions") or []
    if tk == "ImplicitType" and not dims:
        return val
    info = _param_decl_type_info(type_node, const_map)
    if info is None:
        return None
    bw, is_signed = info
    masked = val & ((1 << bw) - 1)
    if not is_signed:
        return masked
    return masked - (1 << bw) if masked >= (1 << (bw - 1)) else masked


_PARAM_WALK_SKIP_KINDS = frozenset((
    "ContinuousAssign", "DataDeclaration", "NetDeclaration", "PortDeclaration",
    "HierarchyInstantiation", "FunctionDeclaration", "TaskDeclaration",
    "TypedefDeclaration", "GenvarDeclaration", "AnsiPortList", "NonAnsiPortList",
    "EmptyMember", "ModportDeclaration", "ClockingDeclaration",
    "ConcurrentAssertionMember", "ModportPort", "TimeUnitsDeclaration",
    "DPIImport", "DPIExport", "AssertionItemPortList",
))


def extract_param_types(mod_json, const_map=None):
    """Collect module-scope parameter/localparam (width, is_signed) metadata."""
    out = {}
    _skip = _PARAM_WALK_SKIP_KINDS | frozenset((
        "LoopGenerate", "GenerateBlock", "IfGenerate", "CaseGenerate",
    ))

    def walk(n):
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            k = n.get("kind", "")
            if k in _skip:
                return
            if k == "ParameterDeclarationStatement":
                pd = n.get("parameter")
                if isinstance(pd, synth_ir.AST_NODE_TYPES):
                    walk(pd)
                return
            if k == "ParameterDeclaration":
                ptype = n.get("type")
                kw = get_text_safe(n.get("keyword", "")).strip().lower()
                tinfo = _param_decl_type_info(ptype, const_map)
                is_implicit = (
                    isinstance(ptype, synth_ir.AST_NODE_TYPES)
                    and ptype.get("kind") == "ImplicitType"
                    and not (ptype.get("dimensions") or [])
                )
                for d in n.get("declarators") or []:
                    if not isinstance(d, synth_ir.AST_NODE_TYPES):
                        continue
                    nm = get_text_safe(d.get("name"))
                    if not nm:
                        continue
                    dt = tinfo
                    if dt is None and kw == "localparam" and is_implicit:
                        init = d.get("initializer")
                        if isinstance(init, dict) and init.get("kind") == "EqualsValueClause":
                            init = init.get("expr")
                        if isinstance(init, synth_ir.AST_NODE_TYPES):
                            dt = infer_const_expr_type(init, const_map, out)
                    if dt is not None:
                        out[nm] = dt
                return
            for kk, v in n.items():
                if kk != "trivia" and isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    walk(v)
        elif isinstance(n, list):
            for it in n:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    walk(it)

    walk(mod_json)
    return out


def _collect_module_local_nonparam_names(mod_json):
    """Collect direct non-parameter declaration names in a ModuleDeclaration JSON."""
    names = set()
    if not isinstance(mod_json, synth_ir.AST_NODE_TYPES):
        return names
    hdr = mod_json.get("header")
    if isinstance(hdr, synth_ir.AST_NODE_TYPES):
        plist = hdr.get("ports")
        if isinstance(plist, synth_ir.AST_NODE_TYPES):
            pk = plist.get("kind", "")
            for p in (plist.get("ports") or ()):
                if not isinstance(p, dict) or p.get("kind") == "Comma":
                    continue
                ppk = p.get("kind", "")
                if pk == "AnsiPortList":
                    if ppk in ("ImplicitAnsiPort", "ExplicitAnsiPort", "InterfacePort"):
                        dcl = p.get("declarator")
                        nm = get_text_safe(dcl.get("name")) if isinstance(dcl, synth_ir.AST_NODE_TYPES) else ""
                        if not nm:
                            nm = get_text_safe(p.get("name"))
                        if nm:
                            names.add(nm)
                elif pk == "NonAnsiPortList":
                    ex = p.get("expr") if ppk == "NonAnsiPort" else p
                    if isinstance(ex, synth_ir.AST_NODE_TYPES):
                        nm = get_text_safe(ex.get("identifier") if ex.get("kind") == "IdentifierName" else ex.get("name"))
                        if nm:
                            names.add(nm)
    for m in (mod_json.get("members") or ()):
        if not isinstance(m, synth_ir.AST_NODE_TYPES):
            continue
        mk = m.get("kind", "")
        if mk in ("DataDeclaration", "NetDeclaration", "PortDeclaration", "GenvarDeclaration"):
            ty = (m.get("header") or {}).get("dataType") if mk == "PortDeclaration" else m.get("type")
            names.update(_collect_enum_member_names(ty))
            for d in (m.get("declarators") or ()):
                if isinstance(d, dict) and d.get("kind") != "Comma":
                    nm = get_text_safe(d.get("name"))
                    if nm:
                        names.add(nm)
        elif mk == "TypedefDeclaration":
            nm = get_text_safe(m.get("name"))
            if nm:
                names.add(nm)
            names.update(_collect_enum_member_names(m.get("type")))
        elif mk in ("FunctionDeclaration", "TaskDeclaration"):
            nm = get_text_safe((m.get("prototype") or {}).get("name")) or get_text_safe(m.get("name"))
            if nm:
                names.add(nm)
    return names


def extract_param_values(mod_json, overrides=None, skip_keys=None, scope_defaults=None):
    """Walk a ModuleDeclaration and capture {param_name: int_value} for parameters
    whose default is a statically evaluable integer. Useful for unrolling loops
    whose bounds reference parameters."""
    params = dict(overrides) if overrides else {}
    override_keys = set(params.keys())
    _skip = set(skip_keys) if skip_keys else set()
    if scope_defaults:
        _own_decl_names = set()
        def _collect_own_names(n):
            if isinstance(n, synth_ir.AST_NODE_TYPES):
                kind = n.get("kind", "")
                if kind in _PARAM_WALK_SKIP_KINDS:
                    return
                if "Parameter" in kind and "Declaration" in kind:
                    for d in n.get("declarators", []) or []:
                        if isinstance(d, synth_ir.AST_NODE_TYPES):
                            nm = get_text_safe(d.get("name"))
                            if nm:
                                _own_decl_names.add(nm)
                    return
                for kk, v in n.items():
                    if kk != "trivia" and isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                        _collect_own_names(v)
            elif isinstance(n, list):
                for i in n:
                    if isinstance(i, synth_ir.AST_CONTAINER_TYPES):
                        _collect_own_names(i)
        _collect_own_names(mod_json)
        eval_env = {k: v for k, v in scope_defaults.items() if k not in _own_decl_names}
        eval_env.update(params)
    else:
        eval_env = params
    def walk(n):
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            kind = n.get("kind", "")
            if kind in _PARAM_WALK_SKIP_KINDS:
                return
            if "Parameter" in kind and "Declaration" in kind:
                for d in n.get("declarators", []) or []:
                    if isinstance(d, synth_ir.AST_NODE_TYPES):
                        nm = get_text_safe(d.get("name"))
                        if nm in override_keys or nm in _skip:
                            continue
                        init = d.get("initializer")
                        if isinstance(init, dict) and init.get("kind") == "EqualsValueClause":
                            init = init.get("expr", {})
                        if nm and isinstance(init, synth_ir.AST_NODE_TYPES):
                            val = _apply_param_decl_type(_eval_const_int(init, eval_env), n.get("type"), eval_env)
                            if val is not None:
                                params[nm] = val
                                if eval_env is not params:
                                    eval_env[nm] = val
                            elif not _skip:
                                # m2 (one-shot): unresolvable parameter -> any
                                # loop bounded by it will not unroll (the
                                # slli_* known-fail family). Never silent.
                                _psig_warn_once(("param-unresolved", nm),
                                                f"parameter {nm!r} initializer is not "
                                                f"const-resolvable -> loops bounded by "
                                                f"it will NOT unroll")
                                # W23-C, keying REVISED W24-C (hygiene C.i):
                                # recorded UNCONDITIONALLY, independent of
                                # _psig_warn_once's name-only dedup above --
                                # keyed (module, name) so the census can name
                                # every module a same-named unresolvable
                                # parameter recurs in, not just the first;
                                # `events` counts every VISIT of that SAME
                                # pair (first init/reason text kept -- the
                                # declarator's text does not change between
                                # visits of the same pair).
                                _pu_key = (fo4_state._CUR_MODULE[0] or "?", nm)
                                _pu_rec = fo4_state._PARAM_UNRESOLVED.get(_pu_key)
                                if _pu_rec is None:
                                    fo4_state._PARAM_UNRESOLVED[_pu_key] = {
                                        "events": 1,
                                        "init": _syntax_text(init),
                                        "reason": _param_unresolved_reason(init),
                                        # W25-C: this walker only ever
                                        # reaches the module-HEADER
                                        # #(parameter ...) list -- see
                                        # _census_scan_wrapper_params below
                                        # for the body/package sibling.
                                        "kind": "header",
                                    }
                                else:
                                    _pu_rec["events"] += 1
                return
            for kk, v in n.items():
                if kk != "trivia" and isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    walk(v)
        elif isinstance(n, list):
            for i in n:
                if isinstance(i, synth_ir.AST_CONTAINER_TYPES):
                    walk(i)
    walk(mod_json)
    return params


def _census_scan_wrapper_params(mod_json, kind, header_pmap):
    """W25-C (ledger 47.2 part C): CENSUS-ONLY sibling of
    extract_param_values. That walker matches the ParameterDeclaration
    module-HEADER wrapper only: a module BODY `parameter`/`localparam`
    (or ANY package-level `parameter`/`localparam`) sits one level down,
    under a ParameterDeclarationStatement wrapper that carries no
    declarators of its own -- extract_param_values' `return` at the
    "Parameter" + "Declaration" substring match kills recursion into it,
    so those declarators can never become a census pair. This function
    descends the SAME wrapper node and records the same shape into
    fo4_state._PARAM_UNRESOLVED for declarators whose initializer the
    text fold ALSO cannot evaluate.

    DIAGNOSTIC ONLY, by construction: it builds its own throwaway `local`
    dict (seeded read-only from `header_pmap` -- the module/package's
    already-resolved header parameters -- so a body localparam that only
    depends on a header parameter is not reported as a false survivor),
    and that dict is never returned, never merged into the caller's
    pmap, never passed to loop-bound folding, and never written into
    fo4_state._R3_PARAMS or fo4_state._GLOBAL_PARAM_VALUES -- this
    function has no reference to any of those three, so it cannot feed
    them even by accident. `kind` is "body" when `mod_json` is a module
    tree (fo4_state._CUR_MODULE[0] names the module) or "package" when
    it is a package tree (fo4_state._CUR_MODULE[0] names the package --
    W25 fresh-context verification round item 4a: previously the shared
    reserved literal "<packages>" for every package, which merged two
    different packages' same-named unresolvable localparams into one
    census pair; cli.py now stamps the package's own name instead)."""
    local = dict(header_pmap or {})

    def scan_wrapper(wrapper):
        def walk(n):
            if isinstance(n, synth_ir.AST_NODE_TYPES):
                if n.get("kind") == "ParameterDeclaration":
                    for d in n.get("declarators", []) or []:
                        if isinstance(d, synth_ir.AST_NODE_TYPES):
                            nm = get_text_safe(d.get("name"))
                            init = d.get("initializer")
                            if isinstance(init, dict) and init.get("kind") == "EqualsValueClause":
                                init = init.get("expr", {})
                            if nm and isinstance(init, synth_ir.AST_NODE_TYPES):
                                val = _eval_const_int(init, local)
                                if val is not None:
                                    local[nm] = val
                                else:
                                    _pu_key = (fo4_state._CUR_MODULE[0] or "?", nm)
                                    _pu_rec = fo4_state._PARAM_UNRESOLVED.get(_pu_key)
                                    if _pu_rec is None:
                                        fo4_state._PARAM_UNRESOLVED[_pu_key] = {
                                            "events": 1,
                                            "init": _syntax_text(init),
                                            "reason": _param_unresolved_reason(init),
                                            "kind": kind,
                                        }
                                    else:
                                        _pu_rec["events"] += 1
                    return
                for v in n.values(): walk(v)
            elif isinstance(n, list):
                for i in n: walk(i)
        walk(wrapper)

    def find_wrappers(n):
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            if n.get("kind") == "ParameterDeclarationStatement":
                scan_wrapper(n)
                return
            for v in n.values(): find_wrappers(v)
        elif isinstance(n, list):
            for i in n: find_wrappers(i)
    find_wrappers(mod_json)


def _named_type_packed_selectors(type_node):
    """Return packed selector AST nodes embedded inside a NamedType's IdentifierSelectName."""
    if not isinstance(type_node, synth_ir.AST_NODE_TYPES) or type_node.get("kind") != "NamedType":
        return []
    nm = type_node.get("name")
    while isinstance(nm, synth_ir.AST_NODE_TYPES) and nm.get("kind") in ("ScopedName", "ClassScopedName"):
        nm = nm.get("right")
    if isinstance(nm, synth_ir.AST_NODE_TYPES) and nm.get("kind") == "IdentifierSelectName":
        return [s for s in (nm.get("selectors") or ()) if isinstance(s, synth_ir.AST_NODE_TYPES)]
    return []


def _extract_step_value(step_node, loop_var, const_map=None):
    """W23-LOOPFORM: read ONE for-loop step expression's signed per-iteration
    delta for `loop_var`. Live pyslang JSON kinds (probed on `lane--`,
    `k -= 2`, `j++`, `m += 3`, `p = p - 1`, `q = q + 2`; report has the raw
    dumps): PostincrementExpression / UnaryPreincrementExpression -> +1;
    PostdecrementExpression / UnaryPredecrementExpression -> -1;
    AddAssignmentExpression (`+= k`) -> +k; SubtractAssignmentExpression
    (`-= k`) -> -k (k via _eval_const_int); a plain AssignmentExpression
    whose rhs is `loop_var + k` / `loop_var - k` -> +/-k. Returns None for
    anything else (unrecognised kind, operand isn't `loop_var`, or k doesn't
    resolve) -- the caller must NOT unroll on a None.
    Uses get_base_name (a plain bare-IdentifierName reader), NOT
    extract_single_name/extract_signals: a for-loop induction variable is
    always a scalar identifier in the recognised forms, and extract_signals
    is one of refactor_gate.py's HOTSPOT_PIN call-count labels -- an
    indexed/struct step target (unsupported; falls through to None below,
    same as any other unrecognised form) must not silently inflate that
    pinned count."""
    if not isinstance(step_node, synth_ir.AST_NODE_TYPES):
        return None
    sk = step_node.get("kind", "")
    if sk in ("PostincrementExpression", "UnaryPreincrementExpression"):
        return 1 if get_base_name(step_node.get("operand", {})) == loop_var else None
    if sk in ("PostdecrementExpression", "UnaryPredecrementExpression"):
        return -1 if get_base_name(step_node.get("operand", {})) == loop_var else None
    if sk in ("AddAssignmentExpression", "SubtractAssignmentExpression"):
        if get_base_name(step_node.get("left", {})) != loop_var:
            return None
        k = _eval_const_int(step_node.get("right"), const_map)
        if k is None: return None
        return k if sk == "AddAssignmentExpression" else -k
    if sk == "AssignmentExpression":
        if get_base_name(step_node.get("left", {})) != loop_var:
            return None
        rhs = step_node.get("right", {})
        if not isinstance(rhs, synth_ir.AST_NODE_TYPES): return None
        rk = rhs.get("kind", "")
        if rk not in ("AddExpression", "SubtractExpression"): return None
        if get_base_name(rhs.get("left", {})) != loop_var: return None
        k = _eval_const_int(rhs.get("right"), const_map)
        if k is None: return None
        return k if rk == "AddExpression" else -k
    return None


def _extract_loop_step(steps_field, loop_var, const_map=None):
    """W23-LOOPFORM: resolve the per-iteration step for `loop_var` from a
    ForLoopStatement's `steps` LIST or a LoopGenerate's `iterationExpr`
    SINGLE node (both shapes accepted -- probed: ForLoopStatement carries a
    list because C-style for allows comma-separated steps; LoopGenerate
    allows only one genvar, so it is a bare node). Returns (step, note):
      steps_field absent/empty (`for(;cond;)`) -> (1, "empty-step"): the
        LEGACY hard-coded `i += 1` is kept EXACTLY as before (V1c, no golden
        may change) -- "empty-step" is a LOUD marker, not a decline.
      a resolved step of exactly 0 (e.g. `i += 0`) -> (0, "step-zero").
      no entry resolves a step for `loop_var` -> (None, "unrecognised-step").
      otherwise -> (step, None)."""
    if not steps_field:
        return 1, "empty-step"
    items = steps_field if isinstance(steps_field, list) else [steps_field]
    for it in items:
        if isinstance(it, synth_ir.AST_NODE_TYPES):
            v = _extract_step_value(it, loop_var, const_map)
            if v is not None:
                return (v, None) if v != 0 else (0, "step-zero")
    return None, "unrecognised-step"


def _step_reaches_bound(step, init_val, bound, cmp_op):
    """W23-LOOPFORM (V1a fix): validity of a RESOLVED, NONZERO `step` against
    `cmp_op`/`init_val`/`bound`. Returns None when reachable (safe to
    unroll), else a decline reason: 'wrong-direction' (the step's SIGN
    cannot move `init_val` toward `bound` -- the silent-ascending-default
    bug: a `>=`/`>` loop advanced with a hard-coded +1 runs to the cap
    instead of the true descending trip count) or 'unreachable-bound'
    (only for `!=`: the right DIRECTION but `(bound - init_val) % step`
    is nonzero, so `i` steps past `bound` and never equals it --
    `for (int i=1; i!=4; i+=2)` is 1,3,5,7,...: never 4). A zero-trip loop
    (`init_val == bound`, ANY comparison) is always reachable -- 0 minted
    arms, the pre-loop value stands, exactly like `for(i=4;i<4;i++)`
    already does for the ordinary comparisons. Defensive only: callers
    filter step is None/0 and cmp_op is None via _extract_loop_step's
    `note` / the cmp_op resolution before ever reaching here.

    Round-3 fix: a header FALSE AT ENTRY (`i=3; i<=0; i--` or
    `i=0; i>3; i++`) is ALSO always reachable -- 0 iterations -- regardless
    of the step's sign. The old code only special-cased `init_val==bound`
    and otherwise ran the direction check unconditionally, so a step whose
    sign happened to disagree with the comparison operator (but which would
    never actually execute the body, because the header is false the very
    first time it is evaluated) was wrongly declined as 'wrong-direction'
    and billed a phantom Mux2:1. `_loop_continues` is the SAME predicate
    the four unrollers already use to decide whether to mint another
    iteration -- reusing it here keeps the accept/decline call and the
    unroll loop's own termination test byte-for-byte consistent."""
    if step is None or step == 0:
        return "step-zero"
    if cmp_op is None:
        return "unrecognised-cmp"
    if init_val == bound or not _loop_continues(init_val, bound, cmp_op):
        return None                    # zero-trip / header false at entry
    if cmp_op in ("<", "<="):
        return None if step > 0 else "wrong-direction"
    if cmp_op in (">", ">="):
        return None if step < 0 else "wrong-direction"
    if cmp_op == "!=":
        if step > 0:
            if bound < init_val: return "wrong-direction"
        else:
            if bound > init_val: return "wrong-direction"
        return None if (bound - init_val) % step == 0 else "unreachable-bound"
    return "wrong-direction"


def _cur_module_name():
    """W23-LOOPFORM: best-effort current-module name for cap/warning
    diagnostics -- the active per-psig walk's own module if one is running
    (_PSIG_CTX carries (module, psig)), else the unconditional per-module
    stamp the cli.py extraction loop sets for every module (fo4_state.
    _CUR_MODULE)."""
    _ctx = fo4_state._PSIG_CTX[0]
    if _ctx is not None and _ctx[0]:
        return _ctx[0]
    return fo4_state._CUR_MODULE[0] or "?"


def _w31_scope_lps(members):
    """[(name, initializer expr), ...] of the localparams a generate scope
    declares DIRECTLY (a `parameter` there is a localparam), in order."""
    out = []
    for m in members if isinstance(members, list) else ():
        if not isinstance(m, synth_ir.AST_NODE_TYPES) or m.get("kind") != "ParameterDeclarationStatement":
            continue
        pd = m.get("parameter")
        if not isinstance(pd, dict) or pd.get("kind") != "ParameterDeclaration":
            continue
        for d in pd.get("declarators", []) or []:
            if not isinstance(d, synth_ir.AST_NODE_TYPES):
                continue
            nm = get_text_safe(d.get("name"))
            init = d.get("initializer")
            if isinstance(init, dict) and init.get("kind") == "EqualsValueClause":
                init = init.get("expr", {})
            if nm and isinstance(init, synth_ir.AST_NODE_TYPES):
                out.append((nm, init))
    return out


def _w31_scope_lps_typed(members):
    """[(name, initializer expr, type_node), ...] for generate-scope localparams."""
    out = []
    for m in members if isinstance(members, list) else ():
        if not isinstance(m, synth_ir.AST_NODE_TYPES) or m.get("kind") != "ParameterDeclarationStatement":
            continue
        pd = m.get("parameter")
        if not isinstance(pd, dict) or pd.get("kind") != "ParameterDeclaration":
            continue
        ptype = pd.get("type")
        for d in pd.get("declarators", []) or []:
            if not isinstance(d, synth_ir.AST_NODE_TYPES):
                continue
            nm = get_text_safe(d.get("name"))
            init = d.get("initializer")
            if isinstance(init, dict) and init.get("kind") == "EqualsValueClause":
                init = init.get("expr", {})
            if nm and isinstance(init, synth_ir.AST_NODE_TYPES):
                out.append((nm, init, ptype))
    return out


def _w31_eval_lps(lps, cm, out_types=None, param_types=None):
    """Evaluate a scope's localparams in order over `cm` (each resolved one
    visible to the next) -> ({name: int}, [unresolved names])."""
    cm = dict(cm or {})
    pt = dict(param_types or {})
    vals, unres = {}, []
    for entry in lps:
        nm, init = entry[0], entry[1]
        ptype = entry[2] if len(entry) >= 3 else None
        v = _apply_param_decl_type(_eval_const_int(init, cm), ptype, cm)
        if v is None:
            unres.append(nm)
            cm.pop(nm, None)
            pt.pop(nm, None)
            continue
        vals[nm] = v
        cm[nm] = v
        tinfo = _param_decl_type_info(ptype, cm)
        if (tinfo is None and isinstance(ptype, synth_ir.AST_NODE_TYPES)
                and ptype.get("kind") == "ImplicitType"
                and not (ptype.get("dimensions") or [])):
            tinfo = infer_const_expr_type(init, cm, pt)
        if tinfo is not None:
            pt[nm] = tinfo
            if out_types is not None:
                out_types[nm] = tinfo
    return vals, unres


def _resolve_step_and_reason(steps_field, loop_var, const_map, init_val, bound, cmp_op):
    """W23-LOOPFORM verifier fixes V1a/V1b/V1c: shared step/reason resolver
    used by both _extract_for_bounds and _extract_genvar_bounds. Returns
    (step, reason): `step` is the value the unroller should use (None means
    'do not unroll'), `reason` is None (fully valid, no warning) or one of
    unrecognised-step / step-zero / unrecognised-cmp / wrong-direction /
    unreachable-bound / empty-step (the last one keeps step usable -- V1c,
    the legacy +1 is NOT a decline). Never called with init_val/bound
    unresolved by the caller (that path stays the pre-existing SILENT
    fallback, unrelated to this reason system)."""
    step, note = _extract_loop_step(steps_field, loop_var, const_map)
    if note == "empty-step":
        return step, "empty-step"          # legacy +1, ungated (V1c: no golden may change)
    if note is not None:                   # "unrecognised-step" or "step-zero"
        return None, note
    if cmp_op is None:
        return None, "unrecognised-cmp"
    if init_val is None or bound is None:
        return step, None                  # bound unresolved: pre-existing silent path
    _dr = _step_reaches_bound(step, init_val, bound, cmp_op)
    if _dr is not None:
        return None, _dr
    return step, None


def _extract_genvar_bounds(node, const_map=None, record_census=True):
    """(genvar_name, init_int, bound_int, cmp_op, step, reason) from a
    LoopGenerate header `for (genvar g = INIT; g <cmp> BOUND; ITER)`.
    Mirrors _extract_for_bounds but reads the flat genvar header
    (identifier + initialExpr) instead of a ForVariableDeclaration list,
    and the single `iterationExpr` node instead of a `steps` list; the
    stopExpr/step resolution rules (incl. `reason`) are identical -- see
    _extract_for_bounds / _resolve_step_and_reason. Returns
    (None, None, None, None, None, None) when the bounds are not
    statically resolvable, so the caller can fall back to the generic
    (symbolic) walk."""
    gv = get_text_safe(node.get("identifier")) or None
    init_val = _eval_const_int(node.get("initialExpr"), const_map)
    stop = node.get("stopExpr", {})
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
        # W25-C (ledger 47.2 part C): see _extract_for_bounds -- same
        # loop-bound reference recording, no compensating layer.
        if record_census:
            fo4_state._census_record_ref(
                fo4_state._PARAM_REF_LOOP, "loop-bound", _cur_module_name(),
                _syntax_text(stop.get("right")), bound is None)
    step, reason = None, None
    if gv:
        step, reason = _resolve_step_and_reason(
            node.get("iterationExpr"), gv, const_map, init_val, bound, cmp_op)
    if gv and record_census:
        fo4_state._LOOPVAR_LEAVES.add(gv)   # W21b: see _extract_for_bounds
    return gv, init_val, bound, cmp_op, step, reason


def _loop_continues(i, bound, cmp_op):
    if cmp_op == "<":  return i < bound
    if cmp_op == "<=": return i <= bound
    if cmp_op == ">":  return i > bound
    if cmp_op == ">=": return i >= bound
    if cmp_op == "!=": return i != bound
    return False


def _int_literal_node(i):
    return {"kind": "IntegerLiteralExpression",
            "literal": {"kind": "IntegerLiteral", "text": str(i)}}


def _typed_int_literal_node(val, type_info=None):
    """Emit a sized/signed literal node when type_info differs from 32-bit signed int."""
    if (isinstance(type_info, tuple) and len(type_info) == 2
            and isinstance(type_info[0], int) and not isinstance(type_info[0], bool)
            and 1 <= type_info[0] <= 1024 and isinstance(type_info[1], bool)
            and type_info != (32, True)):
        bw, is_signed = type_info
        mag = val & ((1 << bw) - 1)
        suf = "sd" if is_signed else "d"
        return {"kind": "IntegerLiteralExpression",
                "literal": {"kind": "IntegerLiteral", "text": f"{bw}'{suf}{mag}"}}
    return _int_literal_node(val)


def _loop_body_decl_names(body_json):
    # Names declared (DataDeclaration / Declarator) directly inside a
    # behavioural for-loop body. Each unrolled iteration re-assigns these
    # per-iteration temporaries. register_assignment treats them as plain
    # last-write-wins assignments instead of merging successive writes into
    # an ArtificialMux: a loop-local temp is not a real N-way mux, and
    # merging fabricates a priority chain synth never builds. Keeping a
    # single (last-iteration) signal-map entry under the original name also
    # lets a downstream `|=` AOI accumulation that references the temp trace
    # through it instead of hitting a lookup miss.
    #
    # Nested ForLoopStatement subtrees are skipped: the inner loop's own
    # unroll frame collects its locals.
    out = set()
    def walk(n):
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            k = n.get("kind", "")
            if k == "ForLoopStatement":
                return  # inner loop's unroll frame handles its own locals
            if k in ("Declarator", "VariableDeclarator"):
                nm = get_text_safe(n.get("name", {}))
                if nm:
                    out.add(nm)
            for v in n.values(): walk(v)
        elif isinstance(n, list):
            for it in n: walk(it)
    walk(body_json)
    return out


def _parent_prefixes(nm):
    """Yield dotted/bracketed prefixes of `nm` from most-specific to least-specific."""
    cuts = []
    for idx, ch in enumerate(nm):
        if ch in (".", "[") and idx > 0:
            cuts.append(idx)
    for idx in reversed(cuts):
        yield nm[:idx]


def _unwrap_prop_seq(node):
    """W18 Family D (the M1 function-inlined bare name), inline-end fix.

    slang parses call actuals through the property grammar, so every
    OrderedArgument / NamedArgument `expr` arrives wrapped as
    SimplePropertyExpr -> SimpleSequenceExpr -> <expr> (measured: every
    actual in the corpus carries exactly this two-layer chain).
    inline_function_call used to store the wrapper itself in local_vars;
    every downstream namer then saw an unknown kind, and utils
    get_node_name's ScopedName tail (`return l_name or r_name`) degraded
    the substituted `<formal>.<member>` to the BARE member name instead
    of failing loud. That bare name is the inline-end source of the M1
    family: unique/sized-literal rescues masked it in most fixtures, the
    conflicting-name class stayed at width 1 (fn_implicit_conflict).

    Unwrap the two layers at extraction so local_vars holds the real
    expression node. Only the plain single-expr forms unwrap: a
    SimpleSequenceExpr carrying a repetition is a real sequence, not an
    expression -- left alone (it cannot be a function actual anyway).
    """
    for _ in range(2):
        if not isinstance(node, synth_ir.AST_NODE_TYPES):
            return node
        k = node.get("kind")
        if k == "SimplePropertyExpr":
            inner = node.get("expr")
            if isinstance(inner, synth_ir.AST_NODE_TYPES):
                node = inner
                continue
        elif k == "SimpleSequenceExpr" and not node.get("repetition"):
            inner = node.get("expr")
            if isinstance(inner, synth_ir.AST_NODE_TYPES):
                node = inner
                continue
        break
    return node


def _genblock_label(block):
    """Begin-block label of a GenerateBlock (e.g. 'gen_or'). '' if anonymous."""
    if not isinstance(block, synth_ir.AST_NODE_TYPES):
        return ""
    bn = block.get("beginName")
    if isinstance(bn, synth_ir.AST_NODE_TYPES):
        nm = bn.get("name")
        if isinstance(nm, synth_ir.AST_NODE_TYPES):
            txt = (nm.get("text", "") or "").strip()
            if txt.startswith("\\"):
                txt = txt[1:]
            return txt
    return ""


# ---------------------------------------------------------------------------
# W8-W R3: AST-declaration width tables (the four default-to-1 surfaces fix).
# Built at extraction with the MODULE's elaborated params; consumed by
# delay_calc's width fallback at the two instrumented consumer sites only.
# A SEPARATE evaluator on purpose: extending _eval_const_int would feed the
# decoded/priority mux classifier and move goldens outside R3's scope.

_R3_LITERAL_BOUND = None    # set below (compiled once)


def _r3_dims_of(type_node, pmap, expr_flag=None, mod_name=None):
    """Evaluated packed-dim width tuple from a type's `dimensions` list,
    or None when any bound does not evaluate. R3-E: when `expr_flag` is a
    one-element list it is set True if ANY bound was a non-literal
    EXPRESSION (a parameter, arithmetic, $clog2 ...), so a resulting
    width of 1 can be told apart from a source that literally says one
    bit. W25-C (ledger 47.2 part C): when `mod_name` is given, record a
    census reference (site "decl-dim") for each bound's text -- this is
    the busiest consumption site in the estimator (742 folds on the
    fixture corpus, zero failures, because _r3_eval supports $clog2 where
    _eval_const_int does not) and the one plug points miss entirely."""
    import re as _re
    dims = []
    _dim_sels = []
    for d in (type_node or {}).get("dimensions", []) or []:
        _dim_sels.append(((d.get("specifier") or {}).get("selector")) or {})
    if isinstance(type_node, synth_ir.AST_NODE_TYPES) and type_node.get("kind") == "NamedType":
        for s in _named_type_packed_selectors(type_node):
            _dim_sels.append((s.get("selector") if s.get("kind") == "ElementSelect" else s) or {})
    for sel in _dim_sels:
        if sel.get("kind") not in ("SimpleRangeSelect", "RangeSelect"):
            return None
        lt = _r3_expr_text(sel.get("left"))
        rt = _r3_expr_text(sel.get("right"))
        if expr_flag is not None and not all(
                _re.fullmatch(r"\s*\d+\s*", t or "") for t in (lt, rt)):
            expr_flag[0] = True
        a = _r3_eval(lt, pmap)
        b = _r3_eval(rt, pmap)
        if mod_name:
            fo4_state._census_record_ref(
                fo4_state._PARAM_REF_WIDTH, "decl-dim", mod_name, lt, a is None)
            fo4_state._census_record_ref(
                fo4_state._PARAM_REF_WIDTH, "decl-dim", mod_name, rt, b is None)
        if a is None or b is None:
            return None
        dims.append(abs(a - b) + 1)
    return tuple(dims)


def _r3_type_name(type_node):
    """LAST identifier text of a NamedType's name (handles pkg::t scoped
    names and skips packed selector bounds), else None."""
    if not isinstance(type_node, synth_ir.AST_NODE_TYPES) or type_node.get("kind") != "NamedType":
        return None
    nm = type_node.get("name")
    while isinstance(nm, synth_ir.AST_NODE_TYPES) and nm.get("kind") in ("ScopedName", "ClassScopedName"):
        nm = nm.get("right")
    if isinstance(nm, synth_ir.AST_NODE_TYPES) and nm.get("kind") in ("IdentifierName", "IdentifierSelectName"):
        ident = nm.get("identifier")
        if isinstance(ident, dict) and ident.get("text"):
            return ident["text"]
    last = [None]

    def walk(n):
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            if n.get("kind") == "Identifier" and n.get("text"):
                last[0] = n["text"]
            for k, v in n.items():
                if k == "selectors":
                    continue
                if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    walk(v)
        elif isinstance(n, list):
            for it in n:
                walk(it)
    walk(type_node.get("name"))
    return last[0]


# LRM-fixed integer atom widths (explicit keywords only -- a DEFAULT enum
# base or an implicit type is deliberately NOT defaulted to int/32: synthesis
# recodes enum encodings, so billing 32b there would be a guess).
_R3_ATOM_DIMS = fo4_state.external_state_var("ast_decl", "_R3_ATOM_DIMS", lambda: {"IntType": (32,), "IntegerType": (32,), "ByteType": (8,),
                 "ShortIntType": (16,), "LongIntType": (64,)}, "preserve_across_runs", "shared_readonly", "frontend")


def _w19_collect_param_leaves(mod_json):
    """W19 review fix (BLOCKING finding): every Parameter/localparam
    declarator NAME -- evaluable or not -- joins the enum-const
    blocklist, so a foreign enum's base width can never be floored onto
    a same-named parameter (the bugb collision class, second sighting).
    Enum MEMBERS are not ParameterDeclarations, so genuine members are
    unaffected."""
    def walk(n):
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            kind = n.get("kind", "")
            if "Parameter" in kind and "Declaration" in kind:
                for d in n.get("declarators", []) or []:
                    if isinstance(d, synth_ir.AST_NODE_TYPES):
                        nm = get_text_safe(d.get("name"))
                        if nm:
                            fo4_state._W19_PARAM_LEAVES.add(nm)
            for v in n.values():
                walk(v)
        elif isinstance(n, list):
            for v in n:
                walk(v)
    walk(mod_json)


def _extract_pkg_import_pairs(items):
    """Extract (pkg, name_or_star) pairs from direct PackageImportDeclaration items."""
    pairs = []
    for it in (items or ()):
        if not isinstance(it, dict) or it.get("kind") != "PackageImportDeclaration":
            continue
        for pit in (it.get("items") or ()):
            if not isinstance(pit, dict) or pit.get("kind") != "PackageImportItem":
                continue
            pkg = get_text_safe(pit.get("package"))
            item_n = pit.get("item")
            if not isinstance(item_n, synth_ir.AST_NODE_TYPES) or not pkg:
                continue
            nm = "*" if (item_n.get("kind") == "Star" or get_text_safe(item_n) == "*") else get_text_safe(item_n)
            if nm:
                pairs.append((pkg, nm))
    return pairs


def _resolve_pkg_import_params(items):
    """Two-pass lookup of direct PackageImportDeclaration params via fo4_state._PKG_PARAMS."""
    pairs = _extract_pkg_import_pairs(items)
    if not pairs:
        return {}
    wild_vals = {}
    wild_conf = set()
    for pkg, nm in pairs:
        if nm == "*":
            for pk, pv in (fo4_state._PKG_PARAMS.get(pkg) or {}).items():
                if not isinstance(pv, int) or isinstance(pv, bool):
                    continue
                if pk in wild_conf:
                    continue
                if pk in wild_vals and wild_vals[pk] != pv:
                    wild_conf.add(pk)
                    wild_vals.pop(pk, None)
                else:
                    wild_vals[pk] = pv
    out = dict(wild_vals)
    expl_seen = {}
    expl_conf = set()
    for pkg, nm in pairs:
        if nm != "*":
            pmap = fo4_state._PKG_PARAMS.get(pkg) or {}
            pv = pmap.get(nm)
            val = pv if (isinstance(pv, int) and not isinstance(pv, bool)) else None
            if nm in expl_conf:
                out.pop(nm, None)
                continue
            if nm in expl_seen and expl_seen[nm] != val:
                expl_conf.add(nm)
                out.pop(nm, None)
                continue
            expl_seen[nm] = val
            if val is None:
                out.pop(nm, None)
            else:
                out[nm] = val
    return out


def _resolve_block_pkg_import_params(items):
    """Resolve direct PackageImportDeclaration params for a block, excluding
    names declared locally by non-import declarations or localparams."""
    non_imp_direct = set()
    for it in (items or ()):
        if isinstance(it, dict) and it.get("kind") != "PackageImportDeclaration":
            non_imp_direct.update(_direct_block_decl_names(it))
    non_imp_direct.update(nm for nm, _ in _w31_scope_lps(items))
    imp_vals = _resolve_pkg_import_params(items)
    if imp_vals and non_imp_direct:
        imp_vals = {k: v for k, v in imp_vals.items() if k not in non_imp_direct}
    return imp_vals, non_imp_direct


def _r3_types_equiv(a, b, types_tab, pkg_tab, depth=0):
    """True iff two _R3_TYPES entries are structurally equivalent across block-scoped keys."""
    if depth > 8:
        return False
    if a == b:
        return True
    if not isinstance(a, synth_ir.AST_NODE_TYPES) or not isinstance(b, synth_ir.AST_NODE_TYPES):
        return False
    ka, kb = a.get("k"), b.get("k")
    if ka != kb or ka == "conflict":
        return False
    if a.get("upd", 0) != b.get("upd", 0) or a.get("dims") != b.get("dims"):
        return False

    def _lk(tn):
        ent = types_tab.get(tn) if isinstance(types_tab, synth_ir.AST_NODE_TYPES) else None
        if ent is None and isinstance(pkg_tab, synth_ir.AST_NODE_TYPES):
            ent = pkg_tab.get(tn)
        return ent

    if ka == "alias":
        ba, bb = a.get("base"), b.get("base")
        if ba == bb:
            return True
        if not ba or not bb:
            return False
        ea, eb = _lk(ba), _lk(bb)
        return (ea is not None and eb is not None
                and _r3_types_equiv(ea, eb, types_tab, pkg_tab, depth + 1))
    if ka in ("struct", "union"):
        ma, mb = a.get("members") or {}, b.get("members") or {}
        if ma.keys() != mb.keys():
            return False
        for mk, va in ma.items():
            vb = mb[mk]
            if va[0] != vb[0] or va[1] != vb[1]:
                return False
            ta, tb = va[2], vb[2]
            if ta == tb:
                continue
            if not ta or not tb:
                return False
            ea, eb = _lk(ta), _lk(tb)
            if (ea is None or eb is None
                    or not _r3_types_equiv(ea, eb, types_tab, pkg_tab, depth + 1)):
                return False
        return True
    return False


_R3_TYPE_NODE_KINDS = frozenset((
    "LogicType", "BitType", "RegType", "NamedType",
    "StructType", "UnionType", "EnumType",
))


def _is_unqual_named_type(ty):
    """True iff `ty` is an unqualified NamedType (not pkg::t)."""
    if not isinstance(ty, synth_ir.AST_NODE_TYPES) or ty.get("kind") != "NamedType":
        return False
    nm = ty.get("name")
    return not (isinstance(nm, synth_ir.AST_NODE_TYPES) and nm.get("kind") in ("ScopedName", "ClassScopedName"))


def _has_bits_call(node):
    """Fast iterative check for any `$bits` invocation inside `node`."""
    if not isinstance(node, synth_ir.AST_CONTAINER_TYPES):
        return False
    stack = [node]
    while stack:
        cur = stack.pop()
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            if cur.get("kind") == "InvocationExpression" and _extract_sys_name(cur.get("left")) == "$bits":
                return True
            for v in cur.values():
                if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(v)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    stack.append(it)
    return False


def _eval_r3_type_entry_bits(tentry, mod_types, pkg_types, depth=0):
    """Packed bit-width of one _R3_TYPES entry, or None if unresolved/unpacked/conflict."""
    if depth > 8 or not isinstance(tentry, dict) or tentry.get("upd"):
        return None
    k = tentry.get("k")
    if k == "alias":
        base_w = 1
        base = tentry.get("base")
        if base:
            base_w = _eval_r3_type_name_bits(base, mod_types, pkg_types, depth + 1)
            if base_w is None:
                return None
        dims = tentry.get("dims")
        if dims is None:
            return None
        w = base_w
        for x in dims:
            if not isinstance(x, int) or x <= 0:
                return None
            w *= x
        return w
    if k in ("struct", "union"):
        total, mx = 0, 0
        for me in (tentry.get("members") or {}).values():
            mw = _eval_r3_decl_entry_bits(me, mod_types, pkg_types, depth + 1)
            if mw is None:
                return None
            total += mw
            if mw > mx:
                mx = mw
        base_w = mx if k == "union" else total
        if "dims" in tentry:
            dims = tentry.get("dims")
            if dims is None:
                return None
            for x in dims:
                if not isinstance(x, int) or x <= 0:
                    return None
                base_w *= x
        return base_w if base_w > 0 else None
    return None


def _eval_r3_type_name_bits(tname, mod_types, pkg_types, depth=0):
    """Look up `tname` in mod_types then pkg_types and return its packed bit-width."""
    if depth > 8 or not tname:
        return None
    ent = mod_types.get(tname) if isinstance(mod_types, synth_ir.AST_NODE_TYPES) else None
    if ent is None and isinstance(pkg_types, synth_ir.AST_NODE_TYPES):
        ent = pkg_types.get(tname)
    return _eval_r3_type_entry_bits(ent, mod_types, pkg_types, depth + 1)


def _eval_r3_decl_entry_bits(entry, mod_types, pkg_types, depth=0):
    """Packed bit-width of one (dims, upd, tname) declaration entry, or None."""
    if depth > 8 or not isinstance(entry, tuple) or len(entry) != 3:
        return None
    dims, upd, tname = entry
    if dims is None or upd > 0:
        return None
    w = 1
    if tname is not None:
        tw = _eval_r3_type_name_bits(tname, mod_types, pkg_types, depth + 1)
        if tw is None:
            return None
        w = tw
    for x in dims:
        if not isinstance(x, int) or x <= 0:
            return None
        w *= x
    return w


def _eval_r3_decl_entry_shape(entry, mod_types, pkg_types, depth=0):
    """Return `(eff_dim_count, kind, struct_member_sigs)` for struct/union or `(eff_dim_count, None)`."""
    if depth > 8 or not isinstance(entry, tuple) or len(entry) != 3:
        return None
    dims, upd, tname = entry
    if dims is None or upd > 0:
        return None
    eff_dims = len(dims)
    cur = tname
    while cur is not None:
        if depth > 8:
            return None
        ent = mod_types.get(cur) if isinstance(mod_types, synth_ir.AST_NODE_TYPES) else None
        if ent is None and isinstance(pkg_types, synth_ir.AST_NODE_TYPES):
            ent = pkg_types.get(cur)
        if not isinstance(ent, synth_ir.AST_NODE_TYPES) or ent.get("upd"):
            return None
        k = ent.get("k")
        if k == "alias":
            adims = ent.get("dims")
            if adims is None:
                return None
            eff_dims += len(adims)
            cur = ent.get("base")
            depth += 1
            continue
        if k in ("struct", "union"):
            tdims = ent.get("dims")
            if "dims" in ent:
                if tdims is None:
                    return None
                eff_dims += len(tdims)
            mem_sig = []
            for mk, mv in sorted((ent.get("members") or {}).items()):
                mw = _eval_r3_decl_entry_bits(mv, mod_types, pkg_types, depth + 1)
                ms = _eval_r3_decl_entry_shape(mv, mod_types, pkg_types, depth + 1)
                if mw is None or ms is None:
                    return None
                mem_sig.append((mk, mw, ms))
            return (eff_dims, k, tuple(mem_sig))
        return None
    return (eff_dims, None)


def _eval_type_node_bits_readonly(ty, cur_pm, cur_types, mod_types, pkg_types, depth=0):
    """Evaluate packed bit-width of an AST type node without mutating global tables."""
    if depth > 8 or not isinstance(ty, synth_ir.AST_NODE_TYPES):
        return None
    k = ty.get("kind", "")
    if k in _R3_ATOM_DIMS:
        w = 1
        for x in _R3_ATOM_DIMS[k]:
            w *= x
        return w
    if k == "NamedType":
        dims = _r3_dims_of(ty, cur_pm)
        if dims is None:
            return None
        raw_tn = _r3_type_name(ty)
        if not raw_tn:
            return None
        tkey = (cur_types.get(raw_tn, raw_tn) if _is_unqual_named_type(ty) and cur_types else raw_tn)
        tw = (
            _eval_r3_type_entry_bits(tkey, mod_types, pkg_types, depth + 1)
            if isinstance(tkey, synth_ir.AST_NODE_TYPES)
            else _eval_r3_type_name_bits(tkey, mod_types, pkg_types, depth + 1)
        )
        if tw is None:
            return None
        w = tw
        for x in dims:
            w *= x
        return w
    if k in ("StructType", "UnionType"):
        total, mx = 0, 0
        for m in ty.get("members", []) or []:
            if not isinstance(m, synth_ir.AST_NODE_TYPES) or m.get("kind") != "StructUnionMember":
                continue
            mw = _eval_type_node_bits_readonly(
                m.get("type"), cur_pm, cur_types, mod_types, pkg_types, depth + 1
            )
            if mw is None:
                return None
            for dcl in m.get("declarators", []) or []:
                if not isinstance(dcl, synth_ir.AST_NODE_TYPES):
                    continue
                if dcl.get("dimensions"):
                    return None
                total += mw
                if mw > mx:
                    mx = mw
        base_w = mx if k == "UnionType" else total
        if ty.get("dimensions"):
            dims = _r3_dims_of(ty, cur_pm)
            if dims is None:
                return None
            for x in dims:
                base_w *= x
        return base_w if base_w > 0 else None
    if k == "EnumType":
        base = ty.get("baseType") or {}
        bk = base.get("kind", "")
        if bk in _R3_ATOM_DIMS:
            dims = _R3_ATOM_DIMS[bk]
        elif bk in ("LogicType", "BitType", "RegType"):
            dims = _r3_dims_of(base, cur_pm)
        else:
            return None
        if dims is None:
            return None
        w = 1
        for x in dims:
            w *= x
        return w
    dims = _r3_dims_of(ty, cur_pm)
    if dims is None:
        return None
    w = 1
    for x in dims:
        w *= x
    return w


def _eval_bits_call_in_scope(arg_node, cur_pm, cur_types, mod_types, pkg_types,
                             mod_decls=None, mod_name=""):
    """Evaluate `$bits(arg_node)` using lexical typedefs, module/package types, and decls."""
    arg = _unwrap_prop_seq(arg_node)
    while isinstance(arg, synth_ir.AST_NODE_TYPES) and arg.get("kind") == "ParenthesizedExpression":
        nxt = arg.get("expression") or arg.get("expr")
        if not isinstance(nxt, synth_ir.AST_NODE_TYPES):
            break
        arg = _unwrap_prop_seq(nxt)
    if not isinstance(arg, synth_ir.AST_NODE_TYPES):
        return None
    ak = arg.get("kind", "")
    if ak == "IdentifierName":
        nm = get_text_safe(arg.get("identifier"))
        if not nm:
            return None
        if cur_types and nm in cur_types:
            tkey = cur_types[nm]
            if isinstance(tkey, synth_ir.AST_NODE_TYPES):
                return _eval_r3_type_entry_bits(tkey, mod_types, pkg_types)
            return _eval_r3_type_name_bits(tkey, mod_types, pkg_types)
        if isinstance(mod_types, synth_ir.AST_NODE_TYPES) and nm in mod_types:
            tw = _eval_r3_type_name_bits(nm, mod_types, pkg_types)
            if tw is not None:
                return tw
        if isinstance(pkg_types, synth_ir.AST_NODE_TYPES) and nm in pkg_types:
            tw = _eval_r3_type_name_bits(nm, mod_types, pkg_types)
            if tw is not None:
                return tw
        if isinstance(mod_decls, synth_ir.AST_NODE_TYPES) and nm in mod_decls:
            return _eval_r3_decl_entry_bits(mod_decls[nm], mod_types, pkg_types)
        return None
    if ak == "ScopedName":
        tn = _r3_type_name({"kind": "NamedType", "name": arg})
        left_nm = get_text_safe(arg.get("left"))
        if not tn:
            return None
        if left_nm and mod_name and left_nm == mod_name and isinstance(mod_types, synth_ir.AST_NODE_TYPES) and tn in mod_types:
            return _eval_r3_type_name_bits(tn, mod_types, pkg_types)
        return _eval_r3_type_entry_bits(
            pkg_types.get(tn) if isinstance(pkg_types, synth_ir.AST_NODE_TYPES) else None, mod_types, pkg_types
        )
    if ak in _R3_TYPE_NODE_KINDS or ak in _R3_ATOM_DIMS:
        return _eval_type_node_bits_readonly(arg, cur_pm, cur_types, mod_types, pkg_types)
    return None


def _subst_bits_in_expr(expr_node, cur_pm, cur_types, mod_types, pkg_types,
                        mod_decls=None, mod_name=""):
    """Replace resolvable `$bits(...)` calls inside `expr_node` with int literals."""
    if not _has_bits_call(expr_node):
        return expr_node

    def _rw(n):
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            if n.get("kind") == "InvocationExpression" and _extract_sys_name(n.get("left")) == "$bits":
                args = _extract_invocation_args(n)
                if len(args) == 1:
                    bw = _eval_bits_call_in_scope(
                        args[0], cur_pm, cur_types, mod_types, pkg_types,
                        mod_decls=mod_decls, mod_name=mod_name,
                    )
                    if isinstance(bw, int) and bw > 0:
                        return _int_literal_node(bw)
                return n
            changed = False
            out = {}
            for k, v in n.items():
                if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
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

    return _rw(expr_node)


def _resolve_lexical_typedef_map(mod_types, pkg_types, extra_tds=None, extra_cm=None):
    """Evaluate enclosing typedef stack (plus optional current frame) outer-to-inner."""
    cur_map = {}
    frames = list(fo4_state._ENCL_TYPEDEF_STACK)
    if extra_tds:
        frames.append((extra_tds, extra_cm))
    for frame_tds, frame_cm in frames:
        if not frame_tds:
            continue
        f_pm = dict(frame_cm or {})
        f_types = dict(cur_map)
        for tn, _ty, _tupd in frame_tds:
            f_types[tn] = {"k": "conflict"}
        for _ in range(max(2, len(frame_tds) + 1)):
            f_prog = False
            for tname, tnode, tupd in frame_tds:
                if tupd:
                    continue
                bw = _eval_type_node_bits_readonly(tnode, f_pm, f_types, mod_types, pkg_types)
                if isinstance(bw, int) and bw > 0:
                    ent = {"k": "alias", "dims": (bw,), "base": None}
                    if f_types.get(tname) != ent:
                        f_types[tname] = ent
                        f_prog = True
            if not f_prog:
                break
        cur_map = f_types
    return cur_map


def _eval_block_lps_with_bits(typed_lps, block_typedefs, cm, out_types=None, param_types=None):
    """Evaluate block localparams with `$bits(type)` support using lexical typedef frames."""
    has_bits = any(_has_bits_call(entry[1]) for entry in (typed_lps or ()))
    if not has_bits:
        return _w31_eval_lps(typed_lps, cm, out_types=out_types, param_types=param_types)
    cur_mod = fo4_state._CUR_MODULE[0] or ""
    mod_types = fo4_state._R3_TYPES.get(cur_mod, {}) if cur_mod else {}
    pkg_types = fo4_state._R3_TYPES.get("<packages>", {})
    mod_decls = fo4_state._R3_DECL.get(cur_mod, {}) if cur_mod else {}
    lps_list = list(typed_lps or ())
    tds_list = list(block_typedefs or ())
    loc_pm = dict(cm or {})
    cm_clean = dict(cm) if isinstance(cm, synth_ir.AST_NODE_TYPES) else cm
    loc_types = _resolve_lexical_typedef_map(mod_types, pkg_types)
    for tn, _ty, _tupd in tds_list:
        loc_types[tn] = {"k": "conflict"}
    for tn in loc_types:
        loc_pm.pop(f"__bits__{tn}", None)
        if isinstance(cm_clean, synth_ir.AST_NODE_TYPES):
            cm_clean.pop(f"__bits__{tn}", None)
    for entry in lps_list:
        _lnm = entry[0]
        loc_pm.pop(_lnm, None)
        loc_pm.pop(f"__bits__{_lnm}", None)
        if isinstance(cm_clean, synth_ir.AST_NODE_TYPES):
            cm_clean.pop(_lnm, None)
            cm_clean.pop(f"__bits__{_lnm}", None)
    rw_map = {}
    resolved_lps = set()
    for _pass in range(max(3, len(lps_list) + len(tds_list) + 1)):
        progressed = False
        for tname, tnode, tupd in tds_list:
            if tupd:
                continue
            bw = _eval_type_node_bits_readonly(tnode, loc_pm, loc_types, mod_types, pkg_types)
            if isinstance(bw, int) and bw > 0:
                ent = {"k": "alias", "dims": (bw,), "base": None}
                if loc_types.get(tname) != ent:
                    loc_types[tname] = ent
                    progressed = True
        for idx, entry in enumerate(lps_list):
            if idx in resolved_lps:
                continue
            nm, init = entry[0], entry[1]
            ptype = entry[2] if len(entry) >= 3 else None
            rw_init = _subst_bits_in_expr(
                init, loc_pm, loc_types, mod_types, pkg_types,
                mod_decls=mod_decls, mod_name=cur_mod,
            )
            rw_map[idx] = rw_init
            v = _apply_param_decl_type(_eval_const_int(rw_init, loc_pm), ptype, loc_pm)
            if isinstance(v, int) and not isinstance(v, bool):
                loc_pm[nm] = v
                resolved_lps.add(idx)
                progressed = True
        if not progressed:
            break
    rewritten = [
        (entry[0], rw_map.get(idx, entry[1]), entry[2] if len(entry) >= 3 else None)
        for idx, entry in enumerate(lps_list)
    ]
    return _w31_eval_lps(rewritten, cm_clean, out_types=out_types, param_types=param_types)


def _collect_block_typedefs(items):
    """Collect direct (name, type_node, unpacked_dim_count) typedefs from block items."""
    out = []
    for it in (items or ()):
        if isinstance(it, dict) and it.get("kind") == "TypedefDeclaration":
            tn = ((it.get("name") or {}).get("text")) or ""
            ty = it.get("type")
            if tn and isinstance(ty, synth_ir.AST_NODE_TYPES):
                out.append((tn, ty, len(it.get("dimensions") or [])))
    return out


def _block_typedef_bits_map(tds, cm):
    """Return `{"__bits__<tn>": bw}` for direct block typedefs whose packed width resolves."""
    if not tds:
        return {}
    cur_mod = fo4_state._CUR_MODULE[0] or ""
    mod_types = fo4_state._R3_TYPES.get(cur_mod, {}) if cur_mod else {}
    pkg_types = fo4_state._R3_TYPES.get("<packages>", {})
    td_map = _resolve_lexical_typedef_map(mod_types, pkg_types, extra_tds=tds, extra_cm=cm)
    out = {}
    for tn, _ty, tupd in tds:
        if tupd:
            continue
        ent = td_map.get(tn)
        if isinstance(ent, synth_ir.AST_NODE_TYPES) and ent.get("k") == "alias" and ent.get("base") is None:
            dims = ent.get("dims")
            if dims and len(dims) == 1 and isinstance(dims[0], int) and dims[0] > 0:
                out[f"__bits__{tn}"] = dims[0]
    return out


def extract_decl_widths(mod_json, mod_name, pmap, use_pkg_params=True):
    """Populate the R3 width tables for one module/package.

    R3b (coverage fix, ruled after the ~1% real-design acceptance): the
    first cut only saw DataDeclaration + ANSI ports and collapsed NAMED
    types (enum/struct typedefs) to their absent packed dims -- i.e. it
    recorded an enum-typed struct member as ONE BIT, poisoning both
    unique-fallback tables. v2 records
      * wires (NetDeclaration) and non-ANSI PortDeclaration,
      * the NAMED type of every decl/member (width resolved lazily
        through _R3_TYPES at the consumer site),
      * every typedef (struct/union member layout, enum base dims,
        aliases) into _R3_TYPES[scope],
      * dims evaluated against module params + "<packages>" params (a
        package-parameterised packed dim no longer kills the entry).
    Never-guess: dims that do not evaluate on an UNNAMED type are
    skipped; a same-scope re-declaration at an incompatible shape poisons
    the leaf to "__CONFLICT__"; compatible packed shapes keep the wider
    declaration conservatively (KEEP-57)."""
    _w19_collect_param_leaves(mod_json)
    pm2 = dict(fo4_state._R3_PARAMS.get("<packages>", {})) if use_pkg_params else {}
    pm2.update(pmap or {})
    types = fo4_state._R3_TYPES.setdefault(mod_name, {})
    pkg_types = fo4_state._R3_TYPES.get("<packages>", {})
    # R3b: parameters whose defaults _eval_const_int could not fold
    # ($clog2 chains and friends -- deliberately NOT extended, it feeds
    # the mux classifier) are re-tried with the R3 evaluator, so packed
    # dims like [WPrnId-1:0] resolve. Iterated for dependency chains.
    _pend = []
    _top_tds = []

    _NESTED_PARAM_SCOPES = (
        "GenerateBlock",
        "SequentialBlockStatement",
        "FunctionDeclaration",
        "TaskDeclaration",
    )

    def _collect_top_decls(n):
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            nk = n.get("kind", "")
            if nk in _NESTED_PARAM_SCOPES:
                return
            if nk == "ParameterDeclaration":
                for d in n.get("declarators", []) or []:
                    if not isinstance(d, synth_ir.AST_NODE_TYPES):
                        continue
                    nm = ((d.get("name") or {}).get("text")) or ""
                    init = d.get("initializer")
                    if isinstance(init, synth_ir.AST_NODE_TYPES) \
                            and init.get("kind") == "EqualsValueClause":
                        init = init.get("expr")
                    if nm and isinstance(init, synth_ir.AST_NODE_TYPES):
                        _pend.append((nm, init, n.get("type")))
                return
            if nk == "TypedefDeclaration":
                tn = ((n.get("name") or {}).get("text")) or ""
                if tn and isinstance(n.get("type"), synth_ir.AST_NODE_TYPES):
                    _top_tds.append((tn, n.get("type"), len(n.get("dimensions") or [])))
            for v in n.values():
                if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    _collect_top_decls(v)
        elif isinstance(n, list):
            for it in n:
                _collect_top_decls(it)
    _collect_top_decls(mod_json)
    _derived = {}
    _derived_conflict = set()
    _top_types = {}

    def record_decl(name, dims, updims, tname, expr_dims=False):
        if not name or (dims is None and tname is None):
            return
        if expr_dims:
            fo4_state._R3_EXPRDIM[(mod_name, name)] = True
        entry = (dims, updims, tname)
        decls = fo4_state._R3_DECL.setdefault(mod_name, {})
        old = decls.get(name)
        if old is not None and old != entry:
            if old != "__CONFLICT__":
                w_old = _eval_r3_decl_entry_bits(old, types, pkg_types)
                w_new = _eval_r3_decl_entry_bits(entry, types, pkg_types)
                sh_old = _eval_r3_decl_entry_shape(old, types, pkg_types)
                sh_new = _eval_r3_decl_entry_shape(entry, types, pkg_types)
                if (w_old is not None and w_new is not None
                        and sh_old is not None and sh_old == sh_new):
                    if (w_new, str(entry)) > (w_old, str(old)):
                        decls[name] = entry
                else:
                    decls[name] = "__CONFLICT__"
        elif old is None:
            decls[name] = entry
        fo4_state._R3_GLOBAL.setdefault(name, set()).add(
            (dims, updims, tname, mod_name))

    def _entry_has_none_dims(ent):
        if not isinstance(ent, synth_ir.AST_NODE_TYPES):
            return False
        if "dims" in ent and ent["dims"] is None:
            return True
        if ent.get("k") in ("struct", "union"):
            for me in (ent.get("members") or {}).values():
                if isinstance(me, tuple) and len(me) == 3 and me[0] is None:
                    return True
        return False

    def typeref(ty, synth_hint, expr_flag=None, cur_pm=None, cur_types=None, blk_id=0):
        """(dims, tname) of a member/decl type; inline struct/union types
        are registered under a synthetic name. expr_flag (R3-E) reports
        whether any packed-dim bound was a non-literal expression."""
        if cur_pm is None:
            cur_pm = pm2
        k = (ty or {}).get("kind", "")
        if k == "NamedType":
            # NOTE: a None from _r3_dims_of means UNEVAL bounds and must
            # stay None (never-guess); the common no-dims case is ().
            raw_tn = _r3_type_name(ty)
            if raw_tn and _is_unqual_named_type(ty) and cur_types and raw_tn in cur_types:
                raw_tn = cur_types[raw_tn]
            return _r3_dims_of(ty, cur_pm, expr_flag, mod_name), raw_tn
        if k in ("StructType", "UnionType"):
            synth = "<anon:%s>" % synth_hint
            if blk_id > 0 and synth in types:
                synth = "<anon:%s#b%d>" % (synth_hint, blk_id)
            register_type(synth, ty, cur_pm=cur_pm, cur_types=cur_types, blk_id=blk_id)
            return _r3_dims_of(ty, cur_pm, expr_flag, mod_name), synth
        if k in _R3_ATOM_DIMS:
            return _R3_ATOM_DIMS[k], None
        return _r3_dims_of(ty, cur_pm, expr_flag, mod_name), None

    def register_type(name, ty, tupd=0, cur_pm=None, cur_types=None, blk_id=0):
        # tupd: unpacked-dim COUNT from the typedef's own declarator
        # (`typedef ctl_t ctl_arr_t[4]` -- the R3c S1 shape; the walk-side
        # materializer transfers it into the consuming state).
        if not name:
            return
        if cur_pm is None:
            cur_pm = pm2
        is_synth = name.startswith("<anon:") or name.startswith("<blk#")
        store_key = f"<blk#{blk_id}:{name}>" if (blk_id > 0 and not is_synth) else name
        k = (ty or {}).get("kind", "")
        if k in ("StructType", "UnionType"):
            members = {}
            for m in ty.get("members", []) or []:
                if not (isinstance(m, synth_ir.AST_NODE_TYPES)
                        and m.get("kind") == "StructUnionMember"):
                    continue
                mdims, mtname = typeref(m.get("type"),
                                        "%s.%s" % (mod_name, store_key),
                                        cur_pm=cur_pm, cur_types=cur_types,
                                        blk_id=blk_id)
                for dcl in m.get("declarators", []) or []:
                    nm = ((dcl.get("name") or {}).get("text")) or ""
                    if nm:
                        members[nm] = (mdims,
                                       len(dcl.get("dimensions") or []),
                                       mtname)
            val = {"k": "struct" if k == "StructType" else "union",
                   "members": members}
            if ty.get("dimensions"):
                val["dims"] = _r3_dims_of(ty, cur_pm, mod_name=mod_name)
        elif k == "EnumType":
            base = ty.get("baseType") or {}
            bk = base.get("kind", "")
            if bk in _R3_ATOM_DIMS:
                dims = _R3_ATOM_DIMS[bk]
            elif bk in ("LogicType", "BitType", "RegType"):
                dims = _r3_dims_of(base, cur_pm, mod_name=mod_name)
            else:
                dims = None       # default/implicit enum base: never-guess
            val = {"k": "alias", "dims": dims, "base": None}
            # W19 item 3 (ruled): register every enum MEMBER name -> the
            # enum's base width, scoped AND bare.
            _ew = None
            if dims:
                _ew = 1
                for _d in dims:
                    try:
                        _ew *= int(_d)
                    except Exception:
                        _ew = None
                        break
            if _ew and _ew >= 1:
                _scope = mod_name
                if _scope == "<packages>":
                    _hn = ((mod_json.get("header") or {}).get("name")) or {}
                    _hn = _hn.get("text") or _hn.get("valueText") or ""
                    if _hn:
                        _scope = _hn
                _tab = fo4_state._ENUM_MEMBER_W
                for _m in ty.get("members", []) or []:
                    if not isinstance(_m, dict) or _m.get("kind") != "Declarator":
                        continue
                    _mn = ((_m.get("name") or {}).get("text")) or ""
                    if not _mn:
                        continue
                    _sk = f"{_scope}.{_mn}"
                    _sold = _tab.get(_sk)
                    if _sold is None:
                        _tab[_sk] = _ew
                    elif _sold != _ew:
                        _tab[_sk] = "__CONFLICT__"
                    _old = _tab.get(_mn)
                    if _old is None:
                        _tab[_mn] = _ew
                    elif _old != _ew:
                        _tab[_mn] = "__CONFLICT__"
        elif k == "NamedType":
            base_nm = _r3_type_name(ty)
            if base_nm and _is_unqual_named_type(ty) and cur_types and base_nm in cur_types:
                base_nm = cur_types[base_nm]
            val = {"k": "alias", "dims": _r3_dims_of(ty, cur_pm, mod_name=mod_name),
                   "base": base_nm}
        elif k in _R3_ATOM_DIMS:
            val = {"k": "alias", "dims": _R3_ATOM_DIMS[k], "base": None}
        else:
            val = {"k": "alias", "dims": _r3_dims_of(ty, cur_pm, mod_name=mod_name), "base": None}
        if tupd:
            val["upd"] = tupd
        old = types.get(store_key)
        if old is not None and old != val:
            if (blk_id > 0 or store_key == name) and _entry_has_none_dims(old) and not _entry_has_none_dims(val):
                types[store_key] = val
            elif _entry_has_none_dims(val) and not _entry_has_none_dims(old):
                pass
            else:
                types[store_key] = {"k": "conflict"}       # same-scope redefinition
        elif old is None:
            types[store_key] = val
        if blk_id > 0 and not is_synth and name not in _top_types:
            flat_old = types.get(name)
            if flat_old is None:
                types[name] = val
            elif not _r3_types_equiv(flat_old, val, types, pkg_types):
                if _entry_has_none_dims(flat_old) and not _entry_has_none_dims(val):
                    types[name] = val
                elif _entry_has_none_dims(val) and not _entry_has_none_dims(flat_old):
                    pass
                else:
                    types[name] = {"k": "conflict"}
        if cur_types is not None and not is_synth:
            cur_types[name] = store_key

    # Fixed-point pass for top-level typedefs and params (supports $bits(tt)).
    for _ in range(max(3, len(_pend) + len(_top_tds) + 1)):
        moved = False
        for tn, ty, tupd in _top_tds:
            prev = types.get(tn)
            register_type(tn, ty, tupd, cur_pm=pm2, cur_types=_top_types, blk_id=0)
            if types.get(tn) != prev:
                moved = True
        for nm, init, pd_ty in _pend:
            if nm in pm2:
                continue
            rw_init = _subst_bits_in_expr(
                init, pm2, _top_types, types, pkg_types, mod_name=mod_name
            )
            txt = _r3_expr_text(rw_init)
            v = _r3_eval(txt, pm2)
            if v is None and rw_init is not init:
                v = _eval_const_int(rw_init, pm2)
            if isinstance(v, int) and not isinstance(v, bool):
                tv = _apply_param_decl_type(v, pd_ty, pm2)
                rv = tv if tv is not None else v
                pm2[nm] = rv
                _derived[nm] = rv
                moved = True
        if not moved:
            break

    def _apply_nested_scope_decls(cur_pm, cur_types, items, blk_id):
        imp_vals = _resolve_pkg_import_params(items)
        imp_shadow = set()
        local_pds = []
        local_tds = []
        own_names = set()
        for it in (items or ()):
            if not isinstance(it, synth_ir.AST_NODE_TYPES):
                continue
            ik = it.get("kind", "")
            if ik == "PackageImportDeclaration":
                imp_shadow.update(_collect_pkg_import_names(it))
                continue
            if ik == "TypedefDeclaration":
                tn = ((it.get("name") or {}).get("text")) or ""
                if tn and isinstance(it.get("type"), synth_ir.AST_NODE_TYPES):
                    local_tds.append((tn, it.get("type"), len(it.get("dimensions") or [])))
                continue
            pd = it.get("parameter") if ik == "ParameterDeclarationStatement" else it
            if isinstance(pd, dict) and pd.get("kind") == "ParameterDeclaration":
                pd_ty = pd.get("type")
                for d in (pd.get("declarators") or ()):
                    if not isinstance(d, synth_ir.AST_NODE_TYPES):
                        continue
                    nm = ((d.get("name") or {}).get("text")) or ""
                    if not nm:
                        continue
                    own_names.add(nm)
                    init = d.get("initializer")
                    if isinstance(init, dict) and init.get("kind") == "EqualsValueClause":
                        init = init.get("expr")
                    if isinstance(init, synth_ir.AST_NODE_TYPES):
                        local_pds.append((nm, init, pd_ty))
        if not imp_vals and not imp_shadow and not local_pds and not local_tds:
            return cur_pm, cur_types, {}
        loc_pm = (_strip_shadow(cur_pm, imp_shadow) or {}) if imp_shadow else dict(cur_pm)
        loc_pm.update(imp_vals)
        for nm in own_names:
            loc_pm.pop(nm, None)
        loc_types = dict(cur_types) if cur_types else {}
        for tn, _ty, _tupd in local_tds:
            loc_pm.pop(f"__bits__{tn}", None)
        for tn, sk in loc_types.items():
            if sk != tn:
                loc_pm.pop(f"__bits__{tn}", None)
        loc_derived = {}
        for _ in range(max(3, len(local_pds) + len(local_tds) + 1)):
            moved = False
            for tn, ty, tupd in local_tds:
                sk = f"<blk#{blk_id}:{tn}>"
                prev = types.get(sk)
                register_type(tn, ty, tupd, cur_pm=loc_pm, cur_types=loc_types, blk_id=blk_id)
                if types.get(sk) != prev:
                    moved = True
            for nm, init, pd_ty in local_pds:
                if nm in loc_derived:
                    continue
                rw_init = _subst_bits_in_expr(
                    init, loc_pm, loc_types, types, pkg_types,
                    mod_decls=fo4_state._R3_DECL.get(mod_name), mod_name=mod_name,
                )
                v = _r3_eval(_r3_expr_text(rw_init), loc_pm)
                if v is None:
                    v = _eval_const_int(rw_init, loc_pm)
                if isinstance(v, int) and not isinstance(v, bool):
                    tv = _apply_param_decl_type(v, pd_ty, loc_pm)
                    rv = tv if tv is not None else v
                    loc_pm[nm] = rv
                    loc_derived[nm] = rv
                    moved = True
            if not moved:
                break
        return loc_pm, loc_types, loc_derived

    def _merge_nested_derived(loc_der):
        for _dk, _dv in loc_der.items():
            if _dk in pm2 or _dk in _derived_conflict:
                continue
            if _dk in _derived and _derived[_dk] != _dv:
                _derived_conflict.add(_dk)
                _derived.pop(_dk, None)
            else:
                _derived[_dk] = _dv

    blk_seq = [0]

    def walk(n, cur_pm=None, cur_types=None, blk_id=0):
        if cur_pm is None:
            cur_pm = pm2
        if cur_types is None:
            cur_types = _top_types
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            k = n.get("kind", "")
            if k == "LoopGenerate":
                _gv, _ginit, _gbnd, _gcmp, _gstep, _greason = _extract_genvar_bounds(
                    n, cur_pm, record_census=False
                )
                if (_gv is not None and _ginit is not None and _gbnd is not None
                        and _gcmp is not None and _gstep is not None and _greason is None):
                    _gvals = []
                    _gi = _ginit
                    _gn = 0
                    while _gn < fo4_state._UNROLL_CAP and _loop_continues(_gi, _gbnd, _gcmp):
                        _gvals.append(_gi)
                        _gi += _gstep
                        _gn += 1
                    if len(_gvals) > 64:
                        _gvals = [_gvals[0], _gvals[-1]]
                    if _gvals and isinstance(n.get("block"), synth_ir.AST_NODE_TYPES):
                        for _iv in _gvals:
                            _gpm = dict(cur_pm)
                            _gpm[_gv] = _iv
                            walk(n["block"], _gpm, cur_types, blk_id)
                        return
            if k == "GenerateBlock":
                blk_seq[0] += 1
                sub_bid = blk_seq[0]
                loc_pm, loc_types, loc_der = _apply_nested_scope_decls(
                    cur_pm, cur_types, n.get("members"), sub_bid
                )
                _merge_nested_derived(loc_der)
                for v in n.values():
                    if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                        walk(v, loc_pm, loc_types, sub_bid)
                return
            if k == "SequentialBlockStatement":
                blk_seq[0] += 1
                sub_bid = blk_seq[0]
                loc_pm, loc_types, loc_der = _apply_nested_scope_decls(
                    cur_pm, cur_types, n.get("items"), sub_bid
                )
                _merge_nested_derived(loc_der)
                for v in n.values():
                    if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                        walk(v, loc_pm, loc_types, sub_bid)
                return
            if k in ("FunctionDeclaration", "TaskDeclaration"):
                blk_seq[0] += 1
                sub_bid = blk_seq[0]
                loc_pm, loc_types, loc_der = _apply_nested_scope_decls(
                    cur_pm, cur_types, n.get("items"), sub_bid
                )
                _merge_nested_derived(loc_der)
                for fk, fv in n.items():
                    if isinstance(fv, synth_ir.AST_CONTAINER_TYPES):
                        if fk == "items":
                            walk(fv, loc_pm, loc_types, sub_bid)
                        else:
                            walk(fv, cur_pm, cur_types, blk_id)
                return
            if k in ("DataDeclaration", "NetDeclaration",
                     "StructUnionMember", "PortDeclaration"):
                ty = n.get("type")
                if k == "PortDeclaration":
                    ty = (n.get("header") or {}).get("dataType")
                first = ""
                for dcl in n.get("declarators", []) or []:
                    nm = ((dcl.get("name") or {}).get("text")) or ""
                    if nm:
                        first = nm
                        break
                _ef = [False]
                dims, tname = typeref(
                    ty, "%s.%s" % (mod_name, first), _ef,
                    cur_pm=cur_pm, cur_types=cur_types, blk_id=blk_id,
                )
                for dcl in n.get("declarators", []) or []:
                    nm = ((dcl.get("name") or {}).get("text")) or ""
                    upd = len((dcl.get("dimensions") or []))
                    if k == "StructUnionMember":
                        if nm and (dims is not None or tname is not None):
                            fo4_state._R3_MEMBER.setdefault(nm, set()).add(
                                (dims, upd, tname, mod_name))
                            if _ef[0]:
                                fo4_state._R3_EXPRDIM[(mod_name, nm)] = True
                    else:
                        record_decl(nm, dims, upd, tname, _ef[0])
            elif k in ("ImplicitAnsiPort", "FunctionPort"):
                hdr = n.get("header") or {}
                _ef = [False]
                dims, tname = typeref(
                    n.get("dataType") or hdr.get("dataType"), mod_name, _ef,
                    cur_pm=cur_pm, cur_types=cur_types, blk_id=blk_id,
                )
                dcl = n.get("declarator") or {}
                nm = ((dcl.get("name") or {}).get("text")) or ""
                upd = len((dcl.get("dimensions") or []))
                record_decl(nm, dims, upd, tname, _ef[0])
            elif k == "AnsiPortList":
                prev_ty = None
                for port in n.get("ports", []) or []:
                    if not isinstance(port, synth_ir.AST_NODE_TYPES):
                        continue
                    pk = port.get("kind", "")
                    if pk == "Comma":
                        continue
                    if pk == "ImplicitAnsiPort":
                        hdr = port.get("header") or {}
                        if hdr.get("kind") == "InterfacePortHeader":
                            prev_ty = None
                            walk(port, cur_pm, cur_types, blk_id)
                            continue
                        orig_ty = port.get("dataType") or hdr.get("dataType")
                        has_dir = bool(get_text_safe(hdr.get("direction")))
                        has_net = bool(get_text_safe(hdr.get("netType")))
                        has_var = bool(get_text_safe(hdr.get("varKeyword")))
                        is_implicit = (isinstance(orig_ty, synth_ir.AST_NODE_TYPES)
                                       and orig_ty.get("kind") == "ImplicitType")
                        has_implicit_qual = (is_implicit
                                             and bool(orig_ty.get("dimensions")
                                                      or orig_ty.get("signing")))
                        if (is_implicit and not has_dir and not has_net and not has_var
                                and not has_implicit_qual and prev_ty is not None):
                            ty = prev_ty
                            inherited = True
                        else:
                            ty = orig_ty
                            inherited = False
                            if orig_ty is not None and (
                                    not is_implicit or has_dir or has_net or has_var
                                    or has_implicit_qual):
                                prev_ty = orig_ty
                            else:
                                prev_ty = None
                        _ef = [False]
                        dims, tname = typeref(
                            ty, mod_name, _ef,
                            cur_pm=cur_pm, cur_types=cur_types, blk_id=blk_id,
                        )
                        dcl = port.get("declarator") or {}
                        nm = ((dcl.get("name") or {}).get("text")) or ""
                        upd = len((dcl.get("dimensions") or []))
                        record_decl(nm, dims, upd, tname, _ef[0])
                        if not inherited and isinstance(orig_ty, synth_ir.AST_NODE_TYPES):
                            walk(orig_ty, cur_pm, cur_types, blk_id)
                    elif pk in ("ExplicitAnsiPort", "InterfacePort"):
                        prev_ty = None
                        walk(port, cur_pm, cur_types, blk_id)
                    else:
                        walk(port, cur_pm, cur_types, blk_id)
                return
            elif k == "TypedefDeclaration":
                _tn = ((n.get("name") or {}).get("text")) or ""
                _already = (
                    (blk_id > 0 and f"<blk#{blk_id}:{_tn}>" in types)
                    or (blk_id == 0 and _tn in _top_types)
                )
                if not _already:
                    register_type(_tn,
                                  n.get("type"),
                                  len(n.get("dimensions") or []),
                                  cur_pm=cur_pm, cur_types=cur_types, blk_id=blk_id)
            for v in n.values():
                if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    walk(v, cur_pm, cur_types, blk_id)
        elif isinstance(n, list):
            for it in n:
                walk(it, cur_pm, cur_types, blk_id)
    walk(mod_json, pm2, _top_types, 0)
    acc = fo4_state._R3_PARAMS.setdefault(mod_name, {})
    acc.update(pmap or {})
    acc.update(_derived)


def parse_module_interface(mod_json, port_dict, inst_list):
    """Extract a module's interface from its AST JSON: fills `port_dict`
    (port name -> "input"/"output"/"inout") from the ANSI port list, and
    appends to `inst_list` one dict per child instantiation ({name, type,
    connections (NAMED connections only -- positional are not captured; see
    code-review M5), in_generate flag}). PARAMETER-AGNOSTIC: instances inside
    every generate arm are listed regardless of selection (composition-side
    guards -- _SITE_OCC stubs, M3 recursion guard -- handle liveness).
    Mutates its out-params; returns None."""
    header = mod_json.get("header", {})
    ports = header.get("ports", {})
    if isinstance(ports, synth_ir.AST_NODE_TYPES) and ports.get("kind") == "AnsiPortList":
        prev_dir = None
        for port in ports.get("ports", []):
            if isinstance(port, synth_ir.AST_NODE_TYPES) and port.get("kind") in ["ImplicitAnsiPort", "ExplicitAnsiPort", "InterfacePort"]:
                pk = port.get("kind")
                port_header = port.get("header", {})
                raw_dir = get_text_safe(port_header.get("direction"))
                if pk == "InterfacePort" or port_header.get("kind") == "InterfacePortHeader":
                    direction = "inout"
                    prev_dir = None
                elif raw_dir:
                    direction = raw_dir
                    prev_dir = raw_dir
                elif pk == "ImplicitAnsiPort" and prev_dir is not None:
                    direction = prev_dir
                else:
                    direction = "inout"
                    prev_dir = None
                decl = port.get("declarator", {})
                name = get_text_safe(decl.get("name"))
                if name: port_dict[name] = direction

    def _walk_gen_branch(blk, kind_tag, lbl, ord_val, arm_idx, in_gen, gen_shadow, gen_path):
        sub_gp = gen_path + ((kind_tag, lbl, ord_val, arm_idx),)
        if isinstance(blk, dict) and blk.get("kind") == "GenerateBlock":
            _gb_mems = blk.get("members")
            _gb_sh = gen_shadow
            if isinstance(_gb_mems, list):
                _add_sh = _gen_direct_decl_names(_gb_mems) | {nm for nm, _ in _w31_scope_lps(_gb_mems)}
                if _add_sh:
                    _gb_sh = _gb_sh | _add_sh
            walk_members(_gb_mems, in_gen, _gb_sh, sub_gp)
        elif blk is not None:
            walk_members([blk], in_gen, gen_shadow, sub_gp)

    def walk_members(members, in_gen=False, gen_shadow=frozenset(), gen_path=(), ord_ref=None):
        if ord_ref is None:
            ord_ref = [0]
        if not isinstance(members, list):
            return
        for item in members:
            if isinstance(item, synth_ir.AST_NODE_TYPES) and item.get("kind") in (
                "LoopGenerate", "IfGenerate", "CaseGenerate", "GenerateBlock",
            ):
                ord_ref[0] += 1
                walk_body(item, in_gen, gen_shadow, gen_path, ord_ref, arm_ref=[0])
            else:
                walk_body(item, in_gen, gen_shadow, gen_path, ord_ref, arm_ref=None)

    def walk_body(node, in_gen=False, gen_shadow=frozenset(), gen_path=(), ord_ref=None, arm_ref=None):
        if ord_ref is None:
            ord_ref = [0]
        if isinstance(node, synth_ir.AST_NODE_TYPES):
            kind = node.get("kind", "")
            # Track generate-construct ancestry: instances under a loop/if/case
            # generate are composed LAZILY (deferred to first trace touch, see
            # fo4_state._LAZY_SITES). Bare `generate ... endgenerate` regions without a
            # conditional/loop construct stay eager (slang treats them as
            # transparent; so did the pre-descent baseline), sharing the enclosing
            # scope's construct ordinal counter per IEEE 1800-2017 section 27.6.
            if kind == "GenerateRegion":
                walk_members(node.get("members"), in_gen, gen_shadow, gen_path, ord_ref)
                return
            if kind == "LoopGenerate":
                _gv = get_text_safe(node.get("identifier"))
                _lg_sh = (gen_shadow | {_gv}) if _gv else gen_shadow
                _blk = node.get("block")
                _walk_gen_branch(_blk, "arr", _genblock_label(_blk), ord_ref[0], 0, True, _lg_sh, gen_path)
                return
            if kind == "IfGenerate":
                if arm_ref is None:
                    arm_ref = [0]
                _blk = node.get("block")
                if isinstance(_blk, synth_ir.AST_NODE_TYPES):
                    if _blk.get("kind") in ("IfGenerate", "CaseGenerate"):
                        walk_body(_blk, True, gen_shadow, gen_path, ord_ref, arm_ref)
                    else:
                        _aidx = arm_ref[0]
                        arm_ref[0] += 1
                        _walk_gen_branch(_blk, "blk", _genblock_label(_blk), ord_ref[0], _aidx, True, gen_shadow, gen_path)
                _ec = node.get("elseClause")
                if isinstance(_ec, synth_ir.AST_NODE_TYPES):
                    _inner = _ec.get("clause") if _ec.get("kind") == "ElseClause" else _ec
                    if isinstance(_inner, synth_ir.AST_NODE_TYPES):
                        if _inner.get("kind") in ("IfGenerate", "CaseGenerate"):
                            walk_body(_inner, True, gen_shadow, gen_path, ord_ref, arm_ref)
                        else:
                            _aidx = arm_ref[0]
                            arm_ref[0] += 1
                            _walk_gen_branch(_inner, "blk", _genblock_label(_inner), ord_ref[0], _aidx, True, gen_shadow, gen_path)
                return
            if kind == "CaseGenerate":
                if arm_ref is None:
                    arm_ref = [0]
                _cg_items = [it for it in (node.get("items") or ()) if isinstance(it, synth_ir.AST_NODE_TYPES)]
                _ordered_items = (
                    [it for it in _cg_items if it.get("kind") != "DefaultCaseItem"]
                    + [it for it in _cg_items if it.get("kind") == "DefaultCaseItem"]
                )
                for _it in _ordered_items:
                    _cl = _it.get("clause") or _it.get("block") or _it.get("statement")
                    if isinstance(_cl, synth_ir.AST_NODE_TYPES):
                        if _cl.get("kind") in ("IfGenerate", "CaseGenerate"):
                            walk_body(_cl, True, gen_shadow, gen_path, ord_ref, arm_ref)
                        else:
                            _aidx = arm_ref[0]
                            arm_ref[0] += 1
                            _walk_gen_branch(_cl, "blk", _genblock_label(_cl), ord_ref[0], _aidx, True, gen_shadow, gen_path)
                return
            if kind == "GenerateBlock":
                _gb_mems = node.get("members")
                _gb_sh = gen_shadow
                if isinstance(_gb_mems, list):
                    _add_sh = _gen_direct_decl_names(_gb_mems) | {nm for nm, _ in _w31_scope_lps(_gb_mems)}
                    if _add_sh:
                        _gb_sh = _gb_sh | _add_sh
                _sub_gp = gen_path + (("blk", _genblock_label(node), ord_ref[0], 0),)
                walk_members(_gb_mems, in_gen, _gb_sh, _sub_gp)
                return
            if kind == "PortDeclaration":
                d_tok = node.get("header", {}).get("direction", {})
                c_dir = get_text_safe(d_tok) or "inout"
                for decl in node.get("declarators", []):
                    name = get_text_safe(decl.get("name"))
                    if name: port_dict[name] = c_dir

            elif kind == "HierarchyInstantiation":
                type_node = node.get("type", {})
                mod_type = get_base_name(type_node)

                for inst in node.get("instances", []):
                    inst_name = get_text_safe(inst.get("name"))
                    if not inst_name: inst_name = get_text_safe(inst.get("decl", {}).get("name"))

                    connections = []
                    has_wildcard = False

                    _conn_pos = 0
                    for conn in inst.get("connections", []):
                        if conn.get("kind") == "Comma":
                            continue   # separator token entry, not a connection
                        if conn.get("kind") == "WildcardPortConnection":
                            has_wildcard = True
                            continue
                        port_name = get_text_safe(conn.get("name"))
                        expr = conn.get("expr")
                        if not expr and (
                            conn.get("kind") == "ImplicitNamedPortConnection"
                            or (conn.get("kind") == "NamedPortConnection"
                                and port_name and "openParen" not in conn)
                        ):
                            expr = {"kind": "IdentifierName", "identifier": {"text": port_name}}
                        if port_name and expr:
                            connections.append({"port": port_name, "expr": expr})
                        elif (not port_name and expr
                                and conn.get("kind") == "OrderedPortConnection"):
                            # M5 (W2-C3): POSITIONAL connection -- the port
                            # name is unknowable here (the child's declaration
                            # isn't in this module's JSON); capture the
                            # position so the composition side (which holds
                            # child_ports in declaration order) aligns it by
                            # index instead of silently dropping it.
                            connections.append({"port": "", "pos": _conn_pos,
                                                "expr": expr})
                        _conn_pos += 1

                    if inst_name and mod_type:
                        inst_list.append({
                            "name": inst_name,
                            "type": mod_type,
                            "connections": connections,
                            "has_wildcard": has_wildcard,
                            "in_generate": in_gen,
                            "gen_shadow": gen_shadow,
                            "gen_path": gen_path,
                        })
            for v in node.values(): walk_body(v, in_gen, gen_shadow, gen_path, ord_ref, arm_ref)
        elif isinstance(node, list):
            for i in node: walk_body(i, in_gen, gen_shadow, gen_path, ord_ref, arm_ref)

    walk_members(mod_json.get("members", []))


# ---------------------------------------------------------
# Timing Calculation Engine
# ---------------------------------------------------------
# absolute_path -> bit_width; cleared per main() run.


# SCANCACHE (ledger 50.54): (body, name) -> symbol; same lifetime.


# beta2 width channel: instance path -> deep-found psig body, for sites whose
# regular elaborator_body is None (generate-nested / lazy-deferred chains).
# Consulted ONLY by get_bit_width_from_elaborator (read-only type queries);
# _is_parameter_name / connection mapping / elab_inst_map are untouched, so
# the blast radius is exactly the width probe. Without it, every signal
# under a deferred chain probes width 1 and reduction stages degenerate to
# Wire 0 (the real-design `(|u_or.in_trans[0])` op='Wire' lines: a NumIn=100
# reduction billed at ZERO cost).
