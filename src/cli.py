import sys
import os
import gc
import glob
import hashlib
import json
import time
import logging
import tempfile
import traceback
import shlex
import threading
import cProfile
import pstats
import argparse
import statistics
import ast_extract
import cache_contract
import cache_store
import delay_calc
import fo4_state
import hierarchy
import incremental
import knobs
import parallel_fork
import utils
from const_eval import _eval_const_int, _r3_eval, _r3_expr_text


def _load_pyslang():
    import pyslang
    return pyslang


def _pyslang_version_str():
    import importlib.metadata
    try:
        return importlib.metadata.version("pyslang")
    except Exception:
        return _load_pyslang().__version__
from knobs import (env_flag01 as _ef01, env_float_default as _env_float_default,
                   env_int_default as _env_int_default, env_raw)
from reporting import (_report_sources_summary, _w31_cover_rows,
                       _w31_gen_bound_consumed, _write_report_file)
from utils import (_build_path_records, _make_stage, _materialize_stages,
                   _print_path_block, _psig_warn_summary,
                   _psig_warn_once, export_report, get_safe, get_text_safe,
                   setup_logger, AstDepthError)
from delay_calc import (_hotspot_wrap, _operand_snippet,
                        _r3_chain, _w19_decl_leaf_blocklist,
                        calculate_tree_delay)
from hierarchy import (_build_global_param_leaves, build_hybrid_hierarchy,
                       deepfind_census_line, scancache_census_line)
from ast_extract import (extract_decl_widths, _has_loop_generate, _has_param_for_loop,
                         _int_params_of_body, _psig_of_body, _reachable_visit_key,
                         _scan_bare_ifgen, extract_function_decls, extract_param_types,
                         extract_param_values, _census_scan_wrapper_params,
                         parse_module_interface, walk_json_for_assignments)

__all__ = ['_build_arg_parser', 'main']

# LDE_TRUNC_ROOTS=1 (debug, read once, log only): every terminal's DEPTH_LIMIT
# truncation count as one [TRUNC-ROOTS] line -- the W30 gate's F4 scope
# (ledger 50.36) -- and the terminals whose walk had a guard-crossing memo
# hit as one [GUARD-ROOTS] line. Never in json / csv / rpt.
_TRUNC_ROOTS_ON = _ef01("LDE_TRUNC_ROOTS", "TRUNC-ROOTS", "off")


def _flist_resolve(p, base):
    """Resolve a filelist token to a path: CWD-relative first (matching standard
    EDA tool behavior), then filelist-relative; if neither exists, return the
    CWD-relative abspath so the caller's readSource raises and the LOUD guard
    reports it (never silently drop a source)."""
    p = os.path.expandvars(os.path.expanduser(p))
    if os.path.isabs(p):
        return p
    if os.path.exists(p):
        return os.path.abspath(p)
    alt = os.path.join(base, p)
    if os.path.exists(alt):
        return os.path.abspath(alt)
    return os.path.abspath(p)


# M9: known options that TAKE an argument but have no estimator meaning --
# swallow option+argument WITH a named warning so the argument can never be
# misread as a source file.
_FLIST_ARG_OPTS = frozenset({"-timescale"})


def _flist_collect(fpath, incdirs, defines, sources, seen, logger=None, ylib_dirs=None):
    """Parse a Verilog command-file (.f): +incdir+ (one or many '+'-joined
    dirs), +define+, -y <dir>, -v <file>, nested -f/-F <file>, '//' and '#'
    comments, quoted paths (shlex), blank lines, and one-or-many tokens per
    line. Appends to incdirs/defines/sources in file order; recurses nested
    filelists once per path (seen-guarded). M9 (fail-loud): an unparseable
    line raises; unrecognized options are dropped WITH a named WARNING (never
    silently); known argument-taking options consume their argument. No
    pyslang here -- pure text."""
    _log = logger or logging.getLogger(__name__)
    fpath = os.path.abspath(fpath)
    if fpath in seen:
        return
    seen.add(fpath)
    base = os.path.dirname(fpath)
    toks = []
    with open(fpath) as fh:
        for _ln, raw in enumerate(fh, 1):
            line = raw.split("//", 1)[0]   # legacy '//' comments, anywhere on the line
            try:
                # shlex: '#' comments + quoted paths with spaces (M9)
                toks.extend(shlex.split(line, comments=True, posix=True))
            except ValueError as _e:       # e.g. unbalanced quote -- fail loud
                raise RuntimeError(f"[flist] unparseable line {fpath}:{_ln}: "
                                   f"{raw.rstrip()!r} ({_e})")
    i, n = 0, len(toks)
    while i < n:
        t = os.path.expandvars(os.path.expanduser(toks[i]))
        if t.startswith("+incdir+"):
            for d in t[len("+incdir+"):].split("+"):
                if d:
                    incdirs.append(_flist_resolve(d, base))
        elif t.startswith("+define+"):
            for dfn in t[len("+define+"):].split("+"):
                if dfn:
                    defines.append(dfn)
        elif t in ("-f", "-F") and i + 1 < n:
            _flist_collect(_flist_resolve(toks[i + 1], base),
                           incdirs, defines, sources, seen, logger,
                           ylib_dirs=ylib_dirs)
            i += 1
        elif t == "-y" and i + 1 < n:
            yd = _flist_resolve(toks[i + 1], base)
            incdirs.append(yd)
            if ylib_dirs is not None:
                ylib_dirs.append(yd)
            i += 1
        elif t == "-v" and i + 1 < n:
            sources.append(_flist_resolve(toks[i + 1], base)); i += 1
        elif t in _FLIST_ARG_OPTS and i + 1 < n:
            _log.warning("[flist] dropped option with argument: %s %s", t, toks[i + 1])
            i += 1
        elif t.startswith("+") or t.startswith("-"):
            # other plusarg / option -- not a source; dropped, never silently (M9)
            _log.warning("[flist] dropped unrecognized option: %s", t)
        else:
            sources.append(_flist_resolve(t, base))
        i += 1


def _build_single_unit_tree(filelists, cli_incdirs, cli_defines,
                            cli_sources, mock_file, logger):
    """env-compat (2026-07): the venv-rebuilt pyslang command-line API cannot do
    filelist-expansion + --single-unit together (parseCommandLine is str-only;
    str-form -f goes through processCommandFiles which is always MULTI-unit, so
    per-file `include macros don't persist across files -> "unknown macro
    `MY_FF"). Build the ONE translation unit PROGRAMMATICALLY instead:
    SourceManager + readSource -> SourceBuffers -> SyntaxTree.fromBuffers (single
    unit -> cross-file `include macros persist, exactly like a working
    --single-unit command line). Returns (tree, sm, n_buffers).

    W15 (autobind): parse stage split from the compile stage so the CP1 syntax
    sentinel scan can run on the tree BEFORE the one-and-only elaboration
    (compiling first would elaborate the bare top just to throw it away).

    LOUD by design (never silent-skip; dropping RTL under-counts): raises on any
    read failure, a null tree, or any ERROR-severity parse diagnostic
    (structured codes, B1). `filelists` may be one path or a list (B2: EVERY
    -f/-F on the command line is loaded, in order)."""
    pyslang = _load_pyslang()
    from pyslang.syntax import SyntaxTree
    incdirs = list(cli_incdirs)
    defines = list(cli_defines)
    sources = list(cli_sources)
    if isinstance(filelists, (str, os.PathLike)):
        filelists = [filelists]
    _flseen = set()
    for _fl in filelists:
        logger.info("[env-compat] loading filelist: %s", _fl)
        _flist_collect(_fl, incdirs, defines, sources, _flseen, logger)
    if mock_file:
        sources.insert(0, os.path.abspath(mock_file))   # estimator macro_defines, unit-first
    _seen = set()
    incdirs = [d for d in incdirs if not (d in _seen or _seen.add(d))]  # de-dup, keep order

    sm = pyslang.SourceManager()
    for d in incdirs:
        sm.addUserDirectories(d)                          # ONE str per call

    bufs, failed = [], []
    for p in sources:
        try:
            bufs.append(sm.readSource(p, None))           # the SourceBuffer IS the item
        except Exception as e:
            failed.append((p, repr(e)))
    logger.info("[env-compat] programmatic single-unit build: %d source(s), "
                "%d incdir(s), %d define(s), %d read-failure(s)",
                len(sources), len(incdirs), len(defines), len(failed))
    if failed:
        raise RuntimeError("[env-compat] %d source file(s) failed to read -- "
                           "dropping RTL under-counts, refusing. First offenders: %r"
                           % (len(failed), failed[:20]))
    if not bufs:
        raise RuntimeError("[env-compat] no source buffers collected from " + str(filelists))

    bag = pyslang.Bag()
    if defines:
        po = pyslang.parsing.PreprocessorOptions()
        po.predefines = list(defines)
        bag = pyslang.Bag([po])
    tree = SyntaxTree.fromBuffers(bufs, sm, bag)
    if tree is None:
        raise RuntimeError("[env-compat] SyntaxTree.fromBuffers returned None")

    # B1 parse gate (structured codes, NOT rendered-English matching): any
    # ERROR-severity parse diagnostic refuses the run. UnknownDirective (a
    # macro used before/without its `define) adds the macro-scope hint that
    # the old substring guard existed for.
    _pd = list(tree.diagnostics)
    _perrs = [dg for dg in _pd if dg.isError()]
    if _perrs:
        de = pyslang.DiagnosticEngine(sm)
        _hint = ""
        _lines = []
        for dg in _perrs[:50]:
            if hasattr(pyslang, "Diags") and dg.code == pyslang.Diags.UnknownDirective:
                _hint = ("\n[env-compat] UnknownDirective present: a macro is used "
                         "before/without its `define -- macro scope broken or a "
                         "macro file is missing from the filelist.")
            try:
                _loc = dg.location
                _lines.append(f"  {sm.getFileName(_loc)}:{sm.getLineNumber(_loc)}: "
                              f"[{dg.code}] {de.formatMessage(dg)}")
            except Exception:
                _lines.append(f"  [{dg.code}] {de.formatMessage(dg)}")
        if len(_perrs) > 50:
            _lines.append(f"  ... {len(_perrs) - 50} more suppressed")
        raise RuntimeError("[env-compat] %d parse error(s) in the single-unit "
                           "build -- refusing (a mis-parsed source under-counts).%s\n%s"
                           % (len(_perrs), _hint, "\n".join(_lines)))
    return tree, sm, len(bufs)


def _compile_single_unit_tree(tree, top, logger):
    """Compile stage of the programmatic single-unit build: root the
    compilation at `top` (which under autobind is the EFFECTIVE top, i.e. the
    auto-selected parent) and fail loud on an unresolved top."""
    pyslang = _load_pyslang()
    copts = pyslang.ast.CompilationOptions()
    if top:
        copts.topModules = {top}                          # match command-line --top
    comp = pyslang.ast.Compilation(pyslang.Bag([copts]))
    comp.addSyntaxTree(tree)

    if top:
        _tops = [x.name for x in comp.getRoot().topInstances]
        if top not in _tops:
            raise RuntimeError("[env-compat] --top '%s' not among resolved top "
                               "instances %r after single-unit build" % (top, _tops[:20]))
    return comp


def _build_single_unit_compilation(filelists, cli_incdirs, cli_defines,
                                   cli_sources, mock_file, top, logger):
    """Back-compat wrapper (selftest_single_unit.py and any external caller):
    parse stage + compile stage in one call, exactly the pre-W15 behavior.
    Returns (comp, sm, n_buffers). Does NOT autobind -- the autobind decision
    lives in the main() flow, which calls the two stages separately."""
    tree, sm, nbuf = _build_single_unit_tree(filelists, cli_incdirs, cli_defines,
                                             cli_sources, mock_file, logger)
    comp = _compile_single_unit_tree(tree, top, logger)
    return comp, sm, nbuf


def _fail_on_error_diags(comp, sm, phase, closure_files=None, cone_top=None,
                         logger=None):
    """B1 (fail-loud): run every compilation diagnostic (parse + semantic /
    elaboration) through a DiagnosticEngine; if ANY error-severity diagnostic
    exists, print each one to stderr (file:line [code] message) and exit
    non-zero -- a broken compilation silently under-counts (dropped logic,
    blackboxed modules). Clean input (0 errors) prints nothing, so behavior on
    clean designs is unchanged (warnings, as before, are not rendered).

    W15-C4 (ruled: Reachability-Scoped Diagnostics, supersedes the CP3
    constant): with `closure_files` given (autobind mode), an error is fatal
    only if its source file belongs to the analysis cone's file closure OR its
    file cannot be mapped (conservative). Errors outside the closure belong to
    sibling cones the analysis never touches (e.g. external simulation models
    absent from a synthesis filelist by design) -- they are reported in
    FULL as a LOUD WARN and the run proceeds. With closure_files=None (bare
    top = compilation root) every error is fatal, byte-equivalent to the
    pre-C4 gate."""
    dl = list(comp.getAllDiagnostics())
    errs = [dg for dg in dl if dg.isError()]
    if not errs:
        return
    pyslang = _load_pyslang()
    de = pyslang.DiagnosticEngine(sm) if sm is not None else None

    def _render(dg):
        try:
            loc = dg.location
            return (f"{sm.getFileName(loc)}:{sm.getLineNumber(loc)}: "
                    f"[{dg.code}] {de.formatMessage(dg)}")
        except Exception:
            return f"[{dg.code}]"

    if closure_files is not None:
        fatal, outside = [], []
        for dg in errs:
            try:
                _f = sm.getFileName(dg.location)
            except Exception:
                _f = None
            if _f and _f not in closure_files:
                outside.append(dg)
            else:
                # in-closure OR unmappable location: fatal (conservative)
                fatal.append(dg)
        if outside:
            logger.warning(f"[compile] {len(outside)} diagnostic(s) outside "
                           f"analysis cone of '{cone_top}' (modules not "
                           f"analyzed; non-fatal):")
            for dg in outside:
                logger.warning(f"[compile]   {_render(dg)}")
        if not fatal:
            return
        errs = fatal
    sys.stderr.write(f"[{phase}] {len(errs)} error diagnostic(s) -- refusing to "
                     f"produce a report from a broken compilation (dropped/"
                     f"mis-parsed logic under-counts):\n")
    for dg in errs[:100]:
        try:
            loc = dg.location
            sys.stderr.write(f"  {sm.getFileName(loc)}:{sm.getLineNumber(loc)}: "
                             f"[{dg.code}] {de.formatMessage(dg)}\n")
        except Exception:
            sys.stderr.write(f"  [{dg.code}]\n")
    if len(errs) > 100:
        sys.stderr.write(f"  ... {len(errs) - 100} more suppressed\n")
    sys.stderr.flush()
    sys.exit(1)


# ---------------------------------------------------------------------------
# W15: Auto-Parent Binding (docs/AUTOBIND_PLAN.md, operator-approved).
#
# UX iron law: the user only ever gives --top + -f. Modules whose type
# parameters are declared with the 1-bit placeholder default
# (`parameter type X = logic`) cannot be analyzed bare -- production binding
# lives at the parent's instantiation site. CP1 (ruled): detection is a
# SYNTAX-level sentinel scan (no bare elaboration); only on trigger do we do
# a SINGLE parent-rooted elaboration and lock analysis onto the target
# instance subtree. All [bind] messages go through the logger (CP2) -- the
# report body is never polluted.
# ---------------------------------------------------------------------------

# (W15-C4: the CP3 _AUTOBIND_STRICT_DIAGS constant was removed -- superseded
# by Reachability-Scoped Diagnostics; see _fail_on_error_diags and
# _b1_closure_files.)


def _b1_closure_files(target_inst, sm):
    """W15-C4 (Reachability-Scoped Diagnostics): the source-file closure of
    the analysis cone -- every file contributing ANY symbol location in the
    --top instance subtree: module definition sites, body members (which
    attributes `include'd headers by their buffer file, per ruling), selected
    generate scopes. Dedup mirrors _collect_reachable (definition + complete
    param binding via _reachable_visit_key): identical instantiations
    contribute identical files. Files outside this closure define modules the
    analysis never touches."""
    files = set()
    visited = set()

    def _add_loc(sym):
        loc = getattr(sym, "location", None)
        if loc:
            try:
                _f = sm.getFileName(loc)
                if _f:
                    files.add(_f)
            except Exception:
                pass

    def _visit(sym, depth=0):
        if depth > 64 or getattr(sym, "isUninstantiated", False):
            return
        body = getattr(sym, "body", None)
        if body is not None:
            defn = getattr(body, "definition", None)
            name = getattr(defn, "name", "") if defn is not None else ""
            if defn is not None:
                _add_loc(defn)
            if name:
                _vk = _reachable_visit_key(body, name)
                if _vk is not None:
                    if _vk in visited:
                        return
                    visited.add(_vk)
            scope = body
        else:
            scope = sym          # generate scope: iterate the symbol itself
        try:
            members = list(scope)
        except TypeError:
            return
        for m in members:
            _add_loc(m)
            if (getattr(m, "body", None) is not None
                    or "Generate" in str(getattr(m, "kind", ""))):
                _visit(m, depth + 1)

    _visit(target_inst)
    return files


def _ab_iter_modules(trees):
    """Yield (name, module_syntax_node, tree) for every ModuleDeclaration in
    the given syntax trees. Native member walk (the extract_nodes pattern) --
    no JSON serialization at this level, so it is cheap enough to run
    unconditionally on every invocation."""
    for tree in trees:
        root = getattr(tree, "root", None)
        # FIFO (index cursor, not pop()): modules must yield in FILE ORDER --
        # the multi-parent rule is "take the FIRST", and a LIFO walk inverted
        # it (caught by the autobind_multiparent anchor at W15-C2).
        queue = list(getattr(root, "members", []) or [])
        qi = 0
        while qi < len(queue):
            node = queue[qi]
            qi += 1
            kind = getattr(getattr(node, "kind", None), "name", "")
            if kind == "ModuleDeclaration":
                hdr = getattr(node, "header", None)
                nm = getattr(getattr(hdr, "name", None), "valueText", "") if hdr is not None else ""
                if nm:
                    yield nm, node, tree
            queue.extend(getattr(node, "members", []) or [])


def _ab_sentinel_params(mod_node):
    """CP1 sentinel: names of `parameter type X = logic` declarations (the
    bare 1-bit placeholder, no packed dimensions) in the module HEADER's
    parameter port list. JSON cost is bounded to the header only. A type
    param with a non-trivial default (e.g. `= logic [3:0]`, `= some_struct_t`)
    is self-sufficient and does NOT count."""
    hdr = getattr(mod_node, "header", None)
    plist = getattr(hdr, "parameters", None) if hdr is not None else None
    if plist is None:
        return []
    try:
        pj = json.loads(plist.to_json())
    except Exception:
        return []
    out = []

    def _walk(n):
        if isinstance(n, dict):
            if n.get("kind") == "TypeParameterDeclaration":
                for d in n.get("declarators", []) or []:
                    if not isinstance(d, dict) or d.get("kind") != "TypeAssignment":
                        continue
                    nm = (d.get("name") or {}).get("text", "")
                    ty = ((d.get("assignment") or {}).get("type")) or {}
                    if nm and ty.get("kind") == "LogicType" and not ty.get("dimensions"):
                        out.append(nm)
                return
            for v in n.values():
                _walk(v)
        elif isinstance(n, list):
            for i in n:
                _walk(i)

    _walk(pj)
    return out


def _ab_find_hier_insts(mod_node, top):
    """Native child-walk of ONE module's syntax subtree for
    HierarchyInstantiation statements whose type is `top` (generate-nested
    included; `ifdef'd-out code never reaches the tree). Returns the syntax
    nodes so the caller can report exact file:line."""
    hits, stack = [], [mod_node]
    while stack:
        node = stack.pop()
        try:
            n = len(node)
        except TypeError:
            continue
        for i in range(n):
            try:
                ch = node[i]
            except Exception:
                continue
            if ch is None:
                continue
            kind = getattr(getattr(ch, "kind", None), "name", "")
            if kind == "HierarchyInstantiation":
                tt = getattr(getattr(ch, "type", None), "valueText", None)
                if tt is None:
                    tt = str(getattr(ch, "type", "")).strip()
                if tt == top:
                    hits.append(ch)
                continue  # do not descend into the instantiation itself
            if hasattr(ch, "__len__"):
                stack.append(ch)
    return hits


def _ab_find_parents(trees, top):
    """Syntax-level parent scan (P2: the ONLY reliable mechanism -- under a
    bare top the compilation has no elaborated parent instance, only unused
    definitions). Returns [(parent_name, file, line, n_sites)] in tree order.
    A cheap str(module) text prefilter keeps the precise child-walk off the
    ~99% of modules that never mention `top`."""
    parents = []
    for nm, node, tree in _ab_iter_modules(trees):
        if nm == top:
            continue
        try:
            if str(node).find(top) < 0:
                continue
        except Exception:
            pass
        hits = _ab_find_hier_insts(node, top)
        if not hits:
            continue
        fname, line = "?", 0
        smgr = getattr(tree, "sourceManager", None)
        sr = getattr(hits[0], "sourceRange", None)
        if smgr is not None and sr is not None:
            try:
                fname = smgr.getFileName(sr.start)
                line = smgr.getLineNumber(sr.start)
            except Exception:
                pass
        parents.append((nm, fname, line, len(hits)))
    return parents


def _ab_prepare(trees, top, logger):
    """Autobind decision point, run BEFORE the one elaboration (CP1).
    Populates fo4_state._AUTOBIND and returns the EFFECTIVE top module name to
    root the compilation at (== `top` when autobind does not trigger).

    Trigger: `top` declares >=1 sentinel type param. Then climb parents
    (E3 recursive ascent, cap 4) until a level with no sentinels:
      - 0 parents at level 0  -> WARN (ruled text) + proceed bare, B1 is the
        safety net. NEVER a hard error.
      - 0 parents mid-ascent  -> WARN + root at the highest ancestor found.
      - >1 parents / >1 sites -> take the FIRST + WARN listing all.
    """
    fo4_state._AUTOBIND = {"active": False, "top": top, "sentinels": [],
                           "chain": [], "top_mod_json": None}
    if not top:
        return top
    top_node = None
    for nm, node, _t in _ab_iter_modules(trees):
        if nm == top:
            top_node = node
            break
    if top_node is None:
        return top      # unresolved top: the compile stage fails loud as before
    sentinels = _ab_sentinel_params(top_node)
    if not sentinels:
        return top      # no placeholder type params -> current flow, zero delta
    try:
        fo4_state._AUTOBIND["top_mod_json"] = json.loads(top_node.to_json())
    except Exception as _e:
        logger.debug(f"[bind] top module JSON capture failed ({_e!r}); "
                     f"value-param diff will be skipped")
    fo4_state._AUTOBIND["sentinels"] = list(sentinels)

    chain = []          # bottom-up: [immediate parent, ..., highest ancestor]
    cur, cur_sents = top, list(sentinels)
    for _level in range(4):
        if not cur_sents:
            break
        parents = _ab_find_parents(trees, cur)
        if not parents:
            if not chain:
                logger.warning(
                    f"[bind] {len(cur_sents)} sentinel type param(s) on '{top}', "
                    f"no parent instantiation found in filelist; proceeding bare "
                    f"-- compile errors below (if any) likely stem from unbound "
                    f"struct types; add the natural parent file to the filelist")
                return top
            logger.warning(
                f"[bind] ancestor '{cur}' still has sentinel type param(s) "
                f"{cur_sents} but nothing instantiates it; rooting at highest "
                f"ancestor found ('{chain[-1][0]}')")
            break
        if len(parents) > 1:
            listing = ", ".join(f"'{p[0]}' ({p[1]}:{p[2]})" for p in parents)
            logger.warning(f"[bind] multiple parents instantiate '{cur}': "
                           f"{listing} -- using the FIRST")
        p = parents[0]
        if p[3] > 1:
            logger.warning(f"[bind] parent '{p[0]}' instantiates '{cur}' at "
                           f"{p[3]} sites -- using the FIRST elaborated instance")
        chain.append((p[0], p[1], p[2]))
        cur = p[0]
        cur_sents = []
        for nm, node, _t in _ab_iter_modules(trees):
            if nm == cur:
                cur_sents = _ab_sentinel_params(node)
                break
    else:
        if cur_sents:
            logger.warning(f"[bind] ascent cap (4) reached at '{cur}' with "
                           f"sentinel(s) {cur_sents} still unbound; rooting at "
                           f"'{chain[-1][0]}'")

    fo4_state._AUTOBIND["active"] = True
    fo4_state._AUTOBIND["chain"] = chain
    via = ""
    if len(chain) > 1:
        via = " via chain " + " -> ".join(c[0] for c in chain)
    logger.info(f"[bind] top '{top}' has {len(sentinels)} unbound type "
                f"param(s) ({', '.join(sentinels)}); auto-rooted under parent "
                f"'{chain[-1][0]}' ({chain[0][1]}:{chain[0][2]}){via}")
    return chain[-1][0]


def _ab_find_child_inst(body, defname):
    """Deep-find the first elaborated instance whose DEFINITION name is
    `defname`, searching `body` and its SELECTED generate scopes only --
    never crossing another instance boundary (per-level chain semantics).
    Mirrors _collect_reachable's walk-only-selected guard."""
    stack = [body]
    depth = 0
    while stack and depth < 4096:
        scope = stack.pop(0)
        depth += 1
        try:
            members = list(scope)
        except TypeError:
            continue
        for m in members:
            if getattr(m, "isUninstantiated", False):
                continue        # unselected generate arm: never descend
            mb = getattr(m, "body", None)
            if mb is not None:
                if getattr(getattr(mb, "definition", None), "name", "") == defname:
                    return m
                continue        # a different child instance: do not cross
            if "Generate" in str(getattr(m, "kind", "")):
                stack.append(m)
    return None


def _ab_select_target(top_instances, logger):
    """Resolve the analysis target under autobind: start at the effective
    root (the auto-selected ancestor) and descend the chain level by level to
    the requested --top instance. E2 (ruled message): a parent whose
    instantiation exists in syntax but was not elaborated (unselected
    generate arm) is a LOUD error, not a silent fallback."""
    ab = fo4_state._AUTOBIND
    chain, top = ab["chain"], ab["top"]
    root_name = chain[-1][0]
    node = None
    for _inst in top_instances:
        if get_safe(_inst, "name") == root_name:
            node = _inst
            break
    if node is None:
        logger.error(f"[bind] effective root '{root_name}' not among elaborated "
                     f"top instances "
                     f"{[get_safe(i, 'name', '?') for i in top_instances]} -- "
                     f"cannot bind '{top}'")
        sys.exit(1)
    # descent sequence: ancestors below the root (top-down), then the top itself
    for step, (defname, sfile, sline) in enumerate(
            [(c[0], c[1], c[2]) for c in reversed(chain[:-1])] + [(top, chain[0][1], chain[0][2])]):
        body = get_safe(node, "body")
        child = _ab_find_child_inst(body, defname) if body is not None else None
        if child is None:
            logger.error(
                f"[bind] parent instantiation of '{defname}' exists in syntax "
                f"({sfile}:{sline}) but not elaborated (unselected generate "
                f"arm?) -- cannot bind '{top}'")
            sys.exit(1)
        node = child
    return node


def _ab_verify_and_report(target_inst, logger):
    """Post-bind gate (ruled): every SENTINEL type param on the target
    instance must come back isOverridden==True -- any False means the parent
    did not actually bind it, and continuing would silently analyze
    placeholder types: LOUD raise. Then the param-value diff: resolved value
    params vs the module's own declared defaults (syntax-evaluated via
    extract_param_values -- CP1 keeps this elaboration-free); a non-empty
    diff is WARNed per item (non-fatal)."""
    ab = fo4_state._AUTOBIND
    body = get_safe(target_inst, "body")
    tparams, vparams = [], []
    for p in (getattr(body, "parameters", []) or []):
        tn = type(p).__name__
        if tn == "TypeParameterSymbol":
            tparams.append(p)
        elif tn == "ParameterSymbol" and getattr(p, "isPortParam", False) \
                and not getattr(p, "isLocalParam", False):
            vparams.append(p)
    sset = set(ab["sentinels"])
    _sent_present = [p for p in tparams if p.name in sset]
    unbound = [p.name for p in _sent_present
               if not getattr(p, "isOverridden", False)]
    _total_s = len(_sent_present)
    _bound_s = _total_s - len(unbound)
    ab["sentinels_total"] = _total_s
    ab["sentinels_bound"] = _bound_s
    ab["sentinels_unbound"] = list(unbound)
    # W3-C0 (ruled): tri-state -- the rooted elaboration IS the production
    # truth. A parent that leaves SOME sentinels at default (typically
    # declared via a shared decl header but unused by this module) matches
    # the production configuration (e.g. a shared parameter header declaring unused
    # sentinels where the build still compiles cleanly with zero B1 errors). In-cone B1 stays
    # the final safety net for any member access on a defaulted type.
    if unbound and _bound_s == 0:
        # Rooting achieved nothing -> the mechanism failed; refuse as before.
        raise RuntimeError(
            f"[bind] post-bind assertion FAILED: sentinel type param(s) "
            f"{unbound} on target '{ab['top']}' remain unbound after rooting "
            f"under '{ab['chain'][-1][0]}' -- the parent instantiation does "
            f"not override them; refusing to analyze placeholder types")
    if unbound:
        logger.warning(
            f"[bind] {len(unbound)} of {_total_s} sentinel type param(s) "
            f"remain at DEFAULT under production parent "
            f"'{ab['chain'][-1][0]}': {unbound} -- the parent instantiation "
            f"leaves them unbound (typically declared via a shared decl "
            f"header but unused by this module); this matches the production "
            f"elaboration. Any member access on these types inside the "
            f"analysis cone will still fail loudly.")
    n_bound = sum(1 for p in tparams if getattr(p, "isOverridden", False))

    defaults = {}
    if ab.get("top_mod_json") is not None:
        try:
            # W24-C (hygiene C.i): stamp the autobind TARGET's own module
            # name before extraction so a param-unresolved census row from
            # THIS call names it instead of falling through to "?" -- runs
            # well before the main per-module loop below ever sets
            # _CUR_MODULE, so there is nothing to restore afterward (that
            # loop's own stamp always wins once it starts).
            fo4_state._CUR_MODULE[0] = ab.get("top") or fo4_state._CUR_MODULE[0]
            defaults = extract_param_values(ab["top_mod_json"]) or {}
        except Exception as _e:
            logger.debug(f"[bind] default-param evaluation failed ({_e!r}); "
                         f"value-param diff skipped")
    k_rebound = sum(1 for p in vparams if getattr(p, "isOverridden", False))
    diff = []
    for p in vparams:
        if p.name not in defaults:
            continue
        try:
            bound = int(str(getattr(p, "value", None)), 0)
        except (TypeError, ValueError):
            logger.debug(f"[bind] value param '{p.name}' has a non-integer "
                         f"elaborated value ({getattr(p, 'value', None)!r}); "
                         f"excluded from diff")
            continue
        if bound != int(defaults[p.name]):
            diff.append((p.name, int(defaults[p.name]), bound))
    dtxt = "none" if not diff else "; ".join(f"{n}: {d} -> {b}" for n, d, b in diff)
    logger.info(f"[bind] {n_bound} type param(s) bound; {len(vparams)} value "
                f"param(s): {k_rebound} rebound, diff={dtxt}")
    for n, d, b in diff:
        logger.warning(f"[bind] value param '{n}' changes under parent "
                       f"binding: bare default {d} -> bound {b}")


def _hier_scope_of(sym):
    """Lookup scope of a resolved symbol: InstanceSymbol -> .body; a
    GenerateBlock is already a scope -> itself."""
    b = get_safe(sym, "body")
    return b if b is not None else sym


def _hier_children(scope):
    """Instance + generate-block names visible in `scope`, for a near-miss
    list. Generate arrays render as 'lbl[0..k-1]' counting SELECTED
    GenerateBlock slots only (the array's Genvar member is excluded)."""
    out = []
    try:
        for m in scope:
            k = str(get_safe(m, "kind", ""))
            nm = get_safe(m, "name", "")
            if get_safe(m, "body") is not None and nm:
                out.append(nm)                                   # instance
            elif "GenerateBlockArray" in k and nm:
                nslot = sum(1 for sub in m
                            if "GenerateBlock" in str(get_safe(sub, "kind", ""))
                            and not get_safe(sub, "isUninstantiated", False))
                out.append(f"{nm}[0..{nslot - 1}]" if nslot else f"{nm}[](empty)")
            elif "GenerateBlock" in k and nm:
                out.append(nm)
    except TypeError:
        pass
    return sorted(out)


def _hier_resolve(top_instances, args, logger):
    """W4 --hier (ruled): resolve an instance path UNDER --top (the
    elaboration root that binds the params). Dual-spelling: a leading
    '<top>.' is stripped, otherwise the path is relative. Generate [i] /
    gen_ labels resolve via body.lookupName. A None (OOB [i], typo segment,
    unselected slot) is a LOUD near-miss error naming the valid candidates
    at the break point (E2 rule -- never a silent fallback). Populates
    fo4_state._HIER and returns the target InstanceSymbol (or exits)."""
    root_inst = None
    for _i in top_instances:
        if get_safe(_i, "name") == args.top:
            root_inst = _i
            break
    if root_inst is None:
        root_inst = top_instances[0]
    _rootname = get_safe(root_inst, "name", "")
    rel = args.hier.strip()
    if _rootname and (rel == _rootname or rel.startswith(_rootname + ".")):
        rel = rel[len(_rootname):].lstrip(".")          # strip top prefix
    if not rel:
        logger.error(f"[hier] --hier {args.hier!r} points at the root "
                     f"'{_rootname}' itself -- give a sub-instance path, or "
                     f"drop --hier to analyze the whole top")
        sys.exit(1)
    segs = [x for x in rel.split(".") if x]
    body = get_safe(root_inst, "body")
    target = None
    try:
        target = body.lookupName(rel) if body is not None else None
    except Exception:
        target = None
    if target is None or get_safe(target, "body") is None:
        # near-miss: incremental walk to the first failing segment
        cur, brk, brkseg, cands = root_inst, None, None, []
        for _i, seg in enumerate(segs):
            sc = _hier_scope_of(cur)
            nxt = None
            try:
                nxt = sc.lookupName(seg)
            except Exception:
                nxt = None
            if nxt is None:
                brk, brkseg, cands = _i, seg, _hier_children(sc)
                break
            cur = nxt
        if brkseg is None:            # resolved but not an instance (e.g. a net)
            brkseg = segs[-1] if segs else rel
            cands = _hier_children(_hier_scope_of(cur))
        logger.error(f"[hier] path {args.hier!r} does not resolve to an "
                     f"instance under '{_rootname}': segment {brkseg!r} "
                     f"(position {brk if brk is not None else len(segs) - 1}) "
                     f"not found. Valid instances/blocks at that scope: "
                     f"{cands if cands else '(none)'}")
        sys.exit(1)
    tbody = get_safe(target, "body")
    _defn = get_safe(get_safe(tbody, "definition"), "name", "")
    params, all_default = {}, True
    for _p in (getattr(tbody, "parameters", []) or []):
        if type(_p).__name__ == "ParameterSymbol":
            try:
                params[_p.name] = int(str(get_safe(_p, "value", None)), 0)
            except (TypeError, ValueError):
                continue
            if get_safe(_p, "isOverridden", False):
                all_default = False
    fo4_state._HIER = {"active": True, "path": args.hier,
                       "hierarchicalPath": get_safe(target, "hierarchicalPath", ""),
                       "inst_name": get_safe(target, "name", ""),
                       "definition": _defn, "params": params}
    logger.info(f"[hier] analyzing instance "
                f"{get_safe(target, 'hierarchicalPath', '')!r} (definition "
                f"'{_defn}'); key params: {params or '(none)'}")
    # R4 (root too LOW): value params all at declared default -> likely not
    # rooted high enough to bind them (the bare-collapse bug).
    if params and all_default:
        logger.warning(f"[hier] all {len(params)} value param(s) on the target "
                       f"are at their DECLARED DEFAULT ({params}) -- if you "
                       f"expected instance-bound values, --top '{args.top}' may "
                       f"be too LOW to bind them; root higher.")
    # R2 (root too HIGH): a deep target hints a smaller --top would elaborate
    # less (soft, non-blocker).
    elif len(segs) >= 3:
        logger.info(f"[hier] note: target is {len(segs)} levels below --top "
                    f"'{args.top}'; the smallest ancestor that still binds the "
                    f"params is the cheapest --top (elaboration cost, R2).")
    return target


# W25-D (ledger 47.2 part D): env-as-argparse-default hardening for the
# NEW budget/skip-stop knobs below, following LDE_PARAM_CENSUS_TOP's shape
# (cli.py ~2910) but applied at PARSER-BUILD time rather than at a use site
# -- an argparse `default=float(os.environ.get(...))` expression would
# otherwise raise ValueError and crash the whole run before the logger (or
# even argparse itself) exists, for a mistyped env value. A bad value here
# must fall back LOUD, never crash and never silently mean 0.
def _build_arg_parser():
    """Construct the CLI argument parser. Extracted verbatim from main() so the
    CLI surface lives in one place and main() reads as orchestration."""
    parser = argparse.ArgumentParser(
        description="Hybrid Elaboration-AST LDE (Logic Delay Estimator)",
        epilog=(
            "Offline zero-pyslang subcommands (pass as first argument): "
            "doctor, summary, explain, diff, sta. "
            "Run 'lde <subcommand> --help' for details."
        ),
    )
    parser.add_argument("--version", action="version", version="LDE 0.5.0")
    parser.add_argument("--format", choices=['stdout', 'csv', 'json'], default='stdout')
    parser.add_argument("-o", "--output", default="timing_report.csv")
    parser.add_argument("-v", "--verbose", action="store_true")
    parser.add_argument("--top", help="Explicitly specify the top module")
    parser.add_argument("--terminal-only", action="store_true")
    parser.add_argument("--lint", action="store_true")
    parser.add_argument("--find", type=str, default="", help="Filter output by trace keyword")
    parser.add_argument("--report-dir", type=str, default="", metavar="DIR",
                        help="Directory for the timestamped report file "
                             "(default: current working directory). stdout "
                             "format only; write failure is non-fatal.")
    parser.add_argument("--no-report", action="store_true",
                        help="Do not write the timestamped .rpt report file "
                             "(for CI/batch runs that don't want the artifact); "
                             "stdout is unchanged. Default: the file IS written.")
    parser.add_argument("--hier", type=str, default="", metavar="PATH",
                        help="Analyze a specific instance by hierarchical path "
                             "UNDER --top (the elaboration root). Path is "
                             "relative to --top's body; a leading '<top>.' is "
                             "accepted and stripped. Supports generate arrays "
                             "gen_lbl[i] and gen_ labels. Zero match is a LOUD "
                             "error listing valid candidates. Does not trigger "
                             "autobind (params are bound by the --top elab).")
    parser.add_argument("--endpoint", action="append", default=None, metavar="PATTERN",
                        help="Analyze only endpoints matching this fnmatch pattern "
                             "(repeatable; patterns OR together). Applied to the "
                             "endpoint SET before path enumeration; zero matches is "
                             "a LOUD error listing near-miss candidates. Composes "
                             "with --terminal-only.")
    # FEAT-AB: constrained A->B analysis. --to generalizes the endpoint
    # notion to ANY registered key (an internal signal is a legal target;
    # a terminal target behaves exactly as before). --from additionally
    # constrains the LAUNCH point, so the report is the worst path INSIDE
    # the A->B sub-cone -- the differential-workflow query.
    parser.add_argument("--to", type=str, default="", metavar="KEY",
                        help="FEAT-AB: analyze paths that END at this key "
                             "(any registered signal, not only a terminal). "
                             "Unknown key is a LOUD error with near-miss "
                             "candidates. Mutually exclusive with --endpoint.")
    parser.add_argument("--from", dest="from_key", type=str, default="",
                        metavar="KEY",
                        help="FEAT-AB: analyze only paths that pass THROUGH "
                             "this key, which becomes the launch point at "
                             "arrival 0. Requires --to. If the key is not in "
                             "the target's cone the run fails LOUD.")
    parser.add_argument("--config", type=str, default="",
                        help="Path to JSON config: macro_defines, debug_signals, prune_instance_substrings, debug_module_dump")
    parser.add_argument("--max-paths", type=int, default=25,
                        help="Maximum number of paths to print/include in report (default 25)")
    parser.add_argument("--detail", action="store_true",
                        help="CSV mode: also write a per-stage detail CSV next to the summary")
    parser.add_argument("--am-trace", type=str, default="",
                        help="When set, print every ArtificialMux entry whose lvalue contains "
                             "this substring -- branch count, branch kinds, select kinds. "
                             "Use to diagnose unexpected priority/decoded MUX classification.")
    parser.add_argument("--timeout", type=int, default=0,
                        help="Abort the delay-calculation phase after N seconds and report "
                             "whatever endpoints completed so far (0 = no timeout, default).")
    parser.add_argument("--signal-timeout", type=float,
                        default=float(env_raw("LDE_TERMINAL_BUDGET_S", "600")),
                        help="Per-terminal time budget in seconds. DEFAULT-ON "
                             "(W22): env LDE_TERMINAL_BUDGET_S if set, "
                             "else 600s; 0 = unlimited. Any single endpoint "
                             "exceeding this is aborted with a loud "
                             "[SKIPPED-BUDGET] (+ [BUDGET-CENSUS] at end of run) "
                             "and a TIMEOUT stage; the next endpoint is "
                             "processed and the run exits non-zero (PARTIAL).")
    parser.add_argument("--heartbeat-interval", type=float,
                        default=float(env_raw("LDE_HEARTBEAT_S", "30")),
                        help="Emit a [HEARTBEAT] log line at most once every N "
                             "seconds while a terminal's delay walk is in "
                             "progress, naming the terminal and the W22 route "
                             "counters (default: env LDE_HEARTBEAT_S if set, "
                             "else 30; 0 = disabled).")
    # W25-D (ledger 47.2 part D): ADAPTIVE PER-TERMINAL BUDGET. The estimator
    # is the only side that sees per-terminal wall time as it happens and
    # already recomputes the deadline fresh at the top of every terminal, so
    # it owns the adaptation (see the ledger for why a runner-side two-phase
    # probe was rejected). k=0 (the default) is OFF: the static
    # --signal-timeout/LDE_TERMINAL_BUDGET_S value is used unchanged, exactly
    # as before this wave. Armed (k>0), after --terminal-budget-warmup
    # COMPLETED terminals the per-terminal budget becomes
    # min(--signal-timeout, max(--terminal-budget-floor, k * median of
    # completed terminals' elapsed seconds)) -- adaptation may only LOWER
    # the budget, never raise it, so --signal-timeout/LDE_TERMINAL_BUDGET_S
    # stays the ceiling.
    parser.add_argument("--terminal-budget-adapt", type=float,
                        default=_env_float_default("LDE_TERMINAL_BUDGET_ADAPT", 0.0),
                        help="Adaptive per-terminal budget multiplier k "
                             "(env LDE_TERMINAL_BUDGET_ADAPT; default 0 = "
                             "off, static budget only). When >0, after "
                             "--terminal-budget-warmup completed terminals "
                             "the budget becomes "
                             "min(--signal-timeout, max(--terminal-budget-"
                             "floor, k * median completed elapsed)) -- "
                             "may only lower the budget, never raise it.")
    parser.add_argument("--terminal-budget-warmup", type=int,
                        default=_env_int_default("LDE_TERMINAL_BUDGET_WARMUP", 8),
                        help="Number of COMPLETED terminals required before "
                             "--terminal-budget-adapt may fire (env "
                             "LDE_TERMINAL_BUDGET_WARMUP; default 8). "
                             "Aborted terminals never count toward this: "
                             "sampling them would ratchet the median to the "
                             "budget itself.")
    parser.add_argument("--terminal-budget-floor", type=float,
                        default=_env_float_default("LDE_TERMINAL_BUDGET_FLOOR_S", 10.0),
                        help="Floor in seconds the adaptive budget may never "
                             "go below (env LDE_TERMINAL_BUDGET_FLOOR_S; "
                             "default 10).")
    # W25-D: EARLY NAMED STOP. Distinct from the global --timeout / per-
    # terminal --signal-timeout machinery: this stops the WHOLE RUN, loud
    # and named, once too many terminals have been individually skipped on
    # budget -- rather than burning the remaining wall on terminals that are
    # very likely to skip too (field: 76/126 = 60.3% skipped on the fixed
    # 120s budget that motivated this wave). Both default to 0 (off); when
    # BOTH are set the run stops at whichever threshold is reached first.
    parser.add_argument("--max-skipped", type=int,
                        default=_env_int_default("LDE_MAX_SKIPPED", 0),
                        help="Absolute count of [SKIPPED-BUDGET] terminals "
                             "after which the run stops early, LOUD, with "
                             "reason 'skip-threshold' (env LDE_MAX_SKIPPED; "
                             "default 0 = off).")
    parser.add_argument("--max-skipped-frac", type=float,
                        default=_env_float_default("LDE_MAX_SKIPPED_FRAC", 0.0),
                        help="Fraction (0.0-1.0) of terminals STARTED so far "
                             "that may be [SKIPPED-BUDGET] before the run "
                             "stops early (env LDE_MAX_SKIPPED_FRAC; "
                             "default 0.0 = off). Evaluated only once at "
                             "least one terminal has completed or skipped, "
                             "so a 1-of-1 skip on a debug run does not "
                             "trivially trip a small fraction.")
    # ------------------------------------------------------------------
    # W26-A (ledger 48.1): SHARD PARALLELISM.
    # The premise is a proof this project already has twice: 424 module
    # tops (46.4) and 434 (47.3) are byte-identical with the O1 memo on and
    # off, so no terminal's RESULT depends on state another terminal built.
    # Terminals are therefore independent and may be billed in separate
    # processes -- but ONLY if the merge is exact, which is why the merge
    # process rebuilds the report through the SINGLE existing assembly path
    # rather than stitching text: see the --shard-merge block below.
    parser.add_argument("--shard", default="", metavar="I/N",
                        help="Bill only shard I of N of the terminal list "
                             "(1 <= I <= N), striding the list so the shards "
                             "interleave rather than take contiguous blocks. "
                             "Numerically neutral by construction: the split "
                             "happens AFTER every endpoint filter, so each "
                             "shard sees the same canonical root order. Pair "
                             "with --shard-out; merge with --shard-merge.")
    parser.add_argument("--shard-out", default="", metavar="PATH",
                        help="Write this shard's per-endpoint results (and "
                             "the census DELTA its terminals produced) to "
                             "PATH as JSON and EXIT WITHOUT REPORTING. "
                             "Requires --shard.")
    parser.add_argument("--shard-merge", default="", metavar="PATHS",
                        help="Comma-separated shard files written by "
                             "--shard-out. Bills NO terminals of its own: "
                             "loads every shard's results, replays them in "
                             "the canonical root order (so ties sort exactly "
                             "as they do unsharded) and produces ONE report. "
                             "Refuses a set of shards that is not a complete, "
                             "non-overlapping 1..N cover.")
    parser.add_argument("--slow-threshold", type=float, default=1.0,
                        help="Log [SLOW] for any terminal whose delay calculation takes longer "
                             "than this many seconds (default 1.0).")
    parser.add_argument("--progress-every", type=int, default=50,
                        help="Emit [PROGRESS] log every N terminals processed (default 50).")
    parser.add_argument("--profile", type=int, default=0, metavar="N",
                        help="Run cProfile on the first N terminals and print the top 25 "
                             "cumulative entries to stderr. Use to locate hot helpers when "
                             "calculate_tree_delay times appear inflated. 0 = off (default).")
    parser.add_argument("--hotspot", type=float, default=0.0, metavar="SEC",
                        help="When >0, emit [HOTSPOT] line for any single helper call "
                             "(_node_width, get_bit_width_from_elaborator, _node_is_const_subtree, "
                             "_is_parameter_name, _operand_snippet) that exceeds SEC seconds. "
                             "Adds per-call wall-clock probe -- only enable when diagnosing.")
    parser.add_argument("--check-leaf", type=str, default="", metavar="NAMES",
                        help="Comma-separated list of leaf names; after building the "
                             "global param-leaf set, print [LEAF] name -> True/False for "
                             "each. Use to diagnose 'genvar showing as runtime' issues.")
    parser.add_argument("--dump-genvars", action="store_true",
                        help="Print every Genvar symbol found by the visitor "
                             "(with hierarchical path) and the total count. Use "
                             "to verify which genvars the walker is reaching.")
    parser.add_argument("--cache", type=str, default="", metavar="PATH",
                        help="Path to seekable incremental cache file "
                             "(Tier-1 warm hit and Tier-3 incremental recompute).")
    parser.add_argument("--cache-readonly", action="store_true",
                        help="Read cache if valid, never write or replace it.")
    parser.add_argument("--no-cache", action="store_true",
                        help="Disable reading and writing the cache even if --cache is given.")
    parser.add_argument("--workers", type=int, default=_env_int_default("LDE_WORKERS", 1),
                        metavar="N",
                        help="Linux CoW fork worker count using Union-Find affinity clustering "
                             "and LPT scheduling (default 1 = sequential; falls back to sequential "
                             "when fork is unsafe).")
    return parser


_CACHE_BYPASS_KNOBS = (
    "LDE_WIDTH_DUMP",
    "LDE_MISS_DUMP",
    "LDE_FANOUT_DUMP",
    "LDE_AGG_DIAG",
    "LDE_WALKER_TRACE",
    "LDE_SURVEY_DUMP",
    "LDE_PSIG_BODIES_DUMP",
    "LDE_PARAMLEAF_DUMP",
    "LDE_DEEPFIND_TRACE",
    "LDE_MUX_TRACE",
    "LDE_W27_AGREE",
    "LDE_M2_REGION",
    "LDE_M3_SHADOW",
    "LDE_PERF2A_CHECK",
    "LDE_PERF2B_CHECK",
    "LDE_TRUNC_ROOTS",
)


def _cache_bypass_reason(args, cfg=None):
    """Return a short reason string if caching must be bypassed, else empty string."""
    for flag, val in (
        ("--shard", args.shard),
        ("--shard-out", args.shard_out),
        ("--shard-merge", args.shard_merge),
        ("--workers", getattr(args, "workers", 1) > 1),
        ("--lint", args.lint),
        ("--am-trace", args.am_trace),
        ("--check-leaf", args.check_leaf),
        ("--dump-genvars", args.dump_genvars),
        ("--profile", args.profile > 0),
        ("--hotspot", args.hotspot > 0.0),
    ):
        if val:
            return flag
    if cfg and cfg.get("debug_signals"):
        return "debug_signals"
    for kname in _CACHE_BYPASS_KNOBS:
        raw = env_raw(kname, "")
        if raw and raw != "0":
            return kname
    return ""


_SLANG_EXTRA_VALUE_OPTS = frozenset((
    "-G", "-U", "-W", "-j",
    "--undefine-macro", "--std", "--timescale", "--compat", "--timing",
    "--error-limit", "--threads", "--top", "--diag-hierarchy",
    "--defaultLibName", "--max-include-depth", "--max-parse-depth",
    "--max-lexer-errors", "--max-hierarchy-depth", "--max-generate-steps",
    "--max-constexpr-depth", "--max-constexpr-steps", "--max-instance-array",
    "--max-udp-coverage-notes", "--ignore-directive", "--suppress-warnings",
    "--suppress-macro-warnings", "--max-case-analysis-steps",
    "--max-loop-analysis-steps", "--depfile-target",
))


def _compute_cache_inputs(args, cfg, slang_args, logger):
    """Pure-Python (zero pyslang) extraction of canonical cache provenance inputs."""
    filelists = []
    cli_incdirs, cli_defines, cli_sources = [], [], []
    extra_flags = []
    has_ylib = False
    k = 0
    n = len(slang_args)
    while k < n:
        a = slang_args[k]
        if a in ("-f", "-F") and k + 1 < n:
            filelists.append(slang_args[k + 1])
            k += 2
            continue
        if a == "-v" and k + 1 < n:
            vp = os.path.abspath(slang_args[k + 1])
            cli_sources.append(vp)
            extra_flags.append(f"-v={vp}")
            k += 2
            continue
        if a == "-y" and k + 1 < n:
            yd = os.path.abspath(slang_args[k + 1])
            cli_incdirs.append(yd)
            extra_flags.append(f"-y={yd}")
            has_ylib = True
            k += 2
            continue
        if a.startswith("-y") and len(a) > 2:
            yd = os.path.abspath(a[2:])
            cli_incdirs.append(yd)
            extra_flags.append(f"-y={yd}")
            has_ylib = True
            k += 1
            continue
        if a in ("--libdir", "--lib-dir") and k + 1 < n:
            yd = os.path.abspath(slang_args[k + 1])
            cli_incdirs.append(yd)
            extra_flags.append(f"{a}={yd}")
            has_ylib = True
            k += 2
            continue
        if a.startswith(("--libdir=", "--lib-dir=")):
            yd = os.path.abspath(a.split("=", 1)[1])
            cli_incdirs.append(yd)
            extra_flags.append(a)
            has_ylib = True
            k += 1
            continue
        if a.startswith("+libext+"):
            extra_flags.append(a)
            has_ylib = True
            k += 1
            continue
        if a in ("-Y", "--libext", "--libmap") and k + 1 < n:
            extra_flags.append(f"{a}={slang_args[k + 1]}")
            has_ylib = True
            k += 2
            continue
        if a.startswith("-Y") and len(a) > 2:
            extra_flags.append(f"-Y={a[2:]}")
            has_ylib = True
            k += 1
            continue
        if a.startswith(("--libext=", "--libmap=")):
            extra_flags.append(a)
            has_ylib = True
            k += 1
            continue
        if a.startswith("+incdir+"):
            for d in a[len("+incdir+"):].split("+"):
                if d:
                    cli_incdirs.append(os.path.abspath(d))
        elif a in ("-I", "--include-directory", "-isystem", "--isystem") and k + 1 < n:
            d = os.path.abspath(slang_args[k + 1])
            cli_incdirs.append(d)
            extra_flags.append(f"{a}={d}")
            k += 2
            continue
        elif a.startswith("-I") and len(a) > 2:
            d = os.path.abspath(a[2:])
            cli_incdirs.append(d)
            extra_flags.append(f"-I={d}")
        elif a.startswith("--include-directory="):
            d = os.path.abspath(a.split("=", 1)[1])
            cli_incdirs.append(d)
            extra_flags.append(f"--include-directory={d}")
        elif a.startswith(("-isystem=", "--isystem=")):
            d = os.path.abspath(a.split("=", 1)[1])
            cli_incdirs.append(d)
            extra_flags.append(f"{a.split('=', 1)[0]}={d}")
        elif a.startswith("+define+"):
            for df in a[len("+define+"):].split("+"):
                if df:
                    cli_defines.append(df)
        elif a in ("-D", "--define-macro") and k + 1 < n:
            cli_defines.append(slang_args[k + 1])
            extra_flags.append(f"{a}={slang_args[k + 1]}")
            k += 2
            continue
        elif a.startswith("-D") and len(a) > 2:
            cli_defines.append(a[2:])
            extra_flags.append(f"-D={a[2:]}")
        elif a.startswith("--define-macro="):
            cli_defines.append(a.split("=", 1)[1])
            extra_flags.append(a)
        elif a in _SLANG_EXTRA_VALUE_OPTS and k + 1 < n:
            extra_flags.append(f"{a}={slang_args[k + 1]}")
            k += 2
            continue
        elif (a.startswith("-G") or a.startswith("-U")) and len(a) > 2:
            extra_flags.append(f"{a[:2]}={a[2:]}")
        elif not a.startswith("-") and not a.startswith("+"):
            cli_sources.append(os.path.abspath(a))
        else:
            extra_flags.append(a)
        k += 1

    filelist_paths = ()
    if filelists:
        fl_inc = list(cli_incdirs)
        fl_def = list(cli_defines)
        fl_src = list(cli_sources)
        fl_ylib = []
        fl_seen = set()
        for fl in filelists:
            _flist_collect(fl, fl_inc, fl_def, fl_src, fl_seen, logger, ylib_dirs=fl_ylib)
        if fl_ylib:
            has_ylib = True
        ordered_inputs = tuple(os.path.abspath(p) for p in fl_src)
        incdirs_all = fl_inc
        defines_all = fl_def
        filelist_paths = tuple(os.path.abspath(p) for p in sorted(fl_seen))
        base_mode = "single-unit-flist"
    else:
        ordered_inputs = tuple(cli_sources)
        incdirs_all = cli_incdirs
        defines_all = cli_defines
        base_mode = "single-unit"

    seen_d = set()
    incdirs = tuple(d for d in incdirs_all if not (d in seen_d or seen_d.add(d)))
    mode_payload = {
        "mode": base_mode,
        "defines": list(defines_all),
        "incdirs": list(incdirs),
        "flags": extra_flags,
    }
    comp_mode = json.dumps(mode_payload, sort_keys=True, separators=(",", ":"), allow_nan=False)
    q_payload = {
        "top": args.top or "",
        "hier": args.hier or "",
        "terminal_only": bool(args.terminal_only),
        "endpoint": list(args.endpoint or ()),
        "to": args.to or "",
        "from_key": args.from_key or "",
    }
    q_fp = hashlib.sha256(
        json.dumps(q_payload, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    ).hexdigest()
    cfg_fp = hashlib.sha256(
        json.dumps(cfg, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    ).hexdigest()
    expected_pk = cache_contract.build_provenance_key(
        ordered_inputs=ordered_inputs,
        compilation_mode=comp_mode,
        pyslang_version=_pyslang_version_str(),
        query_fingerprint=q_fp,
        config_sha256=cfg_fp,
    )
    return expected_pk, ordered_inputs, incdirs, filelist_paths, has_ylib


def _near_miss_candidates(pool, patterns, cap=15):
    """Ranked-by-nothing-but-useful near-miss list for an unknown key (the
    GT-key episode's legacy): substring / leaf-stem / prefix hits against
    the live key pool, alphabetical, capped. Returns (shown, had_hits) --
    on zero hits the caller says so and shows the first `cap` keys, which
    is what tells a user their whole prefix is wrong rather than one name.
    Factored out of the --endpoint block so FEAT-AB reuses it VERBATIM;
    the emitted text for the endpoint path is unchanged."""
    cands = set()
    for p in patterns:
        core = p.strip("*?[]!")
        if not core:
            continue
        stem = core.split(".")[-1].split("[")[0]
        for s in pool:
            if core in s or (stem and stem in s) or s.startswith(core):
                cands.add(s)
    return (sorted(cands)[:cap] if cands else sorted(pool)[:cap]), bool(cands)


def _resolve_featab_key(key, pool, flag, logger):
    """FEAT-AB name resolution: exact registered key first, then a unique
    fnmatch glob. Ambiguity and misses are LOUD (never a silent pick), and
    a miss carries the near-miss candidates."""
    import fnmatch as _fn      # module-scope helper: cli imports fnmatch
    if key in pool:            # inside _main_impl, not at module level
        return key
    hits = sorted(s for s in pool if _fn.fnmatchcase(s, key))
    if len(hits) == 1:
        return hits[0]
    if len(hits) > 1:
        logger.error("[featab] %s %r is AMBIGUOUS -- %d keys match: %s%s. "
                     "Give an exact key.", flag, key, len(hits), hits[:15],
                     " ..." if len(hits) > 15 else "")
        sys.exit(1)
    shown, had = _near_miss_candidates(pool, [key])
    logger.error("[featab] %s %r is not a registered key (%d keys in the "
                 "map) -- refusing to guess. Near-miss candidates: %s%s",
                 flag, key, len(pool), shown,
                 "" if had else " (no substring/prefix hits; first keys shown)")
    sys.exit(1)


def _is_terminal_signal(sname, top_name, port_map):
    """True if `sname` is a report endpoint: an FF D-pin (`*_dpin`) or a top
    output/inout port (indexed top outputs match by their pre-bracket leaf --
    Bug X S2.3). Extracted from main() (step 9) so it's a testable module fn."""
    if sname.endswith("_dpin"): return True
    if top_name in port_map:
        prefix = f"{top_name}."
        if sname.startswith(prefix):
            leaf = sname[len(prefix):]
            b = leaf.find('[')
            if b >= 0:
                leaf = leaf[:b]
            if port_map[top_name].get(leaf, "") in ("output", "inout"):
                return True
    return False


def _path_text(p):
    """Flattened endpoint + per-stage signal/operator text for the --find filter."""
    return p["endpoint"] + " " + " ".join(st.get("signal", "") + " " + st.get("operator", "") for st in p["stages"])


def _survey_state_dump(path, reachable_defs, logger):
    """LDE_SURVEY_DUMP=<path>: deterministic JSON snapshot of the two scope
    walkers' outputs -- the five site-occurrence-survey containers plus the
    reachable-definition set -- written immediately after the survey phase.
    Diagnostic ONLY: nothing in the run reads it back, and the knob is inert
    when the env var is unset.

    Every container is emitted twice: `items` repr-SORTED (order-insensitive
    on content) and `order` in dict INSERTION order, so the dump also witnesses
    insertion order, which the survey's consumers inherit. Sets are sorted;
    tuples go through repr. _PSIG_MODULE_MAP and _LAZY_SITES are filled by
    LATER phases and are expected to be empty here -- dumped anyway so the
    snapshot covers the whole contract of the phase."""
    def _occ(d):
        return {"order": [repr(k) for k in d],
                "items": sorted([repr(k), list(v)] for k, v in d.items())}

    def _selt(d):
        return {"order": [repr(k) for k in d],
                "items": sorted([repr(k), sorted(v)] for k, v in d.items())}

    def _ifgen(d):
        def _rec(r):
            return {"sel": sorted(r["sel"]), "unsel": sorted(r["unsel"]),
                    "loop_sel": sorted(r["loop_sel"]),
                    "loop_unsel": sorted(r["loop_unsel"]),
                    "params": (None if r["params"] is None
                               else sorted(r["params"].items()))}
        return {"order": [[d_, [repr(p) for p in by]] for d_, by in d.items()],
                "items": sorted([d_, sorted([repr(p), _rec(r)] for p, r in by.items())]
                                for d_, by in d.items())}

    def _keys(d):
        # values are live signal maps / build_hybrid_hierarchy arg tuples whose
        # repr is not address-stable -- key set + armed/blocked marker only.
        return {"order": [repr(k) for k in d],
                "items": sorted([repr(k), (v is not None)] for k, v in d.items())}

    blob = json.dumps({
        "_SITE_OCC": _occ(fo4_state._SITE_OCC),
        "_SITE_SELTYPE": _selt(fo4_state._SITE_SELTYPE),
        "_IFGEN_SELECTION": _ifgen(fo4_state._IFGEN_SELECTION),
        "_PSIG_MODULE_MAP": _keys(fo4_state._PSIG_MODULE_MAP),
        "_LAZY_SITES": _keys(fo4_state._LAZY_SITES),
        "reachable_defs": sorted(reachable_defs or ()),
    }, indent=1, sort_keys=True, allow_nan=False)
    with open(path, "w") as _fh:
        _fh.write(blob + "\n")
    logger.info(f"[SURVEY-DUMP] wrote {len(blob)} byte(s) to {path}")


# ---------------------------------------------------------------------------
# C1b (ledger 49.8): member classification in the two cli.py scope walkers.
#
# Both walkers used to classify EVERY member with `str(getattr(m,'kind',''))`
# + substring tests. On pyslang 11.0.0 `Symbol.kind` is a BASE-class pybind
# property read through a DERIVED wrapper and costs ~10.2 us per member;
# `type(m)` is 9-27 ns. A member's kind string is a property of its WRAPPER
# CLASS, so the substring cascade's verdict is a pure function of `type(m)`
# and can be memoised per type.
#
# The tag is EXACTLY the branch the cascade takes, in the cascade's own order
# -- the order is load-bearing, because 'Instance' is a substring of
# 'InstanceArray' and 'GenerateBlock' of 'GenerateBlockArray'. The five
# classes the walkers care about are seeded so the common design pays no
# string at all; any OTHER type is classified ONCE by running the original
# cascade on its kind string and is then cached, so an unseeded type costs
# one string read per RUN per TYPE (counted in _WALK_TAG_MISS and reported on
# the survey's [PROFILE] line), never one per member.
_WALK_TAG = {}
_WALK_TAG_MISS = [0]


def _walk_tag(m):
    """'uninst' / 'instarray' / 'genarray' / 'genblock' / '' for one member,
    identical to the `str(getattr(m,'kind',''))` substring cascade both
    walkers used before."""
    t = type(m)
    tag = _WALK_TAG.get(t)
    if tag is None:
        _WALK_TAG_MISS[0] += 1
        mkind = str(getattr(m, 'kind', ''))
        if 'Uninstantiated' in mkind:
            tag = 'uninst'
        elif 'InstanceArray' in mkind:
            tag = 'instarray'
        elif 'Generate' in mkind:
            tag = 'genarray' if 'GenerateBlockArray' in mkind else 'genblock'
        else:
            tag = ''
        _WALK_TAG[t] = tag
    return tag


def _walk_tag_seed():
    """Seed the type table from the pyslang classes so the hot designs never
    run the string cascade. getattr-guarded: a build missing one of these
    classes just takes the one-per-type fall-through in _walk_tag."""
    pyslang = _load_pyslang()
    _ast = getattr(pyslang, 'ast', None)
    for _cls, _tag in (('UninstantiatedDefSymbol', 'uninst'),
                       ('InstanceArraySymbol', 'instarray'),
                       ('GenerateBlockArraySymbol', 'genarray'),
                       ('GenerateBlockSymbol', 'genblock'),
                       ('InstanceSymbol', '')):
        _c = getattr(_ast, _cls, None) if _ast is not None else None
        if _c is not None:
            _WALK_TAG[_c] = _tag


# LDE_WALKER_TRACE=<path>: per-object BRANCH-TAKEN log from both scope
# walkers, the direct witness that type dispatch reproduces the substring
# cascade object for object. Inert (and zero-cost: one list truthiness test
# per member) when the env var is unset.
# Worker B (ledger 49.24): this was an unbounded in-memory list -- on a
# gred-sized design ~1M strings before a single write, and a real design
# would be worse. It is now a streamed file handle opened when the knob is
# armed; the list API below is kept so the three append sites are
# unchanged in shape.
_WALK_TRACE_FH = [None]
_WALK_TRACE_ON = [False]
_WALK_TRACE_PATH = [""]


class _WalkTraceSink(list):
    """append() writes the line straight to the armed file; nothing is
    retained. `del sink[:]` and len() keep working for the arming code.

    `written` counts the records that actually reached the file (ledger 49.36
    defect 1): the streamed sink never grows, so the [WALKER-TRACE] line's
    len() was pinned at 0 while the file held every record."""
    __slots__ = ("written",)

    def __init__(self):
        list.__init__(self)
        self.written = 0

    def append(self, line):
        _fh = _WALK_TRACE_FH[0]
        if _fh is not None:
            _fh.write(line)
            _fh.write("\n")
            self.written += 1


_WALK_TRACE = _WalkTraceSink()


def _walk_trace_dump():
    """Flush and close the armed trace file and return the path it was
    actually written to. The path is fixed when the file is opened, so the
    caller reports THAT rather than re-reading the env var (ledger 49.36
    defect 1: the old `path` argument was accepted and then ignored)."""
    _fh = _WALK_TRACE_FH[0]
    if _fh is not None:
        _fh.flush()
        _fh.close()
        _WALK_TRACE_FH[0] = None
    return _WALK_TRACE_PATH[0]


# M6: --config macro-defines temp-file handle; cleaned by main()'s finally on
# every exit path (normal return, sys.exit, exception).
_MOCK_FILE = [None]


def _build_filtered_report(
    temp_delays, args, top_name, port_map, logger,
    global_signal_map=None, _timed_out_roots=None,
    _ep_note=None, _ab_note=None, _capped_taint_by_root=None,
    emit_xcheck=True,
):
    """Build final_delays, filter/rank paths, update diagnostics, and compute cap notes."""
    _to_roots = _timed_out_roots if _timed_out_roots is not None else set()
    _ct_by_root = _capped_taint_by_root if _capped_taint_by_root is not None else {}
    final_delays = {}
    for signal_name, (comb_delay, stages) in temp_delays.items():
        is_dpin = signal_name.endswith("_dpin")
        is_terminal = _is_terminal_signal(signal_name, top_name, port_map)
        _start_sig = stages[0].get("signal", "") if stages else ""
        _stop_meta = (stages[0].get("_stop") or {}) if stages else {}
        _scls = _stop_meta.get("cls")
        if _scls is None:
            _op0 = stages[0].get("operator", "") if stages else ""
            _scls = {"Const/Param": "CONST", "Empty": "CONST",
                     "LoopBreak": "LOOPBRK"}.get(_op0, "TRUNCATION")
        _launch = is_terminal and _scls == "QPIN"
        if is_terminal and emit_xcheck and global_signal_map is not None:
            if signal_name in _to_roots:
                fo4_state._DIAG_XCHECK["budget_artefact"] += 1
                fo4_state._DIAG_XCHECK["budget_samples"].append(
                    (signal_name, _start_sig, _scls))
                _old_probe = None
            else:
                _old_probe = delay_calc._p1_is_ff_q(_start_sig, global_signal_map)
            if _old_probe is not None and _old_probe != _launch:
                fo4_state._DIAG_XCHECK["count"] += 1
                fo4_state._DIAG_XCHECK["samples"].append(
                    (signal_name, _start_sig, _scls, _old_probe))
                if _old_probe and not _launch:
                    fo4_state._DIAG_XCHECK["under"] += 1
                    fo4_state._DIAG_XCHECK["under_samples"].append(
                        (signal_name, _start_sig, _scls, _old_probe))
                    logger.warning(
                        "[P1-XCHECK][UNDER] launch DROPPED at %s: the walk"
                        " stopped with stop_class=%s (no launch billed) but"
                        " the legacy flop-Q probe resolves startpoint %r as"
                        " a register Q -- if the probe is right this path"
                        " is UNDER-billed by %.1f FO4 (walk verdict billed)",
                        signal_name, _scls, _start_sig, fo4_state.FF_LAUNCH)
                else:
                    fo4_state._DIAG_XCHECK["benign"] += 1
        _capture = is_dpin
        ff_split = ((fo4_state.FF_LAUNCH if _launch else 0.0)
                    + (fo4_state.FF_SETUP if _capture else 0.0))
        total_delay = comb_delay + ff_split
        final_delays[signal_name] = {
            "comb_delay": comb_delay,
            "total_delay": total_delay,
            "stages": stages,
            "is_terminal": is_terminal,
            "ff_split": ff_split,
            "ff_launch": _launch,
            "ff_capture": _capture,
        }

    paths = _build_path_records(final_delays)
    filtered = []
    zero_comb_filtered = 0
    _p3_excluded = []
    for p in paths:
        if p["comb_fo4"] <= 0 and p["endpoint"] not in _to_roots:
            if args.endpoint or args.to:
                p["zero_comb"] = True
            else:
                zero_comb_filtered += 1
                continue
        if args.terminal_only and not p["is_terminal"]:
            continue
        if args.find and args.find not in _path_text(p):
            if args.endpoint:
                _p3_excluded.append((p["endpoint"], f"--find {args.find!r} mismatch"))
            continue
        filtered.append(p)
        if not args.find and len(filtered) >= args.max_paths:
            if args.endpoint:
                for _rest in paths[paths.index(p) + 1:]:
                    _p3_excluded.append((_rest["endpoint"], "below --max-paths cap"))
            break
    if _to_roots:
        _in_report = {p["endpoint"] for p in filtered}
        for p in paths:
            if (p["endpoint"] in _to_roots
                    and p["endpoint"] not in _in_report
                    and not (args.terminal_only and not p["is_terminal"])):
                filtered.append(p)

    if args.endpoint and _ep_note is not None and _ep_note[1] > 0 and not filtered:
        if not _p3_excluded:
            _p3_excluded = [(r, "not in the computed path set") for r in
                            sorted({p["endpoint"] for p in paths})[:15]] or \
                           [("(unknown)", "no path records built")]
        logger.warning(f"[endpoint] {_ep_note[1]} endpoint(s) matched the "
                       f"filter but 0 survived to the report:")
        for _ep, _why in _p3_excluded[:15]:
            logger.warning(f"[endpoint]   {_ep}: {_why}")
        logger.error("[endpoint] selected endpoints were all filtered out -- "
                     "refusing to produce an empty report (exit non-zero)")
        sys.exit(1)

    fo4_state._DIAG_P1_SPLIT[0] = sum(
        1 for p in filtered if p["endpoint"] not in _to_roots
        and final_delays.get(p["endpoint"], {}).get("ff_launch"))
    fo4_state._DIAG_P1_SPLIT[1] = sum(
        1 for p in filtered if p["endpoint"] not in _to_roots
        and final_delays.get(p["endpoint"], {}).get("ff_capture"))
    fo4_state._DIAG_P1_SPLIT[2] = sum(
        1 for p in filtered if p["endpoint"] not in _to_roots)

    for p in filtered:
        _st0 = (p["stages"][0] if p.get("stages") else {}) or {}
        _sm = _st0.get("_stop") or {}
        _cls = _sm.get("cls")
        if _cls is None:
            _cls = {"Const/Param": "CONST", "Empty": "CONST",
                    "LoopBreak": "LOOPBRK"}.get(_st0.get("operator", ""),
                                                "TRUNCATION")
        if p["endpoint"] in _to_roots:
            _cls = "budget-aborted"
        _key = "QPIN-reanchored" if (_cls == "QPIN" and _sm.get("reanchored")) \
            else _cls
        fo4_state._DIAG_STOPCLASS["counts"][_key] = \
            fo4_state._DIAG_STOPCLASS["counts"].get(_key, 0) + 1
        _samp = fo4_state._DIAG_STOPCLASS["samples"].setdefault(_key, [])
        if len(_samp) < 5:
            _entry = (p["endpoint"], _st0.get("signal", ""))
            if _cls == "TRUNCATION" and _sm.get("ladder_cls") not in (None, "OTHER"):
                _entry = _entry + ("ladder_cls=" + str(_sm.get("ladder_cls")),)
            _samp.append(_entry)
        if _cls == "LOOPBRK":
            p["_loopbrk"] = True
            fo4_state._DIAG_LOOPBRK["count"] += 1
            if len(fo4_state._DIAG_LOOPBRK["samples"]) < 5:
                fo4_state._DIAG_LOOPBRK["samples"].append(
                    (p["endpoint"], _sm.get("raw", "?"),
                     _st0.get("signal", ""), _sm.get("line", "?")))
        if _cls == "CONST" and p.get("is_terminal"):
            fo4_state._DIAG_CONST_START["count"] += 1
            if len(fo4_state._DIAG_CONST_START["samples"]) < 5:
                fo4_state._DIAG_CONST_START["samples"].append(
                    (p["endpoint"], _st0.get("signal", "")))
            logger.warning(
                "[CONST-START] terminal path (endpoint %s) starts at constant "
                "%r with no non-const operand to re-anchor to -- billed "
                "conservatively at setup-only (1.5); check the cone.",
                p["endpoint"], _st0.get("signal", ""))
    logger.info("[DIAG] %d endpoints with comb<=0 filtered", zero_comb_filtered)

    for new_rank, p in enumerate(filtered, start=1):
        p["rank"] = new_rank

    _capped_report_note = None
    _capped_report_sites = set()
    _capped_hit_paths = []
    for p in filtered:
        _ep = p.get("endpoint", "")
        _p_sites = set()
        _stamp_site = None
        for st in p.get("stages", []):
            _cs = st.get("_capped")
            if _cs:
                _p_sites.add(_cs)
                if _stamp_site is None:
                    _stamp_site = _cs
        if _stamp_site is not None:
            _capped_report_sites.add(_stamp_site)
            _capped_hit_paths.append((_ep, _stamp_site, "stamp"))
        _taint = _ct_by_root.get(_ep)
        if _taint:
            for _site in sorted(_taint):
                _p_sites.add(_site)
                if _site == _stamp_site:
                    continue
                _capped_report_sites.add(_site)
                _capped_hit_paths.append((_ep, _site, "taint"))
        if _p_sites:
            p["capped"] = True
            p["capped_sites"] = sorted(_p_sites)
    if _capped_report_sites:
        _k_capped = len(_capped_hit_paths)
        fo4_state._RUN_FAILURES.append("unroll-cap-in-report")
        _mech_detail = ", ".join(
            f"{ep}:{site}({mech})" for ep, site, mech in _capped_hit_paths)
        logger.error(
            "[UNROLL-CAP-IN-REPORT] %d reported path(s) carry a capped-loop "
            "stage: %s -- %s", _k_capped,
            ", ".join(sorted(_capped_report_sites)), _mech_detail)
        _capped_report_note = (
            f"{_k_capped} reported path(s) carry an [UNROLL-CAP] stage "
            f"from {', '.join(sorted(_capped_report_sites))}")
    return final_delays, filtered, _capped_report_sites, _capped_report_note


def _write_filtered_report(
    filtered, args, top_name, logger,
    _timed_out_roots=None, _ep_note=None, _ab_note=None,
    _capped_report_note=None, _not_attempted_roots=None,
):
    """Emit report via CSV/JSON export or identical stdout + optional timestamped .rpt file."""
    if args.format in ('csv', 'json'):
        export_report(filtered, args.format, args.output, top_name, logger, detail=args.detail)
        return

    def _emit_report():
        bar = "=" * 80
        _units_line = ("Units: LDE = pre-synthesis logic-delay estimate "
                       "(FO4-calibrated). NOT comparable to post-synthesis "
                       "timing or logic-level reports.")
        print(f"\n{bar}\nLDE (Logic Delay Estimator) -- Report for: {top_name}\n{bar}")
        print(_units_line)
        print(f"FF Launch: {fo4_state.FF_LAUNCH} LDE | FF Setup: {fo4_state.FF_SETUP} LDE | Total Overhead: {fo4_state.FF_TOTAL_OVERHEAD} LDE")
        print(f"Paths reported: {len(filtered)} (use --max-paths N to change, --terminal-only for FF/output endpoints only)")
        _n_loopbrk = sum(1 for _p in filtered if _p.get("_loopbrk"))
        if _n_loopbrk:
            print(f"!!! WARNING: {_n_loopbrk} path(s) start at broken "
                  f"combinational loops -- storage/loop semantics suspect. "
                  f"Their startpoints are 0-cost loop cuts, NOT real launch "
                  f"points; see [DIAG] [LOOPBRK] for the cut sites.")
        if _ep_note is not None:
            print(f"Endpoint filter: {_ep_note[0]} -- {_ep_note[1]}/{_ep_note[2]} endpoint(s) analyzed")
        if _ab_note is not None:
            print(f"CONSTRAINED A->B  FROM={_ab_note[0] or '(any launch)'}"
                  f"  TO={_ab_note[1]}")
            print("  (worst path INSIDE this sub-cone -- NOT the module "
                  "worst path; absolute values still governed by the "
                  "accuracy ledger in README.md)")
        print(bar + "\n")
        for p in filtered:
            _print_path_block(p)
        if filtered:
            worst = filtered[0]
            print(bar)
            print(f"Summary: {len(filtered)} paths reported | Worst: {worst['total_fo4']} LDE ({worst['endpoint']})")
            print(_units_line)
            print(bar)
        else:
            print("(no paths matched filters)")

    _emit_report()
    if not args.no_report:
        try:
            import io as _io
            import contextlib as _ctxlib
            _rpt_buf = _io.StringIO()
            with _ctxlib.redirect_stdout(_rpt_buf):
                _emit_report()
            _write_report_file(_rpt_buf.getvalue(), args, top_name, logger,
                               skipped_roots=_timed_out_roots or set(),
                               capped_note=_capped_report_note,
                               not_attempted=_not_attempted_roots or [])
        except Exception as _rpt_e:
            logger.error(f"[report] could not write report file: {_rpt_e} "
                         f"(stdout report is authoritative)")


def main():
    """CLI entry point: delegates to _main_impl inside try/finally so the
    --config macro-defines temp file is removed on EVERY exit path (M6).

    W23-LOOPFORM round-5 fix 2 (MAJOR): the calculate_tree_delay wrapper
    (round-4 fix 1a, deepened by round-5 fix 1's frame-stack push/pop)
    adds roughly TWO Python stack frames per logical recursion level
    (the wrapper + _calculate_tree_delay_impl) on top of whatever the
    identifier-lookup indirection (_w4_walk_signal) already added --
    with the default sys.getrecursionlimit()==1000 and
    fo4_state._DELAY_MAX_DEPTH==500, the interpreter's OWN RecursionError
    now fires at logical depth ~497, BEFORE _DELAY_MAX_DEPTH's loud
    [DEPTH-LIMIT] truncation guard ever gets a chance to run (crash: exit
    1, traceback, no .rpt -- silently worse than the pre-existing 500-
    level guard's intentional, logged, exit-0 truncation). Raise the
    limit once, here, before any walk: pure-Python recursion does not
    consume C stack on CPython 3.11+ (tested on CPython 3.11/3.12),
    so this is safe headroom, not a stack-overflow risk -- it only
    restores room for the SAME 500-level guard to fire as designed."""
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 8000))
    try:
        return _main_impl()
    finally:
        _mf = _MOCK_FILE[0]
        if _mf:
            _MOCK_FILE[0] = None
            try:
                os.remove(_mf)
            except OSError:
                pass   # already gone -- cleanup only, never affects the run


def _main_impl():
    """Orchestration pipeline (one run, ~10 phases in order): reset global
    state -> parse args (+ optional hotspot wrapper install) -> build the
    compilation (direct-.sv via the pyslang Driver, or -f filelists via the
    programmatic single-unit build) -> B1 diagnostics gate -> register
    packages -> reachable-definition scan from --top -> site-occurrence /
    generate-selection survey -> AST extraction (module/port/inst maps,
    per-psig walks) -> hierarchy composition (build_hybrid_hierarchy + eager
    lazy-site compose) -> global param-leaf index -> per-root delay loop
    (calculate_tree_delay with memo + timeouts) -> report (stdout/CSV/JSON)
    -> [DIAG] emission -> deferred fail-loud exit (_RUN_FAILURES). Wrapped by
    main() for temp-file cleanup."""
    # W28-M1 (ledger 50.0): the W27 study knob FAILS LOUD on a value it does
    # not understand, before anything is parsed -- "yes" / "true" / " 1" used
    # to disarm it silently, which is how a field run can report nothing.
    # Exit 4, unique to this refusal: 2 is the deferred [RUN-FAIL] exit at
    # the end of _main_impl ("the run happened, the report may be
    # PARTIAL") and 3 is the [SHARD-OUT] round-trip refusal; a runner must
    # be able to tell "refused to start on a bad knob" from both by the
    # code alone (round-2 verifier, 2026-09-27). See the exit-code list at
    # that [RUN-FAIL] exit.
    if fo4_state._W27_AGREE_RAW not in ("", "0", "1"):
        sys.stderr.write("[W27-AGREE] FATAL: LDE_W27_AGREE=%s is not 0 or 1\n"
                         % fo4_state._W27_AGREE_RAW)
        sys.stderr.flush()
        sys.exit(4)
    # W28-M2 / W28-M3 (ledger 50.5): the same refusal for their knobs, with
    # exit 5 (unique: 4 is the W27 refusal just above). M3 without W27 is
    # refused too -- M3's soundness leg IS the W27 evaluation-frame pairing,
    # so without it no rejection could ever be judged.
    for _tag, _knob, _raw in (("M2-REGION", "LDE_M2_REGION", fo4_state._M2_RAW),
                              ("M3-SHADOW", "LDE_M3_SHADOW", fo4_state._M3_RAW)):
        if _raw not in ("", "0", "1"):
            sys.stderr.write("[%s] FATAL: %s=%s is not 0 or 1\n"
                             % (_tag, _knob, _raw))
            sys.stderr.flush()
            sys.exit(5)
    if fo4_state._M3_ON and not fo4_state._W27_AGREE_ON:
        sys.stderr.write("[M3-SHADOW] FATAL: requires LDE_W27_AGREE=1 (the "
                         "soundness leg is the W27 eval-frame pairing)\n")
        sys.stderr.flush()
        sys.exit(5)
    fo4_state.reset_global_state()
    # W24-B (ledger 46.1b): master switch for the dependency-tracked walk
    # memo (delay_calc.DepSet / _memo_lookup / _memo_store), read once per
    # run so scripts/w24_o1_tests.py can arm/disarm it without a CLI flag
    # (matching LDE_FANOUT_DUMP's own env-only precedent). "0" disables;
    # anything else (including unset) leaves it on.
    fo4_state._O1_MEMO_ON[0] = env_raw("LDE_O1_MEMO", "1") != "0"
    parser = _build_arg_parser()

    args, slang_args = parser.parse_known_args()
    logger = setup_logger(args.verbose)

    # W25 fresh-context verification round, item 1 (V4 major): the five
    # W25-D budget/skip-stop knobs above were only TYPE-validated (a
    # non-numeric env value fell back loud via _env_float_default /
    # _env_int_default) -- never RANGE-validated, and a CLI flag bypasses
    # even that. LDE_TERMINAL_BUDGET_WARMUP=0 (or negative) armed the
    # adaptive branch below on terminal 1 with ZERO completed samples,
    # so `statistics.median(_budget_samples)` (an empty list) raised an
    # unhandled StatisticsError and killed the run BEFORE any terminal
    # was scored and BEFORE any report was written -- the exact class
    # ledger 46.5 ruled against for LDE_PARAM_CENSUS_TOP. Same idiom as
    # that fix (cli.py ~3230): a bad or out-of-range value falls back to
    # the documented default with ONE loud WARNING naming the bad value,
    # never a crash. The median call site itself (below) is ALSO made
    # defensive regardless, so a future change to this block cannot
    # reopen the same crash by construction.
    if args.terminal_budget_adapt < 0.0:
        logger.warning(
            "[BUDGET-ADAPT] --terminal-budget-adapt/LDE_TERMINAL_BUDGET_ADAPT=%r "
            "is negative -- falling back to the default 0.0 (off)",
            args.terminal_budget_adapt)
        args.terminal_budget_adapt = 0.0
    if args.terminal_budget_warmup < 1:
        logger.warning(
            "[BUDGET-ADAPT] --terminal-budget-warmup/LDE_TERMINAL_BUDGET_WARMUP=%r "
            "is not a positive integer -- falling back to the default 8 "
            "(0 or negative would arm the adaptive branch with zero "
            "completed samples and crash statistics.median)",
            args.terminal_budget_warmup)
        args.terminal_budget_warmup = 8
    if args.terminal_budget_floor <= 0.0:
        logger.warning(
            "[BUDGET-ADAPT] --terminal-budget-floor/LDE_TERMINAL_BUDGET_FLOOR_S=%r "
            "is not a positive number -- falling back to the default 10.0",
            args.terminal_budget_floor)
        args.terminal_budget_floor = 10.0
    if args.max_skipped < 0:
        logger.warning(
            "[BUDGET-ADAPT] --max-skipped/LDE_MAX_SKIPPED=%r is negative -- "
            "falling back to the default 0 (off)", args.max_skipped)
        args.max_skipped = 0
    if not (0.0 <= args.max_skipped_frac <= 1.0):
        logger.warning(
            "[BUDGET-ADAPT] --max-skipped-frac/LDE_MAX_SKIPPED_FRAC=%r is "
            "outside [0.0, 1.0] -- falling back to the default 0.0 (off)",
            args.max_skipped_frac)
        args.max_skipped_frac = 0.0
    if args.workers < 1:
        logger.error("[WORKERS] --workers must be >= 1, got %r.", args.workers)
        sys.exit(1)
    if args.workers > 1:
        _w_bad = []
        if args.shard:
            _w_bad.append("--shard")
        if args.shard_out:
            _w_bad.append("--shard-out")
        if args.shard_merge:
            _w_bad.append("--shard-merge")
        if args.terminal_budget_adapt > 0.0:
            _w_bad.append("--terminal-budget-adapt")
        if args.max_skipped > 0:
            _w_bad.append("--max-skipped")
        if args.max_skipped_frac > 0.0:
            _w_bad.append("--max-skipped-frac")
        if args.to:
            _w_bad.append("--to")
        if args.from_key:
            _w_bad.append("--from")
        if args.profile > 0:
            _w_bad.append("--profile")
        if args.hotspot > 0.0:
            _w_bad.append("--hotspot")
        if _w_bad:
            logger.error(
                "[WORKERS] refusing to run --workers %d with incompatible flag(s): %s.",
                args.workers,
                ", ".join(_w_bad),
            )
            sys.exit(1)

    # Activate hotspot wrappers if requested. Bare-name calls resolve from the
    # *calling function's own module* globals at call time, so each wrapper must
    # be installed on the module(s) whose functions call it -- patching only
    # cli's namespace (the monolith-era approach) is a silent no-op for every
    # caller outside cli. Threshold check inside each wrapper is one float
    # compare, so leaving the wrap installed is cheap.
    if args.hotspot > 0.0:
        fo4_state._HOTSPOT_THRESHOLD[0] = args.hotspot
        # owned + called within delay_calc
        delay_calc._node_width = _hotspot_wrap("_node_width", delay_calc._node_width)
        delay_calc._node_is_const_subtree = _hotspot_wrap(
            "_node_is_const_subtree", delay_calc._node_is_const_subtree)
        _snip = _hotspot_wrap("_operand_snippet", delay_calc._operand_snippet)
        delay_calc._operand_snippet = _snip
        globals()["_operand_snippet"] = _snip   # cli's own am-trace call sites
        # owned by hierarchy; delay_calc reaches them through lazy shims that
        # do attribute lookup on the hierarchy module per call
        hierarchy._is_parameter_name = _hotspot_wrap(
            "_is_parameter_name", hierarchy._is_parameter_name)
        hierarchy.get_bit_width_from_elaborator = _hotspot_wrap(
            "get_bit_width_from_elaborator", hierarchy.get_bit_width_from_elaborator)
        # star-imported from utils into every namespace with bare callers
        _es = _hotspot_wrap("extract_signals", utils.extract_signals)
        utils.extract_signals = delay_calc.extract_signals = _es
        ast_extract.extract_signals = hierarchy.extract_signals = _es
        logger.info(f"[HOTSPOT] probe enabled at {args.hotspot}s threshold "
                    f"on _node_width / get_bit_width_from_elaborator / "
                    f"_node_is_const_subtree / _is_parameter_name / _operand_snippet / "
                    f"extract_signals")

    cfg = {"macro_defines": [], "debug_signals": [], "prune_instance_substrings": [], "debug_module_dump": []}
    if args.config:
        try:
            def _reject_nf(tok):
                raise ValueError(f"Non-finite JSON constant: {tok!r}")
            with open(args.config) as cf:
                _loaded_cfg = json.load(cf, parse_constant=_reject_nf)
            if not isinstance(_loaded_cfg, dict):
                raise ValueError("config JSON root must be an object")
            cfg.update(_loaded_cfg)
        except Exception as e:
            logger.error(f"Failed to load --config {args.config}: {e}")
            sys.exit(1)

    logger.info("Initializing Hybrid LDE (Logic Delay Estimator)...")

    _cache_path = "" if args.no_cache else (args.cache or "")
    _cache_write_enabled = False
    _cache_pk = None
    _cache_ordered_inputs = ()
    _cache_incdirs = ()
    _cache_filelist_paths = ()
    _cache_has_ylib = False
    if _cache_path:
        _bypass_why = _cache_bypass_reason(args, cfg)
        if _bypass_why:
            logger.info("[CACHE] bypassed due to diagnostic/shard mode (%s)", _bypass_why)
            _cache_path = ""
        else:
            try:
                _cache_pk, _cache_ordered_inputs, _cache_incdirs, _cache_filelist_paths, _cache_has_ylib = (
                    _compute_cache_inputs(args, cfg, slang_args, logger)
                )
                _cache_write_enabled = not bool(args.cache_readonly)
            except Exception as _ce:
                logger.warning("[CACHE] provenance setup failed (%s) -- bypassing cache", _ce)
                _cache_path = ""
            if _cache_path:
                _has_glob_src = any(
                    (not os.path.isfile(_p) or glob.has_magic(_p))
                    for _p in (list(_cache_ordered_inputs or ()) + list(_cache_filelist_paths or ()))
                )
            else:
                _has_glob_src = False
            if _cache_path and _has_glob_src:
                logger.info(
                    "[CACHE] bypassed due to glob or non-regular source path"
                )
                _cache_write_enabled = False
                _cache_path = ""
            elif _cache_path and _cache_has_ylib and os.path.isfile(_cache_path):
                logger.info(
                    "[CACHE] Tier-1 bypassed due to -y/libdir library search dirs "
                    "(verifying via parse/elaborate)"
                )
            elif _cache_path and os.path.isfile(_cache_path):
                _t1_res = incremental.try_tier1_warm_hit(
                    _cache_path, _cache_pk, _cache_incdirs, logger
                )
                if _t1_res is not None:
                    _t1_top = _t1_res["top_name"]
                    _t1_pm = _t1_res.get("port_map") or {}
                    _t1_ab = _t1_res.get("autobind")
                    if isinstance(_t1_ab, dict):
                        fo4_state._AUTOBIND.clear()
                        fo4_state._AUTOBIND.update(_t1_ab)
                    _t1_hr = _t1_res.get("hier")
                    if isinstance(_t1_hr, dict):
                        fo4_state._HIER.clear()
                        fo4_state._HIER.update(_t1_hr)
                    _t1_td = {
                        _k: (_v[0], _v[1])
                        for _k, _v in _t1_res["temp_delays"].items()
                    }
                    _t1_ep_raw = _t1_res.get("ep_note")
                    _t1_ep_note = (
                        (list(_t1_ep_raw[0]), _t1_ep_raw[1], _t1_ep_raw[2])
                        if isinstance(_t1_ep_raw, list) and len(_t1_ep_raw) == 3
                        else None
                    )
                    _t1_ab_raw = _t1_res.get("ab_note")
                    _t1_ab_note = (
                        (_t1_ab_raw[0], _t1_ab_raw[1])
                        if isinstance(_t1_ab_raw, list) and len(_t1_ab_raw) == 2
                        else None
                    )
                    logger.info(
                        "[CACHE] Tier-1 warm hit: skipping parse/elaborate/walk (%d roots)",
                        len(_t1_td),
                    )
                    _t1_fd, _t1_filt, _t1_csites, _t1_cnote = _build_filtered_report(
                        _t1_td, args, _t1_top, _t1_pm, logger,
                        global_signal_map=None,
                        _timed_out_roots=set(),
                        _ep_note=_t1_ep_note,
                        _ab_note=_t1_ab_note,
                        _capped_taint_by_root=None,
                        emit_xcheck=False,
                    )
                    _write_filtered_report(
                        _t1_filt, args, _t1_top, logger,
                        _timed_out_roots=set(),
                        _ep_note=_t1_ep_note,
                        _ab_note=_t1_ab_note,
                        _capped_report_note=_t1_cnote,
                        _not_attempted_roots=[],
                    )
                    return 0

    pyslang = _load_pyslang()
    mock_file = None
    if cfg["macro_defines"]:
        # M6: unique tempfile (no fixed-name collision between concurrent runs
        # in one CWD, no litter in the user's working dir); removed on EVERY exit
        # path by main()'s try/finally.
        _tf = tempfile.NamedTemporaryFile(mode="w", suffix=".sv",
                                          prefix="_lde_macro_defines_",
                                          delete=False)
        _tf.write("\n".join(cfg["macro_defines"]) + "\n")
        _tf.close()
        mock_file = _tf.name
        _MOCK_FILE[0] = mock_file

    # DISCRIMINATOR: a -f/-F <filelist> in the passthrough args means the
    # filelist invocation (e.g. `--top top_mod -f design.f`).
    # Direct .sv invocations (no -f) take the existing
    # command-line path unchanged -> byte-identical goldens. The filelist path
    # uses the PROGRAMMATIC single-unit build because the venv-rebuilt pyslang
    # can't expand a filelist AND keep --single-unit (see
    # _build_single_unit_compilation).
    _filelists = []
    _cli_incdirs, _cli_defines, _cli_sources = [], [], []
    _k = 0
    while _k < len(slang_args):
        _a = slang_args[_k]
        if _a in ("-f", "-F") and _k + 1 < len(slang_args):
            # B2: collect EVERY -f/-F in order -- a scalar here silently
            # dropped all but the last filelist (dropped RTL = under-count).
            _filelists.append(slang_args[_k + 1]); _k += 2; continue
        if _a == "-v" and _k + 1 < len(slang_args):
            _cli_sources.append(slang_args[_k + 1]); _k += 2; continue
        if _a in ("-y", "--libdir", "--lib-dir", "-Y", "--libext", "--libmap") and _k + 1 < len(slang_args):
            _k += 2; continue
        if _a.startswith("+incdir+"):
            for _d in _a[len("+incdir+"):].split("+"):
                if _d:
                    _cli_incdirs.append(_d)
        elif _a in ("-I", "--include-directory", "-isystem", "--isystem") and _k + 1 < len(slang_args):
            _cli_incdirs.append(slang_args[_k + 1]); _k += 2; continue
        elif _a.startswith("-I") and len(_a) > 2:
            _cli_incdirs.append(_a[2:])
        elif _a.startswith("--include-directory="):
            _cli_incdirs.append(_a.split("=", 1)[1])
        elif _a.startswith(("-isystem=", "--isystem=")):
            _cli_incdirs.append(_a.split("=", 1)[1])
        elif _a.startswith("+define+"):
            for _df in _a[len("+define+"):].split("+"):
                if _df:
                    _cli_defines.append(_df)
        elif _a in ("-D", "--define-macro") and _k + 1 < len(slang_args):
            _cli_defines.append(slang_args[_k + 1]); _k += 2; continue
        elif _a.startswith("-D") and len(_a) > 2:
            _cli_defines.append(_a[2:])
        elif _a.startswith("--define-macro="):
            _cli_defines.append(_a.split("=", 1)[1])
        elif _a in _SLANG_EXTRA_VALUE_OPTS and _k + 1 < len(slang_args):
            _k += 2; continue
        elif not _a.startswith("-") and not _a.startswith("+"):
            _cli_sources.append(_a)
        _k += 1

    _source_raced = False
    _pre_parse_snaps = {}
    _post_parse_f_snaps = None
    _post_parse_i_snaps = None
    _post_parse_inc_res = None
    _post_parse_rev_inc = None
    if _cache_write_enabled:
        _skip_abs_pre = os.path.abspath(mock_file) if mock_file else ""
        for _pp in list(_cache_ordered_inputs or ()) + list(_cache_filelist_paths or ()) + ([args.config] if args.config else []):
            if _pp:
                _ap = os.path.abspath(_pp)
                if _ap != _skip_abs_pre and os.path.isfile(_ap):
                    try:
                        _pre_parse_snaps[_ap] = cache_contract.snapshot_file(_ap)
                    except OSError:
                        _source_raced = True

    driver = None
    if _filelists:
        _t_phase_start = time.time()
        logger.info("Parsing & Elaborating RTL sources...")
        _tree_prog, _sm_prog, _nbuf = _build_single_unit_tree(
            _filelists, _cli_incdirs, _cli_defines, _cli_sources,
            mock_file, logger)
        # W15 autobind (CP1): syntax sentinel scan on the parsed tree BEFORE
        # the one-and-only elaboration; on trigger the compilation is rooted
        # at the auto-selected parent instead of the bare --top.
        # W4 --hier: skip autobind parent-search -- params are bound by
        # the --top elaboration; --hier selects the target below.
        _eff_top = args.top if args.hier else _ab_prepare([_tree_prog], args.top, logger)
        comp = _compile_single_unit_tree(_tree_prog, _eff_top, logger)
        _t_parse = time.time()
        logger.info(f"[PROFILE] Parse + Elaborate: {_t_parse - _t_phase_start:.2f}s "
                    f"(programmatic single-unit, {_nbuf} buffers)")
    else:
        slang_args.insert(0, "lde")
        if mock_file: slang_args.insert(1, mock_file)

        if "--single-unit" not in slang_args: slang_args.append("--single-unit")
        if args.workers > 1:
            _has_threads_opt = any(
                a in ("-j", "--threads")
                or a.startswith("-j=")
                or a.startswith("--threads=")
                or (a.startswith("-j") and len(a) > 2 and a[2:].isdigit())
                for a in slang_args[1:]
            )
            if not _has_threads_opt:
                slang_args.extend(["-j", "1"])
        if args.top: slang_args.extend(["--top", args.top])

        # pyslang packaging differs across hosts: some expose Driver at top level,
        # some under the driver submodule
        driver = pyslang.driver.Driver() if hasattr(pyslang, "driver") else pyslang.Driver()
        driver.addStandardArgs()

        try: parsed_ok = driver.parseCommandLine(slang_args)
        except TypeError: parsed_ok = driver.parseCommandLine(shlex.join(slang_args))

        if not parsed_ok or not driver.processOptions():
            # m9: pyslang already printed its specific `error:` line(s) to
            # stderr; add our own context so the exit is attributable.
            logger.error("slang rejected the command line / filelist options "
                         "(see the 'error:' line(s) above from pyslang)")
            sys.exit(1)

        _t_phase_start = time.time()
        logger.info("Parsing & Elaborating RTL sources...")
        driver.parseAllSources()
        comp = driver.createCompilation()
        _t_parse = time.time()
        logger.info(f"[PROFILE] Parse + Elaborate: {_t_parse - _t_phase_start:.2f}s")

        # W15 autobind (driver path): scan the parsed trees; on trigger,
        # re-root a FRESH compilation at the auto-selected parent. The first
        # compilation was never elaborated (pyslang elaborates lazily at
        # getRoot/getAllDiagnostics), so the triggered path still performs a
        # single elaboration (CP1); the untriggered path is byte-identical.
        _dtrees = list(comp.getSyntaxTrees())
        _eff_top = args.top if args.hier else _ab_prepare(_dtrees, args.top, logger)
        if fo4_state._AUTOBIND.get("active"):
            _copts2 = pyslang.ast.CompilationOptions()
            _copts2.topModules = {_eff_top}
            _comp2 = pyslang.ast.Compilation(pyslang.Bag([_copts2]))
            for _dt in _dtrees:
                _comp2.addSyntaxTree(_dt)
            comp = _comp2

    # B1 compilation gate: W15-C4 moved the gate AFTER target-instance
    # resolution (Reachability-Scoped Diagnostics, ruled) -- diagnostics are
    # collected during elaboration but gated against the analysis cone's
    # source-file closure, so a broken SIBLING cone under an auto-selected
    # parent (e.g. external sim models absent from a synthesis filelist by design)
    # WARNs instead of blocking the target analysis. Non-autobind runs gate
    # exactly as before (every error fatal). See the call below the target
    # selection block.
    _b1_sm = (getattr(comp, "sourceManager", None)
              or (getattr(driver, "sourceManager", None) if driver is not None else None))

    if _cache_write_enabled and not _source_raced:
        try:
            _post_parse_f_snaps, _post_parse_i_snaps, _post_parse_inc_res, _post_parse_rev_inc = (
                incremental.collect_loaded_files(
                    comp, _b1_sm, _cache_ordered_inputs, _cache_filelist_paths,
                    args.config, mock_file,
                )
            )
            _post_by_path = {_s[0]: _s for _s in (_post_parse_f_snaps + _post_parse_i_snaps)}
            for _ap, _pre_s in _pre_parse_snaps.items():
                _post_s = _post_by_path.get(_ap)
                if _post_s is None or _post_s[2] != _pre_s[2] or _post_s[5] != _pre_s[5]:
                    _source_raced = True
                    break
            if not _source_raced and _b1_sm is not None:
                _skip_abs_post = os.path.abspath(mock_file) if mock_file else ""
                for _bid in _b1_sm.getAllBuffers():
                    _ap = incremental.real_file_buffer_path(_b1_sm, _bid)
                    if not _ap or _ap == _skip_abs_post:
                        continue
                    if not os.path.isfile(_ap):
                        _source_raced = True
                        break
                    _post_s = _post_by_path.get(_ap)
                    if _post_s is None:
                        _source_raced = True
                        break
                    try:
                        _stxt = _b1_sm.getSourceText(_bid)
                    except Exception:
                        _source_raced = True
                        break
                    if isinstance(_stxt, str):
                        if _stxt.endswith("\x00"):
                            _stxt = _stxt[:-1]
                        _bsha = hashlib.sha256(_stxt.encode("utf-8", errors="surrogateescape")).hexdigest()
                    elif isinstance(_stxt, (bytes, bytearray)):
                        _braw = bytes(_stxt[:-1] if _stxt.endswith(b"\x00") else _stxt)
                        _bsha = hashlib.sha256(_braw).hexdigest()
                    else:
                        _source_raced = True
                        break
                    if _bsha != _post_s[5]:
                        _source_raced = True
                        break
        except Exception:
            _source_raced = True

    # C1b: seed the scope walkers' type table and arm the branch-taken trace
    # before either walker runs.
    _WALK_TAG.clear()
    _WALK_TAG_MISS[0] = 0
    del _WALK_TRACE[:]
    _WALK_TRACE.written = 0
    _walk_tag_seed()
    hierarchy._deepfind_seed()
    _WALK_TRACE_ON[0] = bool(env_raw("LDE_WALKER_TRACE"))
    if _WALK_TRACE_ON[0]:
        _WALK_TRACE_PATH[0] = env_raw("LDE_WALKER_TRACE", "")
        _WALK_TRACE_FH[0] = open(_WALK_TRACE_PATH[0], "w")

    # Register user packages so _is_parameter_name can resolve package-imported
    # parameters (`import pkg::*; ... PKG_NENT`). Skip `std` (built-in) -- it
    # only contains class types, not parameters we'd const-fold.
    try:
        for _pkg in comp.getPackages():
            _pname = getattr(_pkg, "name", "")
            if _pname and _pname != "std":
                fo4_state._PACKAGE_BODIES.append(_pkg)
        logger.debug(f"[PKG] registered {len(fo4_state._PACKAGE_BODIES)} package(s): "
                     f"{[getattr(p,'name','') for p in fo4_state._PACKAGE_BODIES]}")
    except Exception as _e:
        # B8 (fail-loud): with zero packages registered, package-imported
        # parameters stop const-folding and pkg functions never inline --
        # silent numeric change in both directions. Refuse.
        logger.error("[PKG] package enumeration FAILED: %r -- package-imported "
                     "parameters/functions would silently stop resolving; "
                     "refusing to continue.", _e)
        sys.exit(1)

    if args.lint:
        # lint mode has no analysis cone: keep the pre-C4 semantics exactly
        # (any error-severity diagnostic prints + exits non-zero).
        _fail_on_error_diags(comp, _b1_sm, "compile")
        sys.exit(0)

    # Determine reachable module DEFINITION names from --top via pyslang's
    # elaborated hierarchy BEFORE walking ASTs. Big design libraries can have
    # 1000+ modules in source; only ~10 are actually reachable from a given
    # top, and walking the rest dominates total runtime.
    _t_reach_start = time.time()
    root = get_safe(comp, "getRoot")
    top_instances = list(get_safe(root, "topInstances", []))
    target_inst = None
    if top_instances:
        if args.hier:
            # W4 --hier: resolve an explicit instance path under --top (the
            # elaboration root). LOUD near-miss on miss; no autobind.
            target_inst = _hier_resolve(top_instances, args, logger)
        elif fo4_state._AUTOBIND.get("active"):
            # W15 autobind: the compilation is rooted at the auto-selected
            # parent; descend the chain to the requested --top instance and
            # run the post-bind gate (sentinel isOverridden assertion +
            # value-param diff) on it.
            target_inst = _ab_select_target(top_instances, logger)
            _ab_verify_and_report(target_inst, logger)
        elif args.top:
            for _inst in top_instances:
                if get_safe(_inst, "name") == args.top:
                    target_inst = _inst
                    break
            if target_inst is None:
                target_inst = top_instances[0]
        else:
            if len(top_instances) > 1:
                # m10: silent instance[0] default hid the other tops entirely.
                logger.warning("no --top given and %d top instances exist: %s "
                               "-- analyzing %r only (pass --top to choose)",
                               len(top_instances),
                               [get_safe(_i, "name", "?") for _i in top_instances],
                               get_safe(top_instances[0], "name", "?"))
            target_inst = top_instances[0]

    # W15-C4 B1 gate (Reachability-Scoped Diagnostics, ruled): now that the
    # target instance is resolved, gate the collected diagnostics. Autobind:
    # fatal only inside the target subtree's source-file closure (or
    # unmappable -- conservative); outside -> LOUD WARN + proceed. Bare top:
    # closure=None -> every error fatal, byte-equivalent to the pre-C4 gate.
    if ((fo4_state._AUTOBIND.get("active") or fo4_state._HIER.get("active"))
            and target_inst is not None and _b1_sm is not None):
        # scoped diagnostics: --hier analyzes a subtree of the --top elab, so
        # sibling cones (e.g. the SX flavor when analyzing LS) are out-of-cone
        # WARN, not fatal -- same rule as autobind.
        _cone = fo4_state._HIER.get("inst_name") or args.top
        _fail_on_error_diags(comp, _b1_sm, "compile",
                             closure_files=_b1_closure_files(target_inst, _b1_sm),
                             cone_top=_cone, logger=logger)
    else:
        # bare top (closure = whole compilation) OR no SourceManager to map
        # files with (conservative): every error fatal, pre-C4 semantics.
        _fail_on_error_diags(comp, _b1_sm, "compile")

    reachable_defs = set()
    if target_inst is not None:
        # Perf (reachable-scan dedup): repeated instantiations of the SAME
        # definition with the SAME complete parameter binding (e.g. 40
        # identical per-slot muxes under an array generate, each hiding a
        # NumIn x Width transpose subtree) contribute the same def names --
        # walk the first, skip the rest. Bench gred_xxl (40x100x32):
        # reachable scan dominated by exactly this re-walking.
        _reach_visited = set()
        def _collect_reachable(sym, depth=0):
            if depth > 64: return
            # Selection guard (P2 walk-only-selected): an if/case-generate
            # elaborates BOTH branches; the not-taken one is a GenerateBlock
            # with isUninstantiated=True whose instances are UninstantiatedDef
            # stubs. Never descend into it. For-genvar generates are unrolled
            # by slang into concrete slots, so the guard is decidable on every
            # GenerateBlock (selected=False / unselected=True), uniformly for
            # for/conditional/nested forms. Capturing the stubs' definitionName
            # instead (stage-1) pulled unselected-branch modules into
            # module_map and cross-wired false cones.
            if getattr(sym, 'isUninstantiated', False):
                if _WALK_TRACE_ON[0]:
                    _WALK_TRACE.append(f"reach-enter|{getattr(sym, 'name', '')}|"
                                       f"{str(getattr(sym, 'kind', ''))}|unsel-return")
                return
            body = getattr(sym, 'body', None)
            if body is not None:
                # Instance symbol: record its module definition; iterate its body.
                defn = getattr(body, 'definition', None)
                name = getattr(defn, 'name', '') if defn is not None else ''
                if name and name not in reachable_defs:
                    reachable_defs.add(name)
                if name:
                    _vk = _reachable_visit_key(body, name)
                    if _vk is not None:
                        if _vk in _reach_visited:
                            if _WALK_TRACE_ON[0]:
                                _WALK_TRACE.append(
                                    f"reach-enter|{getattr(sym, 'name', '')}|"
                                    f"{str(getattr(sym, 'kind', ''))}|dedup-return|{name}")
                            return  # identical instantiation already walked
                        _reach_visited.add(_vk)
                scope = body
                if _WALK_TRACE_ON[0]:
                    _WALK_TRACE.append(f"reach-enter|{getattr(sym, 'name', '')}|"
                                       f"{str(getattr(sym, 'kind', ''))}|body|{name}")
            else:
                # Generate scope (GenerateBlock / GenerateBlockArray): no
                # `.body`; iterate the symbol itself so instances nested in
                # SELECTED generate blocks are reached. Their module defs are
                # captured by the body.definition path above -- the same plain-
                # instance path as a non-generate instance. No definitionName
                # capture here: UninstantiatedDef only appears under unselected
                # branches (or for genuinely missing modules, unwalkable anyway).
                scope = sym
                if _WALK_TRACE_ON[0]:
                    _WALK_TRACE.append(f"reach-enter|{getattr(sym, 'name', '')}|"
                                       f"{str(getattr(sym, 'kind', ''))}|genscope")
            try:
                for m in scope:
                    # C1b: _walk_tag(m) is the same verdict the
                    # `str(getattr(m,'kind',''))` substring cascade gave, at
                    # type-dispatch cost. Recurse into: sub-instances (have a
                    # body), generate scopes (GenerateBlock /
                    # GenerateBlockArray), and InstanceArray (`mod u_x [N-1:0]
                    # (...)`, no genvar loop -- W24-A-ii same-class fix: the
                    # array itself has no `.body`, so without this it is
                    # invisible to BOTH this filter and the
                    # `isUninstantiated`/body checks inside
                    # _collect_reachable, and its definition never becomes
                    # reachable -- a strict blocker for the array-instance
                    # fixture, not just a psig-channel gap). Deliberately
                    # NOT UninstantiatedDef -- see selection guard above.
                    _tag = _walk_tag(m)
                    _rec = (_tag in ('genblock', 'genarray', 'instarray')
                            or getattr(m, 'body', None) is not None)
                    if _WALK_TRACE_ON[0]:
                        _WALK_TRACE.append(
                            f"reach|{getattr(sym, 'name', '')}|"
                            f"{str(getattr(m, 'kind', ''))}|"
                            f"{getattr(m, 'name', '')}|"
                            f"{'recurse' if _rec else 'skip'}")
                    if _rec:
                        _collect_reachable(m, depth + 1)
            except TypeError:
                pass  # symbol is not an iterable scope
            # B6: no broad except here -- any other exception PROPAGATES.
            # (A debug-swallow silently truncated reachable_defs -> modules
            # never walked -> under-count.)
        _collect_reachable(target_inst)

    if args.top and not fo4_state._AUTOBIND.get("active"):
        # (under autobind the compilation root is the parent, so args.top is
        # deliberately NOT among top_instances -- the target was already
        # resolved and post-bind-verified by _ab_select_target above)
        found_top = False
        for _inst in top_instances:
            if get_safe(_inst, "name") == args.top:
                found_top = True
                break
        if not found_top:
            logger.error(f"Top module '{args.top}' not found or contains 0 reachable instances.")
            sys.exit(1)

    if len(reachable_defs) == 0:
        _err_top = args.top if args.top else (get_safe(target_inst, "name", "") or "")
        logger.error(f"Top module '{_err_top}' not found or contains 0 reachable instances.")
        sys.exit(1)

    elaborator_body = get_safe(target_inst, "body") if target_inst else None
    if fo4_state._HIER.get("active"):
        # module_map / build_hybrid_hierarchy are keyed by the module
        # DEFINITION name -- use it (not the instance label) so the traversal
        # resolves; the analyzed instance is identified by the [hier] line and
        # the .rpt Bind header (which carry the full hierarchicalPath).
        top_name = (fo4_state._HIER.get("definition")
                    or get_safe(get_safe(target_inst, "body"), "definition", None) and
                    get_safe(get_safe(target_inst, "body").definition, "name", "")
                    or get_safe(target_inst, "name", ""))
    else:
        top_name = args.top if args.top else (get_safe(target_inst, "name", "") or "")
    logger.info(f"[PROFILE] Reachable scan: {time.time() - _t_reach_start:.2f}s, "
                f"{len(reachable_defs)} reachable definitions from top={top_name!r}")
    # W2-C4 rideshare (ruled): the full module list drops to DEBUG -- the
    # [PROFILE] line above already carries the count.
    logger.debug(f"[DEBUG-REACHABLE] {sorted(list(reachable_defs))}")

    # P0 (param print): dump the top module's ELABORATED parameter/localparam
    # concrete values (post-elaboration constants from slang, not symbolic) so
    # the operator can eyeball the width/count params (WPredReg, NIduSdbDataReq,
    # MaxLdStConsRegs, ...) that drive timing. Pure observation -- reads only
    # the elaborated body, touches no map / no delay logic. Best-effort: any
    # failure is swallowed so it can never affect a run.
    try:
        _tbody = get_safe(target_inst, "body")
        _sm = getattr(comp, "sourceManager", None) or getattr(driver, "sourceManager", None)
        if _tbody is not None:
            _params = []
            for _m in _tbody:
                if "Parameter" in str(getattr(_m, "kind", "")):
                    _pn = getattr(_m, "name", "") or ""
                    if not _pn:
                        continue
                    try:
                        _pv = getattr(_m, "value", None)
                    except Exception:
                        _pv = None
                    # C2: TypeParameterSymbol has no .value -- printing
                    # `T = None` is noise; skip type params entirely.
                    if _pv is None:
                        continue
                    _loc = getattr(_m, "location", None)
                    _file = ""
                    if _sm and _loc:
                        try:
                            _file = _sm.getFileName(_loc)
                        except Exception:
                            _file = ""
                    if not _file:
                        _file = "<unknown>"
                    _params.append((_pn, _pv, _file))
            if _params:
                _w = max(len(_pn) for _pn, _, _ in _params)
                # W2-C4 rideshare (ruled): keep ONE count line at INFO; the
                # per-param dump drops to DEBUG (can be dozens of lines on large designs).
                logger.info(f"[PARAMS] top={top_name!r} elaborated "
                            f"parameter/localparam values ({len(_params)}) "
                            f"-- full dump at DEBUG (-v)")
                for _pn, _pv, _file in _params:
                    logger.debug(f"[PARAMS]   {_pn:<{_w}} = {_pv} (Source: {_file})")
    except Exception as _e:
        logger.debug(f"[PARAMS] top-parameter dump skipped: {_e}")

    # Pre-descent baseline reachable set (body-only iteration, no generate
    # descent -- the eacceafd rule). Defines the lazy frontier: only types
    # OUTSIDE this set are deferred/stubbed; types inside it keep the
    # baseline's eager composition exactly (endpoint set included).
    fo4_state._PLAIN_REACHABLE.clear()
    if target_inst is not None:
        def _collect_plain(sym, depth=0):
            if depth > 64: return
            body = getattr(sym, 'body', None)
            if body is None: return
            defn = getattr(body, 'definition', None)
            name = getattr(defn, 'name', '') if defn is not None else ''
            if name:
                if name in fo4_state._PLAIN_REACHABLE: return
                fo4_state._PLAIN_REACHABLE.add(name)
            try:
                for m in body:
                    if getattr(m, 'body', None) is not None:
                        _collect_plain(m, depth + 1)
            except TypeError:
                pass
            # B6: no broad except -- any other exception PROPAGATES (a swallow
            # here silently shrank _PLAIN_REACHABLE -> wrong lazy frontier).
        _collect_plain(target_inst)

    # Site-occurrence survey for the lazy-splice selection check: one pass over
    # the elaborated tree (INCLUDING uninstantiated generate blocks -- this is
    # a survey, not a walk), counting per (parent def, child inst name) how
    # many occurrences are concrete Instances vs UninstantiatedDef stubs. A
    # site with uninst-only occurrences is a globally-unselected generate
    # branch: it is parked as a permanent leaf and never composed.
    fo4_state._LAZY_SITES.clear()
    fo4_state._SITE_OCC.clear()
    fo4_state._IFGEN_SELECTION.clear()
    fo4_state._PSIG_MODULE_MAP.clear()
    fo4_state._MODULE_CONST_MAPS.clear()
    fo4_state._PSIG_CONST_MAPS.clear()
    fo4_state._MODULE_WALK_SPEC.clear()
    fo4_state._PSIG_LAZY_RECIPES.clear()
    fo4_state._ALL_WIDTH_BODIES_CACHE.clear()
    fo4_state._INST_ALL_PARAMS_CACHE.clear()
    fo4_state._PATH_PSIG_BODIES.clear()
    fo4_state._PARTIAL_PSIG_CACHE.clear()
    fo4_state._PKG_EXPORT_NAMES.clear()
    fo4_state._PKG_PARAMS.clear()
    fo4_state._SIGMAP_PARAM_SYM.clear()
    fo4_state._PARAM_SYM_OUT[0] = None
    fo4_state._PARAM_SYM_KEYS.clear()
    fo4_state._PARAM_SYM_READS.clear()
    fo4_state._ARRAY_PARAM_SYM_INDEX.clear()
    fo4_state._FOLDED_READS_OUT[0] = None
    fo4_state._SIGMAP_FOLDED_READS.clear()
    fo4_state._FOLDED_SELECT_READS.clear()
    fo4_state._OPT_WRITE_OUT[0] = None
    fo4_state._OPTIONAL_WRITE_DEPTH[0] = 0
    fo4_state._COND_ELSE_DEPTH[0] = 0
    fo4_state._SIGMAP_OPT_WRITES.clear()
    fo4_state._OPTIONAL_WRITE_KEYS.clear()
    fo4_state._PSIG_ACTIVE_DEFS.clear()
    # W15-C5 (ruled): param-unresolved is GLOBAL once-per-name -- this phase
    # clear (survey -> extract boundary) was re-arming it, printing every
    # unresolved param twice (previously duplicated across phases).
    _keep_once = {k for k in fo4_state._PSIG_WARNED
                  if isinstance(k, tuple) and k and k[0] == "param-unresolved"}
    fo4_state._PSIG_WARNED.clear()
    fo4_state._PSIG_WARNED.update(_keep_once)
    fo4_state._PSIG_CTX[0] = None
    fo4_state._PSIG_STATS[0] = fo4_state._PSIG_STATS[1] = 0
    fo4_state._PSIG_STATS[2] = 0.0
    del fo4_state._PSIG_SCAN_HITS[:]
    del fo4_state._PSIG_SURVEY_DEFS[:]
    fo4_state._PSIG_RESOLVE_STATS.clear()
    fo4_state._PSIG_WALK_LOOKUPS[0] = fo4_state._PSIG_WALK_LOOKUPS[1] = 0
    del fo4_state._PSIG_CONFLICT_DROPPED[:]
    fo4_state._PSIG_IN_LOOP[0] = 0
    fo4_state._PSIG_WIDTH_BODIES.clear()
    _t_occ_start = time.time()
    _top_dname = ""
    _surveyed_defs = set()
    _surveyed_psigs = {}
    _surveyed_failed_defs = set()
    _survey_truncated = [False]
    if target_inst is not None:
        # psig_ctx: [psig_or_None, body_symbol] -- psig computed lazily on the
        # FIRST named bare GenerateBlock under this instance body, so bodies
        # without the construct pay nothing. in_array: GenerateBlockArray
        # entries are themselves GenerateBlock kinds (genvar slots, handled by
        # the existing LoopGenerate machinery) -- recorded into the SEPARATE
        # loop_sel/loop_unsel space (beta1): loop-INVARIANT in-loop if-gens
        # select identically in every slot, so the per-slot records agree;
        # genvar-conditional ones disagree and are dropped PER-LABEL by the
        # loop-space conflict pass below (the walk-side free-identifier check
        # declines those anyway -- the drop is the backstop). in_unsel: inside
        # an UNSELECTED generate subtree nothing is a selection decision --
        # recording its interior labels as unsel poisons the loop space with
        # false conflicts (the dead Slow==0 arm's gen_or/gen_and/gen_xor
        # collide with gen_bit's identically-named LIVE arms). fo4_state._SITE_OCC
        # counting and recursion are unaffected by in_unsel.
        def _record_inst_psig(_def_name, _body_obj):
            if not _def_name or _body_obj is None:
                return
            try:
                _ps = _psig_of_body(_body_obj)
                _surveyed_defs.add(_def_name)
                if not _ps:
                    return
                _iparams = _int_params_of_body(_body_obj)
                _surveyed_psigs.setdefault(_def_name, {}).setdefault(_ps, _iparams)
                rec = fo4_state._IFGEN_SELECTION.setdefault(
                    _def_name, {}).setdefault(
                        _ps,
                        {'sel': set(), 'unsel': set(),
                         'loop_sel': set(), 'loop_unsel': set(),
                         'params': None})
                if rec['params'] is None:
                    rec['params'] = _iparams
            except Exception as _se:
                _surveyed_failed_defs.add(_def_name)
                fo4_state._IFGEN_FALLBACK_COUNT[0] += 1
                _psig_warn_once(("survey-inst", _def_name),
                                f"inst psig record failed: {_se!r}")

        def _survey_instarray(_arr, _mname, _parent_def, _depth):
            if _depth > 200:
                _survey_truncated[0] = True
                return
            try:
                _elems = list(_arr)
            except TypeError:
                _elems = []
            for _e in _elems:
                _ebody = getattr(_e, 'body', None)
                if _ebody is not None:
                    fo4_state._SITE_OCC.setdefault((_parent_def, _mname), [0, 0])[0] += 1
                    _edefn = getattr(_ebody, 'definition', None)
                    _ecdef = getattr(_edefn, 'name', '') if _edefn is not None else ''
                    if _ecdef:
                        fo4_state._SITE_SELTYPE.setdefault(
                            (_parent_def, _mname), set()).add(_ecdef)
                        _record_inst_psig(_ecdef, _ebody)
                    _survey_sites(_ebody, _ecdef, _depth + 1,
                                  psig_ctx=[None, _ebody], in_array=False)
                else:
                    _etag = _walk_tag(_e)
                    if _etag == 'instarray':
                        _survey_instarray(_e, _mname, _parent_def, _depth + 1)
                    elif _etag == 'uninst':
                        fo4_state._SITE_OCC.setdefault((_parent_def, _mname), [0, 0])[1] += 1

        def _survey_sites(scope, parent_def, depth=0, psig_ctx=None,
                          in_array=False, in_unsel=False):
            if depth > 200:
                _survey_truncated[0] = True
                return
            try:
                # C1b: iterate the scope DIRECTLY -- the loop never indexes or
                # re-iterates, and `iter()` raises TypeError on a non-iterable
                # scope exactly where `list()` did.
                _members = iter(scope)
            except TypeError:
                return
            for m in _members:
                mbody = getattr(m, 'body', None)
                if mbody is not None:
                    mname = getattr(m, 'name', '') or ''
                    if _WALK_TRACE_ON[0]:
                        _WALK_TRACE.append(f"survey|{parent_def}|"
                                           f"{str(getattr(m, 'kind', ''))}|{mname}|body")
                    fo4_state._SITE_OCC.setdefault((parent_def, mname), [0, 0])[0] += 1
                    _defn = getattr(mbody, 'definition', None)
                    _cdef = getattr(_defn, 'name', '') if _defn is not None else ''
                    # W6b'-C1: per-(parent, inst-name) SELECTED elaborated
                    # type(s). Same-named instantiation rows across generate
                    # arms share the site key; a row whose type is absent
                    # from this set is the unselected-arm sibling.
                    if _cdef:
                        fo4_state._SITE_SELTYPE.setdefault(
                            (parent_def, mname), set()).add(_cdef)
                        _record_inst_psig(_cdef, mbody)
                    _survey_sites(mbody, _cdef, depth + 1,
                                  psig_ctx=[None, mbody], in_array=False)
                    continue
                # The classification is read only past the body branch; it is
                # deferred so the ~65% plain members (Parameter/
                # ContinuousAssign/Genvar: no body, not generate/
                # uninstantiated -> survey does nothing) skip it. Instance
                # detection still keys off body presence (NOT the class --
                # ProceduralBlock has a body but no 'Instance' in its kind).
                # C1b: _walk_tag(m) replaces `str(getattr(m,'kind',''))` +
                # substring cascade with the same verdict at type-dispatch
                # cost, and `.name` is now fetched inside the arm that uses it
                # (the generate arm fetches it only when the cheap guards
                # already passed, so array slots and unselected/psig-less
                # subtrees never pay the ~10 us name read).
                _tag = _walk_tag(m)
                if _WALK_TRACE_ON[0]:
                    _WALK_TRACE.append(f"survey|{parent_def}|"
                                       f"{str(getattr(m, 'kind', ''))}|"
                                       f"{getattr(m, 'name', '')}|{_tag or 'none'}")
                if _tag == 'uninst':
                    mname = getattr(m, 'name', '') or ''
                    fo4_state._SITE_OCC.setdefault((parent_def, mname), [0, 0])[1] += 1
                elif _tag == 'instarray':
                    # W24-A-ii: an array-of-instances declaration (`mod
                    # u_x [N-1:0] (...)`, no genvar loop) has no `.body` of
                    # its own -- recurse into 1-D or multi-dimensional elements
                    # so every resolved instance and def below it is surveyed.
                    mname = getattr(m, 'name', '') or ''
                    _survey_instarray(m, mname, parent_def, depth)
                elif _tag == 'genblock' or _tag == 'genarray':
                    _is_arr = _tag == 'genarray'
                    _m_unsel = bool(getattr(m, 'isUninstantiated', False))
                    # `mname` is only ever READ by the selection record below,
                    # so the three free guards are tested first and the ~10 us
                    # name read happens only if they all pass (C1b): array
                    # slots, unselected subtrees and psig-less scopes never
                    # pay it, and neither does an anonymous block beyond the
                    # single read that proves it anonymous.
                    if not _is_arr and psig_ctx is not None and not in_unsel:
                        mname = getattr(m, 'name', '') or ''
                    else:
                        mname = ''
                    if mname:
                        # L1: record this named bare generate block's selection
                        # for (parent def, psig). Single criterion:
                        # isUninstantiated from elaboration. Module space and
                        # loop (in-array) space are disjoint record sets.
                        try:
                            if psig_ctx[0] is None:
                                psig_ctx[0] = _psig_of_body(psig_ctx[1])
                            rec = fo4_state._IFGEN_SELECTION.setdefault(
                                parent_def, {}).setdefault(
                                    psig_ctx[0],
                                    {'sel': set(), 'unsel': set(),
                                     'loop_sel': set(), 'loop_unsel': set(),
                                     'params': None})
                            if rec['params'] is None:
                                rec['params'] = _int_params_of_body(psig_ctx[1])
                            if in_array:
                                (rec['loop_unsel'] if _m_unsel
                                 else rec['loop_sel']).add(mname)
                            else:
                                (rec['unsel'] if _m_unsel
                                 else rec['sel']).add(mname)
                        except Exception as _se:
                            # warn-once per def: a silently dead survey is the
                            # exact observability hole [PSIG-SCAN] exists for.
                            # m11: run-level counter so fallbacks are QUANTIFIED
                            # at end of run, not just first-seen.
                            fo4_state._IFGEN_FALLBACK_COUNT[0] += 1
                            _psig_warn_once(("survey", parent_def),
                                            f"selection record failed: {_se!r}")
                    _survey_sites(m, parent_def, depth + 1,
                                  psig_ctx, in_array or _is_arr,
                                  in_unsel or _m_unsel)
        # B6: no broad except around the survey -- any exception PROPAGATES.
        # (A debug-swallow could drop generate-arm selection records ->
        # mis-selected arms.) The per-record failures inside _survey_sites
        # remain individually warn-once'd, which is the intended granularity.
        _top_def = get_safe(target_inst, "body")
        _top_defn = get_safe(_top_def, "definition")
        _top_dname = get_safe(_top_defn, "name", "") or top_name
        _record_inst_psig(_top_dname, _top_def)
        _survey_sites(_top_def, _top_dname, psig_ctx=[None, _top_def])
        # Conflict guard: a label both selected AND unselected for the same
        # (def, psig) means the value-psig under-keys the real selection
        # space (e.g. a $bits(T)-dependent condition). Drop that psig ->
        # per-def fallback (today's behavior) + loud report.
        for _d, _by_psig in fo4_state._IFGEN_SELECTION.items():
            for _ps in [p for p, r in _by_psig.items() if r['sel'] & r['unsel']]:
                _psig_warn_once(("conflict", _d, _ps),
                                "sel/unsel label conflict -> psig dropped, "
                                "per-def fallback")
                fo4_state._PSIG_CONFLICT_DROPPED.append((_d, _ps))
                del _by_psig[_ps]
        # beta1 loop-space conflict pass: a label selected in one array slot
        # and unselected in another = genvar-conditional selection -- drop
        # that LABEL from both loop sets (NOT the psig: module-level arm
        # selection stays intact). The walk-side free-identifier check
        # declines genvar conditions before lookup; this per-label drop is
        # the backstop ("do not pick, do not guess").
        for _d, _by_psig in fo4_state._IFGEN_SELECTION.items():
            for _ps, _r in _by_psig.items():
                _bad = _r['loop_sel'] & _r['loop_unsel']
                # W15-C5 (ruled): dedup key = (def, param-tuple) -- one WARN
                # per site, not one per conflicting label (avoids repeated
                # warnings per conflicting label). The per-label DROP
                # semantics below are untouched.
                if _bad:
                    _psig_warn_once(("loopconflict", _d, _ps),
                                    f"{len(_bad)} in-loop label(s) selected "
                                    f"AND unselected across array slots "
                                    f"(genvar-conditional) -> dropped from "
                                    f"loop space, generic fallback for their "
                                    f"constructs (first: "
                                    f"{sorted(_bad)[0]!r})")
                _r['loop_sel'] -= _bad
                _r['loop_unsel'] -= _bad
    logger.info(f"[PROFILE] Site-occurrence survey: {time.time() - _t_occ_start:.2f}s, "
                f"{len(fo4_state._SITE_OCC)} (parent,inst) site keys")
    # C1b: its own line -- the survey's [PROFILE] line is parsed elsewhere
    # (tools/run_wave.sh, scripts/subtree_reach_tests.py) and stays byte-stable.
    logger.info(f"[PROFILE] Scope-walker member types: {len(_WALK_TAG)} types "
                f"({_WALK_TAG_MISS[0]} classified by kind string)")
    _dump_path = env_raw("LDE_SURVEY_DUMP")
    if _dump_path:
        _survey_state_dump(_dump_path, reachable_defs, logger)
    if _WALK_TRACE_ON[0]:
        _trace_path = _walk_trace_dump()
        logger.info(f"[WALKER-TRACE] wrote {_WALK_TRACE.written} branch record(s) "
                    f"to {_trace_path}")

    logger.info("Extracting AST topologies and Interface boundaries...")
    module_map = {}
    port_map = {}
    inst_map = {}

    # Collect elaborated TypeParameter/TypeAlias bitWidths per module definition
    # (conflicting widths across multiple instances fail closed to None -> omitted).
    elab_type_bits = {}
    _seen_inst_ids = set()

    _etb_sym = pyslang.ast.Symbol
    _etb_tp = pyslang.ast.TypeParameterSymbol
    _etb_ta = pyslang.ast.TypeAliasType
    _etb_inst = pyslang.ast.InstanceSymbol
    _etb_instarr = pyslang.ast.InstanceArraySymbol
    _etb_gb = pyslang.ast.GenerateBlockSymbol
    _etb_gba = pyslang.ast.GenerateBlockArraySymbol

    def _walk_elab_scope(scope_sym, bucket, depth):
        if scope_sym is None or depth > 32:
            return
        for mem in scope_sym:
            tp = type(mem)
            if tp is _etb_tp:
                t_obj = getattr(getattr(getattr(mem, "typeAlias", None), "targetType", None), "type", None)
            elif tp is _etb_ta:
                t_obj = getattr(getattr(mem, "targetType", None), "type", None)
            elif tp is _etb_inst:
                _collect_elab_type_bits(mem, depth + 1)
                continue
            elif tp is _etb_instarr:
                _ia_q = list(reversed(list(getattr(mem, "elements", None) or ())))
                if not _ia_q:
                    try:
                        _ia_q = list(reversed(list(mem)))
                    except TypeError:
                        _ia_q = []
                while _ia_q:
                    elem = _ia_q.pop()
                    etp = type(elem)
                    if etp is _etb_instarr or (not isinstance(elem, _etb_sym) and "InstanceArray" in str(getattr(elem, "kind", ""))):
                        _sub = list(getattr(elem, "elements", None) or ())
                        if not _sub:
                            try:
                                _sub = list(elem)
                            except TypeError:
                                _sub = []
                        _ia_q.extend(reversed(_sub))
                    else:
                        _collect_elab_type_bits(elem, depth + 1)
                continue
            elif tp is _etb_gb:
                if not getattr(mem, "isUninstantiated", False):
                    _walk_elab_scope(mem, bucket, depth + 1)
                continue
            elif tp is _etb_gba:
                if not getattr(mem, "isUninstantiated", False):
                    for _ge in mem.entries:
                        if not getattr(_ge, "isUninstantiated", False):
                            _walk_elab_scope(_ge, bucket, depth + 1)
                continue
            elif isinstance(mem, _etb_sym):
                continue
            else:
                mk = str(getattr(mem, "kind", ""))
                if "TypeParameter" in mk:
                    t_obj = getattr(getattr(getattr(mem, "typeAlias", None), "targetType", None), "type", None)
                elif "TypeAlias" in mk:
                    t_obj = getattr(getattr(mem, "targetType", None), "type", None)
                elif "Instance" in mk and "Array" not in mk:
                    _collect_elab_type_bits(mem, depth + 1)
                    continue
                elif "InstanceArray" in mk:
                    _ia_q = list(reversed(list(getattr(mem, "elements", None) or ())))
                    if not _ia_q:
                        try:
                            _ia_q = list(reversed(list(mem)))
                        except TypeError:
                            _ia_q = []
                    while _ia_q:
                        elem = _ia_q.pop()
                        if "InstanceArray" in str(getattr(elem, "kind", "")):
                            _sub = list(getattr(elem, "elements", None) or ())
                            if not _sub:
                                try:
                                    _sub = list(elem)
                                except TypeError:
                                    _sub = []
                            _ia_q.extend(reversed(_sub))
                        else:
                            _collect_elab_type_bits(elem, depth + 1)
                    continue
                elif "GenerateBlock" in mk and not getattr(mem, "isUninstantiated", False):
                    _walk_elab_scope(mem, bucket, depth + 1)
                    continue
                else:
                    continue
            bw = getattr(t_obj, "bitWidth", None)
            nm = getattr(mem, "name", "")
            if nm and isinstance(bw, int) and bw > 0:
                key = f"__bits__{nm}"
                if key not in bucket:
                    bucket[key] = bw
                elif bucket[key] != bw:
                    bucket[key] = None

    def _collect_elab_type_bits(inst_sym, depth=0):
        if inst_sym is None or depth > 32:
            return
        try:
            ipath = getattr(inst_sym, "hierarchicalPath", None) or str(getattr(inst_sym, "name", ""))
        except Exception:
            ipath = ""
        if ipath and ipath in _seen_inst_ids:
            return
        if ipath:
            _seen_inst_ids.add(ipath)
        try:
            def_name = str(inst_sym.definition.name)
            body = inst_sym.body
        except Exception:
            return
        if body is None:
            return
        bucket = elab_type_bits.setdefault(def_name, {})
        _walk_elab_scope(body, bucket, depth)

    try:
        for _ti in comp.getRoot().topInstances:
            _collect_elab_type_bits(_ti)
    except Exception as _etb_err:
        logger.debug("[BITS-COLLECT] skipped: %s", _etb_err)

    # Pre-pass: collect every function declaration from PackageDeclaration
    # subtrees across all syntax trees. Per-module func_map (built below)
    # gets merged on top of this baseline so a module-local function
    # shadowing a package one still wins. Without this, `pkg::foo(...)`
    # calls in user modules can never be inlined -- the function lives
    # in the package and was invisible to extract_function_decls().
    package_func_map: dict = {}
    fo4_state._PKG_EXPORT_NAMES.clear()
    fo4_state._PKG_PARAMS.clear()
    _pkg_direct = {}
    _pkg_imports = {}
    _pkg_exports = {}
    _pkg_export_all = set()
    _pkg_own_params = {}
    _pkg_r3_params = {}
    _pkg_entries = []
    _pkg_param_decls = {}
    _pkg_own_names_map = {}
    _tree_cu_scope = {}

    def _apply_two_pass_pkg_imports(dst, imp_pairs, pkg_r3_params):
        _wild_vals = {}
        _wild_conf = set()
        _wild_exported = set()
        for _ipkg, _inm in imp_pairs:
            if _inm == "*":
                _exp = fo4_state._PKG_EXPORT_NAMES.get(_ipkg)
                if _exp:
                    for _en in _exp:
                        if _en != "*":
                            _wild_exported.add(_en)
                for _wk, _wv in (pkg_r3_params.get(_ipkg) or {}).items():
                    if _wk in _wild_conf:
                        continue
                    if _wk in _wild_vals and _wild_vals[_wk] != _wv:
                        _wild_conf.add(_wk)
                        _wild_vals.pop(_wk, None)
                    else:
                        _wild_vals[_wk] = _wv
        for _ck in _wild_conf:
            dst.pop(_ck, None)
        for _wk in _wild_exported:
            if _wk not in _wild_vals:
                dst.pop(_wk, None)
        dst.update(_wild_vals)
        _expl_seen = {}
        _expl_conf = set()
        for _ipkg, _inm in imp_pairs:
            if _inm != "*":
                _ipmap = pkg_r3_params.get(_ipkg) or {}
                _has = _inm in _ipmap
                _val = _ipmap[_inm] if _has else None
                if _inm in _expl_conf:
                    dst.pop(_inm, None)
                    continue
                if _inm in _expl_seen and _expl_seen[_inm] != _val:
                    _expl_conf.add(_inm)
                    dst.pop(_inm, None)
                    continue
                _expl_seen[_inm] = _val
                if _has:
                    dst[_inm] = _val
                else:
                    dst.pop(_inm, None)

    _syntax_trees = tuple(comp.getSyntaxTrees())
    # Pass 1a: collect package JSONs, parameter declarator ASTs, imports, exports, and direct names.
    for _tree in _syntax_trees:
        def _collect_pkg_funcs(node):
            if node is None: return
            _k = get_safe(node.kind, "name", str(getattr(node, "kind", "")))
            if "PackageDeclaration" in _k:
                try:
                    pkg_json = json.loads(node.to_json())
                    _pkg_hdr = get_safe(node, "header")
                    _pkg_name_node = get_safe(_pkg_hdr, "name")
                    _pkg_name = get_safe(_pkg_name_node, "valueText",
                                         get_safe(_pkg_name_node, "text", "")) or "<packages>"
                    _pkg_entries.append((_pkg_name, pkg_json))
                    _p_decls = []
                    _p_own_names = set()
                    for _pm_it in (pkg_json.get("members") or ()):
                        if not isinstance(_pm_it, dict):
                            continue
                        _pd_n = _pm_it.get("parameter") if _pm_it.get("kind") == "ParameterDeclarationStatement" else _pm_it
                        if isinstance(_pd_n, dict) and _pd_n.get("kind") == "ParameterDeclaration":
                            _pd_ty = _pd_n.get("type")
                            for _d in (_pd_n.get("declarators") or ()):
                                if isinstance(_d, dict):
                                    _dn = ((_d.get("name") or {}).get("text")) or ""
                                    if _dn:
                                        _p_own_names.add(_dn)
                                        _init = _d.get("initializer")
                                        if isinstance(_init, dict) and _init.get("kind") == "EqualsValueClause":
                                            _init = _init.get("expr")
                                        if isinstance(_init, dict):
                                            _p_decls.append((_dn, _init, _pd_ty))
                    if _pkg_name != "<packages>":
                        _pkg_param_decls.setdefault(_pkg_name, []).extend(_p_decls)
                        _pkg_own_names_map.setdefault(_pkg_name, set()).update(_p_own_names)
                        _pdir = _pkg_direct.setdefault(_pkg_name, set())
                        _pimp = _pkg_imports.setdefault(_pkg_name, [])
                        _pexp = _pkg_exports.setdefault(_pkg_name, [])
                        for _pm in (pkg_json.get("members") or ()):
                            if not isinstance(_pm, dict):
                                continue
                            _pmk = _pm.get("kind", "")
                            if _pmk in ("DataDeclaration", "NetDeclaration"):
                                for _d in (_pm.get("declarators") or ()):
                                    if isinstance(_d, dict) and _d.get("kind") != "Comma":
                                        _dn = get_text_safe(_d.get("name"))
                                        if _dn:
                                            _pdir.add(_dn)
                                _pdir.update(ast_extract._collect_enum_member_names(_pm.get("type")))
                            elif _pmk == "ParameterDeclarationStatement":
                                _pd = _pm.get("parameter")
                                if isinstance(_pd, dict) and _pd.get("kind") == "ParameterDeclaration":
                                    for _d in (_pd.get("declarators") or ()):
                                        if isinstance(_d, dict) and _d.get("kind") != "Comma":
                                            _dn = get_text_safe(_d.get("name"))
                                            if _dn:
                                                _pdir.add(_dn)
                                    _pdir.update(ast_extract._collect_enum_member_names(_pd.get("type")))
                            elif _pmk == "TypedefDeclaration":
                                _tn = get_text_safe(_pm.get("name"))
                                if _tn:
                                    _pdir.add(_tn)
                                _pdir.update(ast_extract._collect_enum_member_names(_pm.get("type")))
                            elif _pmk in ("FunctionDeclaration", "TaskDeclaration"):
                                _fn = get_text_safe((_pm.get("prototype") or {}).get("name")) or get_text_safe(_pm.get("name"))
                                if _fn:
                                    _pdir.add(_fn)
                            elif _pmk == "ClassDeclaration":
                                _cn = get_text_safe(_pm.get("name"))
                                if _cn:
                                    _pdir.add(_cn)
                            elif _pmk in ("PackageImportDeclaration", "PackageExportDeclaration"):
                                _dst = _pimp if _pmk == "PackageImportDeclaration" else _pexp
                                for _it in (_pm.get("items") or ()):
                                    if not isinstance(_it, dict) or _it.get("kind") != "PackageImportItem":
                                        continue
                                    _ipkg = get_text_safe(_it.get("package"))
                                    _iit = _it.get("item")
                                    if isinstance(_iit, dict) and _ipkg:
                                        _inm = "*" if (_iit.get("kind") == "Star" or get_text_safe(_iit) == "*") else get_text_safe(_iit)
                                        if _inm:
                                            _dst.append((_ipkg, _inm))
                            elif _pmk == "PackageExportAllDeclaration":
                                _pkg_export_all.add(_pkg_name)
                except Exception as _e:
                    logger.error("[PKG-FUNC] extract FAILED for a package: %r -- "
                                 "its functions will not inline (callee logic "
                                 "depth would silently drop)", _e)
                    fo4_state._RUN_FAILURES.append(f"pkg-func-extract:{_e!r:.60}")
                return
            _members = get_safe(node, "members")
            if _members:
                for _m in list(_members): _collect_pkg_funcs(_m)
        _collect_pkg_funcs(_tree.root)
    for _pkg in fo4_state._PACKAGE_BODIES:
        _pn = getattr(_pkg, "name", "") or ""
        if not _pn:
            continue
        _pdir = _pkg_direct.setdefault(_pn, set())
        try:
            _pmems = list(_pkg)
        except TypeError:
            _pmems = ()
        for _m in _pmems:
            _mk = str(getattr(_m, "kind", ""))
            _mn = getattr(_m, "name", "") or ""
            if _mn and "WildcardImport" not in _mk and "ExplicitImport" not in _mk:
                _pdir.add(_mn)
    _all_pkgs = sorted(set(_pkg_direct) | set(_pkg_imports) | set(_pkg_exports) | _pkg_export_all)
    _resolved_pkgs = {p: set(_pkg_direct.get(p, ())) for p in _all_pkgs}
    for _ in range(len(_all_pkgs) + 2):
        _changed = False
        for _p in _all_pkgs:
            _cur = _resolved_pkgs[_p]
            _before = len(_cur)
            for _ep, _ei in _pkg_exports.get(_p, ()):
                if _ei != "*":
                    _cur.add(_ei)
                elif _ep in _resolved_pkgs:
                    _cur.update(_resolved_pkgs[_ep])
                else:
                    _cur.add("*")
            if _p in _pkg_export_all:
                for _ip, _ii in _pkg_imports.get(_p, ()):
                    if _ii != "*":
                        _cur.add(_ii)
                    elif _ip in _resolved_pkgs:
                        _cur.update(_resolved_pkgs[_ip])
                    else:
                        _cur.add("*")
            if len(_cur) != _before:
                _changed = True
        if not _changed:
            break
    for _p, _names in _resolved_pkgs.items():
        fo4_state._PKG_EXPORT_NAMES[_p] = frozenset(_names)

    # Pass 1b: bounded convergence loop resolving cross-package params (incl. pkg::PARAM
    # regardless of file order) and 3-layer export propagation with zero census warnings.
    for _ in range(len(_all_pkgs) + 4):
        _round_changed = False
        for _p in _all_pkgs:
            _p_decls = _pkg_param_decls.get(_p) or ()
            if not _p_decls:
                continue
            _p_own = _pkg_own_params.setdefault(_p, {})
            _p_scope = {}
            _apply_two_pass_pkg_imports(_p_scope, _pkg_imports.get(_p, ()), _pkg_r3_params)
            for _onm in _pkg_own_names_map.get(_p, ()):
                _p_scope.pop(_onm, None)
            _p_scope.update(_p_own)
            for _ in range(max(4, len(_p_decls) + 1)):
                _moved = False
                for _nm, _init_n, _ty_n in _p_decls:
                    if _nm in _p_own:
                        continue
                    _ev = _eval_const_int(_init_n, _p_scope)
                    _val = ast_extract._apply_param_decl_type(_ev, _ty_n, _p_scope) if _ev is not None else None
                    if _val is None:
                        _rv = _r3_eval(_r3_expr_text(_init_n), _p_scope)
                        if isinstance(_rv, int) and not isinstance(_rv, bool):
                            _tv = ast_extract._apply_param_decl_type(_rv, _ty_n, _p_scope)
                            _val = _tv if _tv is not None else _rv
                    if isinstance(_val, int) and not isinstance(_val, bool):
                        _p_own[_nm] = _val
                        _p_scope[_nm] = _val
                        _moved = True
                        _round_changed = True
                if not _moved:
                    break
        for _p in _all_pkgs:
            _old_pm = _pkg_r3_params.get(_p) or {}
            _new_pm = {}
            _p_imps = _pkg_imports.get(_p, ())
            _exp_wild_pkgs = {_ep for _ep, _ei in _pkg_exports.get(_p, ()) if _ei == "*"}
            _export_all_p = _p in _pkg_export_all
            # Layer 1 (lowest): wildcard imports exported via export pkg::* or export *::*
            _exp_wild_vals = {}
            _exp_wild_conf = set()
            for _ip, _ii in _p_imps:
                if _ii == "*" and (_export_all_p or _ip in _exp_wild_pkgs):
                    for _ik, _iv in (_pkg_r3_params.get(_ip) or {}).items():
                        if _ik in _exp_wild_conf:
                            continue
                        if _ik in _exp_wild_vals and _exp_wild_vals[_ik] != _iv:
                            _exp_wild_conf.add(_ik)
                            _exp_wild_vals.pop(_ik, None)
                        else:
                            _exp_wild_vals[_ik] = _iv
            _new_pm.update(_exp_wild_vals)
            # Layer 2 (middle): explicit exports and explicit imports exported via export pkg::* or export *::*
            _expl_pm = {}
            _expl_seen = {}
            _expl_conf = set()
            _expl_shadow = set()
            for _ep, _ei in _pkg_exports.get(_p, ()):
                if _ei != "*":
                    _expl_shadow.add(_ei)
                    _ep_pm = _pkg_r3_params.get(_ep) or {}
                    _has = _ei in _ep_pm
                    _val = _ep_pm[_ei] if _has else None
                    if _ei in _expl_conf:
                        _expl_pm.pop(_ei, None)
                        continue
                    if _ei in _expl_seen and _expl_seen[_ei] != _val:
                        _expl_conf.add(_ei)
                        _expl_pm.pop(_ei, None)
                        continue
                    _expl_seen[_ei] = _val
                    if _has:
                        _expl_pm[_ei] = _val
                    else:
                        _expl_pm.pop(_ei, None)
            for _ip, _ii in _p_imps:
                if _ii != "*":
                    _expl_shadow.add(_ii)
                    if _export_all_p or _ip in _exp_wild_pkgs:
                        _ip_pm = _pkg_r3_params.get(_ip) or {}
                        _has = _ii in _ip_pm
                        _val = _ip_pm[_ii] if _has else None
                        if _ii in _expl_conf:
                            _expl_pm.pop(_ii, None)
                            continue
                        if _ii in _expl_seen and _expl_seen[_ii] != _val:
                            _expl_conf.add(_ii)
                            _expl_pm.pop(_ii, None)
                            continue
                        _expl_seen[_ii] = _val
                        if _has:
                            _expl_pm[_ii] = _val
                        else:
                            _expl_pm.pop(_ii, None)
            for _sh_k in _expl_shadow:
                if _sh_k not in _expl_pm:
                    _new_pm.pop(_sh_k, None)
            _new_pm.update(_expl_pm)
            # Layer 3 (highest): package's own declared parameters override all re-exports
            for _onm in _pkg_own_names_map.get(_p, ()):
                _new_pm.pop(_onm, None)
            _new_pm.update(_pkg_own_params.get(_p) or {})
            if _new_pm != _old_pm:
                _pkg_r3_params[_p] = _new_pm
                _round_changed = True
        for _p, _pm in _pkg_r3_params.items():
            fo4_state._PKG_PARAMS[_p] = dict(_pm)
        if not _round_changed:
            break

    # Pass 1c: run extract_function_decls, census, and extract_decl_widths ONCE per package.
    for _pkg_name, pkg_json in _pkg_entries:
        try:
            fo4_state._CUR_MODULE[0] = _pkg_name
            _pkg_imp_scope = {}
            if _pkg_name != "<packages>":
                _apply_two_pass_pkg_imports(_pkg_imp_scope, _pkg_imports.get(_pkg_name, ()), _pkg_r3_params)
                for _onm in _pkg_own_names_map.get(_pkg_name, ()):
                    _pkg_imp_scope.pop(_onm, None)
            _pkg_edw_scope = dict(_pkg_imp_scope)
            if _pkg_name != "<packages>":
                _pkg_edw_scope.update(_pkg_own_params.get(_pkg_name, {}))
            _pkg_funcs = extract_function_decls(pkg_json)
            _pkg_pmap = extract_param_values(pkg_json, scope_defaults=_pkg_imp_scope)
            _pkg_fn_cm = dict(_pkg_edw_scope)
            _pkg_fn_cm.update(_pkg_pmap)
            _pkg_pt = extract_param_types(pkg_json, _pkg_fn_cm)
            for _fn_rec in _pkg_funcs.values():
                _fn_rec["scope_cm"] = _pkg_fn_cm
                _fn_rec["scope_pt"] = _pkg_pt
            package_func_map.update(_pkg_funcs)
            _census_scan_wrapper_params(pkg_json, "package", {**_pkg_imp_scope, **_pkg_pmap})
            _pkg_prev = dict(fo4_state._R3_PARAMS.get("<packages>", {}))
            _pkg_own_names = set(_pkg_own_names_map.get(_pkg_name, ())) | set(_pkg_pmap.keys())
            if _pkg_name == "<packages>":
                for _pm_it in (pkg_json.get("members") or ()):
                    if not isinstance(_pm_it, dict):
                        continue
                    _pd_n = _pm_it.get("parameter") if _pm_it.get("kind") == "ParameterDeclarationStatement" else _pm_it
                    if isinstance(_pd_n, dict) and _pd_n.get("kind") == "ParameterDeclaration":
                        for _d in (_pd_n.get("declarators") or ()):
                            if isinstance(_d, dict):
                                _dn = ((_d.get("name") or {}).get("text")) or ""
                                if _dn:
                                    _pkg_own_names.add(_dn)
            fo4_state._R3_PARAMS["<packages>"] = {}
            extract_decl_widths(pkg_json, "<packages>", _pkg_edw_scope, use_pkg_params=False)
            _pkg_after = fo4_state._R3_PARAMS.get("<packages>", {})
            if _pkg_name != "<packages>":
                _pkg_own = _pkg_own_params.setdefault(_pkg_name, {})
                for _kn in _pkg_own_names:
                    if _kn not in _pkg_own and _kn in _pkg_after:
                        _pkg_own[_kn] = _pkg_after[_kn]
                _pkg_r3_params.setdefault(_pkg_name, {}).update(_pkg_own)
                fo4_state._PKG_PARAMS[_pkg_name] = dict(_pkg_r3_params[_pkg_name])
            _merged_pkg = dict(_pkg_prev)
            _merged_pkg.update(_pkg_pmap)
            if _pkg_name != "<packages>":
                _merged_pkg.update(_pkg_own_params.get(_pkg_name, {}))
            for _kn in _pkg_own_names:
                if _kn in _pkg_after:
                    _merged_pkg[_kn] = _pkg_after[_kn]
            fo4_state._R3_PARAMS["<packages>"] = _merged_pkg
        except Exception as _e:
            logger.error("[PKG-FUNC] extract FAILED for a package: %r -- "
                         "its functions will not inline (callee logic "
                         "depth would silently drop)", _e)
            fo4_state._RUN_FAILURES.append(f"pkg-func-extract:{_e!r:.60}")

    def _build_cu_scope(wild_pkgs, direct_map, shadow_names=()):
        _wild_vals = {}
        _wild_conf = set()
        for _wp in wild_pkgs:
            for _wk, _wv in (_pkg_r3_params.get(_wp) or {}).items():
                if _wk in _wild_conf:
                    continue
                if _wk in _wild_vals and _wild_vals[_wk] != _wv:
                    _wild_conf.add(_wk)
                    _wild_vals.pop(_wk, None)
                else:
                    _wild_vals[_wk] = _wv
        _sc = dict(_wild_vals)
        for _sn in shadow_names:
            _sc.pop(_sn, None)
        _sc.update(direct_map)
        return _sc

    for _t_idx, _tree in enumerate(_syntax_trees):
        _t_cu_wild = []
        _t_cu_direct = {}
        _t_cu_shadow = set()
        _t_cu_expl_seen = {}
        _t_cu_expl_conf = set()
        _cu_members = get_safe(_tree.root, "members")
        if _cu_members:
            for _cm_node in list(_cu_members):
                _cmk = get_safe(_cm_node.kind, "name", str(getattr(_cm_node, "kind", "")))
                if _cmk == "PackageImportDeclaration":
                    try:
                        _ci_d = json.loads(_cm_node.to_json())
                        for _it in (_ci_d.get("items") or ()):
                            if not isinstance(_it, dict) or _it.get("kind") != "PackageImportItem":
                                continue
                            _ipkg = get_text_safe(_it.get("package"))
                            _iit = _it.get("item")
                            if isinstance(_iit, dict) and _ipkg:
                                _inm = "*" if (_iit.get("kind") == "Star" or get_text_safe(_iit) == "*") else get_text_safe(_iit)
                                if _inm == "*":
                                    _t_cu_wild.append(_ipkg)
                                elif _inm:
                                    _t_cu_shadow.add(_inm)
                                    _ipmap = _pkg_r3_params.get(_ipkg) or {}
                                    _has = _inm in _ipmap
                                    _val = _ipmap[_inm] if _has else None
                                    if _inm in _t_cu_expl_conf:
                                        _t_cu_direct.pop(_inm, None)
                                        continue
                                    if _inm in _t_cu_expl_seen and _t_cu_expl_seen[_inm] != _val:
                                        _t_cu_expl_conf.add(_inm)
                                        _t_cu_direct.pop(_inm, None)
                                        continue
                                    _t_cu_expl_seen[_inm] = _val
                                    if _has:
                                        _t_cu_direct[_inm] = _val
                                    else:
                                        _t_cu_direct.pop(_inm, None)
                    except Exception:
                        pass
                elif _cmk in ("ParameterDeclarationStatement", "ParameterDeclaration"):
                    try:
                        _cp_d = json.loads(_cm_node.to_json())
                        if (isinstance(_cp_d, dict)
                                and _cp_d.get("kind") == "ParameterDeclarationStatement"
                                and isinstance(_cp_d.get("parameter"), dict)):
                            _cp_d = _cp_d["parameter"]
                    except Exception:
                        _cp_d = None
                    if isinstance(_cp_d, dict):
                        _decl_names = []
                        for _d in (_cp_d.get("declarators") or ()):
                            if isinstance(_d, dict):
                                _dn = ((_d.get("name") or {}).get("text")) or ""
                                if _dn:
                                    _decl_names.append(_dn)
                        _eval_scope = _build_cu_scope(_t_cu_wild, _t_cu_direct, _t_cu_shadow)
                        for _dn in _decl_names:
                            if _dn not in _t_cu_direct:
                                _eval_scope.pop(_dn, None)
                        _t_cu_shadow.update(_decl_names)
                        _prev_mod = fo4_state._CUR_MODULE[0]
                        _had_r3_pkg = "<packages>" in fo4_state._R3_PARAMS
                        _prev_r3_pkg = dict(fo4_state._R3_PARAMS.get("<packages>", {}))
                        try:
                            fo4_state._R3_PARAMS["<packages>"] = {}
                            extract_decl_widths(
                                {"kind": "CompilationUnit", "members": [_cp_d]},
                                "<packages>",
                                _eval_scope,
                                use_pkg_params=False,
                            )
                            _after_cu = fo4_state._R3_PARAMS.get("<packages>", {})
                            for _dn in _decl_names:
                                if _dn not in _t_cu_direct and _dn in _after_cu:
                                    _t_cu_direct[_dn] = _after_cu[_dn]
                            if any(_dn not in _t_cu_direct for _dn in _decl_names):
                                _fb_scope = dict(_eval_scope)
                                for _dn in _decl_names:
                                    if _dn in _t_cu_direct:
                                        _fb_scope[_dn] = _t_cu_direct[_dn]
                                _fb_pm = extract_param_values(
                                    {"kind": "CompilationUnit", "members": [_cp_d]},
                                    overrides=_fb_scope,
                                )
                                for _dn in _decl_names:
                                    if _dn not in _t_cu_direct and _dn in _fb_pm:
                                        _t_cu_direct[_dn] = _fb_pm[_dn]
                        finally:
                            fo4_state._CUR_MODULE[0] = _prev_mod
                            if _had_r3_pkg:
                                fo4_state._R3_PARAMS["<packages>"] = _prev_r3_pkg
                            else:
                                fo4_state._R3_PARAMS.pop("<packages>", None)
                elif _cmk == "TypedefDeclaration":
                    try:
                        _td_d = json.loads(_cm_node.to_json())
                    except Exception:
                        _td_d = None
                    if isinstance(_td_d, dict):
                        _prev_mod = fo4_state._CUR_MODULE[0]
                        _had_r3_pkg = "<packages>" in fo4_state._R3_PARAMS
                        _prev_r3_pkg = dict(fo4_state._R3_PARAMS.get("<packages>", {}))
                        try:
                            fo4_state._R3_PARAMS["<packages>"] = {}
                            extract_decl_widths(
                                {"kind": "CompilationUnit", "members": [_td_d]},
                                "<packages>",
                                _build_cu_scope(_t_cu_wild, _t_cu_direct, _t_cu_shadow),
                                use_pkg_params=False,
                            )
                        finally:
                            fo4_state._CUR_MODULE[0] = _prev_mod
                            if _had_r3_pkg:
                                fo4_state._R3_PARAMS["<packages>"] = _prev_r3_pkg
                            else:
                                fo4_state._R3_PARAMS.pop("<packages>", None)
        _tree_cu_scope[_t_idx] = _build_cu_scope(_t_cu_wild, _t_cu_direct, _t_cu_shadow)
    if package_func_map:
        logger.debug("[PKG-FUNC] registered %d package function(s): %s",
                     len(package_func_map), sorted(package_func_map.keys())[:8])

    # P-2 (ledger 50.36): the module walks locate a dropped generate-for
    # body on these trees (the AST JSON has no source locations).
    ast_extract._GEN_NOBLOCK_TREES[0] = _syntax_trees
    # Printed by the process that writes the report (unsharded, or the
    # merge), never by a --shard-out worker.
    ast_extract._GEN_NOBLOCK_QUIET[0] = bool(args.shard_out)
    def _has_any_ifgen(root):
        if not isinstance(root, (dict, list)):
            return False
        stack = [root]
        seen = set()
        while stack:
            cur = stack.pop()
            if not isinstance(cur, (dict, list)):
                continue
            cid = id(cur)
            if cid in seen:
                continue
            seen.add(cid)
            if isinstance(cur, dict):
                if cur.get("kind") == "IfGenerate":
                    return True
                for _v in cur.values():
                    if isinstance(_v, (dict, list)):
                        stack.append(_v)
            else:
                for _it in cur:
                    if isinstance(_it, (dict, list)):
                        stack.append(_it)
        return False

    for _t_idx, tree in enumerate(_syntax_trees):
        def extract_nodes(node):
            if node is None: return
            kind = get_safe(node.kind, "name", str(getattr(node, "kind", "")))
            if "ModuleDeclaration" in kind:
                name_node = get_safe(get_safe(node, "header"), "name")
                mod_name = get_safe(name_node, "valueText", get_safe(name_node, "text", ""))
                # Skip modules not reachable from --top. When `reachable_defs`
                # is empty (no top discovered) we fall back to walking all.
                if reachable_defs and mod_name and mod_name not in reachable_defs:
                    return
                if mod_name not in module_map:
                    module_map[mod_name] = {}
                    port_map[mod_name] = {}
                    inst_map[mod_name] = []
                try:
                    mod_json = json.loads(node.to_json())
                    if any(s in mod_name for s in cfg["debug_module_dump"]):
                        with open(f"debug_{mod_name}_ast.json", "w") as dbg_f:
                            json.dump(mod_json, dbg_f, indent=2, allow_nan=False)
                    fmap = dict(package_func_map)  # start with package funcs
                    fmap.update(extract_function_decls(mod_json))  # module overrides win
                    # W23-LOOPFORM: UNCONDITIONAL per-module stamp (unlike
                    # _TRACE_CUR_MODULE below, which is gated on the opt-in
                    # trace) so every module/per-psig walk below can name its
                    # module for [UNROLL-CAP] / [LOOPFORM] diagnostics. W23-C
                    # moved this ABOVE extract_param_values: that call is the
                    # 'param-unresolved' warn site, and its census entry
                    # (fo4_state._PARAM_UNRESOLVED) reads _CUR_MODULE[0] --
                    # the old post-extract_param_values placement left it
                    # naming the PREVIOUS module (or None for the first).
                    fo4_state._CUR_MODULE[0] = mod_name
                    _def_ov = {k: v for k, v in (elab_type_bits.get(mod_name) or {}).items()
                               if v is not None}
                    _cur_mod_cu_scope = _tree_cu_scope.get(_t_idx) or {}
                    _mod_scope_base = dict(_cur_mod_cu_scope)
                    if _pkg_r3_params:
                        _imp_nodes = list((mod_json.get("header") or {}).get("imports") or ())
                        _imp_nodes.extend(mod_json.get("members") or ())
                        _mod_imports = []
                        for _in in _imp_nodes:
                            if not isinstance(_in, dict) or _in.get("kind") != "PackageImportDeclaration":
                                continue
                            for _it in (_in.get("items") or ()):
                                if not isinstance(_it, dict) or _it.get("kind") != "PackageImportItem":
                                    continue
                                _ipkg = get_text_safe(_it.get("package"))
                                _iit = _it.get("item")
                                if not isinstance(_iit, dict) or not _ipkg:
                                    continue
                                _inm = "*" if (_iit.get("kind") == "Star" or get_text_safe(_iit) == "*") else get_text_safe(_iit)
                                if _inm:
                                    _mod_imports.append((_ipkg, _inm))
                        _apply_two_pass_pkg_imports(_mod_scope_base, _mod_imports, _pkg_r3_params)
                    pmap = extract_param_values(mod_json, overrides=_def_ov, scope_defaults=_mod_scope_base)
                    _mod_unres_pnames = set()
                    if _pkg_r3_params or _cur_mod_cu_scope:
                        _hdr_params = (mod_json.get("header") or {}).get("parameters")
                        _p_sources = []
                        if isinstance(_hdr_params, dict):
                            _p_sources.extend(_hdr_params.get("declarations") or ())
                            _p_sources.extend(_hdr_params.get("parameters") or ())
                        _p_sources.extend(mod_json.get("members") or ())
                        for _ps in _p_sources:
                            if not isinstance(_ps, dict):
                                continue
                            _pd = _ps.get("parameter") if _ps.get("kind") == "ParameterDeclarationStatement" else _ps
                            if isinstance(_pd, dict) and _pd.get("kind") == "ParameterDeclaration":
                                for _d in (_pd.get("declarators") or ()):
                                    if isinstance(_d, dict):
                                        _dn = ((_d.get("name") or {}).get("text")) or ""
                                        if _dn and _dn not in pmap:
                                            _mod_unres_pnames.add(_dn)
                    # W25-C (ledger 47.2 part C): census-only sibling --
                    # body localparams sit under the SAME
                    # ParameterDeclarationStatement wrapper extract_param_
                    # values cannot see into; diagnostic-only, does not
                    # touch pmap/_R3_PARAMS/_GLOBAL_PARAM_VALUES.
                    _census_pmap = {
                        **{k: v for k, v in _mod_scope_base.items() if k not in _mod_unres_pnames},
                        **pmap,
                    } if _mod_scope_base else pmap
                    _census_scan_wrapper_params(mod_json, "body", _census_pmap)
                    if not (_pkg_r3_params or _cur_mod_cu_scope):
                        extract_decl_widths(mod_json, mod_name, pmap)  # W8 R3
                    else:
                        _edw_pmap = {k: v for k, v in _mod_scope_base.items() if k not in _mod_unres_pnames}
                        _edw_pmap.update(pmap)
                        extract_decl_widths(mod_json, mod_name, _edw_pmap, use_pkg_params=False)  # W8 R3
                    _mod_shadow = (
                        set(pmap.keys())
                        | _mod_unres_pnames
                        | set(fo4_state._R3_DECL.get(mod_name, {}).keys())
                        | ast_extract._collect_module_local_nonparam_names(mod_json)
                    )
                    _scope_ext = {k: v for k, v in _mod_scope_base.items() if k not in _mod_shadow}
                    if fo4_state._WIDTH_DUMP is not None:   # R2e sidecar
                        fo4_state._WDUMP_PARAMS[mod_name] = dict(pmap)
                    if fo4_state._MUX_TRACE:           # W8 LDE_MUX_TRACE
                        fo4_state._TRACE_CUR_MODULE[0] = mod_name
                    _by_psig = fo4_state._IFGEN_SELECTION.get(mod_name)
                    _all_psigs = _surveyed_psigs.get(mod_name)
                    _ov_keys = set()
                    if target_inst is not None and (
                        _survey_truncated[0]
                        or mod_name in _surveyed_failed_defs
                        or (mod_name != _top_dname and mod_name not in _surveyed_defs)
                    ):
                        _ov_keys.update(pmap.keys())
                    elif _all_psigs:
                        for _ps, _rp in _all_psigs.items():
                            for _pk, _pv in (_rp or {}).items():
                                if _pk in pmap and _pv != pmap[_pk]:
                                    _ov_keys.add(_pk)
                            for _pk, _ in _ps:
                                if _pk in pmap and _pk not in (_rp or {}):
                                    _ov_keys.add(_pk)
                    if (_all_psigs and (len(_all_psigs) >= 2 or _ov_keys)) or _survey_truncated[0]:
                        fo4_state._MODULE_WALK_SPEC[mod_name] = (mod_json, fmap, _def_ov, _mod_scope_base, _scope_ext)
                    _def_cm = (
                        extract_param_values(mod_json, overrides=_def_ov, skip_keys=_ov_keys,
                                             scope_defaults=_mod_scope_base)
                        if _ov_keys else pmap
                    )
                    _def_pt = extract_param_types(mod_json, _def_cm)
                    fo4_state._MODULE_CONST_MAPS[mod_name] = (_def_cm, _def_pt)
                    _def_ucm = None
                    if _ov_keys:
                        _def_ucm_list = []
                        for _ps, _rp in sorted((_all_psigs or {}).items()):
                            _uov = dict(_def_ov)
                            _uov.update(_rp or {})
                            _uskip = {_pk for _pk, _ in _ps} - set((_rp or {}).keys())
                            _def_ucm_list.append(
                                extract_param_values(mod_json, overrides=_uov, skip_keys=_uskip,
                                                     scope_defaults=_mod_scope_base)
                            )
                        if (not _def_ucm_list or _survey_truncated[0]
                                or mod_name in _surveyed_failed_defs
                                or (mod_name != _top_dname and mod_name not in _surveyed_defs)):
                            _def_ucm_list.append(pmap)
                            if (_survey_truncated[0] or mod_name in _surveyed_failed_defs
                                    or (mod_name != _top_dname and mod_name not in _surveyed_defs)):
                                _def_ucm_list.append(None)
                        _def_ucm = tuple(_def_ucm_list)
                    _saved_psym = fo4_state._PARAM_SYM_OUT[0]
                    _saved_freads = fo4_state._FOLDED_READS_OUT[0]
                    _saved_owrite = fo4_state._OPT_WRITE_OUT[0]
                    _saved_owdepth = fo4_state._OPTIONAL_WRITE_DEPTH[0]
                    _saved_cedepth = fo4_state._COND_ELSE_DEPTH[0]
                    _sym_lhs = set()
                    _sym_reads = set()
                    _sym_inst = {}
                    _fold_reads = set()
                    _opt_writes = set()
                    fo4_state._PARAM_SYM_OUT[0] = [_sym_lhs, _sym_reads, {}, _sym_inst] if _def_ucm is not None else None
                    fo4_state._FOLDED_READS_OUT[0] = _fold_reads
                    fo4_state._OPT_WRITE_OUT[0] = _opt_writes
                    fo4_state._OPTIONAL_WRITE_DEPTH[0] = 0
                    fo4_state._COND_ELSE_DEPTH[0] = 0
                    _walk_cm = {**_scope_ext, **_def_cm} if _scope_ext else _def_cm
                    _walk_ucm = (
                        tuple({**_scope_ext, **u} if isinstance(u, dict) else u for u in _def_ucm)
                        if (_def_ucm is not None and _scope_ext)
                        else _def_ucm
                    )
                    _anon_seq_before = fo4_state._GEN_ANON_SEQ[0]
                    _gen_bound_before = len(fo4_state._DIAG_GEN_BOUND)
                    _gen_noblock_before = len(fo4_state._DIAG_GEN_NOBLOCK)
                    try:
                        walk_json_for_assignments(mod_json, module_map[mod_name], func_map=fmap,
                                                  const_map=_walk_cm, param_types=_def_pt,
                                                  unroll_const_map=_walk_ucm)
                    finally:
                        fo4_state._PARAM_SYM_OUT[0] = _saved_psym
                        fo4_state._FOLDED_READS_OUT[0] = _saved_freads
                        fo4_state._OPT_WRITE_OUT[0] = _saved_owrite
                        fo4_state._OPTIONAL_WRITE_DEPTH[0] = _saved_owdepth
                        fo4_state._COND_ELSE_DEPTH[0] = _saved_cedepth
                    if _def_ucm is not None:
                        _mod_stripped = frozenset(ast_extract._active_stripped_params(_def_cm, _def_ucm))
                        if _sym_lhs or _sym_reads or _mod_stripped or _sym_inst:
                            fo4_state._SIGMAP_PARAM_SYM[id(module_map[mod_name])] = (
                                frozenset(_sym_lhs),
                                frozenset(_sym_reads),
                                _mod_stripped,
                                {k: frozenset(v) for k, v in _sym_inst.items()},
                            )
                    if _fold_reads:
                        fo4_state._SIGMAP_FOLDED_READS[id(module_map[mod_name])] = frozenset(_fold_reads)
                    if _opt_writes:
                        fo4_state._SIGMAP_OPT_WRITES[id(module_map[mod_name])] = frozenset(_opt_writes)
                    parse_module_interface(mod_json, port_map[mod_name], inst_map[mod_name])
                    # L1: per-psig walks, for defs whose syntax has a bare
                    # param-conditional IfGenerate, a LoopGenerate, a
                    # param-bounded for loop, OR any surveyed parameter override
                    # whose elaborated psigs were surveyed. Real per-psig
                    # parameter values overlay the declaration defaults so loop
                    # bounds and select indices resolve with instance truth; arm
                    # choice comes from fo4_state._IFGEN_SELECTION inside the
                    # walk (via fo4_state._PSIG_CTX).
                    _has_bare_ig = _scan_bare_ifgen(mod_json, mod_name, quick=True)
                    if _has_bare_ig:
                        fo4_state._PSIG_SCAN_HITS.append(mod_name)
                    if _by_psig and any(
                        r.get('sel') or r.get('unsel') or r.get('loop_sel') or r.get('loop_unsel')
                        for r in _by_psig.values()
                    ):
                        fo4_state._PSIG_SURVEY_DEFS.append(mod_name)
                    if _by_psig and (_has_bare_ig or _has_loop_generate(mod_json) or _has_param_for_loop(mod_json) or _ov_keys):
                        if _has_bare_ig:
                            _scan_bare_ifgen(mod_json, mod_name)
                        _force_eager_psig = bool(
                            len(_by_psig) <= 8
                            or env_raw("LDE_SURVEY_DUMP")
                            or _WALK_TRACE_ON[0]
                            or fo4_state._WIDTH_DUMP is not None
                        )
                        if not _force_eager_psig:
                            fo4_state._PSIG_LAZY_RECIPES[mod_name] = (
                                mod_json, fmap, _def_ov, _mod_scope_base, _scope_ext, _by_psig
                            )
                            fo4_state._PSIG_ACTIVE_DEFS.add(mod_name)
                            fo4_state._PSIG_STATS[0] += 1
                        else:
                            _t_psig = time.time()
                            _has_ifgen_any = _has_bare_ig or _has_any_ifgen(mod_json)
                            for _ps, _rec in _by_psig.items():
                                _rp = _rec.get('params') or {}
                                _ov = dict(_def_ov)
                                _ov.update(_rp)
                                _skip_p = {_pk for _pk, _ in _ps} - set(_rp.keys())
                                _cm = extract_param_values(mod_json, overrides=_ov, skip_keys=_skip_p,
                                                           scope_defaults=_mod_scope_base)
                                _pt = extract_param_types(mod_json, _cm)
                                fo4_state._PSIG_CONST_MAPS[(mod_name, _ps)] = (_cm, _pt)
                                _psig_walk_cm = {**_scope_ext, **_cm} if _scope_ext else _cm
                                if (not _ov_keys and not _has_ifgen_any
                                        and not (_rec.get('sel') or _rec.get('unsel')
                                                 or _rec.get('loop_sel') or _rec.get('loop_unsel'))
                                        and _psig_walk_cm == _walk_cm and _pt == _def_pt
                                        and fo4_state._GEN_ANON_SEQ[0] == _anon_seq_before
                                        and len(fo4_state._DIAG_GEN_BOUND) == _gen_bound_before
                                        and len(fo4_state._DIAG_GEN_NOBLOCK) == _gen_noblock_before
                                        and not _WALK_TRACE_ON[0]
                                        and not env_raw("LDE_SURVEY_DUMP")
                                        and fo4_state._WIDTH_DUMP is None
                                        and not fo4_state._MUX_TRACE):
                                    fo4_state._PSIG_MODULE_MAP[(mod_name, _ps)] = module_map[mod_name]
                                    continue
                                fo4_state._PSIG_CTX[0] = (mod_name, _ps)
                                _saved_freads_p = fo4_state._FOLDED_READS_OUT[0]
                                _saved_owrite_p = fo4_state._OPT_WRITE_OUT[0]
                                _saved_owdepth_p = fo4_state._OPTIONAL_WRITE_DEPTH[0]
                                _saved_cedepth_p = fo4_state._COND_ELSE_DEPTH[0]
                                _fold_reads_p = set()
                                _opt_writes_p = set()
                                fo4_state._FOLDED_READS_OUT[0] = _fold_reads_p
                                fo4_state._OPT_WRITE_OUT[0] = _opt_writes_p
                                fo4_state._OPTIONAL_WRITE_DEPTH[0] = 0
                                fo4_state._COND_ELSE_DEPTH[0] = 0
                                try:
                                    _pm = {}
                                    walk_json_for_assignments(mod_json, _pm, func_map=fmap, const_map=_psig_walk_cm, param_types=_pt)
                                    fo4_state._PSIG_MODULE_MAP[(mod_name, _ps)] = _pm
                                    if _fold_reads_p:
                                        fo4_state._SIGMAP_FOLDED_READS[id(_pm)] = frozenset(_fold_reads_p)
                                    if _opt_writes_p:
                                        fo4_state._SIGMAP_OPT_WRITES[id(_pm)] = frozenset(_opt_writes_p)
                                finally:
                                    fo4_state._PSIG_CTX[0] = None
                                    fo4_state._FOLDED_READS_OUT[0] = _saved_freads_p
                                    fo4_state._OPT_WRITE_OUT[0] = _saved_owrite_p
                                    fo4_state._OPTIONAL_WRITE_DEPTH[0] = _saved_owdepth_p
                                    fo4_state._COND_ELSE_DEPTH[0] = _saved_cedepth_p
                            fo4_state._PSIG_ACTIVE_DEFS.add(mod_name)
                            fo4_state._PSIG_STATS[0] += 1
                            fo4_state._PSIG_STATS[1] += len(_by_psig)
                            fo4_state._PSIG_STATS[2] += time.time() - _t_psig
                except Exception as e:
                    logger.error(f"AST Error in {mod_name}: {e}")
                    # W7-DCREC C2 (ruled): for depth-class failures, emit the
                    # SAME structured identity block the C1 guard uses instead
                    # of a bare stdlib traceback. Exit semantics below are
                    # UNCHANGED. Other exception kinds keep the full traceback
                    # (it is their only diagnostic).
                    if isinstance(e, (RecursionError, AstDepthError)):
                        logger.error(
                            "[ASTDEPTH] structured identity: module=%r "
                            "phase=extraction hierarchy_path='<pre-compose "
                            "(per-module walk)>' lhs='<inside extraction "
                            "walk>' cause=%s -- pathological construct "
                            "nesting in this module; run tools/"
                            "depth_census.py for the exact (lhs, depth) "
                            "sites (docs/DEEPCOPY_RECURSION_DIAG.md).",
                            mod_name, type(e).__name__)
                    else:
                        traceback.print_exc()
                    # M8 (fail-loud): a module that failed extraction is a
                    # blackboxed cone. Reachable from --top -> refuse NOW;
                    # otherwise count it and exit non-zero at end of run.
                    if reachable_defs and mod_name in reachable_defs:
                        logger.error(f"[EXTRACT] module '{mod_name}' is REACHABLE "
                                     f"from --top; refusing to continue with a "
                                     f"blackboxed cone.")
                        sys.exit(1)
                    fo4_state._RUN_FAILURES.append(f"extract:{mod_name}")
                return
            members = get_safe(node, "members")
            if members:
                for m in list(members): extract_nodes(m)
        extract_nodes(tree.root)
    # Bounded post-extraction diagnostic. Surfaces both extraction misses
    # ("we couldn't read the function name") and lookup misses ("the name
    # we read isn't in any module/package func_map") with the first 5
    # offending call shapes each, capped to avoid log explosion on a real
    # design with 500+ calls.
    _nm = fo4_state._INLINE_DIAG["name_misses"]
    _lm = fo4_state._INLINE_DIAG["lookup_misses"]
    if _nm or _lm:
        logger.info(
            "[INLINE-DIAG] %d name-extract miss(es), %d func-map lookup miss(es); "
            "first %d sample(s): %s",
            _nm, _lm, len(fo4_state._INLINE_DIAG["samples"]), fo4_state._INLINE_DIAG["samples"],
        )

    _t_ast = time.time()
    logger.info(f"[PROFILE] AST extraction ({len(module_map)} modules walked, "
                f"out of {len(reachable_defs) if reachable_defs else '?'} reachable): "
                f"{_t_ast - _t_parse:.2f}s")
    if fo4_state._PSIG_STATS[0]:
        logger.info(f"[PSIG] {fo4_state._PSIG_STATS[0]} hit def(s), {fo4_state._PSIG_STATS[1]} "
                    f"per-psig walk(s), {fo4_state._PSIG_STATS[2]:.2f}s (included in "
                    f"AST extraction above)")
    # [PSIG-SCAN] UNCONDITIONAL observability (a silent [PSIG] line is
    # ambiguous: it cannot distinguish "no construct in the design" from
    # "survey recorded nothing so the scan/walk short-circuited").
    # Lists are printed IN FULL -- a truncated def list is exactly the kind
    # of evidence hole that stalled the 150.9 investigation.
    _scan_only = [d for d in fo4_state._PSIG_SCAN_HITS if d not in set(fo4_state._PSIG_SURVEY_DEFS)]
    _survey_only = [d for d in fo4_state._PSIG_SURVEY_DEFS if d not in set(fo4_state._PSIG_SCAN_HITS)]
    logger.info(
        f"[PSIG-SCAN] syntax-hit defs: {len(fo4_state._PSIG_SCAN_HITS)} {fo4_state._PSIG_SCAN_HITS} | "
        f"survey-recorded (walked defs): {len(fo4_state._PSIG_SURVEY_DEFS)} {fo4_state._PSIG_SURVEY_DEFS} | "
        f"total selection records: {sum(len(v) for v in fo4_state._IFGEN_SELECTION.values())} "
        f"across {len(fo4_state._IFGEN_SELECTION)} def(s)")
    if _scan_only:
        logger.warning(f"[PSIG-SCAN] syntax-hit but NEVER survey-recorded "
                       f"(per-psig disabled, producer-side): {_scan_only}")
    if fo4_state._PSIG_CONFLICT_DROPPED:
        logger.warning(f"[PSIG-SCAN] conflict-DROPPED psigs (sel/unsel clash, "
                       f"per-def fallback): {fo4_state._PSIG_CONFLICT_DROPPED}")
    if _survey_only:
        logger.warning(f"[PSIG-SCAN] survey-recorded but no syntax hit "
                       f"(scan blind spot?): {_survey_only}")

    # root / target_inst / elaborator_body / top_name already resolved during
    # the reachability scan above. Fall back to the first walked module if
    # no top was discovered (e.g. running without --top on an unrooted lib).
    if not top_name:
        top_name = next(iter(module_map.keys()), "")

    logger.info(f"Root module resolved: {top_name}. Traversing deep hybrid hierarchy...")

    global_signal_map = {}
    elab_inst_map = {}

    build_hybrid_hierarchy(top_name, top_name, module_map, port_map, inst_map, global_signal_map, elab_inst_map, elaborator_body, set(), logger, cfg["prune_instance_substrings"])
    # bug(b) scope-aware fix: collision-detection set = leaf names of every driven
    # signal/net. A param-leaf that also appears here is a sec.8.10 name collision,
    # disambiguated per-scope in _is_parameter_name. One O(N_signals) string pass.
    for _sk in global_signal_map:
        _lf = _sk.rsplit('.', 1)[-1]
        _b = _lf.find('[')
        if _b >= 0:
            _lf = _lf[:_b]
        if _lf:
            fo4_state._SIGNAL_LEAF_NAMES.add(_lf)
    _t_hier = time.time()
    logger.info(f"[PROFILE] Hierarchy build ({len(global_signal_map)} signals, "
                f"{len(elab_inst_map)} elab instances): {_t_hier - _t_ast:.2f}s")

    # Flatten all port names across reachable modules. Used by the IdentifierName
    # heuristic in calculate_tree_delay to distinguish runtime signals from
    # genvar/localparam references that escaped _is_parameter_name.
    fo4_state._KNOWN_PORTS.clear()
    fo4_state._INPUT_PORT_LEAVES.clear()
    for _mod_ports in port_map.values():
        if isinstance(_mod_ports, dict):
            fo4_state._KNOWN_PORTS.update(_mod_ports.keys())
            # [DIAG] lookup-miss classifier input set (any module's inputs)
            fo4_state._INPUT_PORT_LEAVES.update(
                _p for _p, _d in _mod_ports.items() if _d == "input")
        else:
            try: fo4_state._KNOWN_PORTS.update(_mod_ports)
            except Exception: pass
    # [DIAG] STARTPOINT set: the TOP module's own input ports (legitimate primary
    # launch points, separated from the INPUT_PORT fault class which is non-top).
    fo4_state._TOP_INPUT_LEAVES.clear()
    _top_ports = port_map.get(top_name, {})
    if isinstance(_top_ports, dict):
        fo4_state._TOP_INPUT_LEAVES.update(
            _p for _p, _d in _top_ports.items() if _d == "input")
    logger.debug(f"[PORTS] registered {len(fo4_state._KNOWN_PORTS)} unique port names")

    # P1.4 Option B (endpoint-hole fix): eager-compose EVERY armed _LAZY_SITES
    # entry before the roots snapshot, so a deferred generate-nested child's own
    # internal cones -- especially FF `_dpin` endpoints -- exist as candidate
    # roots instead of being invisible (roots was snapshotted before the delay
    # loop, so lazily-spliced keys never became endpoints). stub_unselected
    # (None) sites stay stubbed. Composing a site may arm nested sites, so drain
    # to a fixpoint. Placed AFTER _SIGNAL_LEAF_NAMES (line above) so the bug(b)
    # collision set stays identical to the lazy path (which never added deferred
    # keys to it), and BEFORE _ARRAY_BASE_INDEX so that index covers the new
    # keys (matching the lazy incremental update). Then the map is frozen for the
    # delay loop -- the mid-loop splice is a no-op (fo4_state._LAZY_FROZEN).
    _t_eager = time.time()
    _eager_before = len(global_signal_map)
    _eager_sites = 0
    _eager_guard = 0
    while True:
        _armed = [_k for _k, _v in fo4_state._LAZY_SITES.items() if _v is not None]
        if not _armed:
            break
        for _k in _armed:
            _entry = fo4_state._LAZY_SITES.get(_k)
            if _entry is None:
                continue
            fo4_state._LAZY_SITES.pop(_k, None)
            build_hybrid_hierarchy(*_entry)
            _eager_sites += 1
        _eager_guard += 1
        if _eager_guard > 100000:
            logger.warning("[DIAG] eager-compose guard tripped (>100k drain rounds); stopping")
            break
    fo4_state._LAZY_FROZEN[0] = True
    fo4_state._MODULE_WALK_SPEC.clear()
    fo4_state._SIGMAP_PARAM_SYM.clear()
    fo4_state._SIGMAP_FOLDED_READS.clear()
    fo4_state._SIGMAP_OPT_WRITES.clear()
    # Populate post-eager-compose non-parameter symbol leaves for _safe_param_map()
    # without altering _SIGNAL_LEAF_NAMES (legacy lazy/eager _is_parameter_name parity).
    fo4_state._NONPARAM_LEAF_NAMES.clear()
    for _sk in global_signal_map:
        _lf = _sk.rsplit('.', 1)[-1]
        _b = _lf.find('[')
        if _b >= 0:
            _lf = _lf[:_b]
        if _lf:
            fo4_state._NONPARAM_LEAF_NAMES.add(_lf)
            if _lf.endswith('_dpin') and len(_lf) > 5:
                fo4_state._NONPARAM_LEAF_NAMES.add(_lf[:-5])
    _np_out = fo4_state._NONPARAM_LEAF_NAMES
    _np_seen = set()
    _np_keepalive = []
    _np_prune = tuple(p.lower() for p in (cfg.get("prune_instance_substrings") or ()))
    _np_has_defparam = []

    # Universal SyntaxTree non-parameter declaration scan across user trees only
    # (covers GenericClassDef, ClassDeclaration, VariablePattern, ForeachLoopList,
    # let/assertion ports, etc. without touching built-in std methods). Run
    # before _np_walk_scope so DefParam presence disables leaf-body dedup.
    try:
        _SK = pyslang.syntax.SyntaxKind

        def _np_add_tok(_tok):
            if _tok is None:
                return
            _raw = (getattr(_tok, "rawText", "") or "").strip()
            _val = (getattr(_tok, "valueText", "") or _raw).strip()
            if _val and (_val[0].isalpha() or _val[0] in ("_", "$") or _raw.startswith("\\")):
                _np_out.add(_val)
                if _raw.startswith("\\") and _raw != _val:
                    _np_out.add(_raw)

        def _np_syn_decls(_nd):
            for _d in getattr(_nd, "declarators", ()):
                _np_add_tok(getattr(_d, "name", None))

        def _np_syn_cprop(_nd):
            _d = getattr(_nd, "declaration", None)
            if _d is not None:
                _np_syn_decls(_d)

        def _np_syn_decl_name(_nd):
            _np_add_tok(getattr(getattr(_nd, "declarator", None), "name", None))

        def _np_syn_name(_nd):
            _np_add_tok(getattr(_nd, "name", None))

        def _np_syn_vpat(_nd):
            _np_add_tok(getattr(_nd, "variableName", None))

        def _np_syn_foreach(_nd):
            for _lv in getattr(_nd, "loopVariables", ()):
                _np_add_tok(getattr(_lv, "identifier", _lv))

        def _np_syn_clocking(_nd):
            for _d in getattr(_nd, "decls", ()):
                _np_add_tok(getattr(_d, "name", None))

        def _np_syn_array_method(_nd):
            if getattr(_nd, "constraints", None) is not None:
                return
            _m = getattr(_nd, "method", None)
            _got_explicit = False
            if _m is not None and getattr(_m, "kind", None) == _SK.InvocationExpression:
                _al = getattr(_m, "arguments", None)
                _params = list(getattr(_al, "parameters", ())) if _al is not None else []
                if len(_params) == 1 and getattr(_params[0], "kind", None) == _SK.OrderedArgument:
                    _e = getattr(_params[0], "expr", None)
                    while _e is not None and getattr(_e, "kind", None) in (
                        _SK.SimplePropertyExpr,
                        _SK.SimpleSequenceExpr,
                        _SK.ParenthesizedExpression,
                    ):
                        _e = getattr(_e, "expr", getattr(_e, "expression", None))
                    if _e is not None and getattr(_e, "kind", None) == _SK.IdentifierName:
                        _np_add_tok(getattr(_e, "identifier", None))
                        _got_explicit = True
            if not _got_explicit and getattr(_nd, "args", None) is not None:
                _np_out.add("item")

        _np_syn_table = {
            _SK.DataDeclaration: _np_syn_decls,
            _SK.NetDeclaration: _np_syn_decls,
            _SK.UserDefinedNetDeclaration: _np_syn_decls,
            _SK.PortDeclaration: _np_syn_decls,
            _SK.LocalVariableDeclaration: _np_syn_decls,
            _SK.ClassPropertyDeclaration: _np_syn_cprop,
            _SK.ForVariableDeclaration: _np_syn_decl_name,
            _SK.FunctionPort: _np_syn_decl_name,
            _SK.ImplicitAnsiPort: _np_syn_decl_name,
            _SK.ExplicitAnsiPort: _np_syn_name,
            _SK.AssertionItemPort: _np_syn_name,
            _SK.VariablePattern: _np_syn_vpat,
            _SK.ForeachLoopList: _np_syn_foreach,
            _SK.ClockingItem: _np_syn_clocking,
            _SK.ArrayOrRandomizeMethodExpression: _np_syn_array_method,
            _SK.DefParam: lambda _nd: _np_has_defparam.append(True),
            _SK.BindDirective: lambda _nd: _np_has_defparam.append(True),
        }
        for _st in comp.getSyntaxTrees():
            _st.root.visit(lookup_table=_np_syn_table)
    except Exception as _np_exc:
        logger.debug(f"[NONPARAM] syntax scan skipped: {_np_exc}")
        _np_has_defparam.append(True)

    _pa = pyslang.ast
    _np_cls_var = _pa.VariableSymbol
    _np_cls_net = _pa.NetSymbol
    _np_cls_port = _pa.PortSymbol
    _np_cls_mport = _pa.MultiPortSymbol
    _np_cls_ifport = _pa.InterfacePortSymbol
    _np_cls_modport_p = _pa.ModportPortSymbol
    _np_cls_iter = _pa.IteratorSymbol
    _np_cls_clkvar = _pa.ClockVarSymbol
    _np_cls_patvar = _pa.PatternVarSymbol
    _np_cls_cprop = _pa.ClassPropertySymbol
    _np_cls_farg = _pa.FormalArgumentSymbol
    _np_cls_genblk = _pa.GenerateBlockSymbol
    _np_cls_genarr = _pa.GenerateBlockArraySymbol
    _np_cls_proc = _pa.ProceduralBlockSymbol
    _np_cls_cont = _pa.ContinuousAssignSymbol
    _np_cls_subr = _pa.SubroutineSymbol
    _np_cls_sblk = _pa.StatementBlockSymbol
    _np_cls_modport = _pa.ModportSymbol
    _np_cls_clkblk = _pa.ClockingBlockSymbol
    _np_cls_class = _pa.ClassType
    _np_cls_inst = _pa.InstanceSymbol
    _np_cls_instarr = _pa.InstanceArraySymbol
    _np_cls_body = _pa.InstanceBodySymbol
    _np_cls_param = _pa.ParameterSymbol
    _np_cls_tparam = _pa.TypeParameterSymbol
    _np_cls_vdecl = _pa.VariableDeclStatement
    _np_cls_block = _pa.BlockStatement
    _np_cls_foreach = _pa.ForeachLoopStatement
    _np_cls_vpat = _pa.VariablePattern
    _np_cls_named = _pa.NamedValueExpression
    _np_cls_call = _pa.CallExpression
    _np_sym_types = frozenset((
        _np_cls_var, _np_cls_net, _np_cls_port, _np_cls_mport,
        _np_cls_ifport, _np_cls_modport_p, _np_cls_iter,
        _np_cls_clkvar, _np_cls_patvar, _np_cls_cprop,
    ))
    _np_init_types = frozenset((_np_cls_var, _np_cls_net, _np_cls_cprop))
    _np_subr_types = frozenset((_np_cls_var, _np_cls_farg))
    _np_scope_types = frozenset((_np_cls_sblk, _np_cls_modport, _np_cls_clkblk, _np_cls_class))
    _np_if_types = frozenset((_np_cls_ifport, _np_cls_modport_p))
    _np_no_loc = pyslang.SourceLocation.NoLocation
    _np_leaf_sigs = set()
    _np_plain_leaf_defs = set()
    _np_saw_call = [False]
    _np_dedup_ok = not _np_has_defparam

    def _np_body_sig(body_sym):
        if not _np_dedup_ok or type(body_sym) is not _np_cls_body:
            return None
        _def = getattr(body_sym, "definition", None)
        _dnm = getattr(_def, "name", "") or ""
        if not _dnm:
            return None
        _ps = []
        for _m in body_sym:
            _mtp = type(_m)
            if _mtp is _np_cls_param:
                _pv = getattr(_m, "value", None)
                _pt = getattr(_m, "type", None)
                _pct = getattr(_pt, "canonicalType", _pt) if _pt is not None else None
                _ps.append(("P", getattr(_m, "name", ""), str(_pv), str(_pct)))
            elif _mtp is _np_cls_tparam:
                _ta = getattr(_m, "typeAlias", None)
                _tt = getattr(getattr(_ta, "targetType", None), "type", None)
                _tct = getattr(_tt, "canonicalType", _tt) if _tt is not None else None
                _ps.append(("T", getattr(_m, "name", ""), str(_tct)))
        return (_dnm, tuple(_ps))

    def _np_proc_cb(node):
        _ntp = type(node)
        if _ntp is _np_cls_vdecl:
            _vs = getattr(node, "symbol", None)
            if _vs is not None and _vs.name:
                _np_out.add(_vs.name)
        elif _ntp is _np_cls_block:
            _br = getattr(node, "blockSymbol", None)
            if _br is not None:
                for _bm in _br:
                    if type(_bm) in _np_sym_types and _bm.name:
                        _np_out.add(_bm.name)
        elif _ntp is _np_cls_foreach:
            for _ld in getattr(node, "loopDims", ()):
                _lv = getattr(_ld, "loopVar", None)
                if _lv is not None and _lv.name:
                    _np_out.add(_lv.name)
        elif _ntp is _np_cls_vpat:
            _pv = getattr(node, "variable", None)
            if _pv is not None and _pv.name:
                _np_out.add(_pv.name)
        elif _ntp is _np_cls_named:
            _nsym = getattr(node, "symbol", None)
            if type(_nsym) is _np_cls_iter and _nsym.name:
                _np_out.add(_nsym.name)
        elif _ntp is _np_cls_call:
            _np_saw_call[0] = True
            _sub = getattr(node, "subroutine", None)
            if (
                type(_sub) is _np_cls_subr
                and getattr(_sub, "location", None) != _np_no_loc
                and id(_sub) not in _np_seen
            ):
                _np_seen.add(id(_sub))
                _np_keepalive.append(_sub)
                _sub.visit(_np_proc_cb)
                for _sm in _sub:
                    if type(_sm) in _np_subr_types and _sm.name:
                        _np_out.add(_sm.name)
                _ps = getattr(_sub, "parentScope", None)
                if _ps is not None and id(_ps) not in _np_seen:
                    _np_seen.add(id(_ps))
                    _np_keepalive.append(_ps)
                    for _pm in _ps:
                        _pmtp = type(_pm)
                        if _pmtp in _np_sym_types:
                            if _pm.name:
                                _np_out.add(_pm.name)
                            if _pmtp in _np_init_types:
                                _pini = getattr(_pm, "initializer", None)
                                if _pini is not None:
                                    _pini.visit(_np_proc_cb)

    def _np_walk_inst(sym, pruned=False):
        _nm_l = (getattr(sym, "name", "") or "").lower()
        _is_pruned = pruned or bool(_np_prune and any(_p in _nm_l for _p in _np_prune))
        _stp = type(sym)
        if _stp is _np_cls_inst:
            for _pc in getattr(sym, "portConnections", ()):
                _pexpr = getattr(_pc, "expression", None)
                if _pexpr is not None:
                    _pexpr.visit(_np_proc_cb)
            if not _is_pruned:
                _np_walk_scope(sym.body)
        elif _stp is _np_cls_instarr:
            for _el in getattr(sym, "elements", ()):
                _np_walk_inst(_el, pruned=_is_pruned)

    def _np_walk_scope(scope):
        if scope is None:
            return False
        _key = id(scope)
        if _key in _np_seen:
            return False
        _dnm = ""
        if _np_dedup_ok and type(scope) is _np_cls_body:
            _def = getattr(scope, "definition", None)
            _dnm = getattr(_def, "name", "") or ""
            if _dnm and _dnm in _np_plain_leaf_defs:
                _np_seen.add(_key)
                _np_keepalive.append(scope)
                return False
        _bsig = _np_body_sig(scope)
        if _bsig is not None and _bsig in _np_leaf_sigs:
            _np_seen.add(_key)
            _np_keepalive.append(scope)
            return False
        _np_seen.add(_key)
        _np_keepalive.append(scope)
        _has_sub_or_if = False
        _plain_ok = bool(_dnm)
        _call_before = _np_saw_call[0]
        for _sym in scope:
            _stp = type(_sym)
            if _stp in _np_sym_types:
                if _sym.name:
                    _np_out.add(_sym.name)
                if _stp in _np_if_types:
                    _has_sub_or_if = True
                    _plain_ok = False
                if _stp in _np_init_types:
                    _ini = getattr(_sym, "initializer", None)
                    if _ini is not None:
                        _ini.visit(_np_proc_cb)
            elif _stp is _np_cls_tparam:
                _plain_ok = False
            elif _stp is _np_cls_genblk:
                _plain_ok = False
                if not getattr(_sym, "isUninstantiated", False):
                    if _np_walk_scope(_sym):
                        _has_sub_or_if = True
            elif _stp is _np_cls_genarr:
                _plain_ok = False
                for _ge in _sym.entries:
                    if not getattr(_ge, "isUninstantiated", False):
                        if _np_walk_scope(_ge):
                            _has_sub_or_if = True
            elif _stp in _np_scope_types:
                _plain_ok = False
                if _np_walk_scope(_sym):
                    _has_sub_or_if = True
            elif _stp is _np_cls_proc or _stp is _np_cls_cont:
                _sym.visit(_np_proc_cb)
            elif _stp is _np_cls_subr:
                _plain_ok = False
                if getattr(_sym, "location", None) == _np_no_loc or id(_sym) in _np_seen:
                    continue
                _np_seen.add(id(_sym))
                _np_keepalive.append(_sym)
                _sym.visit(_np_proc_cb)
                for _sm in _sym:
                    if type(_sm) in _np_subr_types and _sm.name:
                        _np_out.add(_sm.name)
            elif _stp is _np_cls_inst or _stp is _np_cls_instarr:
                _has_sub_or_if = True
                _plain_ok = False
                _np_walk_inst(_sym)
        if _bsig is not None and not _has_sub_or_if:
            _np_leaf_sigs.add(_bsig)
        if _plain_ok and not _has_sub_or_if and _np_saw_call[0] == _call_before:
            _np_plain_leaf_defs.add(_dnm)
        return _has_sub_or_if

    _np_roots = (
        list(elab_inst_map.values())
        + list(fo4_state._PSIG_WIDTH_BODIES.values())
        + list(fo4_state._PACKAGE_BODIES)
        + list(getattr(comp.getRoot(), "compilationUnits", ()))
    )
    for _ebody in _np_roots:
        if _ebody is None:
            continue
        try:
            _np_walk_scope(_ebody)
        except Exception as _np_exc:
            logger.debug(f"[NONPARAM] scope walk skipped: {_np_exc}")
    _np_keepalive.clear()
    # W22 A2: elab_inst_map / _PSIG_WIDTH_BODIES stop growing exactly
    # here (see hierarchy.py:126/:132/:993 for the only three writers, all
    # pre-freeze); the W1/W2 width-body caches are belt-and-braces cleared at
    # this exact point too, generation-stamping notwithstanding -- nothing
    # should be populated yet (get_bit_width_from_elaborator is only reached
    # from the delay loop below), but the invariant is stated explicitly
    # rather than assumed.
    fo4_state._W1_NEGATIVE_CACHE.clear()
    fo4_state._W2_DEEPFIND_CACHE.clear()
    fo4_state._ALL_WIDTH_BODIES_CACHE.clear()
    fo4_state._INST_ALL_PARAMS_CACHE.clear()
    fo4_state._W1_GENERATION[0] += 1
    logger.info(f"[DIAG] eager-compose (P1.4 Option B): {_eager_sites} armed sites composed, "
                f"+{len(global_signal_map) - _eager_before} keys, "
                f"{time.time() - _t_eager:.2f}s "
                f"(stub_unselected left parked: {len(fo4_state._LAZY_SITES)})")

    # Build the array-base -> matching-keys index in O(N), bucketed by the
    # `base[` prefix. After this, the enum-entry fallback in calculate_tree_delay
    # is a dict lookup instead of a full map scan.
    fo4_state._ARRAY_BASE_INDEX.clear()
    fo4_state._ARRAY_SYM_INDEX.clear()
    fo4_state._ARRAY_PARAM_SYM_INDEX.clear()
    fo4_state._DOT_CHILD_BASES.clear()
    fo4_state._DPIN_ARRAY_BASES.clear()
    for _k in global_signal_map.keys():
        _br = _k.find('[')
        if _k.endswith("_dpin"):
            # EPSILON: bracketed flop-site keys (arr_q[g_x]_dpin), indexed by
            # pre-'[' base for the bracket-aware QPIN *classing* (log-only;
            # the delay-path enum fallback still excludes _dpin by design).
            if _br >= 0:
                fo4_state._DPIN_ARRAY_BASES.add(_k[:_br])
            continue
        if _br >= 0:
            _pfx = _k[:_br + 1]  # includes the '['
            fo4_state._ARRAY_BASE_INDEX.setdefault(_pfx, []).append(_k)
            fo4_state.index_array_sym_key(_k)
            fo4_state.index_array_param_sym_key(_k)
        fo4_state.index_partial_override_key(_k)
    # M4-P1b whole-struct-from-children: index the member-array prefixes so a
    # whole-struct read can find its `X.member[i]` children in O(1). Keyed by
    # the struct base X (the prefix before the last '.member' that carries the
    # '['). Excludes instance paths (elab_inst_map) and direct arrays (X[).
    # Consumed ONLY on a delay-loop read-miss (calculate_tree_delay), so it
    # never mutates the map or perturbs other readers -- the fix is a pure
    # miss-path fan-in, conservative (worst child), byte-identical unless a
    # read genuinely truncated at an absent struct-with-array-member whole key.
    fo4_state._STRUCT_MEMBER_CHILDREN.clear()
    for _k in global_signal_map:
        _p = _k.find('[')
        if _p < 0:
            continue
        _pre = _k[:_p]
        if '.' not in _pre:
            continue
        _xbase = _pre.rsplit('.', 1)[0]
        if '.' not in _xbase or _xbase in global_signal_map or _xbase in elab_inst_map:
            continue
        if (_xbase + '[') in fo4_state._ARRAY_BASE_INDEX:
            continue
        fo4_state._STRUCT_MEMBER_CHILDREN.setdefault(_xbase, []).append(_k)

    # Build the global param-leaf positive set: single walk over the elaborator
    # tree, O(N_symbols). Subsequent _is_parameter_name calls on non-parameter
    # identifiers become O(1). Most identifiers in a typical design are NOT
    # parameters, so this turns the common case from full elab-tree scan into
    # a hash lookup.
    _t_param_idx_start = time.time()
    _build_global_param_leaves(
        comp, fo4_state._PACKAGE_BODIES, logger,
        dump_genvars=bool(args.dump_genvars),
    )
    logger.info(f"[PROFILE] Global param-leaf index: "
                f"{len(fo4_state._GLOBAL_PARAM_LEAVES)} unique param/genvar/enum names "
                f"in {time.time() - _t_param_idx_start:.2f}s")

    if args.check_leaf:
        wanted = [n.strip() for n in args.check_leaf.split(",") if n.strip()]
        for n in wanted:
            present = n in fo4_state._GLOBAL_PARAM_LEAVES
            print(f"[LEAF] {n} -> {present}")
    logger.debug(f"[INDEX] fo4_state._ARRAY_BASE_INDEX: {len(fo4_state._ARRAY_BASE_INDEX)} array bases "
                 f"covering {sum(len(v) for v in fo4_state._ARRAY_BASE_INDEX.values())} entries")

    logger.info(f"Extracted {len(global_signal_map)} interconnected signals. Calculating Datapaths...")

    if args.am_trace:
        needle = args.am_trace
        print(f"\n[AM-TRACE] Scanning global_signal_map for keys containing {needle!r} ...")
        hits = 0
        for sig, rhs in global_signal_map.items():
            if needle not in sig: continue
            if not isinstance(rhs, dict) or rhs.get("kind") != "ArtificialMux": continue
            br = rhs.get("branches", []) or rhs.get("operands", []) or []
            sel = rhs.get("selects", []) or []
            print(f"  {sig}")
            print(f"    branches ({len(br)}):")
            for i, b in enumerate(br[:16]):
                bk = b.get(
"kind", "?") if isinstance(b, dict) else type(b).__name__
                bc = _eval_const_int(b) if isinstance(b, dict) else None
                snip = _operand_snippet(b) if isinstance(b, dict) else "?"
                print(f"      [{i}] kind={bk}, const={bc}, snippet={snip!r}")
            if len(br) > 16: print(f"      ... ({len(br) - 16} more)")
            print(f"    selects ({len(sel)}):")
            for i, s in enumerate(sel[:16]):
                sk = s.get("kind", "?") if isinstance(s, dict) else type(s).__name__
                snip = _operand_snippet(s) if isinstance(s, dict) else "?"
                print(f"      [{i}] kind={sk}, snippet={snip!r}")
            if len(sel) > 16: print(f"      ... ({len(sel) - 16} more)")
            print(f"    is_case={rhs.get('is_case', False)}")
            hits += 1
        print(f"[AM-TRACE] {hits} matching entries\n")

    final_delays = {}
    memo = {}
    # W28-M2/M3: the instruments' tables keyed by id() of this memo's dicts
    # and entries live exactly as long as this memo (a second _main_impl in
    # one interpreter must not inherit records whose ids a freed memo
    # reused).
    if fo4_state._M2_ON or fo4_state._M3_ON:
        delay_calc._m23_memo_reset()
    # Profile counters live in the memo dict under reserved keys so we don't
    # have to change calculate_tree_delay's signature. The function reads /
    # writes name-keyed entries; these "@hits"/"@misses" keys are off-limits
    # to real signal names (the `@` prefix never appears in SV identifiers).
    memo["@hits"] = 0
    memo["@misses"] = 0
    rhs_dependencies = set()
    temp_delays = {}
    # W23-LOOPFORM round-3 (V1 taint propagation): per-root snapshot of
    # fo4_state._CAPPED_TAINT (the "module:var" cap-hit site ids touched
    # while computing THAT root's delay) -- keyed by signal_name, the SAME
    # key temp_delays/final_delays use, which utils._build_path_records
    # carries through unchanged as p["endpoint"]. Consumed by the
    # end-of-run in-report scan below (replaces the deleted substring
    # name-based fallback).
    _capped_taint_by_root = {}

    # Terminal detection -- factored out so we can do lazy evaluation when
    # --terminal-only is set: skip calculate_tree_delay on non-terminal signals
    # entirely. The memo will pull in intermediate signals on-demand through
    # the recursion, but their TOP-LEVEL stages chain (only useful for reports
    # of internal signals) is never built. Real-design observation: a 6.5k-signal
    # design typically has <10% terminals, so this is the dominant optimization.
    if args.terminal_only:
        roots = [s for s in global_signal_map if _is_terminal_signal(s, top_name, port_map)]
        logger.info(f"[PROFILE] Terminal roots: {len(roots)}/{len(global_signal_map)} "
                    f"terminal endpoints (eager-composed map; intermediates resolved inline)")
    else:
        roots = list(global_signal_map.keys())

    # W15-C6 (ruled): --endpoint pre-filters the endpoint SET before path
    # enumeration -- excluded endpoints never enter the delay loop (the memo
    # still resolves shared intermediates on demand). Repeatable fnmatch
    # patterns OR together; composes with --terminal-only (applied above).
    _ep_note = None
    if args.endpoint:
        import fnmatch
        _ep_pool = list(roots)
        roots = [s for s in roots
                 if any(fnmatch.fnmatchcase(s, p) for p in args.endpoint)]
        _ep_note = (args.endpoint, len(roots), len(_ep_pool))
        logger.info(f"[endpoint] filter {args.endpoint}: kept "
                    f"{len(roots)}/{len(_ep_pool)} endpoint(s)")
        if not roots:
            _shown, _hit = _near_miss_candidates(_ep_pool, args.endpoint)
            logger.error(f"[endpoint] 0 of {len(_ep_pool)} endpoint(s) match "
                         f"{args.endpoint} -- refusing to produce an empty "
                         f"report. Near-miss candidates: {_shown}"
                         + ("" if _hit else " (no substring/prefix hits; "
                            "first endpoints shown)"))
            sys.exit(1)

    # FEAT-AB: --to picks the target key (any registered signal); --from
    # additionally constrains the launch point. Both resolve against the
    # signal map with the SAME near-miss suggester the endpoint filter
    # uses. --to replaces the root pool outright, so it cannot perturb the
    # --endpoint code path (the two are mutually exclusive above).
    _ab_note = None
    if args.from_key and not args.to:
        logger.error("[featab] --from requires --to: a launch constraint "
                     "without a target is not a query.")
        sys.exit(1)
    if args.to and args.endpoint:
        logger.error("[featab] --to and --endpoint are mutually exclusive "
                     "(--to selects exactly one target key; --endpoint "
                     "filters the endpoint set). Use one or the other.")
        sys.exit(1)
    if args.to:
        _ab_to_pool = list(global_signal_map.keys())
        _ab_to = _resolve_featab_key(args.to, _ab_to_pool, "--to", logger)
        roots = [_ab_to]
        _ab_from = ""
        if args.from_key:
            _ab_from_set = set(_ab_to_pool)
            for _gk in _ab_to_pool:
                if _gk.endswith("_dpin"):
                    _ab_from_set.add(_gk[:-5])
            for _p, _d in port_map.get(top_name, {}).items():
                if _d in ("input", "inout"):
                    _ab_from_set.add(f"{top_name}.{_p}")
            _ab_from_pool = sorted(_ab_from_set)
            _ab_from = _resolve_featab_key(args.from_key, _ab_from_pool, "--from",
                                           logger)
            if _ab_from == _ab_to:
                logger.error("[featab] --from and --to resolve to the same "
                             f"key {_ab_to!r} -- an A->B query needs two "
                             "distinct points.")
                sys.exit(1)
            fo4_state._FEATAB_FROM[0] = _ab_from
        _ab_note = (_ab_from, _ab_to)
        logger.info("[featab] constrained analysis: FROM=%s TO=%s",
                    _ab_from or "(unconstrained launch)", _ab_to)

    # ------------------------------------------------------------------
    # W26-A: the shard split. Placed HERE, after --terminal-only,
    # --endpoint and --to have all run, so `roots` is already the exact
    # canonical list an unsharded run would walk; the shards partition
    # THAT list and nothing else. _shard_all_roots keeps the unsplit list
    # for the merge process, which needs it to replay results in the
    # canonical order (see the merge block after the loop: the report's
    # sort is stable, so insertion order decides ties).
    _shard_all_roots = list(roots)
    _shard_i = _shard_n = 0
    if args.shard:
        import re as _re
        _m = _re.fullmatch(r"\s*(\d+)\s*/\s*(\d+)\s*", args.shard)
        if not _m:
            logger.error("[SHARD] --shard %r is not I/N (e.g. 2/4).", args.shard)
            sys.exit(1)
        _shard_i, _shard_n = int(_m.group(1)), int(_m.group(2))
        if _shard_n < 1 or not (1 <= _shard_i <= _shard_n):
            logger.error("[SHARD] --shard %r out of range: need 1 <= I <= N "
                         "and N >= 1.", args.shard)
            sys.exit(1)
        # The neutrality claim has exactly one precondition: a terminal's
        # outcome must not depend on WHICH OTHER TERMINALS this process
        # happened to bill first. Three W25-D features break that, and all
        # three are silent about it -- so they are REFUSED under --shard
        # rather than quietly producing a report that differs from the
        # unsharded one:
        #   * --terminal-budget-adapt lowers the budget from the median of
        #     the terminals THIS process completed. n shards see n
        #     different medians, so a terminal can be SKIPPED-BUDGET in a
        #     4-shard run and scored in a 1-shard run.
        #   * --max-skipped / --max-skipped-frac stop the run early, which
        #     under sharding leaves a DIFFERENT set of terminals
        #     not-attempted in each shard.
        # A fixed --signal-timeout is fine and stays supported: it is a
        # constant, identical in every process.
        _shard_bad = []
        if args.terminal_budget_adapt > 0.0:
            _shard_bad.append("--terminal-budget-adapt/LDE_TERMINAL_BUDGET_ADAPT=%g"
                              % args.terminal_budget_adapt)
        if args.max_skipped > 0:
            _shard_bad.append("--max-skipped/LDE_MAX_SKIPPED=%d" % args.max_skipped)
        if args.max_skipped_frac > 0.0:
            _shard_bad.append("--max-skipped-frac/LDE_MAX_SKIPPED_FRAC=%g"
                              % args.max_skipped_frac)
        if args.to or args.from_key:
            _shard_bad.append("--to/--from (FEAT-AB replaces the root list "
                              "with ONE key, and a shard that does not hold "
                              "the launch point exits 1)")
        if args.signal_timeout > 0:
            # W26 verifier repro 1 -- THE NEUTRALITY CLAIM IS SCOPED, and this
            # is where the scope gets said out loud. A fixed --signal-timeout
            # is a constant every shard shares, but the WORK it bounds is not:
            # the walk memo is per-process, so a terminal that another
            # terminal's walk had already memoized costs far more inside a
            # shard (measured: one endpoint went 2 walk entries unsharded to
            # 1288 in its shard, 644x; 137 of 2082 terminals differed, total
            # work +25.3%). A constant TIME budget over non-constant WORK
            # therefore aborts MORE terminals when sharded -- and a
            # budget-aborted terminal drops out of the ranking entirely, so
            # the merged report can lose a path the unsharded run reports,
            # including the WORST one (measured on spr_decode_huge at
            # --signal-timeout 0.01: rank-1 bank_rd[0] at 21.3 FO4 vanished,
            # deterministically, 4 reruns of 4).
            # This is NOT refused, because the field needs a budget as its
            # hang protection -- it is made LOUD, and the merge repeats it
            # whenever a shard actually did abort something.
            logger.warning(
                "[SHARD] --signal-timeout %.3gs bounds TIME, but sharding "
                "changes WORK: each shard re-walks intermediates the "
                "unsharded run memoized once, so a terminal can abort here "
                "and not unsharded. Byte-identity to an unsharded report "
                "holds only for runs where NOTHING hits the budget. Set it "
                "high enough that no terminal aborts, and treat any "
                "[SKIPPED-BUDGET] under sharding as making the report "
                "NON-COMPARABLE to an unsharded one.", args.signal_timeout)
        if args.timeout > 0:
            # Not a refusal: --timeout is a safety valve, and if it never
            # fires there is no difference. But n shards each get the FULL
            # wall budget, so the run can take n times longer to give up
            # than the operator asked for -- say so rather than let it be
            # discovered at hour n.
            logger.warning(
                "[SHARD] --timeout %.0fs is a PER-PROCESS wall clock: each "
                "of the %d shards gets the full budget, so the run gives up "
                "no earlier than %.0fs of worker time. Results are unaffected "
                "unless the timeout actually fires (which is a PARTIAL run "
                "either way).", args.timeout, _shard_n, args.timeout)
        if _shard_bad:
            logger.error(
                "[SHARD] refusing to shard with %s: these make a terminal's "
                "outcome depend on which OTHER terminals the SAME process "
                "already billed, so an n-shard run would not be numerically "
                "identical to the unsharded one. Use a fixed "
                "--signal-timeout (a constant every shard shares), or run "
                "unsharded.", " and ".join(_shard_bad))
            sys.exit(1)
        roots = roots[_shard_i - 1::_shard_n]
        logger.info("[SHARD] shard %d/%d bills %d of %d terminal(s) "
                    "(stride partition of the canonical root order)",
                    _shard_i, _shard_n, len(roots), len(_shard_all_roots))
    if args.shard_out and not args.shard:
        logger.error("[SHARD] --shard-out requires --shard: a shard file "
                     "with no shard identity cannot be merged.")
        sys.exit(1)
    if args.shard_merge and args.shard:
        logger.error("[SHARD] --shard-merge and --shard are mutually "
                     "exclusive: the merge process bills no terminals.")
        sys.exit(1)
    if args.shard_merge:
        # Bill nothing; every result comes from the shard files. The front
        # end still runs in full because the report path needs it (port_map
        # for terminal classification, the signal map for name resolution).
        roots = []
        logger.info("[SHARD-MERGE] billing 0 terminals locally; results come "
                    "from %d shard file(s)", len(args.shard_merge.split(",")))
    _shard_snap_before = fo4_state._shard_snapshot() if args.shard_out else None

    # Reset cooperative-timeout state for this run.
    fo4_state._GLOBAL_TIMED_OUT[0] = False
    fo4_state._SIGNAL_DEADLINE[0] = 0.0
    fo4_state._ABORT_COUNTER[0] = 0
    # W22 A3(iii): heartbeat period is a run-constant (from argparse,
    # itself env-overridable) -- set once here, read per-terminal below.
    fo4_state._HEARTBEAT_PERIOD[0] = max(0.0, args.heartbeat_interval)

    # RunCtx (step 8): inject the hierarchy-owned elab services into delay_calc
    # once (kills the old per-call `import hierarchy` shims + the circular import),
    # binding whatever hierarchy currently holds -- so any hotspot-wrapped
    # _is_parameter_name / get_bit_width_from_elaborator is captured and its
    # [HOTSPOT] labels still fire. Then bundle the invariant delay-phase state; the
    # per-root current_path (seed) is set on the ctx just before each call.
    delay_calc.set_elab_services(hierarchy._is_parameter_name,
                                 hierarchy.get_bit_width_from_elaborator,
                                 hierarchy._lazy_splice_for,
                                 hierarchy._inst_params,          # W23-C
                                 hierarchy._inst_all_params)
    delay_calc._w31_reset(global_signal_map, elab_inst_map)       # W31-UNDER
    if not delay_calc._W31_OFF:
        logger.info("[PROFILE] W31 R2 census (ledger 50.57; the static R2 "
                    "guard's scan, 50.47): %.2fs, %d signals resolved, %d "
                    "array(s) R2 would narrow (withdrawn to W32)",
                    delay_calc._W31_R2_STAT[0], delay_calc._W31_R2_STAT[1],
                    len(delay_calc._W31_R2_WD))
        # D_out, the third structural scan (ledger 50.49): its cost
        logger.info("[W31-DOUT] signals=%d wall=%.3fs",
                    delay_calc._W31_DOUT_STAT[1], delay_calc._W31_DOUT_STAT[0])
    # W31 (e): the guard bookkeeping is armed only for a design with a W30
    # chain or W31 candidate (ledger 50.41 decision 3).
    _w31_book = delay_calc._w31_book_arm(global_signal_map)
    if _w31_book is not None:
        logger.info("[W30-BOOK] armed=%s (%s) -- W31 (e): the depth-guard "
                    "bookkeeping (memo extent bounds) runs only for a design "
                    "with a W30 chain or a W31 candidate, and on every run "
                    "the DEPTHMEMO census reads", bool(_w31_book),
                    ", ".join(_w31_book) or "no W30 chain, no W31 candidate")
    _all_roots_canon = list(roots)
    _walk_roots = _all_roots_canon
    _gctx_info = None
    _new_sig_digests = None
    _new_csr = None
    _inc_plan = None
    _walk_signal_map = global_signal_map
    _new_root_dyn_edges = {}
    if _cache_path:
        _gctx_info = incremental.compute_global_ctx_digest(
            top_name, port_map, inst_map, elab_inst_map, comp,
            _w31_book, delay_calc._W31_R2_WD, delay_calc._W31B_KEYS,
        )
        _new_sig_digests = incremental.compute_signal_digests(global_signal_map)
        _new_csr = incremental.build_reverse_csr(
            global_signal_map, elab_inst_map=elab_inst_map
        )
        if _cache_write_enabled:
            _walk_signal_map = incremental._TrackingSignalMap(global_signal_map)
        if os.path.isfile(_cache_path):
            _inc_plan = incremental.plan_tier3_incremental(
                _cache_path,
                _cache_pk,
                _gctx_info["global_ctx_sha256"],
                _new_sig_digests,
                _gctx_info["array_bases"],
                _gctx_info["struct_children"],
                _gctx_info["dpin_array_bases"],
                _new_csr,
                _all_roots_canon,
                bool(fo4_state._CAPPED_LOOPS),
                bool(_w31_book),
                logger,
            )
            if _inc_plan is not None:
                _walk_roots = [r for r in _all_roots_canon if r in _inc_plan.dirty_roots]
                logger.info(
                    "[CACHE] Tier-3 incremental: recomputing %d/%d roots (reusing %d clean roots)",
                    len(_walk_roots),
                    len(_all_roots_canon),
                    len(_all_roots_canon) - len(_walk_roots),
                )
                if _inc_plan.allow_lazy_memo and not fo4_state._FEATAB_FROM[0]:
                    memo = incremental.LazyMemoOverlay(
                        _inc_plan.reader,
                        _inc_plan.impacted_nodes,
                        old_memo_dyn_edges=_inc_plan.old_memo_dyn_edges,
                        dyn_tracker=_walk_signal_map if _cache_write_enabled else None,
                    )
                    memo["@hits"] = 0
                    memo["@misses"] = 0
    _ctx = delay_calc.RunCtx(_walk_signal_map, memo, None, rhs_dependencies, elab_inst_map)

    _gc_froze = False

    _t_calc_start = time.time()
    _global_timer = None
    if args.timeout > 0 and args.workers <= 1:
        # threading.Timer flips a flag from a background thread; calculate_tree_delay
        # polls it every fo4_state._ABORT_CHECK_PERIOD recursive entries. This works around
        # SIGALRM's inability to interrupt code executing inside C extensions.
        def _set_global_timeout():
            fo4_state._GLOBAL_TIMED_OUT[0] = True
        _global_timer = threading.Timer(args.timeout, _set_global_timeout)
        _global_timer.daemon = True
        _global_timer.start()

    n_roots = len(_walk_roots)
    progress_every = max(1, args.progress_every) if args.progress_every > 0 else 0
    _timed_out_roots = set()   # M7: endpoints aborted by --signal-timeout

    # W25-D (ledger 47.2 part D): ADAPTIVE PER-TERMINAL BUDGET, owned by the
    # estimator (the runner cannot see per-terminal timings; this loop
    # already recomputes the deadline and measures elapsed per terminal, so
    # "change what value gets added to t_start" is the whole mechanism).
    # _budget_ceiling is float('inf') when --signal-timeout/
    # LDE_TERMINAL_BUDGET_S is 0 (unlimited) so the comparisons below never
    # mistake "no cap" for "cap of zero seconds". _budget_eff is the
    # CURRENT effective per-terminal budget -- starts at the ceiling and
    # may only be LOWERED (never raised) by the warmup/median check inside
    # the loop; a run with --terminal-budget-adapt unset/0 never touches it,
    # so behavior is byte-identical to before this wave.
    _budget_ceiling = args.signal_timeout if args.signal_timeout > 0.0 else float('inf')
    _budget_eff = _budget_ceiling
    _budget_samples = []       # elapsed seconds of COMPLETED terminals ONLY
    _budget_adapt_changes = 0
    # W28 (ledger 50.5): census-only companions -- (elapsed, terminal) of the
    # same completed terminals, and each budget skip classed by whether the
    # budget that governed it was below the ceiling (i.e. adapted) or at it.
    # _budget_samples' contents and the adaptation math are untouched.
    _budget_completed = []
    _budget_skips_below = 0
    _budget_skips_at = 0
    # W25-D (item 2): EARLY NAMED STOP. Set inside the _SignalTimeout
    # handler below; consumed at the END of the loop body (never inside the
    # handler itself -- see the comment there for why).
    _skip_stop_pending = False
    _not_attempted_roots = []

    # cProfile gating: profile the first args.profile terminals end-to-end.
    # Output goes to stderr after the profiled window ends.
    _profiler = None
    _profile_n_remaining = max(0, int(args.profile))
    if _profile_n_remaining > 0:
        _profiler = cProfile.Profile()
        logger.info(f"[PROFILE] cProfile active for first {_profile_n_remaining} terminal(s); "
                    f"top 25 cumulative entries will print to stderr")

    # W28-M1 (ledger 50.0): an armed W27 instrument SAYS so, once per process
    # (single run, every --shard-out worker, and the --shard-merge process,
    # which bills no terminal but reaches this point), so a runner can fail
    # loud on its absence instead of reading silence as "nothing to count".
    # _w27_emit prints the per-terminal lines ([W27-AGREE], [W27-COST], the
    # [W27-DIFF] samples) and is called on EVERY exit path of a terminal:
    # after the walk (complete or budget-aborted), in the _GlobalTimeout
    # handler, and from the finally below for anything else that unwinds a
    # terminal mid-walk. _w27_open names the terminal whose line is owed.
    # The armed line carries memo=on|off: with LDE_O1_MEMO=0 nothing is
    # ever looked up, so an armed instrument would print a clean all-zero
    # reconcile=OK that measures nothing -- say so LOUD instead.
    _w27_open = None
    if delay_calc._W27_AGREE_ON:
        logger.info("[W27-AGREE] armed pid=%d pending_cap=%d diff_samples=%d "
                    "pairing=%s memo=%s", os.getpid(),
                    delay_calc._W27_PENDING_CAP,
                    delay_calc._W27_DIFF_SAMPLE_CAP, fo4_state._W27_PAIRING,
                    "on" if fo4_state._O1_MEMO_ON[0] else "off")
        if not fo4_state._O1_MEMO_ON[0]:
            logger.error("[W27-AGREE] memo is OFF (LDE_O1_MEMO=0) -- the "
                         "instrument has nothing to measure; no W27 number "
                         "from this process is meaningful")
        sys.stdout.flush()

    # W28-M2 / W28-M3 (ledger 50.5): the W27 discipline -- one armed line per
    # process (single run, every --shard-out worker, the --shard-merge
    # process), memo=off said LOUD, and the per-terminal lines (_m23_emit)
    # printed on every exit path of a terminal, at the three _w27_emit
    # sites; _m23_open names the terminal whose lines are owed.
    _m23_open = None
    # PERF-2b (ledger 50.24): LDE_PERF2B_CHECK=1's per-terminal
    # [PERF2B-CHECK] line, owed and printed the same way (_p2b_open).
    _p2b_open = None
    _memo_txt = "on" if fo4_state._O1_MEMO_ON[0] else "off"
    if delay_calc._M2_ON:
        logger.info("[M2-REGION] armed pid=%d sites=%s carry=memo memo=%s",
                    os.getpid(),
                    ",".join("S%d" % _k for _k in delay_calc._M2_SITES),
                    _memo_txt)
        if not fo4_state._O1_MEMO_ON[0]:
            logger.error("[M2-REGION] memo is OFF (LDE_O1_MEMO=0) -- the "
                         "memo carry has nothing to carry; no a2_region_frac "
                         "from this process is meaningful")
    if delay_calc._M3_ON:
        logger.info("[M3-SHADOW] armed pid=%d columns=%s lists=L,C "
                    "fence=fired:A,AE;tested:B carry=memo requires=w27 "
                    "memo=%s", os.getpid(), ",".join(delay_calc._M3_COLS),
                    _memo_txt)
        if not fo4_state._O1_MEMO_ON[0]:
            logger.error("[M3-SHADOW] memo is OFF (LDE_O1_MEMO=0) -- the "
                         "instrument has nothing to measure; no M3 number "
                         "from this process is meaningful")
    if delay_calc._M23_ON:
        sys.stdout.flush()

    def _m23_emit(sig, status):
        if delay_calc._M2_ON:
            _line, _bad = delay_calc._m2_region_line(sig, status)
            logger.info(_line)
            if _bad:
                logger.error("[M2-REGION] RECONCILE MISMATCH at %s: %s",
                             sig, "; ".join(_bad))
        if delay_calc._M3_ON:
            for _lvl, _txt in delay_calc._m3_lines(sig, status):
                logger.log(_lvl, _txt)
        sys.stdout.flush()

    def _w27_emit(sig, status):
        logger.info(fo4_state._w27_agree_line(sig, status))
        logger.info(fo4_state._w27_cost_line(sig))
        # P1 (delay_calc): both counters are 0 by construction under
        # eval_frame pairing. Nonzero means a rejection lost its evaluation.
        if fo4_state._W27["stale_unpaired"] or fo4_state._W27["park_overwritten"]:
            logger.error("[W27-AGREE] PAIRING DEFECT at %s: stale_unpaired=%d "
                         "park_overwritten=%d -- both must be 0 under %s "
                         "pairing; this terminal's W27 numbers are not "
                         "trustworthy", sig, fo4_state._W27["stale_unpaired"],
                         fo4_state._W27["park_overwritten"],
                         fo4_state._W27_PAIRING)
        # W27 (ledger 48.1): name the keys whose re-walk did NOT agree with
        # every entry the (E, N) test rejected. The aggregate rate answers
        # "is the rejection conservative"; these samples answer "and if
        # not, WHICH construct is genuinely path-dependent".
        for _k, _fresh, _rej, _verdict, _fn, _rn in fo4_state._W27_DIFF_SAMPLES:
            logger.warning("[W27-DIFF] %s: re-walk=%s rejected=%s verdict=%s "
                           "stages=%d rejected_stages=%s",
                           _k, _fresh, _rej, _verdict, _fn, _rn)
        sys.stdout.flush()

    _lazy_corrupt_fallback = False
    try:
        if env_raw("LDE_GC_FREEZE", "1") != "0":
            gc.collect()
            gc.freeze()
            _gc_froze = True
        if _cache_write_enabled:
            fo4_state._DYN_TRACKER[0] = _walk_signal_map
        fo4_state._R3_TOP[0] = top_name                      # W8 R3
        fo4_state._R3_ELABMAP[0] = elab_inst_map              # W23-C
        fo4_state._R3_INSTMAP.clear()
        fo4_state._R3_INSTMAP.update(inst_map)
        _run_sequential = True
        if args.workers > 1:
            _fork_ok, _fork_why = parallel_fork.is_fork_safe()
            if not _fork_ok:
                logger.warning(
                    "[WORKERS] fork unsafe (%s) -- falling back to sequential execution",
                    _fork_why,
                )
            elif len(_walk_roots) <= 1:
                logger.info(
                    "[WORKERS] %d terminal(s) <= 1 -- running sequentially",
                    len(_walk_roots),
                )
            else:
                _run_sequential = False

                def _on_steal_reset():
                    memo.clear()
                    memo["@hits"] = 0
                    memo["@misses"] = 0
                    _wm = getattr(_ctx, "wmemo", None)
                    if isinstance(_wm, dict):
                        _wm.clear()

                _worker_prev_snap = [fo4_state._shard_snapshot()]

                def _walk_chunk(chunk_roots):
                    _csnap0 = _worker_prev_snap[0]
                    _rf0 = len(fo4_state._RUN_FAILURES)
                    c_delays = {}
                    c_to = []
                    c_taint = {}
                    for signal_name in chunk_roots:
                        t_start = time.time()
                        if _budget_eff != float('inf'):
                            fo4_state._SIGNAL_DEADLINE[0] = t_start + _budget_eff
                        else:
                            fo4_state._SIGNAL_DEADLINE[0] = 0.0
                        fo4_state._ABORT_COUNTER[0] = 0
                        for _k22 in fo4_state._W22:
                            fo4_state._W22[_k22] = 0
                        _cw27 = None
                        _cm23 = None
                        _cp2b = None
                        if delay_calc._W27_AGREE_ON:
                            for _k27 in fo4_state._W27:
                                fo4_state._W27[_k27] = 0
                            del fo4_state._W27_DIFF_SAMPLES[:]
                            del delay_calc._W27_EVAL[:]
                            delay_calc._W27_LIVE[0] = 0
                            delay_calc._W27_UNWOUND[0] = 0
                            for _k27 in delay_calc._W27_COST:
                                delay_calc._W27_COST[_k27] = 0
                            delay_calc._W27_DIFF_KEYS.clear()
                            fo4_state._W27_REROUTE[0] = 0
                            _cw27 = signal_name
                        if delay_calc._M23_ON:
                            if delay_calc._M2_ON:
                                delay_calc._m2_reset()
                            if delay_calc._M3_ON:
                                delay_calc._m3_reset()
                            _cm23 = signal_name
                        if delay_calc._PERF2B_CHECK:
                            delay_calc._perf2b_reset()
                            _cp2b = signal_name
                        fo4_state._TERMINAL_T0[0] = t_start
                        fo4_state._NEXT_HEARTBEAT[0] = t_start + fo4_state._HEARTBEAT_PERIOD[0]
                        rhs_node = global_signal_map[signal_name]
                        _w30_t0 = fo4_state._DEPTH_LIMIT_HITS[0]
                        fo4_state._W30_GUARD[0] = False
                        fo4_state._W30_HW[0] = 0
                        delay_calc._W30_IN[0] = 0
                        _aborted = False
                        try:
                            try:
                                seed = {signal_name}
                                if '[' in signal_name:
                                    _pfx = signal_name[:signal_name.find('[') + 1]
                                    seed.update(fo4_state._ARRAY_BASE_INDEX.get(_pfx, ()))
                                    if (delay_calc._W31B_KEYS
                                            and signal_name in delay_calc._W31B_KEYS):
                                        seed.add(delay_calc._W31B_ANC + signal_name)
                                _ctx.current_path = (
                                    delay_calc.M3DepSet if delay_calc._M3_ON
                                    else delay_calc.DepSet
                                )(seed)
                                fo4_state._R3_SCOPE[0] = ".".join(
                                    signal_name.split("[", 1)[0].split(".")[:-1])
                                fo4_state._W4_LHS[0] = signal_name
                                fo4_state._CUR_ROOT[0] = signal_name
                                fo4_state._W4_RHS_ROOT[0] = rhs_node
                                if fo4_state._WIDTH_DUMP is not None:
                                    fo4_state._WDUMP_ENDPOINT[0] = signal_name
                                fo4_state._CAPPED_TAINT.clear()
                                del fo4_state._TAINT_STACK[:]
                                comb_delay, stages = calculate_tree_delay(rhs_node, _ctx)
                            except fo4_state._SignalTimeout:
                                _aborted = True
                                comb_delay = 0.0
                                stages = [_make_stage(
                                    0.0, "TIMEOUT",
                                    signal=f"{signal_name} (aborted: --signal-timeout "
                                           f"{_budget_eff:.1f}s)")]
                                c_to.append(signal_name)
                                fo4_state._RUN_FAILURES.append("signal-timeout")
                                logger.error(
                                    f"[SKIPPED-BUDGET] {signal_name}: aborted at "
                                    f"{time.time() - t_start:.1f}s (budget "
                                    f"{_budget_eff:.1f}s; override with "
                                    f"--signal-timeout or LDE_TERMINAL_BUDGET_S) "
                                    f"{fo4_state._w22_counters_str()}")
                                sys.stdout.flush()
                            _st_txt = "aborted" if _aborted else "complete"
                            if _cw27 is not None:
                                _cw27 = None
                                _w27_emit(signal_name, _st_txt)
                            if _cm23 is not None:
                                _cm23 = None
                                _m23_emit(signal_name, _st_txt)
                            if _cp2b is not None:
                                _cp2b = None
                                logger.info(delay_calc._perf2b_line(signal_name))
                                sys.stdout.flush()
                            _materialize_stages(stages)
                            c_delays[signal_name] = [comb_delay, stages]
                            _w30_tr = fo4_state._DEPTH_LIMIT_HITS[0] - _w30_t0
                            if _TRUNC_ROOTS_ON:
                                if _w30_tr:
                                    fo4_state._TRUNC_ROOTS[signal_name] = _w30_tr
                                if fo4_state._W30_GUARD[0]:
                                    fo4_state._GUARD_ROOTS.add(signal_name)
                            _w30_mk = True
                            if delay_calc._W31_E_ON:
                                _w30_mk = delay_calc._W30_MARK in fo4_state._CAPPED_TAINT
                                fo4_state._CAPPED_TAINT.discard(delay_calc._W30_MARK)
                            if delay_calc._W31_DM_ON and (_w30_tr or fo4_state._W30_GUARD[0]):
                                _dmd = fo4_state._DIAG_DEPTHMEMO
                                _dmd["eps"].add(signal_name)
                                if _w30_tr:
                                    _dmd["trunc"].add(signal_name)
                                if fo4_state._W30_GUARD[0]:
                                    _dmd["cross"].add(signal_name)
                            if (fo4_state._W30_ACTIVE[0] and _w30_mk
                                    and (_w30_tr or fo4_state._W30_GUARD[0])):
                                _w30d = fo4_state._DIAG_W30
                                _w30d["healed_eps"].add(signal_name)
                                if len(_w30d["healed_first"]) < 5:
                                    _w30d["healed_first"].append(signal_name)
                            if (delay_calc._W31_DSM_ON
                                    and delay_calc._W31_DSM_TAG in fo4_state._CAPPED_TAINT):
                                fo4_state._CAPPED_TAINT.discard(delay_calc._W31_DSM_TAG)
                                fo4_state._DIAG_DYNSELMEMO["eps"].add(signal_name)
                            if delay_calc._W31_ANY:
                                delay_calc._w31_close_terminal(signal_name, _w30_tr)
                            if fo4_state._CAPPED_TAINT:
                                c_taint[signal_name] = sorted(fo4_state._CAPPED_TAINT)
                        finally:
                            if _cw27 is not None:
                                _w27_emit(_cw27, "aborted")
                            if _cm23 is not None:
                                _m23_emit(_cm23, "aborted")
                            if _cp2b is not None:
                                logger.info(delay_calc._perf2b_line(_cp2b))
                                sys.stdout.flush()
                    _c_fails = list(fo4_state._RUN_FAILURES[_rf0:])
                    _csnap1 = fo4_state._shard_snapshot()
                    _cd, _cbad = fo4_state._shard_delta(_csnap0, _csnap1)
                    _worker_prev_snap[0] = _csnap1
                    _c_cross = bool(
                        fo4_state._DIAG_DEPTHMEMO["eps"]
                        or fo4_state._DIAG_DYNSELMEMO["eps"]
                        or fo4_state._DIAG_W30["healed_eps"]
                    )
                    return {
                        "temp_delays": c_delays,
                        "timed_out_roots": sorted(set(c_to)),
                        "capped_taint": c_taint,
                        "run_failures": _c_fails,
                        "census_delta": fo4_state._shard_enc(_cd),
                        "census_unmergeable": [list(x) for x in _cbad],
                        "cross_tainted": _c_cross,
                    }

                logger.info(
                    "[WORKERS] launching up to %d Linux CoW fork workers over %d terminal(s)",
                    args.workers,
                    len(_walk_roots),
                )
                sys.stdout.flush()
                try:
                    _fork_results = parallel_fork.run_fork_workers(
                        _walk_roots,
                        args.workers,
                        _walk_chunk,
                        signal_map=_walk_signal_map,
                        timeout_s=args.timeout,
                        on_steal_reset_fn=_on_steal_reset,
                    )
                except parallel_fork.ParallelTimeoutError as _pte:
                    fo4_state._RUN_FAILURES.append("global-timeout")
                    logger.warning("[WORKERS] %s", _pte)
                    _fork_results = None
                except parallel_fork.ParallelWorkerError as _pwe:
                    logger.error("[WORKERS] %s", _pwe)
                    sys.exit(1)
                if _fork_results is not None and any(
                    _pl.get("cross_tainted") for _ch_roots, _pl in _fork_results
                ):
                    logger.warning(
                        "[WORKERS] depth-guard/memo-order-tainted endpoint(s) detected in "
                        "parallel chunks -- discarding parallel results and re-running "
                        "sequentially for 1==N determinism"
                    )
                    _fork_results = None
                    _run_sequential = True
                if _fork_results is not None:
                    _f_union = {}
                    _f_to = set()
                    _f_taint = {}
                    _f_bad = []
                    for _cid, (_ch_roots, _pl) in enumerate(_fork_results):
                        _td_chunk = _pl["temp_delays"]
                        if set(_td_chunk.keys()) != set(_ch_roots):
                            logger.error(
                                "[WORKERS] chunk %d returned mismatched roots (%d vs %d)",
                                _cid, len(_td_chunk), len(_ch_roots),
                            )
                            sys.exit(1)
                        for _k, _v in _td_chunk.items():
                            if _k in _f_union:
                                logger.error(
                                    "[WORKERS] endpoint %r returned by multiple chunks", _k
                                )
                                sys.exit(1)
                            _f_union[_k] = (_v[0], _v[1])
                        _f_to.update(_pl["timed_out_roots"])
                        for _k, _tvals in _pl["capped_taint"].items():
                            _f_taint[_k] = _tvals
                        for _f in _pl["run_failures"]:
                            _base, _sep, _num = _f.rpartition(":")
                            if _sep and _num.isdigit():
                                _hit = next(
                                    (_j for _j, _e in enumerate(fo4_state._RUN_FAILURES)
                                     if _e.rpartition(":")[1] == ":"
                                     and _e.rpartition(":")[0] == _base
                                     and _e.rpartition(":")[2].isdigit()),
                                    None,
                                )
                                if _hit is not None:
                                    _old = int(fo4_state._RUN_FAILURES[_hit].rpartition(":")[2])
                                    fo4_state._RUN_FAILURES[_hit] = "%s:%d" % (_base, _old + int(_num))
                                    continue
                            if _f not in fo4_state._RUN_FAILURES:
                                fo4_state._RUN_FAILURES.append(_f)
                        _f_bad.extend(
                            ("chunk%d:%s" % (_cid, _n_), _w)
                            for _n_, _w in fo4_state._shard_apply(
                                fo4_state._shard_dec(_pl["census_delta"])
                            )
                        )
                        _f_bad.extend(
                            ("chunk%d:%s" % (_cid, _n_), _w)
                            for _n_, _w in _pl["census_unmergeable"]
                        )
                    for _k in _walk_roots:
                        if _k not in _f_union:
                            logger.error("[WORKERS] missing endpoint %r after merge", _k)
                            sys.exit(1)
                        temp_delays[_k] = _f_union.pop(_k)
                        if _k in _f_taint:
                            _capped_taint_by_root[_k] = set(_f_taint[_k])
                    if _f_union:
                        logger.error(
                            "[WORKERS] unexpected extra endpoint(s) after merge: %s",
                            sorted(_f_union)[:10],
                        )
                        sys.exit(1)
                    _timed_out_roots.update(_f_to)
                    if _f_bad:
                        logger.error(
                            "[WORKERS] %d unmergeable census container(s): %s",
                            len(_f_bad), _f_bad[:20],
                        )
                    logger.info(
                        "[WORKERS] merged %d chunk(s): %d endpoint(s), %d skipped-budget",
                        len(_fork_results), len(temp_delays), len(_timed_out_roots),
                    )
            if _run_sequential and args.timeout > 0 and _global_timer is None:
                def _set_global_timeout_fb():
                    fo4_state._GLOBAL_TIMED_OUT[0] = True
                _global_timer = threading.Timer(args.timeout, _set_global_timeout_fb)
                _global_timer.daemon = True
                _global_timer.start()
        for idx, signal_name in enumerate(_walk_roots if _run_sequential else ()):
            if fo4_state._GLOBAL_TIMED_OUT[0]:
                fo4_state._RUN_FAILURES.append("global-timeout")
                logger.warning(f"[TIMEOUT] Global deadline reached after {args.timeout}s; "
                               f"{idx}/{n_roots} terminals completed before stop")
                break
            t_start = time.time()
            # W25-D: recompute the adaptive budget BEFORE the deadline is
            # set, using only the samples gathered so far (COMPLETED
            # terminals -- see the append site below for why aborted ones
            # must never enter this list: sampling them would ratchet the
            # median to the budget itself and pin it there). A run with
            # --terminal-budget-adapt unset/0 skips this block entirely and
            # _budget_eff stays at _budget_ceiling forever, so behavior is
            # unchanged from before this wave.
            # W25 fresh-context verification round, item 1: `and
            # _budget_samples` guards statistics.median (empty-list
            # StatisticsError) DEFENSIVELY, regardless of
            # args.terminal_budget_warmup's value -- the validation block
            # above already keeps warmup >= 1 (so len(_budget_samples) >=
            # warmup already implies non-empty), but this site must never
            # trust that invariant alone to stay crash-proof.
            if (args.terminal_budget_adapt > 0.0
                    and len(_budget_samples) >= args.terminal_budget_warmup
                    and _budget_samples):
                _budget_median = statistics.median(_budget_samples)
                _budget_candidate = max(args.terminal_budget_floor,
                                        args.terminal_budget_adapt * _budget_median)
                _budget_candidate = min(_budget_ceiling, _budget_candidate)
                if _budget_candidate < _budget_eff:
                    _budget_adapt_changes += 1
                    _old_txt = ("%.1fs" % _budget_eff) if _budget_eff != float('inf') else "unlimited"
                    _ceil_txt = ("%.1fs" % _budget_ceiling) if _budget_ceiling != float('inf') else "unlimited"
                    logger.warning(
                        "[BUDGET-ADAPT] armed after n=%d completed: "
                        "median=%.2fs k=%s budget %s -> %.1fs "
                        "(floor %.1fs ceiling %s)",
                        len(_budget_samples), _budget_median,
                        args.terminal_budget_adapt, _old_txt,
                        _budget_candidate, args.terminal_budget_floor,
                        _ceil_txt)
                    sys.stdout.flush()
                    _budget_eff = _budget_candidate
            if _budget_eff != float('inf'):
                fo4_state._SIGNAL_DEADLINE[0] = t_start + _budget_eff
            else:
                fo4_state._SIGNAL_DEADLINE[0] = 0.0
            # Reset the throttle counter so this signal gets at least one
            # fo4_state._ABORT_CHECK_PERIOD-bounded check window before its deadline check.
            fo4_state._ABORT_COUNTER[0] = 0
            # W22 A1/A3: per-terminal counters + heartbeat clock reset,
            # and the loud terminal-start marker (a hang used to leave only
            # "[PROGRESS] 50/583" as the last line -- [PROGRESS] fires AFTER a
            # terminal returns, so it never named the terminal that hung).
            for _k22 in fo4_state._W22:
                fo4_state._W22[_k22] = 0
            # W27 (ledger 48.1): the study counters are per-terminal like the
            # W22 ones, and no park may survive a terminal -- a rejection
            # parked under terminal k and judged under terminal k+1 would be
            # a fabricated verdict. W28-M1: every evaluation frame has closed
            # by now (each pops on every exit), so the frame stack is already
            # empty; it is cleared with the counters, not relied upon.
            if delay_calc._W27_AGREE_ON:
                for _k27 in fo4_state._W27:
                    fo4_state._W27[_k27] = 0
                del fo4_state._W27_DIFF_SAMPLES[:]
                del delay_calc._W27_EVAL[:]
                delay_calc._W27_LIVE[0] = 0
                delay_calc._W27_UNWOUND[0] = 0
                for _k27 in delay_calc._W27_COST:
                    delay_calc._W27_COST[_k27] = 0
                delay_calc._W27_DIFF_KEYS.clear()
                fo4_state._W27_REROUTE[0] = 0
                _w27_open = signal_name
            # W28-M2 / W28-M3: per-terminal counters and frame stacks, reset
            # like W27's (the memo-side tables -- M2's entry sites, M3's L/C
            # lists and signature hashes -- are run-wide like the memo).
            if delay_calc._M23_ON:
                if delay_calc._M2_ON:
                    delay_calc._m2_reset()
                if delay_calc._M3_ON:
                    delay_calc._m3_reset()
                _m23_open = signal_name
            if delay_calc._PERF2B_CHECK:
                delay_calc._perf2b_reset()
                _p2b_open = signal_name
            fo4_state._TERMINAL_T0[0] = t_start
            fo4_state._NEXT_HEARTBEAT[0] = t_start + fo4_state._HEARTBEAT_PERIOD[0]
            if (n_roots <= 256 or logger.isEnabledFor(logging.DEBUG)
                    or idx == 0 or (idx + 1) % (progress_every or 256) == 0 or idx + 1 == n_roots):
                logger.info(f"[TERMINAL-START] {idx+1}/{n_roots} {signal_name}")
                sys.stdout.flush()
            rhs_node = global_signal_map[signal_name]
            _profile_this = _profiler is not None and _profile_n_remaining > 0
            if _profile_this: _profiler.enable()
            # W30 guard bookkeeping (ledger 50.36 condition 1): this
            # terminal's DEPTH_LIMIT truncations and guard-crossing hits.
            _w30_t0 = fo4_state._DEPTH_LIMIT_HITS[0]
            fo4_state._W30_GUARD[0] = False
            fo4_state._W30_HW[0] = 0
            delay_calc._W30_IN[0] = 0
            try:
                # Seed current_path with the signal we're computing so the FIRST
                # self-reference inside the RHS short-circuits to LoopBreak.
                # Also seed array-base siblings (symbolic and literal-indexed
                # variants registered for the same logical array) so a walk of
                # `pend_cnt_nx[g_id]` doesn't re-enter through `pend_cnt_nx[0]`
                # and produce a duplicate Compound+Mux layer.
                # W31 R2 (the narrowed seed) is WITHDRAWN to W32 (ledger
                # 50.57): every sibling is seeded, as before W31; the arrays
                # R2 would narrow are named by [W31-SEED] r2_withdrawn=.
                seed = {signal_name}
                if '[' in signal_name and not signal_name.endswith("_dpin"):
                    _pfx = signal_name[:signal_name.find('[') + 1]
                    seed.update(fo4_state._ARRAY_BASE_INDEX.get(_pfx, ()))
                    # W31(c): the root's own key is an ANCESTOR of its walk.
                    if (delay_calc._W31B_KEYS
                            and signal_name in delay_calc._W31B_KEYS):
                        seed.add(delay_calc._W31B_ANC + signal_name)
                # W24-B (ledger 46.1b): current_path is a DepSet so every
                # `in` / `not in` test against it anywhere in the walk
                # records the tested name into the dependency memo's
                # TESTED set -- see delay_calc.DepSet's docstring.
                # W28-M3: the shadow-recording subclass, only when armed.
                _ctx.current_path = (delay_calc.M3DepSet if delay_calc._M3_ON
                                     else delay_calc.DepSet)(seed)
                # W8 R3b: the endpoint's instance-path prefix gives BARE
                # operands their defining-module scope (always on -- the
                # width fallback needs it outside dump runs too).
                fo4_state._R3_SCOPE[0] = ".".join(
                    signal_name.split("[", 1)[0].split(".")[:-1])
                fo4_state._W4_LHS[0] = signal_name      # W-4b root lhs
                fo4_state._CUR_ROOT[0] = signal_name    # ITEM-2 roster
                fo4_state._W4_RHS_ROOT[0] = rhs_node    # W-4b root RHS
                if fo4_state._WIDTH_DUMP is not None:      # W8-W R2
                    fo4_state._WDUMP_ENDPOINT[0] = signal_name
                fo4_state._CAPPED_TAINT.clear()   # W23-LOOPFORM round-3
                # W23-LOOPFORM round-5 fix 1: defensive per-terminal clear.
                # Should already be empty here (every push in the
                # calculate_tree_delay wrapper has a matching pop, even on
                # an exception unwind), but cleared explicitly per the
                # round-5 spec so a stray frame from a prior terminal can
                # never leak into this one.
                del fo4_state._TAINT_STACK[:]
                if _cache_write_enabled:
                    _walk_signal_map.begin_root()
                comb_delay, stages = calculate_tree_delay(rhs_node, _ctx)
                if _cache_write_enabled:
                    _dh, _dm = _walk_signal_map.end_root()
                    _new_root_dyn_edges[signal_name] = [sorted(_dh), sorted(_dm)]
            except cache_store.CacheCorruptError as _lce:
                logger.warning(
                    "[CACHE] corrupt lazy memo frame (%s) -- falling back to clean cold recompute",
                    _lce,
                )
                _lazy_corrupt_fallback = True
                break
            except fo4_state._SignalTimeout:
                # M7: keep the endpoint IN the report with an explicit TIMEOUT
                # stage (exempt from the comb<=0 filter below) -- the endpoint
                # that times out is precisely the most expensive one; erasing
                # it silently hid the likely critical path. Run exits non-zero.
                # W25-D: name the budget that ACTUALLY governed this terminal
                # (_budget_eff, not args.signal_timeout) -- once adaptation has
                # fired the two can differ, and the old text would lie about
                # what this terminal was actually held to.
                comb_delay = 0.0
                stages = [_make_stage(0.0, "TIMEOUT",
                                       signal=f"{signal_name} (aborted: --signal-timeout "
                                              f"{_budget_eff:.1f}s)")]
                _timed_out_roots.add(signal_name)
                if _budget_eff < _budget_ceiling:
                    _budget_skips_below += 1
                else:
                    _budget_skips_at += 1
                fo4_state._RUN_FAILURES.append("signal-timeout")
                # W22 A3(ii): ERROR level (not WARNING) so the runner's
                # log_ERROR loop prints it in full with no digest change
                # needed; [SKIPPED-BUDGET] replaces the old [SIGNAL-TIMEOUT]
                # tag (no gate referenced the old string).
                logger.error(
                    f"[SKIPPED-BUDGET] {signal_name}: aborted at "
                    f"{time.time() - t_start:.1f}s (budget "
                    f"{_budget_eff:.1f}s; override with "
                    f"--signal-timeout or LDE_TERMINAL_BUDGET_S) "
                    f"{fo4_state._w22_counters_str()}")
                sys.stdout.flush()
                # W25-D (item 2): EARLY NAMED STOP. Only SET the flag here --
                # do NOT break: a break inside this handler would skip the
                # temp_delays write below (M7's own comment above forbids
                # exactly that -- it would erase this just-timed-out endpoint
                # from the report). The actual break is at the END of the
                # loop body, after the [PROGRESS] bookkeeping, so this
                # terminal is recorded with its TIMEOUT stage first.
                _skipped_so_far = len(_timed_out_roots)
                _started_so_far = idx + 1
                if ((args.max_skipped > 0 and _skipped_so_far >= args.max_skipped)
                        or (args.max_skipped_frac > 0.0 and _started_so_far > 0
                            and _skipped_so_far / _started_so_far >= args.max_skipped_frac)):
                    _skip_stop_pending = True
            except fo4_state._GlobalTimeout:
                fo4_state._RUN_FAILURES.append("global-timeout")
                logger.warning(f"[TIMEOUT] Global deadline reached mid-signal at {signal_name}; "
                               f"{idx}/{n_roots} terminals completed")
                if _w27_open is not None:          # W28-M1: this exit owes a line too
                    _w27_open = None
                    _w27_emit(signal_name, "aborted")
                if _m23_open is not None:          # W28-M2/M3: so do these
                    _m23_open = None
                    _m23_emit(signal_name, "aborted")
                if _p2b_open is not None:          # PERF-2b check mode
                    _p2b_open = None
                    logger.info(delay_calc._perf2b_line(signal_name))
                    sys.stdout.flush()
                break
            if _profile_this:
                _profiler.disable()
                _profile_n_remaining -= 1
                if _profile_n_remaining == 0:
                    sys.stderr.write(f"\n=== PROFILE TOP 25 (after {int(args.profile)} terminal(s)) ===\n")
                    pstats.Stats(_profiler, stream=sys.stderr).sort_stats("cumulative").print_stats(25)
                    sys.stderr.write("=== END PROFILE ===\n\n")
                    sys.stderr.flush()
            elapsed = time.time() - t_start
            # W25-D: sample COMPLETED terminals ONLY -- control flows through
            # here after the _SignalTimeout handler too, so this guard is
            # load-bearing (see the ledger): sampling an aborted terminal's
            # elapsed time would ratchet the median up to the budget itself
            # and pin adaptation there forever.
            if signal_name not in _timed_out_roots:
                _budget_samples.append(elapsed)
                _budget_completed.append((elapsed, signal_name))
            # W28-M1: the walk is over (completed, or unwound by the budget);
            # the W27 counters are final. After `elapsed`, so the log write
            # never enters the adaptive budget's samples.
            if _w27_open is not None:
                _w27_open = None
                _w27_emit(signal_name, "aborted" if signal_name in _timed_out_roots
                          else "complete")
            if _m23_open is not None:
                _m23_open = None
                _m23_emit(signal_name, "aborted" if signal_name in _timed_out_roots
                          else "complete")
            if _p2b_open is not None:
                _p2b_open = None
                logger.info(delay_calc._perf2b_line(signal_name))
                sys.stdout.flush()
            # C1a (ledger 49.7): THE materialisation point. The walk parks
            # each stage's display text as a utils.LazySignal (renderer +
            # frozen AST node); here, for THIS root's winning chain only, it
            # becomes the identical plain string. Placed before every
            # consumer: the FEATAB error path just below, _build_path_records
            # (and utils.py's in-place [TOP OUTPUT] retag / _sanitize_signal),
            # --find's _path_text, the STOPCLASS / LOOPBRK / const-start
            # samplers, P1-XCHECK, and the --shard-out JSON dump -- a shard
            # worker never reaches report assembly, so anything still lazy at
            # that dump would be lost across the process boundary. Stage
            # dicts are shared across roots (memo hits), so this is IN PLACE:
            # a chain rendered for one root is already text for the next, and
            # the render is a pure function of the node so the string is the
            # same whichever root gets there first. AFTER the `elapsed` /
            # _budget_samples bookkeeping above, so the budget adaptation
            # still sees pure walk time.
            _materialize_stages(stages)
            # FEAT-AB: strip the launch constant back out. A total that
            # never picked it up means NO path from A reaches this target
            # -- LOUD, with the reachable launch points that WERE found,
            # never an empty or silently-truncated report.
            if fo4_state._FEATAB_FROM[0]:
                _K = fo4_state._FEATAB_K
                if comb_delay >= _K / 2.0:
                    comb_delay = round(comb_delay - _K, 4)
                    _sum = round(sum(float(st.get("delay", 0.0))
                                     for st in stages), 4)
                    if abs(_sum - comb_delay) > 0.01:
                        logger.error(
                            "[featab] internal check FAILED: stage sum %.4f "
                            "!= constrained total %.4f for %s -- refusing to "
                            "report a number the stage table does not "
                            "support.", _sum, comb_delay, signal_name)
                        sys.exit(1)
                else:
                    _anc = []
                    for st in stages:
                        _s = (st.get("signal") or "").strip()
                        if _s and _s not in _anc:
                            _anc.append(_s)
                    logger.error(
                        "[featab] --from %r is NOT in the cone of --to %r: "
                        "the worst path to the target carries no launch from "
                        "it. Nearest ancestors of the target that WERE found "
                        "(worst-path stages): %s%s",
                        fo4_state._FEATAB_FROM[0], signal_name, _anc[:15],
                        " ..." if len(_anc) > 15 else "")
                    sys.exit(1)
            temp_delays[signal_name] = (comb_delay, stages)
            # Ledger 50.36 condition 1, complete by construction: once W30's
            # pass 2 has walked in this process, name every terminal whose
            # walk touched the depth guard (a DEPTH_LIMIT truncation, or a
            # memo hit whose extent bound crosses it), chain or not.
            _w30_tr = fo4_state._DEPTH_LIMIT_HITS[0] - _w30_t0
            if _TRUNC_ROOTS_ON:
                if _w30_tr:
                    fo4_state._TRUNC_ROOTS[signal_name] = _w30_tr
                if fo4_state._W30_GUARD[0]:
                    fo4_state._GUARD_ROOTS.add(signal_name)
            # W31 (e): ... and its walk carries W30 provenance (the mark
            # leaves the taint set here, before the snapshot below).
            _w30_mk = True
            if delay_calc._W31_E_ON:
                _w30_mk = delay_calc._W30_MARK in fo4_state._CAPPED_TAINT
                fo4_state._CAPPED_TAINT.discard(delay_calc._W30_MARK)
            # W31 [DEPTHMEMO] (ledger 50.45 R2 (i)): the same evidence,
            # independent of W30 -- this terminal's value can depend on run
            # composition (D-DEPTHMEMO, ledger 50.36).
            if delay_calc._W31_DM_ON and (_w30_tr or fo4_state._W30_GUARD[0]):
                _dmd = fo4_state._DIAG_DEPTHMEMO
                _dmd["eps"].add(signal_name)
                if _w30_tr:
                    _dmd["trunc"].add(signal_name)
                if fo4_state._W30_GUARD[0]:
                    _dmd["cross"].add(signal_name)
            if (fo4_state._W30_ACTIVE[0] and _w30_mk
                    and (_w30_tr or fo4_state._W30_GUARD[0])):
                _w30d = fo4_state._DIAG_W30
                _w30d["healed_eps"].add(signal_name)
                if len(_w30d["healed_first"]) < 5:
                    _w30d["healed_first"].append(signal_name)
            # W31 [DYNSEL-MEMO] (ledger 50.57): this terminal's value consumed
            # a dynamic-select memo hit another read's text stored -- it can
            # depend on run composition (the tag leaves the taint set here,
            # before the snapshot below).
            if (delay_calc._W31_DSM_ON
                    and delay_calc._W31_DSM_TAG in fo4_state._CAPPED_TAINT):
                fo4_state._CAPPED_TAINT.discard(delay_calc._W31_DSM_TAG)
                fo4_state._DIAG_DYNSELMEMO["eps"].add(signal_name)
            # W31-UNDER: the W31 taint tags leave the taint set here, before
            # the snapshot (never in [UNROLL-CAP-IN-REPORT] / the exit code),
            # and name this endpoint in the census of the item that raised it.
            if delay_calc._W31_ANY:
                delay_calc._w31_close_terminal(signal_name, _w30_tr)
            if fo4_state._CAPPED_TAINT:   # W23-LOOPFORM round-3 (V1 taint)
                _capped_taint_by_root[signal_name] = set(fo4_state._CAPPED_TAINT)

            # Post-call backstop. If the in-recursion check missed (signal
            # finished before the throttled counter saw the deadline), log
            # loudly so we can diagnose which paths bypass the abort counter.
            # W25-D: compares against _budget_eff (the budget THIS terminal
            # was actually held to), not args.signal_timeout -- once
            # adaptation has fired the two can differ.
            if _budget_eff != float('inf') and elapsed > _budget_eff * 2:
                logger.warning(f"[SIGNAL-TIMEOUT-BYPASS] {signal_name}: ran {elapsed:.2f}s "
                               f">> --signal-timeout {_budget_eff}s -- "
                               f"in-recursion check missed; this signal likely uses "
                               f"a code path that doesn't increment fo4_state._ABORT_COUNTER")
            if elapsed > args.slow_threshold:
                logger.warning(f"[SLOW] {signal_name}: {elapsed:.2f}s "
                               f"(comb={comb_delay:.2f} LD, stages={len(stages)}) "
                               f"{fo4_state._w22_counters_str()}")
            if progress_every and (idx + 1) % progress_every == 0:
                cum = time.time() - _t_calc_start
                logger.info(f"[PROGRESS] {idx+1}/{n_roots} terminals "
                            f"(cum {cum:.1f}s, last {elapsed:.2f}s)")
            # W25-D (item 2): EARLY NAMED STOP -- evaluated and acted on HERE,
            # at the very end of the loop body, never inside the
            # _SignalTimeout handler (see the flag-setting site above for
            # why). By this point temp_delays[signal_name] is already
            # written, so the terminal that tripped the threshold is not
            # erased from the report.
            if _skip_stop_pending:
                _not_attempted_roots = list(_walk_roots[idx + 1:])
                fo4_state._RUN_FAILURES.append("skip-threshold")   # DISTINCT from 'global-timeout'
                _thresh_bits = []
                if args.max_skipped > 0:
                    _thresh_bits.append(f"max_skipped={args.max_skipped}")
                if args.max_skipped_frac > 0.0:
                    _thresh_bits.append(f"max_skipped_frac={args.max_skipped_frac}")
                _threshold_desc = " and/or ".join(_thresh_bits) or "none"
                logger.error(
                    "[SKIP-ABORT] STOPPING EARLY: %d of %d terminal(s) "
                    "skipped on budget (threshold: %s); %d/%d started, "
                    "%d NEVER ATTEMPTED. Skipped: %s",
                    len(_timed_out_roots), idx + 1, _threshold_desc,
                    idx + 1, n_roots, len(_not_attempted_roots),
                    ", ".join(sorted(_timed_out_roots)))
                sys.stdout.flush()
                break
    finally:
        fo4_state._DYN_TRACKER[0] = None
        if _gc_froze:
            gc.unfreeze()
            _gc_froze = False
        if _inc_plan is not None and sys.exc_info()[0] is not None:
            _inc_plan.reader.close()
            _inc_plan = None
        if _global_timer is not None:
            _global_timer.cancel()
        fo4_state._SIGNAL_DEADLINE[0] = 0.0
        fo4_state._TERMINAL_T0[0] = 0.0     # W22: no terminal on the stack
        # W26-A: the census "after" snapshot is taken HERE, first thing in
        # the finally, so the delta a shard ships contains exactly what its
        # TERMINALS produced -- nothing the post-loop reporting blocks below
        # happen to append. Taken in the finally rather than after the try
        # so a shard that is killed by the global timeout still ships the
        # census of the terminals it did finish.
        _shard_snap_after = (fo4_state._shard_snapshot()
                             if args.shard_out else None)
        # W28-M1: any other unwind of a terminal mid-walk (an exception that
        # is not one of the two timeouts, a KeyboardInterrupt) still owes
        # that terminal its [W27-AGREE] line -- the rejections its open
        # evaluations made are still_parked. A synchronous exception leaves
        # the line reconciled; an ASYNCHRONOUS interrupt (SIGINT) can land
        # between an invalid-hit count and its park, and then the line
        # prints reconcile=MISMATCH(...) with no ratio -- loud, never a
        # silently wrong fraction.
        if _w27_open is not None:
            _w27_emit(_w27_open, "aborted")
            _w27_open = None
        if _m23_open is not None:
            _m23_emit(_m23_open, "aborted")
            _m23_open = None
        if _p2b_open is not None:
            logger.info(delay_calc._perf2b_line(_p2b_open))
            sys.stdout.flush()
            _p2b_open = None
        # If the loop exited (timeout / completion) before _profile_n_remaining
        # hit zero, still dump whatever profile we collected.
        # W26 verifier repro 2: `pstats.Stats` on a profiler that was NEVER
        # enabled raises, and a merge process bills zero terminals so it never
        # enables one -- `--profile N --shard-merge` crashed with a traceback
        # and produced NO merged report at all, at any N including 1, on
        # 117 of 190 corpus fixtures. Same crash for any empty shard
        # (e.g. --shard 64/64 on a 4-terminal top). Requiring that at least
        # one terminal was profiled is the precondition pstats actually has.
        if (_profiler is not None and _profile_n_remaining > 0
                and int(args.profile) > _profile_n_remaining):
            sys.stderr.write(f"\n=== PROFILE TOP 25 (partial, "
                             f"{int(args.profile) - _profile_n_remaining}/{int(args.profile)} terminal(s)) ===\n")
            pstats.Stats(_profiler, stream=sys.stderr).sort_stats("cumulative").print_stats(25)
            sys.stderr.write("=== END PROFILE ===\n\n")
            sys.stderr.flush()
            _profile_n_remaining = 0
        # W22 A3(ii): loud end-of-run census -- ERROR level so the
        # runner's log_ERROR loop prints it in full unconditionally.
        if _timed_out_roots:
            logger.error(
                "[BUDGET-CENSUS] skipped=%d PARTIAL: %s",
                len(_timed_out_roots), ", ".join(sorted(_timed_out_roots)))
            sys.stdout.flush()
        # W25-D: end-of-run adaptive-budget census, same "in this finally"
        # placement as [BUDGET-CENSUS] above -- WARNING (not ERROR): an
        # adapted budget is expected behavior, not a run failure by itself.
        # Printed unconditionally (even 0 changes) so the runner's digest
        # can tell "adaptation was armed but never had to fire" apart from
        # "adaptation was never armed" via the budget_adapt_env field.
        # W28 (ledger 50.5): plus the slowest completed terminal, the p99 of
        # the completed elapsed times (nearest rank), and the skips split by
        # whether an adapted (below-ceiling) or the ceiling budget governed
        # them -- the numbers a budget-policy reading needs from one run.
        if args.terminal_budget_adapt > 0.0:
            _bfinal_txt = ("%.1fs" % _budget_eff) if _budget_eff != float('inf') else "unlimited"
            _bmedian_txt = ("%.2fs" % statistics.median(_budget_samples)) if _budget_samples else "n/a"
            _bceil_txt = ("%.1fs" % _budget_ceiling) if _budget_ceiling != float('inf') else "unlimited"
            if _budget_completed:
                _bmax = max(_budget_completed, key=lambda _t: _t[0])
                _bsorted = sorted(_t[0] for _t in _budget_completed)
                _bp99 = _bsorted[-(-99 * len(_bsorted) // 100) - 1]
                _bmax_txt, _bmax_name = "%.2fs" % _bmax[0], _bmax[1]
                _bp99_txt = "%.2fs" % _bp99
            else:
                _bmax_txt = _bmax_name = _bp99_txt = "n/a"
            logger.warning(
                "[BUDGET-ADAPT-CENSUS] changes=%d final_budget=%s "
                "samples=%d median=%s completed_max=%s "
                "completed_max_terminal=%s completed_p99=%s "
                "skipped_below_ceiling=%d skipped_at_ceiling=%d ceiling=%s",
                _budget_adapt_changes, _bfinal_txt, len(_budget_samples),
                _bmedian_txt, _bmax_txt, _bmax_name, _bp99_txt,
                _budget_skips_below, _budget_skips_at, _bceil_txt)
            sys.stdout.flush()
        # W23-LOOPFORM section B: every per-SITE unroll-cap hit this run
        # (fo4_state._CAPPED_LOOPS, no dedup -- see ast_extract._report_
        # unroll_cap). WARNING (not ERROR): a capped loop is only a run
        # failure if it lands on a REPORTED path (checked below, after
        # filtering/ranking); this census is unconditional visibility.
        if fo4_state._CAPPED_LOOPS:
            _cap_names = ", ".join(
                f"{c['module']}:{c['var']}({c['kind']},{c['minted']})"
                for c in fo4_state._CAPPED_LOOPS)
            logger.warning("[UNROLL-CAP-CENSUS] capped_loops=%d: %s",
                           len(fo4_state._CAPPED_LOOPS), _cap_names)
            sys.stdout.flush()
        # W23-LOOPFORM verifier fix V1b: every per-SITE [LOOPFORM] line this
        # run (fo4_state._LOOPFORM_DECLINED, no dedup -- see ast_extract.
        # _warn_loopform_unrecognised). Not a run failure by itself (an
        # unrecognised loop form falls back to the symbolic walk, which is
        # the pre-existing safe behavior); WARNING-level visibility only.
        if fo4_state._LOOPFORM_DECLINED:
            # empty-step headers are NOT declines (the legacy +1 unroll
            # proceeds); they are counted separately so `declined=` means
            # exactly "not unrolled".
            _lf_decl = [d for d in fo4_state._LOOPFORM_DECLINED
                        if d.get("reason") != "empty-step"]
            _lf_empty = [d for d in fo4_state._LOOPFORM_DECLINED
                         if d.get("reason") == "empty-step"]
            _lf_names = ", ".join(
                f"{d['module']}:{d['var']}({d['reason']})" for d in _lf_decl)
            _lf_tail = ""
            if _lf_empty:
                _lf_tail = " legacy-empty-step=%d: %s" % (
                    len(_lf_empty),
                    ", ".join(f"{d['module']}:{d['var']}" for d in _lf_empty))
            logger.warning("[LOOPFORM-CENSUS] declined=%d: %s%s",
                           len(_lf_decl), _lf_names or "-", _lf_tail)
            sys.stdout.flush()
    _carried_memo_entries = {}
    _carried_memo_dyn_edges = {}
    if (
        not _lazy_corrupt_fallback
        and _inc_plan is not None
        and (
            fo4_state._DIAG_DEPTHMEMO["eps"]
            or fo4_state._DIAG_DYNSELMEMO["eps"]
            or fo4_state._DIAG_W30["healed_eps"]
        )
    ):
        logger.warning(
            "[CACHE] Tier-3 re-walk hit depth-guard/memo-order taint -- "
            "discarding partial merge and running full cold walk"
        )
        _lazy_corrupt_fallback = True
    if _lazy_corrupt_fallback:
        if _inc_plan is not None:
            _inc_plan.reader.close()
            _inc_plan = None
        memo = {"@hits": 0, "@misses": 0}
        _ctx.memo = memo
        _ctx.wmemo.clear()
        temp_delays.clear()
        _capped_taint_by_root.clear()
        _timed_out_roots.clear()
        _new_root_dyn_edges.clear()
        _not_attempted_roots.clear()
        _carried_memo_dyn_edges.clear()
        if _cache_write_enabled:
            _walk_signal_map.reset_tracking()
        fo4_state._RUN_FAILURES[:] = [
            _rf for _rf in fo4_state._RUN_FAILURES if _rf != "signal-timeout"
        ]
        fo4_state._DIAG_DEPTHMEMO["eps"].clear()
        fo4_state._DIAG_DEPTHMEMO["trunc"].clear()
        fo4_state._DIAG_DEPTHMEMO["cross"].clear()
        fo4_state._DIAG_DYNSELMEMO["eps"].clear()
        fo4_state._DIAG_W30["healed_eps"].clear()
        del fo4_state._DIAG_W30["healed_first"][:]
        _walk_roots = _all_roots_canon
        n_roots = len(_walk_roots)
        _fb_timer = None
        if args.timeout > 0 and not fo4_state._GLOBAL_TIMED_OUT[0]:
            _rem = max(0.0, args.timeout - (time.time() - _t_calc_start))
            def _set_fb_timeout():
                fo4_state._GLOBAL_TIMED_OUT[0] = True
            _fb_timer = threading.Timer(_rem, _set_fb_timeout)
            _fb_timer.daemon = True
            _fb_timer.start()
        try:
            if _cache_write_enabled:
                fo4_state._DYN_TRACKER[0] = _walk_signal_map
            for idx, signal_name in enumerate(_walk_roots):
                if fo4_state._GLOBAL_TIMED_OUT[0]:
                    fo4_state._RUN_FAILURES.append("global-timeout")
                    break
                t_start = time.time()
                fo4_state._SIGNAL_DEADLINE[0] = (t_start + _budget_eff) if _budget_eff != float('inf') else 0.0
                fo4_state._ABORT_COUNTER[0] = 0
                rhs_node = global_signal_map[signal_name]
                _w30_t0 = fo4_state._DEPTH_LIMIT_HITS[0]
                fo4_state._W30_GUARD[0] = False
                fo4_state._W30_HW[0] = 0
                delay_calc._W30_IN[0] = 0
                try:
                    seed = {signal_name}
                    if '[' in signal_name:
                        _pfx = signal_name[:signal_name.find('[') + 1]
                        seed.update(fo4_state._ARRAY_BASE_INDEX.get(_pfx, ()))
                        if delay_calc._W31B_KEYS and signal_name in delay_calc._W31B_KEYS:
                            seed.add(delay_calc._W31B_ANC + signal_name)
                    _ctx.current_path = delay_calc.DepSet(seed)
                    fo4_state._R3_SCOPE[0] = ".".join(signal_name.split("[", 1)[0].split(".")[:-1])
                    fo4_state._W4_LHS[0] = signal_name
                    fo4_state._CUR_ROOT[0] = signal_name
                    fo4_state._W4_RHS_ROOT[0] = rhs_node
                    fo4_state._CAPPED_TAINT.clear()
                    del fo4_state._TAINT_STACK[:]
                    if _cache_write_enabled:
                        _walk_signal_map.begin_root()
                    comb_delay, stages = calculate_tree_delay(rhs_node, _ctx)
                    if _cache_write_enabled:
                        _dh, _dm = _walk_signal_map.end_root()
                        _new_root_dyn_edges[signal_name] = [sorted(_dh), sorted(_dm)]
                except fo4_state._SignalTimeout:
                    comb_delay = 0.0
                    stages = [_make_stage(0.0, "TIMEOUT",
                                           signal=f"{signal_name} (aborted: --signal-timeout "
                                                  f"{_budget_eff:.1f}s)")]
                    _timed_out_roots.add(signal_name)
                    fo4_state._RUN_FAILURES.append("signal-timeout")
                except fo4_state._GlobalTimeout:
                    fo4_state._RUN_FAILURES.append("global-timeout")
                    break
                _materialize_stages(stages)
                temp_delays[signal_name] = (comb_delay, stages)
                _w30_tr = fo4_state._DEPTH_LIMIT_HITS[0] - _w30_t0
                if delay_calc._W31_E_ON:
                    _w30_mk = delay_calc._W30_MARK in fo4_state._CAPPED_TAINT
                    fo4_state._CAPPED_TAINT.discard(delay_calc._W30_MARK)
                else:
                    _w30_mk = True
                if delay_calc._W31_DM_ON and (_w30_tr or fo4_state._W30_GUARD[0]):
                    _dmd = fo4_state._DIAG_DEPTHMEMO
                    _dmd["eps"].add(signal_name)
                    if _w30_tr:
                        _dmd["trunc"].add(signal_name)
                    if fo4_state._W30_GUARD[0]:
                        _dmd["cross"].add(signal_name)
                if fo4_state._W30_ACTIVE[0] and _w30_mk and (_w30_tr or fo4_state._W30_GUARD[0]):
                    fo4_state._DIAG_W30["healed_eps"].add(signal_name)
                if delay_calc._W31_DSM_ON and delay_calc._W31_DSM_TAG in fo4_state._CAPPED_TAINT:
                    fo4_state._CAPPED_TAINT.discard(delay_calc._W31_DSM_TAG)
                    fo4_state._DIAG_DYNSELMEMO["eps"].add(signal_name)
                if delay_calc._W31_ANY:
                    delay_calc._w31_close_terminal(signal_name, _w30_tr)
                if fo4_state._CAPPED_TAINT:
                    _capped_taint_by_root[signal_name] = set(fo4_state._CAPPED_TAINT)
        finally:
            fo4_state._DYN_TRACKER[0] = None
            if _fb_timer is not None:
                _fb_timer.cancel()
            fo4_state._SIGNAL_DEADLINE[0] = 0.0
    elif _inc_plan is not None:
        try:
            _merged_td = {}
            for _r in _all_roots_canon:
                if _r in temp_delays:
                    _merged_td[_r] = temp_delays[_r]
                elif _r not in _inc_plan.dirty_roots and _r in _inc_plan.old_td:
                    _ov = _inc_plan.old_td[_r]
                    _merged_td[_r] = (_ov[0], _ov[1])
            temp_delays = _merged_td
            for _r in _all_roots_canon:
                if _r not in _inc_plan.dirty_roots and _r in _inc_plan.old_root_dyn_edges:
                    _new_root_dyn_edges.setdefault(_r, _inc_plan.old_root_dyn_edges[_r])
            if _cache_write_enabled and not fo4_state._RUN_FAILURES and not _timed_out_roots:
                try:
                    _old_mi = _inc_plan.reader.load_memo_index()
                    for _mk in sorted(_old_mi.keys()):
                        if len(_carried_memo_entries) >= 20000:
                            break
                        if _mk in memo or incremental.is_dirty_memo_key(_mk, _inc_plan.impacted_nodes):
                            continue
                        _old_dep = _inc_plan.old_memo_dyn_edges.get(_mk)
                        if _old_dep is None or incremental._dyn_pair_is_dirty(_old_dep, _inc_plan.impacted_nodes):
                            continue
                        _mv = _inc_plan.reader.read_memo_key(_mk)
                        if incremental.memo_entries_are_clean(_mv, _inc_plan.impacted_nodes):
                            _carried_memo_entries[_mk] = _mv
                            _carried_memo_dyn_edges[_mk] = _old_dep
                except cache_store.CacheCorruptError:
                    _carried_memo_entries.clear()
                    _carried_memo_dyn_edges.clear()
        finally:
            _inc_plan.reader.close()
            _inc_plan = None
    # ------------------------------------------------------------------
    # W26-A: SHARD WRITE. Everything downstream of this point is report
    # assembly, and a shard must not do any of it -- one report is
    # assembled once, by the merge process, from the union of the shards.
    if args.shard_out:
        _sd, _sbad = fo4_state._shard_delta(_shard_snap_before, _shard_snap_after)
        _payload = {
            "version": 1,
            "shard": "%d/%d" % (_shard_i, _shard_n),
            "roots_total": len(_shard_all_roots),
            "roots_billed": list(roots),
            "temp_delays": {_k: [_v[0], _v[1]] for _k, _v in temp_delays.items()},
            "timed_out_roots": sorted(_timed_out_roots),
            "not_attempted_roots": list(_not_attempted_roots),
            "run_failures": list(fo4_state._RUN_FAILURES),
            "census_delta": fo4_state._shard_enc(_sd),
            "census_unmergeable": [list(x) for x in _sbad],
            "census_excluded_by_name": sorted(
                set(fo4_state._SHARD_SCAFFOLD)),
        }
        # Round-trip gate: the payload is JSON, and JSON does not preserve
        # tuples. A stage dict that arrives at the merge process as a list
        # where the unsharded run had a tuple would be an invisible
        # difference until it surfaced somewhere in the report, so it is
        # caught HERE, loudly, at the moment of writing.
        # NOT sort_keys: a stage dict's key ORDER is part of the report's
        # bytes in --format json, and sorting them here made the merged
        # report differ from the unsharded one on key order alone (caught
        # by the byte-identity gate on the first 4-shard run).
        _txt = json.dumps(_payload, allow_nan=False)
        if json.loads(_txt) != _payload:
            logger.error("[SHARD-OUT] payload does not survive a JSON round "
                         "trip -- a stage value is a type JSON cannot "
                         "represent (tuple/set). Refusing to write a shard "
                         "file the merge would silently mis-read.")
            sys.exit(3)
        with open(args.shard_out, "w") as _fh:
            _fh.write(_txt)
        logger.warning("[SHARD-OUT] shard %d/%d wrote %d endpoint(s), "
                       "%d census container(s), %d unmergeable -> %s",
                       _shard_i, _shard_n, len(temp_delays), len(_sd),
                       len(_sbad), args.shard_out)
        if _sbad:
            logger.error("[SHARD-OUT] %d container(s) changed during this "
                         "shard's terminals but could not be captured as a "
                         "delta -- their census will be INCOMPLETE in the "
                         "merged log: %s", len(_sbad), _sbad[:20])
        # PERF-CAMPAIGN Phase 0 (ledger 49.0): a worker exits here, before
        # the [PROFILE] Delay calculation line below is printed, so runner
        # 2.3.0's phase_walk_s read "n/a" on every sharded run -- and the
        # primary field benchmark IS sharded. Same line shape as the
        # unsharded one so the runner's record-anchored grep matches; the
        # memo counters are read, not popped, because nothing downstream
        # of this return will read them again.
        logger.info(f"[PROFILE] Delay calculation: {time.time() - _t_calc_start:.2f}s | "
                    f"memo {memo.get('@hits', 0)} hits / {memo.get('@misses', 0)} misses "
                    f"(shard {_shard_i}/{_shard_n}, cache size {len(memo)})")
        logger.info(deepfind_census_line())
        logger.info(scancache_census_line("shard-%d-of-%d" % (_shard_i, _shard_n)))
        sys.stdout.flush()
        return 0
    # ------------------------------------------------------------------
    # W26-A: SHARD MERGE. Replays every shard's endpoints in the CANONICAL
    # root order. Order is load-bearing, not cosmetic: _build_path_records
    # sorts by total_delay with Python's stable sort, so two endpoints with
    # equal delay keep their insertion order -- and insertion order is
    # exactly what a naive "concatenate the shard files" merge would get
    # wrong, producing a report that differs from the unsharded one only
    # in the rank of tied rows.
    if args.shard_merge:
        _paths = [p.strip() for p in args.shard_merge.split(",") if p.strip()]
        _shards, _seen_ids, _n_declared = {}, {}, None
        for _p in _paths:
            try:
                with open(_p) as _fh:
                    _s = json.load(_fh)
            except (OSError, ValueError) as _e:
                logger.error("[SHARD-MERGE] cannot read shard file %s: %s", _p, _e)
                sys.exit(1)
            if _s.get("version") != 1:
                logger.error("[SHARD-MERGE] %s has version %r, expected 1.",
                             _p, _s.get("version"))
                sys.exit(1)
            _i, _n = (int(x) for x in _s["shard"].split("/"))
            if _n_declared is None:
                _n_declared = _n
            elif _n != _n_declared:
                logger.error("[SHARD-MERGE] %s declares N=%d but an earlier "
                             "shard declared N=%d -- these are not shards of "
                             "the same run.", _p, _n, _n_declared)
                sys.exit(1)
            if _i in _seen_ids:
                logger.error("[SHARD-MERGE] shard %d supplied twice (%s and "
                             "%s).", _i, _seen_ids[_i], _p)
                sys.exit(1)
            _seen_ids[_i] = _p
            _shards[_i] = _s
        _missing = sorted(set(range(1, (_n_declared or 0) + 1)) - set(_seen_ids))
        if _missing:
            logger.error("[SHARD-MERGE] incomplete cover: shard(s) %s of %d "
                         "missing. Refusing to report a partial run as a "
                         "whole one.", _missing, _n_declared)
            sys.exit(1)
        if _shards and _shards[1]["roots_total"] != len(_shard_all_roots):
            logger.error("[SHARD-MERGE] the shards billed a root list of %d "
                         "terminal(s) but this process resolved %d -- the "
                         "shards and the merge disagree about the design or "
                         "the filters. Refusing to merge.",
                         _shards[1]["roots_total"], len(_shard_all_roots))
            sys.exit(1)
        # Same COUNT is not the same SET: two runs with different filters can
        # agree on roots_total and disagree on every name. Recompute the
        # stride partition this process would have produced and require each
        # shard to have billed exactly it, so a merge of shards from a
        # different --terminal-only / --endpoint invocation is refused rather
        # than silently reported.
        for _i in sorted(_shards):
            _expect = _shard_all_roots[_i - 1::_n_declared]
            if _shards[_i]["roots_billed"] != _expect:
                logger.error(
                    "[SHARD-MERGE] shard %d billed a different terminal set "
                    "than this process's %d/%d partition (%d vs %d "
                    "terminal(s); first mismatch %r vs %r). The shards and "
                    "the merge were run with different filters. Refusing.",
                    _i, _i, _n_declared, len(_shards[_i]["roots_billed"]),
                    len(_expect),
                    next((a for a, b in zip(_shards[_i]["roots_billed"],
                                            _expect) if a != b), "(length)"),
                    next((b for a, b in zip(_shards[_i]["roots_billed"],
                                            _expect) if a != b), "(length)"))
                sys.exit(1)
        _union = {}
        for _i in sorted(_shards):
            for _k, _v in _shards[_i]["temp_delays"].items():
                if _k in _union:
                    logger.error("[SHARD-MERGE] endpoint %r billed by more "
                                 "than one shard -- the partition is not "
                                 "disjoint.", _k)
                    sys.exit(1)
                _union[_k] = (_v[0], _v[1])
        # THE canonical replay: iterate the unsplit root list, not the
        # shard files.
        for _k in _shard_all_roots:
            if _k in _union:
                temp_delays[_k] = _union.pop(_k)
        if _union:
            logger.error("[SHARD-MERGE] %d endpoint(s) in the shard files are "
                         "not in this process's root list: %s",
                         len(_union), sorted(_union)[:10])
            sys.exit(1)
        _merge_bad = []
        for _i in sorted(_shards):
            _s = _shards[_i]
            _timed_out_roots.update(_s["timed_out_roots"])
            _not_attempted_roots.extend(_s["not_attempted_roots"])
            # re-ordered into the canonical root order below, so the census
            # line reads the same however the shards were interleaved
            for _f in _s["run_failures"]:
                # Counted causes (today only "b4-width-probe:N") carry a
                # PER-SHARD N. Summing them reproduces the unsharded string;
                # appending both would report the same cause twice with two
                # partial counts.
                _base, _sep, _num = _f.rpartition(":")
                if _sep and _num.isdigit():
                    _hit = next((_j for _j, _e in
                                 enumerate(fo4_state._RUN_FAILURES)
                                 if _e.startswith(_base + ":")
                                 and _e.rpartition(":")[2].isdigit()), None)
                    if _hit is not None:
                        _old = int(fo4_state._RUN_FAILURES[_hit]
                                   .rpartition(":")[2])
                        fo4_state._RUN_FAILURES[_hit] = "%s:%d" % (
                            _base, _old + int(_num))
                        continue
                if _f not in fo4_state._RUN_FAILURES:
                    fo4_state._RUN_FAILURES.append(_f)
            _merge_bad.extend(("shard%d:%s" % (_i, _n_), _w)
                              for _n_, _w in fo4_state._shard_apply(
                                  fo4_state._shard_dec(_s["census_delta"])))
            _merge_bad.extend(("shard%d:%s" % (_i, _n_), _w)
                              for _n_, _w in _s["census_unmergeable"])
        _na = set(_not_attempted_roots)
        _not_attempted_roots[:] = [_r for _r in _shard_all_roots if _r in _na]
        logger.warning("[SHARD-MERGE] merged %d shard(s): %d endpoint(s), "
                       "%d skipped-budget, %d not-attempted",
                       len(_shards), len(temp_delays), len(_timed_out_roots),
                       len(_not_attempted_roots))
        # The delay-loop `finally` above already ran -- with zero terminals
        # billed locally -- so [BUDGET-CENSUS] fired before _timed_out_roots
        # existed. Re-emit it here, from the merged set, or a sharded PARTIAL
        # run would report a COUNT of skipped endpoints and never NAME them.
        if _timed_out_roots:
            logger.error("[BUDGET-CENSUS] skipped=%d PARTIAL: %s",
                         len(_timed_out_roots),
                         ", ".join(sorted(_timed_out_roots)))
            # W26 verifier repro 1: say it again, here, where it is actionable.
            # A budget-aborted terminal is absent from the ranking, so this
            # merged report may be MISSING a path an unsharded run would show
            # -- possibly the worst one. This is the one condition under which
            # the wave's byte-identity claim does not hold.
            logger.error(
                "[SHARD-MERGE][NOT-COMPARABLE] %d terminal(s) hit the "
                "per-terminal budget inside a shard. Sharding makes each "
                "terminal cost MORE work (per-process walk memo), so this "
                "set is generally LARGER than an unsharded run's, and every "
                "endpoint in it is missing from the ranking above. This "
                "report is PARTIAL and must NOT be diffed against an "
                "unsharded report. Re-run with a higher --signal-timeout, or "
                "unsharded, before comparing.", len(_timed_out_roots))
        if len(_shards) > 1:
            # Walk-event censuses are NOT shard-invariant: the walk memo is
            # per-process, so n shards re-walk shared intermediates and the
            # summed count legitimately EXCEEDS the unsharded one. Say which
            # ones, every time, rather than let a reader diff a sharded log
            # against an unsharded one and conclude something moved.
            logger.warning(
                "[SHARD-MERGE][WALK-EVENT-CENSUS] the following censuses "
                "count WALK EVENTS, not per-endpoint facts, and are summed "
                "over %d processes; each shard re-walks the intermediates it "
                "shares with the others, so these values are EXPECTED to "
                "exceed an unsharded run's and must not be compared to one: "
                "%s. Every per-ENDPOINT number, and the report itself, IS "
                "byte-identical to the unsharded run.",
                len(_shards), ", ".join(fo4_state._SHARD_WALK_EVENT_CENSUSES))
        if _merge_bad:
            logger.error("[SHARD-MERGE] %d census container(s) could not be "
                         "merged -- the censuses below are INCOMPLETE and the "
                         "per-shard logs are authoritative for them: %s",
                         len(_merge_bad), _merge_bad[:20])
        sys.stdout.flush()

    _t_calc = time.time()
    _hits = memo.pop("@hits", 0)
    _miss = memo.pop("@misses", 0)
    _total = _hits + _miss
    _hit_rate = (100.0 * _hits / _total) if _total else 0.0
    logger.info(f"[PROFILE] Delay calculation: {_t_calc - _t_calc_start:.2f}s | "
                f"memo {_hits} hits / {_miss} misses ({_hit_rate:.0f}% hit-rate, "
                f"cache size {len(memo)})")
    # C1b (ledger 49.27): the deep find's per-type census, ALWAYS printed --
    # a mute classifier is how the *Type fall-through hid for a whole
    # iteration. Same line in the shard-worker return above.
    logger.info(deepfind_census_line())
    # SCANCACHE (ledger 50.54): the deep-find scan cache's per-process census
    # (calls / hits / misses), likewise in every process; a --shard I/N run
    # names its shard, the single run and the --shard-merge process are main.
    logger.info(scancache_census_line("shard-%d-of-%d" % (_shard_i, _shard_n)
                                      if _shard_n else "main"))

    # [PSIG-RESOLVE] UNCONDITIONAL consumer-side summary, printed AFTER the
    # delay loop so lazy-spliced compositions (which resolve during tracing)
    # are included. Per active def: attempts / psig hits / fallbacks split by
    # cause + the first fallback reason verbatim. The consumed-vs-fallback
    # def lists ARE the signal-delta attribution (e.g. the 49-signal gap).
    if fo4_state._PSIG_ACTIVE_DEFS or fo4_state._PSIG_RESOLVE_STATS:
        _consumed = sorted(d for d, r in fo4_state._PSIG_RESOLVE_STATS.items() if r["hit"])
        _fellback = sorted(d for d, r in fo4_state._PSIG_RESOLVE_STATS.items()
                           if r["fb_nobody"] or r["fb_nopsig"] or r["fb_nomap"])
        logger.info(f"[PSIG-RESOLVE] active defs: {sorted(fo4_state._PSIG_ACTIVE_DEFS)} | "
                    f"walk-side selection lookups hit/miss: "
                    f"{fo4_state._PSIG_WALK_LOOKUPS[0]}/{fo4_state._PSIG_WALK_LOOKUPS[1]}")
        for _d in sorted(fo4_state._PSIG_RESOLVE_STATS):
            _r = fo4_state._PSIG_RESOLVE_STATS[_d]
            logger.info(
                f"[PSIG-RESOLVE]   {_d}: attempts={_r['attempts']} hit={_r['hit']} "
                f"fb_nobody={_r['fb_nobody']} fb_nopsig={_r['fb_nopsig']} "
                f"fb_nomap={_r['fb_nomap']}"
                + (f" first_reason={_r['first_reason']!r}" if _r['first_reason'] else ""))
        logger.info(f"[PSIG-RESOLVE] consumed defs: {_consumed} | "
                    f"fallback defs: {_fellback}")
        if _fellback:
            logger.warning(f"[PSIG-RESOLVE] {len(_fellback)} active def(s) had "
                           f"per-def fallbacks: {_fellback} -- psig built but "
                           f"not (fully) consumed")

    # Bounded post-calc diagnostics. Both caps are 5; if hits == 5 the
    # operator can rerun with -v on a smaller scope to see additional
    # samples. Keep the field set small enough to fit one info line each.
    if fo4_state._MUX_DIAG["hits"]:
        logger.info("[MUX-DIAG] %d loop-origin mux(es) routed to PRIORITY "
                    "(first %d sample(s)): %s",
                    fo4_state._MUX_DIAG["hits"], len(fo4_state._MUX_DIAG["samples"]),
                    fo4_state._MUX_DIAG["samples"])
    if fo4_state._WIDTH_DIAG["hits"]:
        logger.info("[WIDTH-DIAG] %d binary-op width(s) > 64b "
                    "(first %d sample(s)): %s",
                    fo4_state._WIDTH_DIAG["hits"], len(fo4_state._WIDTH_DIAG["samples"]),
                    fo4_state._WIDTH_DIAG["samples"])

    for dbg_sig, dbg_val in temp_delays.items():
        if any(s in dbg_sig for s in cfg["debug_signals"]):
            print(f"DEBUG NODE: {dbg_sig} = {dbg_val[0]} LD | stages={len(dbg_val[1])}")

    _t_post = time.time()
    final_delays, filtered, _capped_report_sites, _capped_report_note = _build_filtered_report(
        temp_delays, args, top_name, port_map, logger,
        global_signal_map=global_signal_map,
        _timed_out_roots=_timed_out_roots,
        _ep_note=_ep_note,
        _ab_note=_ab_note,
        _capped_taint_by_root=_capped_taint_by_root,
        emit_xcheck=True,
    )

    _psig_warn_summary(logger)   # W15-C5: capped-family totals (log only)

    # W25-C (ledger 47.2 part C) -- CENSUS REDEFINITION, superseding the
    # W24-C (hygiene C.i, ledger 46.1 part C) print. Unit is still the
    # unique (module, name) pair whose initializer the text fold could
    # not evaluate (fo4_state._PARAM_UNRESOLVED); events = every VISIT of
    # that pair, summed, and STILL counts module TEXTS, not instances (a
    # library header param instantiated 400x is one pair with one event
    # -- never read as a billing-impact ranking). DENOMINATOR FIX: the
    # dict is now populated from BOTH extract_param_values (module-HEADER
    # #(parameter ...) declarators only, "kind":"header") AND
    # ast_extract._census_scan_wrapper_params (a CENSUS-ONLY walker that
    # descends the ParameterDeclarationStatement wrapper the first walker
    # cannot see into, for module BODY ("kind":"body") and PACKAGE
    # ("kind":"package") localparams -- diagnostic only, never feeds
    # pmap/loop-bound folding/_R3_PARAMS/_GLOBAL_PARAM_VALUES). Before
    # this fix `pairs` could only ever hold header parameters, so
    # `overlay-supplied-pairs` (drawn from the ELABORATED body, header AND
    # body alike) was an intersection artefact against a strictly smaller
    # population -- docs/WIDTH_PROVENANCE_DIAG.md 47.2 part C.
    # overlay-supplied = the pair was looked up BY NAME at one of the
    # three W23-C plug points and the lookup SUCCEEDED
    # (fo4_state._INST_OVERLAY_RESOLVED_SCOPED). survivor = fold-failed
    # pair with no successful by-name lookup.
    #
    # CLASSIFICATION: every survivor is classified from the reference
    # recorders (fo4_state._PARAM_REF_WIDTH / _PARAM_REF_LOOP, populated
    # as a pure side effect at the five sites that actually fold a
    # parameter reference -- declaration packed dims, loop/generate
    # bounds, and the three W23-C width plug points; a pkg::NAME
    # reference is attributed to (PKG, NAME) -- PKG the real declaring
    # package's own name -- never the referencing module, to avoid the
    # bare-name collision W23-C round-3 already fixed for the overlay
    # side. W25 fresh-context verification round item 4(b): a BARE
    # (unqualified, e.g. after `import pkg::*`) reference to a name that
    # is not one of the referencing module's own parameters but IS a
    # known parameter of some elaborated package resolves to that
    # package's scope the same way -- see fo4_state._census_ref_scope):
    #   WIDTH-DEFECT  a width site referenced it AND that site's fold
    #                 also failed -- a NAMED under/over-count mechanism.
    #   LOOP-BOUND    referenced at a loop/generate bound fold -- that
    #                 site has no compensating layer, so a genuine
    #                 survivor referenced there always also fails there.
    #   COMPENSATED   referenced at a width site, but every such
    #                 reference folded successfully there (e.g. via
    #                 _r3_eval's $clog2 support, which the declaration
    #                 text-fold's _eval_const_int lacks) -- benign, not a
    #                 billing defect, must be reported and never charged.
    #   NEITHER       never referenced at any recorded site.
    # A pair may carry several classes (the full set is printed); the
    # PRIMARY is the highest-ranked one present. WIDTH-DEFECT rows are
    # named mechanisms and are ALWAYS printed at WARNING, never deferred
    # to DEBUG by the top-N cutoff (the class-first sort below groups
    # every WIDTH-DEFECT row first, so the warning budget only needs to
    # grow past LDE_PARAM_CENSUS_TOP when width-defects alone exceed it).
    if fo4_state._PARAM_UNRESOLVED:
        _pu_resolved_scoped = fo4_state._INST_OVERLAY_RESOLVED_SCOPED
        _pu_pairs = fo4_state._PARAM_UNRESOLVED
        _pu_p = len(_pu_pairs)
        _pu_e = sum(_r["events"] for _r in _pu_pairs.values())
        _pu_survivors = [(_mod, _nm, _r) for (_mod, _nm), _r in _pu_pairs.items()
                         if (_mod, _nm) not in _pu_resolved_scoped]
        _pu_k = _pu_p - len(_pu_survivors)
        _pu_s = len(_pu_survivors)

        _PU_CLASS_RANK = {"WIDTH-DEFECT": 0, "LOOP-BOUND": 1,
                          "COMPENSATED": 2, "NEITHER": 3}

        def _pu_classify(mod, nm):
            _w = fo4_state._PARAM_REF_WIDTH.get((mod, nm), {})
            _l = fo4_state._PARAM_REF_LOOP.get((mod, nm), {})
            _w_refs = sum(_v[0] for _v in _w.values())
            _w_failed = sum(_v[1] for _v in _w.values())
            _l_refs = sum(_v[0] for _v in _l.values())
            _classes = set()
            if _w_failed > 0:
                _classes.add("WIDTH-DEFECT")
            if _l_refs > 0:
                _classes.add("LOOP-BOUND")
            if _w_refs > _w_failed:
                _classes.add("COMPENSATED")
            if not _classes:
                _classes.add("NEITHER")
            _primary = min(_classes, key=lambda c: _PU_CLASS_RANK[c])
            _sites = sorted(list(_w.items()) + list(_l.items()))
            _refs_txt = ",".join(
                f"{_s}:{_v[0]}/{_v[1]}" for _s, _v in _sites) or "none"
            return _primary, _classes, _refs_txt

        _pu_class_counts = {"WIDTH-DEFECT": 0, "LOOP-BOUND": 0,
                            "COMPENSATED": 0, "NEITHER": 0}
        _pu_classified = []
        for _mod, _nm, _r in _pu_survivors:
            _primary, _classes, _refs_txt = _pu_classify(_mod, _nm)
            _pu_class_counts[_primary] += 1
            _pu_classified.append((_mod, _nm, _r, _primary, _classes, _refs_txt))

        # W24-fresh-context verifier V2 (MAJOR): parse defensively. A
        # malformed value (e.g. "abc") used to raise an unhandled
        # ValueError HERE -- after the whole delay walk, before
        # _write_report_file (line ~3177) -- discarding the entire run's
        # report. A negative value used to parse fine (int() accepts a
        # leading '-') but then produced a self-contradictory block:
        # `_pu_classified[:_pu_n_warn]` with a negative _pu_top slices
        # from the END (usually empty for a small survivor list), while
        # `_pu_s - _pu_n_warn` ADDS the negative back, printing a deferred
        # count LARGER than the actual survivor count. Both failure modes
        # fall back to the default 20 with a loud one-line WARNING naming
        # the bad value; 0 is a legitimate value (needs no fallback) and
        # falls straight through the existing slicing below: `[:0]` is
        # empty (no rows at WARNING, unless width-defects force it open)
        # and `_pu_classified[0:]` is every survivor (all logged at
        # DEBUG) -- i.e. 0 means "no rows beyond named mechanisms, all
        # else at DEBUG", exactly the semantics already implemented, just
        # never reachable safely before this guard.
        _pu_top_raw = env_raw("LDE_PARAM_CENSUS_TOP", "20")
        try:
            _pu_top = int(_pu_top_raw)
            if _pu_top < 0:
                raise ValueError(_pu_top_raw)
        except ValueError:
            logger.warning(
                "[PARAM-UNRESOLVED-CENSUS] LDE_PARAM_CENSUS_TOP=%r is not "
                "a non-negative integer -- falling back to the default 20",
                _pu_top_raw)
            _pu_top = 20
        logger.warning(
            "[PARAM-UNRESOLVED-CENSUS] pairs=%d events=%d "
            "overlay-supplied-pairs=%d survivors=%d "
            "by-class: width-defect=%d loop-bound=%d compensated=%d "
            "neither=%d (events counts module TEXTS visited, not "
            "instances -- not a billing-impact ranking; top %d by class "
            "then events; LDE_PARAM_CENSUS_TOP, default 20)",
            _pu_p, _pu_e, _pu_k, _pu_s,
            _pu_class_counts["WIDTH-DEFECT"], _pu_class_counts["LOOP-BOUND"],
            _pu_class_counts["COMPENSATED"], _pu_class_counts["NEITHER"],
            _pu_top)
        _pu_classified.sort(
            key=lambda t: (_PU_CLASS_RANK[t[3]], -t[2]["events"], t[0], t[1]))
        _pu_n_warn = max(_pu_top, _pu_class_counts["WIDTH-DEFECT"])
        for _mod, _nm, _r, _primary, _classes, _refs_txt in _pu_classified[:_pu_n_warn]:
            logger.warning(
                "  %s module=%s kind=%s events=%d class=%s classes=%s "
                "refs=%s init=%s reason=%s",
                _nm, _mod, _r.get("kind", "?"), _r["events"], _primary,
                "+".join(sorted(_classes)), _refs_txt, _r["init"], _r["reason"])
        if _pu_s > _pu_n_warn:
            logger.warning("  ... %d more survivor pair(s) at DEBUG",
                           _pu_s - _pu_n_warn)
            for _mod, _nm, _r, _primary, _classes, _refs_txt in _pu_classified[_pu_n_warn:]:
                logger.debug(
                    "  %s module=%s kind=%s events=%d class=%s classes=%s "
                    "refs=%s init=%s reason=%s",
                    _nm, _mod, _r.get("kind", "?"), _r["events"], _primary,
                    "+".join(sorted(_classes)), _refs_txt, _r["init"], _r["reason"])

    # W25 fresh-context verification round, item 7 (V3 minor): width
    # references the census above can never see at all -- a genuine
    # FAILING part-select reference whose instance has no
    # fo4_state._INST_PARAMS_MOD entry (typically zero int parameters on
    # that module, so hierarchy._inst_params never stamps it) used to be
    # dropped SILENTLY at the plug point. Named here under its own reason
    # so it is counted, never conflated with the (module, name)-keyed
    # pairs above (there is no module to key those by).
    if fo4_state._WIDTH_REF_UNATTRIBUTABLE[0]:
        logger.warning(
            "[PARAM-UNRESOLVED-CENSUS] reason=unattributable-no-inst-params "
            "count=%d (genuine failing part-select width references whose "
            "instance has no module attribution -- typically zero int "
            "parameters on that instance, so the census cannot key a "
            "(module, name) pair; NOT included in the pairs/events/"
            "survivors counts above); samples (site, names): %s",
            fo4_state._WIDTH_REF_UNATTRIBUTABLE[0],
            fo4_state._WIDTH_REF_UNATTRIBUTABLE_SAMPLES)

    # W8-W R2: flush the width-evidence dump (opt-in). Annotated with the
    # endpoint-in-REPORTED-set flag (the top-50 in a --max-paths 50 run),
    # sorted for byte-identical determinism, JSONL to the given file.
    if fo4_state._WIDTH_DUMP is not None:
        _rep_eps = {p["endpoint"] for p in filtered}

        # R2e: annotate each record with the tool's DEFINING MODULE --
        # resolved by walking the operand's (or, for bare operands, the
        # endpoint's) instance path through inst_map. The joiner uses it
        # as the PRIMARY disambiguation key (instance names need not
        # resemble module names).
        def _wd_module(scope_text):
            segs = [x for x in scope_text.split(".") if x]
            if not segs:
                return ""
            cur = top_name if segs[0] == top_name else None
            if cur is None:
                cur = top_name
                segs = segs[:]          # tolerate paths missing the top
            else:
                segs = segs[1:]
            for sg in segs:
                sg_base = sg.split("[", 1)[0]
                nxt = None
                for _inst in inst_map.get(cur, []):
                    if _inst.get("name") == sg_base:
                        nxt = _inst.get("type")
                        break
                if nxt is None:
                    return cur if cur in fo4_state._WDUMP_PARAMS else ""
                cur = nxt
            return cur or ""

        for _r in fo4_state._WDUMP_RECORDS:
            _r["in_reported"] = _r["endpoint"] in _rep_eps
            _sc = _r.get("scope") or ""
            if not _sc:
                _ep = _r.get("endpoint", "")
                _sc = ".".join(_ep.split("[", 1)[0].split(".")[:-1])
            _r["module"] = _wd_module(_sc)
        _recs = sorted(fo4_state._WDUMP_RECORDS,
                       key=lambda r: (r["class"], r["endpoint"], r["operand"],
                                      r["op"], r["via"]))
        with open(fo4_state._WIDTH_DUMP, "w") as _wf:
            for _r in _recs:
                _wf.write(json.dumps(_r, sort_keys=True, allow_nan=False) + "\n")
        logger.warning("[WIDTH-DUMP] wrote %d records -> %s",
                       len(_recs), fo4_state._WIDTH_DUMP)
        # R2e sidecar: elaborated per-module parameter tables (module
        # base params + every per-psig variant the tool built). The
        # joiner consumes this as the AUTHORITATIVE width source.
        _prm_path = fo4_state._WIDTH_DUMP + ".params"
        with open(_prm_path, "w") as _pf:
            for _m in sorted(fo4_state._WDUMP_PARAMS):
                _pf.write(json.dumps(
                    {"module": _m,
                     "params": {str(k): str(v) for k, v in
                                sorted(fo4_state._WDUMP_PARAMS[_m].items())}},
                    sort_keys=True, allow_nan=False) + "\n")
            for (_d, _ps) in sorted(fo4_state._PSIG_MODULE_MAP,
                                    key=lambda t: (t[0], str(t[1]))):
                _pf.write(json.dumps(
                    {"module": _d,
                     "psig": [[str(a), str(b)] for a, b in (_ps or ())]},
                    sort_keys=True, allow_nan=False) + "\n")
        logger.warning("[WIDTH-DUMP-PARAM] wrote %d module scope(s) -> %s",
                       len(fo4_state._WDUMP_PARAMS)
                       + len(fo4_state._PSIG_MODULE_MAP), _prm_path)

    # W11 (opt-in): the FULL truncation roster. Deterministic order,
    # uncapped, undeduped -- the 40-site stdout roster stays as the
    # at-a-glance view. Written even when zero records so the caller can
    # tell "ran with an empty result" from "never ran".
    # W15 (ruled 2026-08-14): the residual-(a) sizing dump. Annotated with
    # in_reported using the SAME pattern as the width dump, because that flag
    # is what turns the raw over-count into a DISPLACEMENT figure: an
    # over-counted endpoint that holds a top-50 slot is the one evicting
    # somebody. Counts are never capped; only the log samples are.
    if fo4_state._AGG_DIAG is not None:
        # Computed LOCALLY on purpose: the width dump's `_rep_eps` is bound
        # inside `if _WIDTH_DUMP is not None`, so borrowing it would NameError
        # whenever this dump is armed alone -- the exact W11 failure (the
        # MISS-DUMP block nested inside the WIDTH-DUMP guard).
        _agg_rep_eps = {p["endpoint"] for p in filtered}
        for _r in fo4_state._AGG_RECORDS:
            _r["in_reported"] = _r["endpoint_cut"] in _agg_rep_eps
        _arecs = sorted(fo4_state._AGG_RECORDS,
                        key=lambda r: (r["site"], -r["delta"],
                                       r["endpoint_cut"], r["request"]))
        with open(fo4_state._AGG_DIAG, "w") as _af:
            for _r in _arecs:
                _af.write(json.dumps(_r, sort_keys=True, allow_nan=False) + "\n")
        logger.warning("[AGG-REACH] wrote %d provably-OUTSIDE record(s) -> %s",
                       len(_arecs), fo4_state._AGG_DIAG)
    if fo4_state._MISS_DUMP is not None:
        _mrecs = sorted(fo4_state._MISS_RECORDS,
                        key=lambda r: (r["outcome"], r["endpoint_cut"],
                                       r["name"], r["ladder"], r["reason"]))
        with open(fo4_state._MISS_DUMP, "w") as _mf:
            for _r in _mrecs:
                _mf.write(json.dumps(_r, sort_keys=True, allow_nan=False) + "\n")
        _nres = sum(1 for _r in _mrecs if _r["outcome"] == "rescued")
        logger.warning("[MISS-DUMP] wrote %d record(s) -> %s "
                       "(%d truncation + %d rescued, both deduped per site; "
                       "ITEM-3: rescues now carry outcome='rescued' with the "
                       "accepted key, so the roster is no longer blind where "
                       "a rescue could mis-bill)",
                       len(_mrecs), fo4_state._MISS_DUMP,
                       len(_mrecs) - _nres, _nres)

    # W21-FSPROBE (opt-in; ledger 43.0.1): per-net static reader accounting
    # from hierarchy composition. in_reported computed LOCALLY (the W11
    # lesson -- never borrow another dump's endpoint set). Width via the
    # PURE R3 declaration resolver (_r3_chain): null when unresolved, never
    # guessed (standing defaulted-provenance rule). Counts and ranks only;
    # nothing here converts to time (README never-convert rule).
    if fo4_state._FANOUT_DUMP is not None:
        _fan_rep_eps = {p["endpoint"] for p in filtered}

        def _fan_module(scope_text):
            # instance path -> module def name via inst_map (the width
            # dump's resolver pattern, minus its params-table fallback).
            segs = [x for x in scope_text.split(".") if x]
            if not segs:
                return ""
            cur = top_name
            if segs[0] == top_name:
                segs = segs[1:]
            for sg in segs:
                sg_base = sg.split("[", 1)[0]
                nxt = None
                for _inst in inst_map.get(cur, []):
                    if _inst.get("name") == sg_base:
                        nxt = _inst.get("type")
                        break
                if nxt is None:
                    return ""
                cur = nxt
            return cur or ""

        # W21 verifier fix (2c): parameter leaves (BASE-style decode
        # constants) are identifiers, not nets -- rank #1 pollution on
        # spr_decode_huge. Marked, never dropped (the record stays; the
        # RANKING populations exclude is_param). bugb lesson respected:
        # a name that is ALSO a declared signal anywhere is NOT a param.
        _param_leaves = (set(fo4_state._GLOBAL_PARAM_LEAVES)
                         | fo4_state._W19_PARAM_LEAVES)
        _sig_leaves = set()
        for _m in fo4_state._R3_DECL.values():
            if isinstance(_m, dict):
                _sig_leaves.update(_m.keys())
        _fanrecs = []
        for _nm, _e in fo4_state._FANOUT_READS.items():
            _scope = _nm.rsplit(".", 1)[0] if "." in _nm else ""
            _leaf = _nm.rsplit(".", 1)[-1].split("[", 1)[0]
            if global_signal_map.get(_nm + "_dpin") is not None:
                _dkind = "ff"
            else:
                _drv = global_signal_map.get(_nm)
                if _drv is None:
                    _dkind = "none"
                elif isinstance(_drv, dict):
                    _dkind = {"PortCrossing": "port",
                              "ArtificialMux": "mux"}.get(
                                  _drv.get("kind", ""), "comb")
                else:
                    _dkind = "comb"
            _dmod = _fan_module(_scope)
            _w = None
            if _dmod:
                _w, _wr = _r3_chain(_dmod, ((_leaf, ()),))
            _sites = _e[1]
            _cross = (_dkind == "port") or any(
                s[1].startswith("<conn") for s in _sites)
            _fanrecs.append({
                "name": _nm,
                "is_param": (_leaf in _param_leaves
                             and _leaf not in _sig_leaves),
                "is_loopvar": (_leaf in fo4_state._LOOPVAR_LEAVES
                               and _leaf not in _sig_leaves),
                "reads": _e[0],
                "reader_sites": len(_sites),
                "reader_paths": sorted(_e[2]),
                "reader_paths_overflow": _e[3],
                "driver_kind": _dkind,
                "driver_module": _dmod,
                "crosses_hier": _cross,
                "width": _w,
                "reads_bw": (len(_sites) * _w) if isinstance(_w, int)
                            else None,
                "in_reported": (_nm in _fan_rep_eps
                                or (_nm + "_dpin") in _fan_rep_eps),
            })
        _fanrecs.sort(key=lambda r: (-r["reader_sites"], -r["reads"],
                                     r["name"]))
        # W21 verifier fix (4): an unwritable dump path must not destroy
        # the run after all compute (report-file precedent: ERROR + run
        # completes, stdout authoritative).
        try:
            with open(fo4_state._FANOUT_DUMP, "w") as _ff:
                for _r in _fanrecs:
                    _ff.write(json.dumps(_r, sort_keys=True, allow_nan=False) + "\n")
            logger.warning("[FANOUT-DUMP] wrote %d net record(s) -> %s",
                           len(_fanrecs), fo4_state._FANOUT_DUMP)
        except OSError as _fe:
            logger.error("[FANOUT-DUMP] WRITE FAILED (%s) -- run "
                         "continues, dump lost", _fe)
    _write_filtered_report(
        filtered, args, top_name, logger,
        _timed_out_roots=_timed_out_roots,
        _ep_note=_ep_note,
        _ab_note=_ab_note,
        _capped_report_note=_capped_report_note,
        _not_attempted_roots=_not_attempted_roots,
    )

    _t_done = time.time()
    logger.info(f"[PROFILE] Report generation: {_t_done - _t_post:.2f}s | "
                f"TOTAL: {_t_done - _t_phase_start:.2f}s")

    # [DIAG] S3.3 instrumentation summary. Log-only (logger -> stderr, and any
    # leak is timestamp-stripped by the gate), emitted once, AFTER the report is
    # written -> never in the report block, goldens stay byte-identical.
    _pm = port_map.get(top_name, {})
    _pfx = f"{top_name}."
    for _k in global_signal_map:
        if not _k.startswith(_pfx):
            continue
        _rest = _k[len(_pfx):]
        if '.' in _rest:
            _port = _rest.split('.', 1)[0].split('[')[0]
            if _pm.get(_port) in ("output", "inout"):
                fo4_state._DIAG_STRUCTFIELD_KEYS[0] += 1
    logger.info(f"[DIAG] body=None build_hybrid_hierarchy nodes: {fo4_state._DIAG_BODYNONE[0]} "
                f"(first {len(fo4_state._DIAG_BODYNONE_PATHS)}: {fo4_state._DIAG_BODYNONE_PATHS})")
    # [W19-ENUM] (queued 42.14, ledger 43.0.1): the enum-registration
    # telemetry decider -- turns hypothesis (b) of the k*-family question
    # into a number. Always-on, log-only; floor_fired is the existing
    # enum-const crossover counter, not a new bill.
    logger.info(f"[W19-ENUM] registered_members={len(fo4_state._ENUM_MEMBER_W)} "
                f"blocklist={len(_w19_decl_leaf_blocklist())} "
                f"floor_fired={fo4_state._DIAG_R3['kinds'].get('enum-const', 0)}")
    logger.info(f"[DIAG] lazy sites: armed_sites={_eager_sites} (unique, composed) "
                f"arm_events={fo4_state._DIAG_LAZY_ARMED[0]} (>= unique; re-arm overwrites) "
                f"stub_unselected={fo4_state._DIAG_LAZY_STUB[0]} "
                f"spliced_midloop={fo4_state._DIAG_LAZY_SPLICED[0]} "
                f"never_touched_remaining={len(fo4_state._LAZY_SITES)}")
    logger.info(f"[DIAG] per-splice signal_map key delta (first "
                f"{len(fo4_state._DIAG_LAZY_KEYDELTA)}): {fo4_state._DIAG_LAZY_KEYDELTA}")
    _mc = fo4_state._DIAG_MISS_CLASS
    _sfd = fo4_state._DIAG_SITEFOLD
    if _sfd["count"] or _sfd["trivial"]:
        _top_sites = sorted(_sfd["site_counts"].items(),
                            key=lambda kv: -kv[1])[:5]
        logger.info(f"[DIAG] [SITEFOLD] worst-slot folds: {_sfd['count']}, "
                    f"trivial-divergence folds: {_sfd['trivial']}, "
                    f"conservative(worst!=actual) residues: "
                    f"{_sfd['conservative']}, unranked ties: {_sfd['unranked']}; "
                    f"top sites (aggregated): {_top_sites}; worst-slot samples "
                    f"(site, slots, distinct, divergent-keys chosen, score): "
                    f"{_sfd['samples']}; trivial samples (site, divergent "
                    f"keys): {_sfd['trivial_samples']}")
    if fo4_state._DIAG_XORTREE["count"]:
        logger.info(f"[DIAG] [XORTREE] reclassified parity folds: "
                    f"{fo4_state._DIAG_XORTREE['count']}; samples (signal, "
                    f"n_inputs, new_cost): {fo4_state._DIAG_XORTREE['samples']}")
    if fo4_state._DIAG_M1_SKIP[0]:
        logger.info(f"[DIAG] [M1] memo skips (en-pin context-dependent "
                    f"chains): {fo4_state._DIAG_M1_SKIP[0]} "
                    f"(en-pin events: {fo4_state._ENPIN_EVENT[0]})")
    if fo4_state._DIAG_M4_REC[0] or fo4_state._DIAG_M4_REC[1]:
        logger.info(f"[DIAG] [M4] param-collision fall-through: "
                    f"recovered={fo4_state._DIAG_M4_REC[0]} "
                    f"defaulted={fo4_state._DIAG_M4_REC[1]}")
    if fo4_state._DIAG_M5_POS[0]:
        logger.info(f"[DIAG] [M5] positional connections captured by index: "
                    f"{fo4_state._DIAG_M5_POS[0]} (first "
                    f"{len(fo4_state._DIAG_M5_POS_SAMPLES)}: "
                    f"{fo4_state._DIAG_M5_POS_SAMPLES})")
    if fo4_state._DIAG_B3_OPS:
        logger.info(f"[DIAG] [B3] case/wildcard-eq & power billing: "
                    f"{dict(sorted(fo4_state._DIAG_B3_OPS.items()))}")
    if fo4_state._DIAG_M2[0]:
        logger.info(f"[DIAG] [M2] !wide -> OR-reduction re-billings: "
                    f"{fo4_state._DIAG_M2[0]}")
    _m45 = fo4_state._DIAG_M4M5
    if any(_m45.values()):
        logger.info(f"[DIAG] [m4m5] 1-bit floors: mult={_m45['mult_floor']} "
                    f"shift={_m45['shift_floor']} "
                    f"(reduction_1b_wire={_m45['reduction_1b_wire']}, "
                    f"NOT floored -- ETA adjudication)")
    _b4 = fo4_state._DIAG_B4
    logger.info(f"[DIAG] [B4] width-probe failures: {len(_b4['paths'])} "
                f"(by site: {_b4['by_site'] or '{}'}; bare-name misses "
                f"{_b4['bare_name'][0]} are non-fatal)")
    if _b4["minted_dotted"][0]:
        # W18b: LOUD-but-nonfatal -- a TOOL-MINTED dot-digit member segment
        # (minted positional artefact; producer = member-leaf capture in
        # _substitute_idents, W19 fix pending). WARNING level on purpose.
        # W18c legibility rule (ruled 2026-08-24): a counter readable two
        # ways gets read the wrong way -- print EVENTS and UNIQUE SITES.
        logger.warning(
            f"[B4][MINTED-DOTTED] {_b4['minted_dotted'][0]} dot-digit member "
            f"segment event(s) at {len(_b4['minted_dotted_paths'])} unique "
            f"site(s) -- TOOL-MINTED positional artefact (NOT a design "
            f"shape); width kept at explicit-unknown(1); producer fix is a "
            f"W19 item. Samples: {sorted(set(_b4['minted_dotted_samples']))[:8]}")
    if _b4["paths"]:
        logger.error(f"[B4] {len(_b4['paths'])} width-probe failure(s) -- "
                     f"widths defaulted to explicit-unknown(1); full list:")
        for _pth, _site, _exc in _b4["samples"]:
            logger.error(f"[B4]   {_pth} ({_site}) {_exc}")
        if len(_b4["paths"]) > len(_b4["samples"]):
            logger.error(f"[B4]   ... {len(_b4['paths']) - len(_b4['samples'])} more")
        fo4_state._RUN_FAILURES.append(f"b4-width-probe:{len(_b4['paths'])}")
    if fo4_state._DIAG_P1_SPLIT[2]:
        logger.info(f"[DIAG] [P1] ff-split billing: launch={fo4_state._DIAG_P1_SPLIT[0]} "
                    f"capture={fo4_state._DIAG_P1_SPLIT[1]} "
                    f"(of {fo4_state._DIAG_P1_SPLIT[2]} reported paths)")
    # W6a-C1: walk-keyed stop_class distribution over reported paths.
    _scd = fo4_state._DIAG_STOPCLASS
    if _scd["counts"]:
        _order = ("QPIN", "QPIN-reanchored", "INPUT_PORT", "CONST",
                  "TRUNCATION", "LOOPBRK")
        _parts = [f"{k}={_scd['counts'][k]}" for k in _order if k in _scd["counts"]]
        _parts += [f"{k}={v}" for k, v in sorted(_scd["counts"].items())
                   if k not in _order]
        logger.info("[DIAG] [STOPCLASS] reported-path startpoint classes: "
                    + " ".join(_parts)
                    + f"; const re-anchor events: {fo4_state._DIAG_CONST_REANCH[0]}")
        for _k in _order:
            if _scd["samples"].get(_k):
                logger.info(f"[DIAG] [STOPCLASS] samples [{_k}] (endpoint, "
                            f"startpoint[, note]): {_scd['samples'][_k]}")
    # ITEM-2 (ruled 2026-08-11): one INFO line with the direction split and
    # a pinned BASELINE for the benign side, so a DEVIATION is what speaks
    # rather than 155 identical WARNINGs. Re-pin with LDE_P1_XCHECK_BASELINE.
    _xc = fo4_state._DIAG_XCHECK
    _base = fo4_state._P1_XCHECK_BASELINE
    logger.info(
        "[DIAG] [P1-XCHECK] legacy-reprobe disagreements: %d = benign %d "
        "(walk=QPIN vs legacy=no; the walk verdict is authoritative by "
        "design (W6a) and the legacy reprobe is the known-buggy side -- "
        "baseline %d) + UNDER %d (walk=no vs legacy=QPIN; the direction "
        "that DROPS a %.1f FO4 launch), budget-artefact=%d (terminals "
        "aborted on --signal-timeout: no walk verdict exists -- excluded "
        "from UNDER and benign)%s%s",
        _xc["count"], _xc["benign"], _base, _xc["under"],
        fo4_state.FF_LAUNCH, _xc["budget_artefact"],
        ("" if fo4_state._P1_XCHECK_BASELINE_ARMED else
         " [baseline comparison NOT armed: it is a REAL-DESIGN number, so it"
         " only speaks on the design it was measured on -- set"
         " LDE_P1_XCHECK_BASELINE to arm it and to re-pin the value]"),
        (f"; samples (endpoint, startpoint, walk_class, legacy): "
         f"{_xc['samples'][:5]}" if _xc["count"] else ""))
    # ADVERSARIAL-REVIEW FIX (confirmed defect): this used to fire whenever
    # the run saw ANY disagreement, which meant 9 of the 228 fixtures -- and
    # ITEM-2's own witness -- emitted a permanently-wrong `delta -154`
    # against a real-design baseline. Armed by opt-in only; the value is
    # still printed unconditionally on the INFO line above.
    if fo4_state._P1_XCHECK_BASELINE_ARMED and _xc["benign"] != _base:
        logger.warning(
            "[P1-XCHECK][DEVIATION] benign disagreements = %d, baseline %d "
            "(delta %+d). The COUNT is the signal here: a wave that did not "
            "intend to move the launch cross-check should reproduce the "
            "baseline exactly. Re-pin by changing LDE_P1_XCHECK_BASELINE "
            "once the move is attributed.",
            _xc["benign"], _base, _xc["benign"] - _base)
    if _xc["under"]:
        logger.warning(
            "[P1-XCHECK][UNDER] %d path(s) lost a launch the legacy probe "
            "would have billed -- this is the ONE direction of this "
            "cross-check that can under-report. Sites (endpoint, "
            "startpoint, walk_class, legacy): %s",
            _xc["under"], _xc["under_samples"][:20])
    if _xc["budget_artefact"]:
        # W24-C (hygiene C.ii): named separately from [UNDER] -- these
        # terminals never got a walk verdict at all (the walk was aborted
        # by --signal-timeout before it could finish), so there is nothing
        # here to call under- or over-billed; just a census of what the
        # budget cut off.
        logger.warning(
            "[P1-XCHECK][BUDGET-ARTEFACT] %d terminal(s) skipped (budget-"
            "aborted, no walk verdict). Sites (endpoint, startpoint, "
            "walk_class): %s",
            _xc["budget_artefact"], _xc["budget_samples"][:20])
    # W6a-C2: fail-loud broken-loop accounting (walk creations + reported).
    _lb = fo4_state._DIAG_LOOPBRK
    logger.info(f"[DIAG] [LOOPBRK] loop-cut stage creations (walk): "
                f"{fo4_state._DIAG_LOOPBRK_MADE[0]}; LoopBreak-START reported "
                f"paths: {_lb['count']}"
                + (f"; samples (endpoint, raw-creation signal, display signal, "
                   f"cut): {_lb['samples']}" if _lb["count"] else ""))
    # W8-W1 [WIDTH-UNRESOLVED] (always-on, numeric-neutral). Two tiers:
    # the LOUD line carries ONLY the rows that can move a number (a
    # width-SENSITIVE operator, or a reduction whose 1-bit status is
    # suspect); the raw default totals ride an INFO line so ~400 harmless
    # flat-operator defaults cannot drown the signal. Residual unresolved
    # is NOT an error yet -- revisited after W-2/W-3
    # (docs/WIDTH_PROVENANCE_DIAG.md sec 8).
    _wu = fo4_state._DIAG_WIDTH_UNRES
    _wu_red_suspect = sum(v for k, v in _wu["red_classes"].items()
                          if k.startswith(("SUSPECT", "UNVERIFIED")))
    _wu_total = _wu["crash"] + _wu["bare"] + _wu["notfound"]
    if _wu_total or _wu["red_classes"]:
        logger.info(
            "[DIAG] [WIDTH-UNRESOLVED] default-to-1 surfaces -- "
            "probe: crash=%d bare-name=%d not-found=%d; "
            "node-width tail=%d; type-without-bitWidth=%d; "
            "array-unwrap-break=%d (probe total %d, all surfaces %d); "
            "reduction 1-bit wire events by class: %s",
            _wu["crash"], _wu["bare"], _wu["notfound"],
            _wu["nodewidth_default"], _wu["no_bitwidth_attr"],
            _wu["nesting_break"], _wu_total,
            _wu_total + _wu["nodewidth_default"] + _wu["no_bitwidth_attr"]
            + _wu["nesting_break"], _wu["red_classes"] or "{}")
    if _wu["sensitive"] or _wu_red_suspect:
        logger.warning(
            "[WIDTH-UNRESOLVED] %d width-SENSITIVE operator(s) billed at "
            "width 1 from a DEFAULTED probe, and %d reduction wire event(s) "
            "whose 1-bit status is SUSPECT -- these are candidate UNDER-"
            "counts (an unresolved width bills the narrowest cost). "
            "op samples: %s; reduction samples: %s",
            _wu["sensitive"], _wu_red_suspect, _wu["samples"],
            _wu["red_samples"])
    # W8-M(a) [ARMRES]: elaboration-time resolvability of arm conditions.
    _ar = fo4_state._DIAG_ARMRES
    _ar_total = sum(_ar[k] for k in ("evaluable", "const_unevaluable",
                                     "runtime", "collision_tainted"))
    if _ar_total:
        logger.info(
            "[DIAG] [ARMRES] mux sites with selectors: %d -- arm conditions "
            "CONFIDENTLY elaboration-evaluable=%d, const-shaped but "
            "UNEVALUABLE=%d (parameter arrays are the known case; "
            "_GLOBAL_PARAM_VALUES holds scalars only), collision-tainted=%d "
            "(M4 default, never confident), genuine runtime selects=%d. "
            "Samples: %s",
            _ar_total, _ar["evaluable"], _ar["const_unevaluable"],
            _ar["collision_tainted"], _ar["runtime"], _ar["samples"])
    # W8-W R3: declaration-width fallback attribution (NUMERIC -- every
    # moved LDE point on the width ledger maps to one of these counters).
    _r3 = fo4_state._DIAG_R3
    _r3h = _r3["hooks"]
    if (_r3h["red"]["attempted"] or _r3h["op"]["attempted"]
            or _r3h["acc"]["attempted"]
            or any((_r3["red_fixed"], _r3["op_fixed"], _r3["lit_fixed"]))):
        logger.info(
            "[DIAG] [R3-WIDTH] declaration-width fallback: reductions "
            "fixed=%d width-sensitive ops fixed=%d popcount-acc fixed=%d "
            "sized-literal fixed=%d (of which bare-unique=%d "
            "member-unique=%d; kinds=%s). Funnel (per candidate): "
            "red attempted=%d resolved=%d skips=%s; op attempted=%d "
            "resolved=%d skips=%s; acc attempted=%d resolved=%d skips=%s. "
            "Samples (site, operand, width): %s; "
            "skip samples (site, operand, reason): %s",
            _r3["red_fixed"], _r3["op_fixed"], _r3["acc_fixed"],
            _r3["lit_fixed"], _r3["bare_fixed"],
            _r3["member_fixed"], _r3["kinds"],
            _r3h["red"]["attempted"], _r3h["red"]["resolved"],
            _r3h["red"]["skips"],
            _r3h["op"]["attempted"], _r3h["op"]["resolved"],
            _r3h["op"]["skips"],
            _r3h["acc"]["attempted"], _r3h["acc"]["resolved"],
            _r3h["acc"]["skips"],
            _r3["samples"], _r3["skip_samples"])
    # R3-E (ruled): a width-1 verdict that came out of EXPRESSION
    # arithmetic is not the same claim as "the source says one bit". It
    # is LOUD, with the full operand text (the 60-char sample truncation
    # hid exactly this evidence once), so the reader can check each site
    # instead of trusting a silent skip.
    if _r3["computed1b"]:
        logger.warning(
            "[R3-WIDTH][COMPUTED-1B] %d width-1 verdict(s) were COMPUTED "
            "from an expression range, not declared as one bit. Each is "
            "SKIPPED (never guessed) and each may be either genuinely 1b "
            "or a resolution failure that landed on 1 -- check the range "
            "bounds at these sites: %s",
            len(_r3["computed1b"]),
            [f"{_o} @{_m}" for _o, _m in _r3["computed1b"]])
    # W-4 (T4): shift DATA-width attribution -- every live-shift billing
    # names HOW its data width was found; "unresolved" kept the pre-W-4
    # width. Samples: (op, site, pre-W-4 width, data width|None).
    _w4 = fo4_state._DIAG_W4
    if any((_w4["data_measured"], _w4["data_const_literal"],
            _w4["data_decl_fallback"], _w4["data_lhs_context"],
            _w4["unresolved"])):
        logger.info(
            "[DIAG] [W4-SHIFT] live-shift data-width billing: measured=%d "
            "const-literal=%d decl-fallback=%d lhs-context=%d (funnel: "
            "shift attempted=%d resolved=%d skips=%s) UNRESOLVED(kept "
            "pre-W-4 width)=%d by reason: %s. "
            "Samples (op, site, old, data): %s",
            _w4["data_measured"], _w4["data_const_literal"],
            _w4["data_decl_fallback"], _w4["data_lhs_context"],
            fo4_state._DIAG_R3["hooks"]["shift"]["attempted"],
            fo4_state._DIAG_R3["hooks"]["shift"]["resolved"],
            fo4_state._DIAG_R3["hooks"]["shift"]["skips"],
            _w4["unresolved"], _w4["reasons"], _w4["samples"])
    # W8-M merge rule: per-target attribution (every moved LDE point maps
    # to a fired site; excluded sites stay at the conservative OVER cost).
    _mg = fo4_state._DIAG_MERGE
    if any((_mg["fired"], _mg["excluded_compound"], _mg["excluded_loopbrk"],
            _mg["excluded_selfref"], _mg["excluded_case"])):
        logger.info(
            "[DIAG] [MERGE] selector-free per-bit merges fired=%d (zero mux "
            "levels, cost=max-of-branches); excluded: compound-accumulate=%d "
            "self-referential(structural)=%d self-referential(LoopBreak)=%d "
            "case=%d; accumulate-remodeled(tree)=%d unmodeled(kept "
            "priority)=%d. Fired sites (branches, origins, first-branch "
            "idents): %s; excluded sites: %s; remodeled sites: %s",
            _mg["fired"], _mg["excluded_compound"], _mg["excluded_selfref"],
            _mg["excluded_loopbrk"], _mg["excluded_case"],
            _mg["remodeled"], _mg["unmodeled"],
            _mg["fired_sites"], _mg["excluded_sites"], _mg["remodel_sites"])
    # W30-PREFIX (ledger 50.35): always printed. F5 reads it: a number W30
    # moved belongs to a run with fired + composed > 0.
    _w30 = fo4_state._DIAG_W30
    logger.info(
        "[DIAG] [W30-PREFIX] 1-bit literal-index prefix chains billed as "
        "min(log-depth tree, today's gate) per element: fired=%d max_n=%d "
        "composed=%d ripple=%d healed=%d%s; bails (roots reading a literal "
        "B[k-1] left to today's code before any walk): %s",
        _w30["fired"], max(_w30["n_seen"], default=0), _w30["composed"],
        _w30["ripple"], len(_w30["healed_eps"]),
        " (LDE_W30_OFF=1: off, today's billing)" if delay_calc._W30_OFF
        else "",
        " ".join("%s=%d" % _kv for _kv in sorted(_w30["bails"].items())
                 if _kv[1]) or "none")
    # Ledger 50.36 condition 1: LOUD (ERROR lines reach the runner digest in
    # full; the exit status comes only from _RUN_FAILURES, untouched here).
    if _w30["healed_eps"]:
        logger.error(
            "[W30-HEALED] endpoints=%d first=%s -- endpoints walked after W30 "
            "rewrote chains in this run whose walk touched the %d depth guard "
            "(a DEPTH_LIMIT truncation, or a memo hit whose extent crosses "
            "it), chain in their own cone or not; numbers there are "
            "order-dependent and F4 is not asserted where either side "
            "truncates (ledger 50.36); a superset: a named endpoint may not "
            "have moved; compare LDE_W30_OFF=1", len(_w30["healed_eps"]),
            ", ".join(_w30["healed_first"][:5]), fo4_state._DELAY_MAX_DEPTH)
        # Every named endpoint, 500 per line.
        _he = sorted(_w30["healed_eps"])
        _hn = (len(_he) + 499) // 500
        for _hi in range(_hn):
            logger.info("[W30-HEALED-ENDPOINTS] n=%d part %d/%d: %s", len(_he),
                        _hi + 1, _hn, " ".join(_he[_hi * 500:(_hi + 1) * 500]))
    # W31 [DEPTHMEMO] (ledger 50.45 R2 (i)): LOUD, the determinism status in
    # words -- every terminal whose walk touched the depth guard, W30 or not
    # (ERROR summary + the INFO list; never in _RUN_FAILURES; a --shard-out
    # worker never gets here).
    _dmd = fo4_state._DIAG_DEPTHMEMO
    if _dmd["eps"]:
        _de = sorted(_dmd["eps"])
        logger.error(
            "[DEPTHMEMO] endpoints=%d (truncated=%d crossing-hit=%d) first=%s "
            "-- single-root and multi-root runs may differ on these endpoints: "
            "each walk touched the %d depth guard (a DEPTH_LIMIT truncation, "
            "or a memo hit whose recorded extent crosses it), so its value can "
            "depend on run composition (D-DEPTHMEMO, ledger 50.36 / 50.45; W32 "
            "chartered); a superset: a named endpoint may not differ",
            len(_de), len(_dmd["trunc"]), len(_dmd["cross"]),
            ", ".join(_de[:5]), fo4_state._DELAY_MAX_DEPTH)
        _dn = (len(_de) + 499) // 500
        for _di in range(_dn):
            logger.info("[DEPTHMEMO-ENDPOINTS] n=%d part %d/%d: %s", len(_de),
                        _di + 1, _dn, " ".join(_de[_di * 500:(_di + 1) * 500]))
    elif delay_calc._W31_DM_ON:
        # the determinism status in EVERY W31 run (ledger 50.45 R2 (i))
        logger.info("[DEPTHMEMO] endpoints=0 -- no endpoint depends on run "
                    "composition on this evidence (D-DEPTHMEMO, W32)")
    # W31 [DYNSEL-MEMO] (ledger 50.57): LOUD, in EVERY W31 run -- every
    # terminal whose value consumed a dynamic-select memo hit another read's
    # text stored (the memo pre-existing, a read item (a) newly walks can
    # expose it; ERROR summary + the INFO list; never in _RUN_FAILURES; a
    # --shard-out worker never gets here).
    if delay_calc._W31_DSM_ON:
        _dse = sorted(fo4_state._DIAG_DYNSELMEMO["eps"])
        if _dse:
            logger.error(
                "[DYNSEL-MEMO] endpoints=%d first=%s -- single-root and "
                "multi-root runs may differ on these endpoints: a "
                "runtime-indexed read reused a result another read stored "
                "under the same base in the per-base dynamic-select memo, so "
                "its value can depend on run composition (the per-base memo "
                "is pre-existing, W30 and earlier; a read W31 item (a) newly "
                "walks can expose it, so a named endpoint can read below "
                "LDE_W31_OFF=1 in a multi-root run; W32, ledger 50.57); a "
                "superset: a named endpoint may not differ", len(_dse),
                ", ".join(_dse[:5]))
            _dsn = (len(_dse) + 499) // 500
            for _dsi in range(_dsn):
                logger.info("[DYNSEL-MEMO-ENDPOINTS] n=%d part %d/%d: %s",
                            len(_dse), _dsi + 1, _dsn,
                            " ".join(_dse[_dsi * 500:(_dsi + 1) * 500]))
        else:
            logger.info("[DYNSEL-MEMO] endpoints=0 -- no endpoint depends on "
                        "run composition through the dynamic-select memo on "
                        "this evidence (W32)")
    # W31 (ledger 50.47): LOUD markers for the three PARKED pre-existing
    # under-counts, one ERROR line per site (never in _RUN_FAILURES; a
    # --shard-out worker never gets here).
    for _w31u, _w31ud in (
            ("U1", "a parenthesised sibling index (o[(i-1)]-style select) "
             "stays unresolved"),
            ("U2", "per-element child instances in a generate-for collapse to "
             "one symbolic endpoint"),
            ("U3", "a bit read of an unpacked array element (m[59][0]-style) "
             "resolves to a constant / startpoint")):
        for _w31s, _w31n in sorted(delay_calc._W31_PARKED[_w31u].items()):
            logger.error("[W31-PARKED] %s site=%s reads=%d -- %s: a possible "
                         "UNDER-count, pre-existing and identical with W31 "
                         "off, PARKED (ledger 50.47)", _w31u, _w31s, _w31n,
                         _w31ud)
    # W31 R2 WITHDRAWN to W32 (ledger 50.57): LOUD, every array R2 would have
    # narrowed keeps the old seed -- a structural census, W32's field target
    # list, with the static guard's numbers (W is not an upper bound, 50.56;
    # never in _RUN_FAILURES; a --shard-out worker never gets here).
    if not delay_calc._W31_OFF:
        _w31wd = delay_calc._W31_R2_WD
        if _w31wd:
            logger.error(
                "[W31-SEED] r2_withdrawn=%d -- R2 (the narrowed root sibling "
                "seed) is withdrawn to W32 (ledger 50.57): these arrays keep "
                "the old seed, a possible UNDER-count as before W31; the "
                "[W31-SEED-WD] list is W32's field target list", len(_w31wd))
        else:
            logger.info("[W31-SEED] r2_withdrawn=0 -- no array R2 would narrow "
                        "(R2 withdrawn to W32, ledger 50.57)")
        _w31G = fo4_state._DELAY_MAX_DEPTH
        for _w31p in sorted(_w31wd):
            # a link's levels saturate at the guard + 1 (d = guard - 1 reads
            # "at least"), D_out at guard + 1 ('exceeds'); W with them
            _w31L, _w31dd, _w31do, _w31W = _w31wd[_w31p]
            _w31g1 = ">=" if _w31dd >= _w31G - 1 else "="
            _w31g2 = ">=" if _w31do > _w31G else "="
            logger.info("[W31-SEED-WD] array=%s L=%d d%s%d D_out%s%d W%s%d",
                        _w31p[:-1], _w31L, _w31g1, _w31dd, _w31g2, _w31do,
                        ">=" if ">=" in (_w31g1, _w31g2) else "=", _w31W)
    # W31 item (d)'s STATIC guard (ledger 50.49): LOUD, every covered read
    # left on today's non-covering route (never in _RUN_FAILURES; a
    # --shard-out worker never gets here).
    _w31ds = fo4_state._DIAG_W31["dskip_sites"]
    if _w31ds:
        logger.error(
            "[W31-COVER-SKIP] d_not_applied=%d -- today's non-covering read "
            "is kept for these reads: the P-4 over-count stays, as before W31 "
            "(static depth guard, ledger 50.49)", len(_w31ds))
        for _w31r in sorted(_w31ds):
            _w31dd, _w31do, _w31W = _w31ds[_w31r]
            logger.info("[W31-COVER-SKIP-READ] read=%s d_r=%d D_out%s%d W%s%d "
                        "> %d", _w31r, _w31dd,
                        ">=" if _w31do > fo4_state._DELAY_MAX_DEPTH else "=",
                        _w31do,
                        ">=" if _w31do > fo4_state._DELAY_MAX_DEPTH else "=",
                        _w31W, fo4_state._DELAY_MAX_DEPTH)
    # Ledger 50.36 condition 3, P-1: an enumerated read's element cap (32,
    # or 64 for agg64) dropped elements somewhere in this run (every kind).
    if fo4_state._DIAG_PORTCAP32:
        _pck = [_k.split(":", 1)[0] for _k in fo4_state._DIAG_PORTCAP32]
        logger.error(
            "[PORT-CAP32] sites=%d (port-agg=%d dynsel=%d struct-member=%d "
            "agg64=%d) first=%s -- elements past the cap (32; agg64: 64) are "
            "not walked (under-count; ledger 50.36 P-1)", len(_pck),
            _pck.count("port-agg"), _pck.count("dynsel"),
            _pck.count("struct-member"), _pck.count("agg64"),
            ", ".join("%s(%d)" % _kv for _kv in
                      list(fo4_state._DIAG_PORTCAP32.items())[:5]))
    # W31-UNDER (ledger 50.40): one census per item -- the sites whose value
    # the item raised and every endpoint it can have moved (by taint, or by
    # the guard rule), all of them, 500 names per line.
    _w31d = fo4_state._DIAG_W31
    for _w31i, _w31tag, _w31what in (
            ("uncap", "W31-UNCAP", "enumerated reads walked past the old cap "
             "(32; agg64: 64) whose worst element lay past it (ledger 50.40 "
             "(a))"),
            ("slice2d", "W31-SLICE2D", "2-D packed-array reads resolved to "
             "their covering writes (ledger 50.40 (c))"),
            ("looplp", "W31-LOOPLP", "generate-for loops unrolled through a "
             "generate-scope localparam bound (ledger 50.40 (b))"),
            ("slice1d", "W31-SLICE1D", "1-D reads resolved to their covering "
             "writes (ledger 50.40 (d))")):
        _w31s = _w31d[_w31i + "_sites"]
        _w31e = sorted(_w31d[_w31i + "_eps"] | _w31d[_w31i + "_guard"])
        _w31x, _w31any = "", bool(_w31s or _w31e)
        if _w31i == "uncap":
            _w31st = sum(_w31d["uncap_walks"].values())
            _w31x = " walks=%d" % _w31st
            _w31any = _w31any or bool(_w31st)
        if _w31i == "slice2d":
            _w31st = (len(_w31d["slice2d_floor"]), len(_w31d["slice2d_anc"]),
                      len(_w31d["slice2d_partial"]))
            _w31x = " floor_held=%d anc_refused=%d partial=%d" % _w31st
            _w31any = _w31any or any(_w31st)
        if not _w31any:
            continue
        _w31sl = sorted(_w31s.items())
        logger.info(
            "[%s] sites=%d endpoints=%d (tagged=%d guard=%d)%s -- %s: %s%s",
            _w31tag, len(_w31s), len(_w31e), len(_w31d[_w31i + "_eps"]),
            len(_w31d[_w31i + "_guard"] - _w31d[_w31i + "_eps"]), _w31x,
            _w31what, ", ".join("%s(%d)" % _kv for _kv in _w31sl[:50]) or "-",
            " ... (+%d more)" % (len(_w31sl) - 50) if len(_w31sl) > 50 else "")
        _w31n = (len(_w31e) + 499) // 500
        for _w31k in range(_w31n):
            logger.info("[%s-ENDPOINTS] n=%d part %d/%d: %s", _w31tag,
                        len(_w31e), _w31k + 1, _w31n,
                        " ".join(_w31e[_w31k * 500:(_w31k + 1) * 500]))
    # W31 R1 = (i) (ledger 50.43): LOUD, every endpoint W31 billed below
    # today's route for one of its reads, with the mechanism -- P-4 or
    # port-slice; one ERROR line per run, the full list at INFO (never in
    # _RUN_FAILURES; a --shard-out worker never gets here).
    _w31cv = _w31_cover_rows()
    if _w31cv:
        logger.error(
            "[W31-COVER] endpoints=%d (P-4=%d P-4-via-(c)=%d port-slice=%d) "
            "sites=%d -- endpoints whose value W31 billed BELOW today's route "
            "for a read: P-4 (a false LoopBreak + spurious gate over a slice-"
            "written vector's merged / whole-bucket driver removed; ruled "
            "50.43 R1 = (i); 'P-4 via (c)', listed P-4-via-(c), when item "
            "(c)'s 2-D rung removed it, 50.47) or port-slice (a port slice "
            "read billed by the slice's own elements; 50.43); a superset of "
            "the falls; compare LDE_W31_OFF=1", len(_w31cv),
            sum(1 for _r in _w31cv if "P-4" in _r[1].split("+")),
            sum(1 for _r in _w31cv if "P-4-via-(c)" in _r[1].split("+")),
            sum(1 for _r in _w31cv if "port-slice" in _r[1].split("+")),
            len(_w31d["cover_sites"]))
        _w31n = (len(_w31cv) + 499) // 500
        for _w31k in range(_w31n):
            logger.info("[W31-COVER-ENDPOINTS] n=%d part %d/%d: %s",
                        len(_w31cv), _w31k + 1, _w31n, " ".join(
                            "%s:%s" % _r for _r in
                            _w31cv[_w31k * 500:(_w31k + 1) * 500]))
    # W31(b): LOUD, one ERROR per consumed site (never in _RUN_FAILURES; a
    # --shard-out worker never gets here).
    for _w31gb in _w31_gen_bound_consumed():
        logger.error(
            "[GEN-BOUND-UNRESOLVED] module=%s genvar=%s bound=%s walk=%s %s "
            "-- generate-for walked ONCE symbolically: its bound did not "
            "resolve (under-count; ledger 50.40 (b))", *_w31gb)
    if _w31d["book_late"]:
        logger.error(
            "[W30-BOOK] late=%d -- a W30 pass 2 or a W31 change found the "
            "guard bookkeeping unarmed (W31 (e)'s pre-scan missed a "
            "candidate): armed late, those terminals poisoned (named, "
            "imprecise): %s", len(_w31d["book_late"]),
            " ".join(sorted(_w31d["book_late"])[:20]))
    if _TRUNC_ROOTS_ON:
        logger.info("[TRUNC-ROOTS] roots=%d: %s", len(fo4_state._TRUNC_ROOTS),
                    " ".join("%s=%d" % _kv for _kv in
                             sorted(fo4_state._TRUNC_ROOTS.items())))
        logger.info("[GUARD-ROOTS] roots=%d: %s", len(fo4_state._GUARD_ROOTS),
                    " ".join(sorted(fo4_state._GUARD_ROOTS)))
    # W8-(f): selector-free mux invariant (LOUD accounting; see delay_calc).
    _ns = fo4_state._DIAG_NOSEL_MUX
    _ns_total = _ns["accumulate"] + _ns["last_write"] + _ns["multi_driver"]
    if _ns_total:
        logger.warning(
            "[NOSEL-MUX] %d mux emission(s) with NO selectors -- a construct "
            "that selects nothing is not a mux: accumulate=%d (class (f): "
            "should be an accumulation tree) last-write-wins=%d (class (g): "
            "the LAST assignment wins, no mux) multi-driver=%d (dead generate "
            "arms / composition echoes). Samples (class, branches, "
            "compound_op, signal): %s",
            _ns_total, _ns["accumulate"], _ns["last_write"],
            _ns["multi_driver"], _ns["samples"])
        logger.warning(
            "[NOSEL-MUX] per-class sites (branches, origins, first "
            "branch-identifiers): accumulate=%s last-write=%s "
            "multi-driver=%s",
            _ns["class_keys"]["accumulate"], _ns["class_keys"]["last_write"],
            _ns["class_keys"]["multi_driver"])
    # W7-DCREC C1: AST nesting profile (always-on, numeric-neutral).
    _adp = fo4_state._DIAG_ASTDEPTH
    if _adp["max"]:
        logger.info("[DIAG] [ASTDEPTH] max node depth: %d; top sites "
                    "(depth, module, lhs): %s", _adp["max"], _adp["top"])
    # W6b'-C1: unselected-arm connection parks + frozen default-input census.
    _pp = fo4_state._DIAG_PORTPARK
    if _pp["a"] or _pp["c_nongen"] or _pp["c_noselinfo"] or _pp["c_selmatch"]:
        logger.info(
            "[DIAG] [PORTPARK] unselected-arm rows parked (a): %d; frozen "
            "default-input rows: c_nongen=%d c_noselinfo=%d c_selmatch=%d"
            % (_pp["a"], _pp["c_nongen"], _pp["c_noselinfo"],
               _pp["c_selmatch"])
            + (f"; (a) samples (parent, inst, arm type, selected types): "
               f"{_pp['samples']}" if _pp["a"] else ""))
    # W25 fresh-context verification round, item 6 (V2 minor,
    # observability): the per-instance park's own depth-cap refusal (an
    # unrelated generate nest >=16 levels deep anywhere in the parent
    # instance's body disables the park for EVERY arm of that instance)
    # and _find_elab_inst_deep's underlying depth cap counter/samples
    # (hierarchy.py) -- both were tracked but never printed before this
    # fix.
    if fo4_state._W25_PERINST_DEPTHCAP_REFUSED[0]:
        logger.warning(
            "[DIAG] [W25-PERINST] depth-cap-ambiguous refusals: %d "
            "instance(s) where the per-instance park could not confirm "
            "arm absence and fell through to the pre-W25 body-less "
            "composition for ALL of that instance's arms; samples "
            "(instance, arm): %s",
            fo4_state._W25_PERINST_DEPTHCAP_REFUSED[0],
            fo4_state._W25_PERINST_DEPTHCAP_REFUSED_SAMPLES)
    if fo4_state._DIAG_DEEPFIND_DEPTHCAP[0]:
        logger.warning(
            "[DIAG] [DEEPFIND-DEPTHCAP] _find_elab_inst_deep gave up at "
            "the depth cap (>16 nested generate levels): %d hit(s); "
            "samples (owner_path, child_name): %s",
            fo4_state._DIAG_DEEPFIND_DEPTHCAP[0],
            fo4_state._DIAG_DEEPFIND_DEPTHCAP_SAMPLES)
    if fo4_state._DIAG_CONST_START["count"]:
        logger.warning(f"[DIAG] [CONST-START] terminal paths anchored at a "
                       f"constant: {fo4_state._DIAG_CONST_START['count']}; "
                       f"samples: {fo4_state._DIAG_CONST_START['samples']}")
    logger.info(f"[DIAG] lookup-miss by LADDER class (heuristic verdict, "
                f"delta-comparable): QPIN={_mc['QPIN']} "
                f"INPUT_PORT={_mc['INPUT_PORT']} NAMEFORM={_mc['NAMEFORM']} "
                f"STARTPOINT={_mc['STARTPOINT']} OTHER={_mc['OTHER']} "
                f"(total={sum(_mc.values())})")
    # ITEM-2 (a)/(c) (ruled 2026-08-10): the LADDER line above says what the
    # heuristic guessed; THIS line says what the walk actually DID. The two
    # outcomes previously merged under "QPIN" are now permanently separate:
    # a qpin-boundary is the correct sequential stop, a truncation CUTS the
    # cone and under-reports that endpoint's total.
    _mo = fo4_state._DIAG_MISS_OUTCOME
    logger.info(
        "[DIAG] [MISS-OUTCOME] what the walk DID: qpin-boundary=%d "
        "(correct flop-Q stop, FF launch billed) truncation=%d (cone CUT "
        "-- the endpoint total is UNDER-reported) input-port=%d (top "
        "primary input, benign). Truncation by ladder class: %s. "
        "Former-OTHER split: %s",
        _mo["qpin-boundary"], _mo["truncation"], _mo["input-port"],
        fo4_state._DIAG_TRUNC_LADDER or "(none)",
        fo4_state._DIAG_OTHER_SPLIT or "(none)")
    # W12 (ruled): every rescue is named so each LDE point of movement maps
    # to a site (unattributed movement is the STOP condition).
    _mfx = fo4_state._DIAG_MISS_FIX
    _rescued = (_mfx["nx_qpin"] + _mfx["symbolic_index"]
                + _mfx["symbolic_loopbrk"] + _mfx["nameform_fold"]
                + _mfx["nameform_loopbrk"])
    if _rescued:
        logger.info(
            "[DIAG] [MISS-FIX] truncations rescued: %d total = "
            "nameform-fold=%d (ITEM-1: all-literal bracket arithmetic "
            "folded and a single-bit part-select collapsed -- "
            "tgt_sel[0][1-1:0] -> [0] -- onto an EXACT registered key that "
            "is NOT on the walk path; CONE ADDED) + nameform-loopbrk=%d "
            "(same fold, but the registered key is already on the path -- "
            "the Bug-3b enum fallback blocks every array sibling while it "
            "aggregates them, which is the context this family is reached "
            "from at all; the folded spelling now gets the SAME loop cut "
            "the registered spelling already got, 0.0 either way, NO cone "
            "added) + nx-qpin=%d (struct flop Q side proven by "
            "<base>_nx.<field>; now a boundary, FF launch billed) + "
            "symbolic-index=%d (loop read x[n-1] resolved to the registered "
            "symbolic x[n]; CONE ADDED) + symbolic-loopbrk=%d (same rewrite "
            "but the key is the signal being walked = a loop-carried "
            "self-reference; 0.0 either way, now named). Each of these "
            "(name, kind, key) sites was booked as a TRUNCATION before the "
            "rescue rungs existed; they are deduped per site, because the "
            "loop-cut branches are deliberately not memoized and would "
            "otherwise be booked once per VISIT while truncations are "
            "booked once per NAME. Samples (kind, lookup, key): %s",
            _rescued, _mfx["nameform_fold"], _mfx["nameform_loopbrk"],
            _mfx["nx_qpin"], _mfx["symbolic_index"],
            _mfx["symbolic_loopbrk"], _mfx["samples"])
    # ITEM-1: the folded candidate that did NOT land. Named, not silent.
    if fo4_state._DIAG_FOLD_RESIDUAL:
        logger.info(
            "[DIAG] [MISS-FOLD-RESIDUAL] folded but NOT accepted: %s "
            "('arrayrow' = the folded name is a ROW of a registered array "
            "(tgt_sel[1-1] over tgt_sel[0][*]) -- row semantics is a "
            "separate question and is deliberately NOT guessed; 'nohit' = "
            "folded, no registered key). Both keep the pre-wave truncation.",
            dict(sorted(fo4_state._DIAG_FOLD_RESIDUAL.items())))
    # W15: residual (a) sizing. SPLIT BY SITE and never summed into one
    # figure -- sizing only one resolver could close (a) on a false negative
    # while the bulk sat in the other.
    if fo4_state._AGG_DIAG is not None:
        _ac = fo4_state._AGG_COUNTS
        _parts = "; ".join(
            f"{_s}: outside={_ac[_s]['outside']} inside={_ac[_s]['inside']} "
            f"undecidable={_ac[_s]['undecidable']}"
            for _s in fo4_state._AGG_SITES)
        logger.info(
            "[DIAG] [AGG-REACH] array-aggregate resolutions by site (%s). "
            "'outside' = the winning sibling is PROVABLY not touched by the "
            "read: that bucket, and ONLY that bucket, is residual (a) "
            "firing. 'undecidable' is the DEFAULT and is evidence of "
            "NEITHER -- so the outside count is a LOWER BOUND, not a "
            "measurement of the whole family. The two sites are deliberately "
            "NOT summed.", _parts)
        _out = [r for r in fo4_state._AGG_RECORDS]
        if _out:
            _tot = sum(r["delta"] for r in _out)
            _rep = [r for r in _out if r.get("in_reported")]
            logger.warning(
                "[AGG-REACH] %d provably-outside site(s), summed over-count "
                "%.2f FO4, of which %d sit on a REPORTED endpoint (summed "
                "%.2f); %d of them had a candidate the read PROVABLY TOUCHES "
                "available and losing, which is the unambiguous sub-class -- "
                "in the rest the winner may be genuinely upstream of the "
                "read, so 'outside' alone is NOT proof of an over-count. "
                "DISPLACEMENT: removing an over-count can only LOWER "
                "a value, so for each reported endpoint the corrected value "
                "lies in [T - delta, T] and T - delta is a LOWER BOUND -- "
                "count how many reported slots would fall below the rank-50 "
                "threshold to size the eviction. THAT FIGURE IS A BOUND, NOT "
                "AN EXACT COUNT. Samples (site, endpoint, request -> winner, "
                "worst/best_inside): %s",
                len(_out), _tot, len(_rep),
                sum(r["delta"] for r in _rep),
                sum(1 for r in _out if r.get("inside_candidate_available")),
                [(r["site"], r["endpoint_cut"], f"{r['request']} -> "
                  f"{r['winner']}", f"{r['worst_d']}/{r['best_inside_d']}")
                 for r in sorted(_out, key=lambda r: -r["delta"])[:10]])
    # ITEM-2 (b): LOUD for the truncation class ONLY, with the FULL name,
    # its scope and the endpoint whose walk was cut -- so a reader can see
    # WHICH totals are suspect. Truncated 60-char samples hid this for
    # months; nothing here is abbreviated.
    if _mo["truncation"]:
        _ts = fo4_state._DIAG_TRUNC_SITES
        logger.warning(
            "[DIAG] [MISS-TRUNCATION] %d walk cut(s): the cone above these "
            "names was never billed, so every listed endpoint's total is a "
            "LOWER BOUND. Sites (name, scope, endpoint cut, ladder class) "
            "-- first %d of %d: %s",
            _mo["truncation"], len(_ts), _mo["truncation"], _ts)
    for _c in ("QPIN", "INPUT_PORT", "NAMEFORM", "STARTPOINT", "OTHER"):
        _s = fo4_state._DIAG_MISS_SAMPLES[_c]
        if _s:
            # M4 discriminator: INPUT_PORT samples are 3-tuples carrying the
            # child-key list (whole-struct-absent / field-present signature).
            _lbl = ("(name, same_leaf_keys, child_keys)"
                    if _c == "INPUT_PORT" else "(name, nearest_key)")
            logger.info(f"[DIAG] lookup-miss samples [{_c}] {_lbl}: {_s}")
    try:  # diagnostics must never kill the run (housekeeping 2026-07-05)
        _mig = fo4_state._DIAG_MISS_MIGRATION
        if _mig:
            _mrows = sorted(_mig.items(), key=lambda kv: (-kv[1], kv[0]))
            logger.info("[DIAG] lookup-miss class-migration old->new: "
                        + " ".join(f"{_o}->{_n}={_c}" for (_o, _n), _c in _mrows))
            _old_tot = {}
            for (_o, _n), _c in _mig.items():
                _old_tot[_o] = _old_tot.get(_o, 0) + _c
            logger.info("[DIAG] lookup-miss old-classifier row sums (delta-comparable): "
                        + " ".join(f"{_o}={_old_tot.get(_o, 0)}"
                                   for _o in ("QPIN", "INPUT_PORT", "NAMEFORM", "STARTPOINT", "OTHER")))
    except Exception as _e:
        fo4_state._DIAG_EMIT_ERRORS[0] += 1
        if not fo4_state._DIAG_EMIT_ERR_FIRST:
            fo4_state._DIAG_EMIT_ERR_FIRST.append(f"migration-emit: {_e!r}")
    logger.info(f"[DIAG] elab connection-mapping fallback: {fo4_state._DIAG_ELAB_FALLBACK[0]} instances "
                f"(mapping_exceptions={fo4_state._DIAG_ELAB_EXC[0]}; first "
                f"{len(fo4_state._DIAG_ELAB_FALLBACK_SAMPLES)}: {fo4_state._DIAG_ELAB_FALLBACK_SAMPLES})")
    logger.info(f"[DIAG] rawstr conn fallback (M3): entries={fo4_state._DIAG_RAWSTR_FALLBACK[0]} "
                f"bracket_glued={fo4_state._DIAG_RAWSTR_FALLBACK[1]} "
                f"samples(child.port, raw, extracted): {fo4_state._DIAG_RAWSTR_SAMPLES}")
    if fo4_state._DIAG_SYMREF_FALLBACK[0]:
        # B7: tier-3 same-name connection guesses -- output ONLY when >0 so
        # clean fixtures stay byte-identical in every capture mode.
        logger.info(f"[DIAG] symref conn fallback (B7): entries={fo4_state._DIAG_SYMREF_FALLBACK[0]} "
                    f"samples(child.port, raw, guessed): {fo4_state._DIAG_SYMREF_SAMPLES}")
    if fo4_state._DEPTH_LIMIT_HITS[0]:
        logger.warning(f"[DIAG] DEPTH_LIMIT truncations: {fo4_state._DEPTH_LIMIT_HITS[0]} "
                       f"(deeper logic billed 0.0 -- under-count)")
    if fo4_state._DYNSEL_PROBE_EXC[0]:
        logger.info(f"[DIAG] DynSel selector-probe exceptions: "
                    f"{fo4_state._DYNSEL_PROBE_EXC[0]} (treated as static)")
    if fo4_state._IFGEN_FALLBACK_COUNT[0]:
        logger.info(f"[DIAG] ifgen selection-record failures (per-def fallback): "
                    f"{fo4_state._IFGEN_FALLBACK_COUNT[0]}")
    logger.info(f"[DIAG] top.<output_port>.<field> signal_map keys "
                f"(struct-field follow-up sizing): {fo4_state._DIAG_STRUCTFIELD_KEYS[0]}")
    # EPSILON F2 (A4): per-port registration-ledger audit (log-only). An
    # expected input port is 'registered' when its PortCrossing key exists.
    try:  # diagnostics must never kill the run (housekeeping 2026-07-05)
        _pl_exp = fo4_state._PORT_LEDGER_EXPECTED
        _pl_missing = sorted((_p, _n) for (_p, _n) in _pl_exp
                             if f"{_p}.{_n}" not in global_signal_map)
        _pl_reasons = {}
        _pl_rows = []
        for _p, _n in _pl_missing:
            _r = (fo4_state._PORT_DROP_TAGS.get((_p, _n))
                  or fo4_state._PORT_DROP_INSTANCE.get(_p)
                  or "UNATTRIBUTED")
            _pl_reasons[_r] = _pl_reasons.get(_r, 0) + 1
            _pl_rows.append((_p, _n, _r))
        logger.info(f"[DIAG] port-ledger: expected_input_ports={len(_pl_exp)} "
                    f"registered={len(_pl_exp) - len(_pl_missing)} "
                    f"missing={len(_pl_missing)} by reason: "
                    + (" ".join(f"{_k}={_v}" for _k, _v in
                                sorted(_pl_reasons.items(), key=lambda kv: (-kv[1], kv[0])))
                       if _pl_reasons else "(none)"))
        # M4 (c): write-site post-write verification count, reported
        # separately from the end-of-run reason histogram -- a nonzero here
        # localizes a tick->write leak to its exact instance visit.
        logger.info(f"[DIAG] port-ledger tick_no_write="
                    f"{fo4_state._DIAG_TICK_NO_WRITE[0]} "
                    f"samples: {fo4_state._DIAG_TICK_NO_WRITE_SAMPLES}")
        # M4-P1 fix (kappa): whole-struct alias registrations this run.
        logger.info(f"[DIAG] struct whole-key aliases registered: "
                    f"{fo4_state._DIAG_STRUCT_ALIAS[0]} "
                    f"samples: {fo4_state._DIAG_STRUCT_ALIAS_SAMPLES}")
        # Dump order: unexplained/sharp reasons first; GEN_STUB is by-design
        # (unselected branch, no hardware) so it stays summary-only to keep the
        # cap for rows worth eyeballs on the real design.
        _PL_PRIO = {"UNATTRIBUTED": 0, "TICK_NO_WRITE": 0, "EXTRACT_EMPTY": 1,
                    "PORT_OBJ_NONE": 2, "TYPE_UNMAPPED": 3, "ELAB_EXC": 4,
                    "NO_CONN_IN_ELAB": 5, "NO_CONN_IN_AST": 6}
        _pl_dump = sorted((_row for _row in _pl_rows if _row[2] != "GEN_STUB"),
                          key=lambda _row: (_PL_PRIO.get(_row[2], 9), _row[0], _row[1]))
        _PL_ROW_CAP = 200
        for _p, _n, _r in _pl_dump[:_PL_ROW_CAP]:
            logger.info(f"[DIAG] port-ledger MISSING ({_r}): {_p}.{_n}")
        if len(_pl_dump) > _PL_ROW_CAP:
            logger.info(f"[DIAG] port-ledger: ... {len(_pl_dump) - _PL_ROW_CAP} "
                        f"more rows suppressed (cap {_PL_ROW_CAP}; GEN_STUB rows "
                        f"always summary-only)")
    except Exception as _e:
        fo4_state._DIAG_EMIT_ERRORS[0] += 1
        if not fo4_state._DIAG_EMIT_ERR_FIRST:
            fo4_state._DIAG_EMIT_ERR_FIRST.append(f"port-ledger-emit: {_e!r}")
    if fo4_state._DIAG_EMIT_ERRORS[0]:
        logger.info(f"[DIAG] diag-emit errors: {fo4_state._DIAG_EMIT_ERRORS[0]} "
                    f"(first: {fo4_state._DIAG_EMIT_ERR_FIRST[0] if fo4_state._DIAG_EMIT_ERR_FIRST else '?'}) "
                    f"-- diagnostics partially suppressed, report unaffected")

    # Wave-1 deferred fail-loud (M7 timeouts, M8 non-reachable extraction
    # failures, B8 pkg-func failures): the report above was still written --
    # it may be PARTIAL -- but the run must not read as success.
    # Exit codes of this program:
    #   0  success.
    #   1  fatal input/setup/elaboration error, a refused / empty result
    #      (the many sys.exit(1) sites above), or an uncaught exception.
    #   2  THIS exit: the run completed and wrote its report, but a deferred
    #      failure condition fired -- the report may be PARTIAL.
    #   3  the [SHARD-OUT] JSON round-trip refusal (a --shard-out worker,
    #      after its walk, writes no shard). Never a partial report.
    #   4  the LDE_W27_AGREE bad-value FATAL (top of _main_impl, before the
    #      RTL is read; stderr "[W27-AGREE] FATAL: ..."). Nothing produced.
    #   5  the LDE_M2_REGION / LDE_M3_SHADOW bad-value FATAL, or
    #      LDE_M3_SHADOW=1 without LDE_W27_AGREE=1 (top of _main_impl, before
    #      the RTL is read; stderr "[M2-REGION] FATAL: ..." / "[M3-SHADOW]
    #      FATAL: ..."). Nothing produced.
    _cross_tainted = sorted(
        set(fo4_state._DIAG_DEPTHMEMO["eps"])
        | set(fo4_state._DIAG_DYNSELMEMO["eps"])
        | set(fo4_state._DIAG_W30["healed_eps"])
    )
    if (
        _cache_write_enabled
        and _source_raced
    ):
        logger.warning("[CACHE] source/include file modified during parse -- skipping cache write")
    elif (
        _cache_write_enabled
        and _cross_tainted
    ):
        logger.warning(
            "[CACHE] skipping cache write: %d depth-guard/memo-order-tainted endpoint(s) present",
            len(_cross_tainted),
        )
    elif (
        _cache_write_enabled
        and not fo4_state._RUN_FAILURES
        and not _timed_out_roots
        and not _not_attempted_roots
        and not _capped_report_sites
        and not fo4_state._CAPPED_LOOPS
        and len(temp_delays) == len(_all_roots_canon)
        and _gctx_info is not None
        and _new_sig_digests is not None
    ):
        try:
            try:
                _f_snaps, _i_snaps, _inc_res, _rev_inc = incremental.collect_loaded_files(
                    comp, _b1_sm, _cache_ordered_inputs, _cache_filelist_paths,
                    args.config, mock_file,
                )
                _post_walk_ok = (_post_parse_f_snaps is not None and _post_parse_i_snaps is not None)
            except FileNotFoundError:
                _f_snaps = _i_snaps = _inc_res = _rev_inc = None
                _post_walk_ok = False
            if _post_walk_ok:
                _pp_by_path = {_s[0]: _s for _s in (_post_parse_f_snaps + _post_parse_i_snaps)}
                _pw_by_path = {_s[0]: _s for _s in (_f_snaps + _i_snaps)}
                if set(_pp_by_path) != set(_pw_by_path) or _inc_res != _post_parse_inc_res:
                    _post_walk_ok = False
                else:
                    for _path_k, _ps in _pp_by_path.items():
                        _ws = _pw_by_path[_path_k]
                        if _ws[2] != _ps[2] or _ws[5] != _ps[5]:
                            _post_walk_ok = False
                            break
            if not _post_walk_ok:
                logger.warning("[CACHE] source/include file modified during run -- skipping cache write")
            else:
                _results_payload = {
                    "top_name": top_name,
                    "port_map": {top_name: dict(port_map.get(top_name, {}))} if top_name in port_map else {},
                    "autobind": dict(fo4_state._AUTOBIND),
                    "hier": dict(fo4_state._HIER),
                    "ep_note": [list(_ep_note[0]), _ep_note[1], _ep_note[2]] if _ep_note is not None else None,
                    "ab_note": list(_ab_note) if _ab_note is not None else None,
                    "temp_delays": {_k: [_v[0], _v[1]] for _k, _v in temp_delays.items()},
                    "cross_root_tainted": _cross_tainted,
                }
                _res_txt = json.dumps(_results_payload, allow_nan=False, separators=(",", ":"))
                if json.loads(_res_txt) != _results_payload:
                    raise cache_store.CacheCorruptError("results payload failed JSON round-trip")
                _prov_payload = {
                    "complete": True,
                    "cache_written_ns": time.time_ns(),
                    "provenance_key": cache_contract.provenance_to_dict(_cache_pk),
                    "file_snapshots": _f_snaps,
                    "include_snapshots": _i_snaps,
                    "include_resolutions": _inc_res,
                    "reverse_includes": _rev_inc,
                }
                _fresh_memo = incremental.serialize_clean_memo(memo, _materialize_stages, max_keys=20000)
                _fresh_memo_dyn = _walk_signal_map.export_memo_dyn_edges(memo, _fresh_memo.keys())
                _memo_out = {}
                _memo_dyn_out = {}
                for _mk in sorted(_fresh_memo.keys()):
                    if _mk in _fresh_memo_dyn:
                        _memo_out[_mk] = _fresh_memo[_mk]
                        _memo_dyn_out[_mk] = _fresh_memo_dyn[_mk]
                        if len(_memo_out) >= 20000:
                            break
                if len(_memo_out) < 20000:
                    for _mk in sorted(_carried_memo_entries.keys()):
                        if _mk not in _memo_out and _mk in _carried_memo_dyn_edges:
                            _memo_out[_mk] = _carried_memo_entries[_mk]
                            _memo_dyn_out[_mk] = _carried_memo_dyn_edges[_mk]
                            if len(_memo_out) >= 20000:
                                break
                _gctx_payload = {
                    "global_ctx_sha256": _gctx_info["global_ctx_sha256"],
                    "signal_digests": _new_sig_digests,
                    "array_bases": _gctx_info["array_bases"],
                    "struct_children": _gctx_info["struct_children"],
                    "dpin_array_bases": _gctx_info["dpin_array_bases"],
                    "root_dyn_edges": _new_root_dyn_edges,
                    "memo_dyn_edges": _memo_dyn_out,
                }
                _write_csr = incremental.build_reverse_csr(
                    global_signal_map,
                    root_dyn_edges=_new_root_dyn_edges,
                    elab_inst_map=elab_inst_map,
                    memo_dyn_edges=_memo_dyn_out,
                )
                cache_store.write_cache_file(
                    _cache_path,
                    _prov_payload,
                    _results_payload,
                    _gctx_payload,
                    _write_csr,
                    memo_entries=_memo_out,
                )
                logger.info(
                    "[CACHE] wrote cache %s (%d roots, %d memo keys)",
                    _cache_path, len(temp_delays), len(_memo_out),
                )
        except Exception as _cw_exc:
            logger.error(
                "[CACHE] failed to write cache %s (%s) -- stdout/report is authoritative",
                _cache_path, _cw_exc,
            )

    if fo4_state._RUN_FAILURES:
        _uniq = sorted(set(fo4_state._RUN_FAILURES))
        logger.error("[RUN-FAIL] %d failure condition(s) during this run: %s "
                     "-- exiting non-zero (report above may be PARTIAL)",
                     len(_uniq), _uniq[:20])
        sys.exit(2)

if __name__ == "__main__":
    main()
