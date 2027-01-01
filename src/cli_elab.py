"""Move-only split from src/cli.py (Wave A1a)."""

import sys
import os
import json
import logging
import shlex
import fo4_state
from knobs import env_flag01 as _ef01
from utils import get_safe
from ast_extract import _reachable_visit_key, extract_param_values

def _load_pyslang():
    import pyslang
    return pyslang


def _pyslang_version_str():
    import importlib.metadata
    try:
        return importlib.metadata.version("pyslang")
    except Exception:
        return _load_pyslang().__version__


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
    fo4_state._AUTOBIND.clear()
    fo4_state._AUTOBIND.update({
        "active": False,
        "top": top,
        "sentinels": [],
        "chain": [],
        "top_mod_json": None,
    })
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
    fo4_state._HIER.clear()
    fo4_state._HIER.update({
        "active": True,
        "path": args.hier,
        "hierarchicalPath": get_safe(target, "hierarchicalPath", ""),
        "inst_name": get_safe(target, "name", ""),
        "definition": _defn,
        "params": params,
    })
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
