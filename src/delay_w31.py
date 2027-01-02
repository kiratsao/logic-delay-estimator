"""Move-only split from src/delay_calc.py (Wave A1a)."""

import re
import time
import fo4_state
import synth_ir
import delay_memo
import delay_width
from const_eval import _eval_const_int, _w31_ceval
from knobs import (
    W31_A_ON as _W31_A_ON, W31_B_ON as _W31_B_ON, W31_C_ON as _W31_C_ON, W31_D_ON as _W31_D_ON,
    W31_E_ON as _W31_E_ON, W31_OFF as _W31_OFF, W31_UNCAP_MAX as _W31_UNCAP_MAX,
)
from utils import (
    _canonical_ast, _log2_ceil, _make_stage, _normalize_brackets, _syntax_text,
    extract_signals, extract_single_name, get_text_safe, LazySignal,
)

def _w30x_hit(key, _depth):
    """A ctx.memo / wmemo HIT at `_depth`: the deepest point a fresh walk of
    the served value could reach is at most `_depth` + the key's extent
    bound; raise the terminal's high-water mark to it and flag the terminal
    when it crosses the depth guard (a key with no recorded bound counts as
    crossing)."""
    b = _depth + delay_memo._W30_XSPAN.get(key, fo4_state._DELAY_MAX_DEPTH + 1)
    if b > fo4_state._DELAY_MAX_DEPTH:
        fo4_state._W30_GUARD[0] = True
    if b > delay_memo._W30_HW[0]:
        delay_memo._W30_HW[0] = b


# ---------------------------------------------------------------------------
# W31-UNDER (ledger docs/WIDTH_PROVENANCE_DIAG.md 50.40 charter, 50.41
# pre-code decisions): remove walk UNDER-counts, so numbers may only RISE.
# LDE_W31_OFF=1 (master) restores the W30 build byte for byte; per item
# LDE_W31_A_OFF / _B_OFF / _C_OFF / _E_OFF=1 (all read once). Attribution:
# an item that raises a value at a site adds a taint tag "<W31-...>" to the
# current frame's slot 0 and to fo4_state._CAPPED_TAINT; the round-5 taint
# machinery carries it through frame pops, memo entries and memo hits, and
# cli.py hands every terminal to _w31_close_terminal BEFORE its per-root
# capped-taint snapshot, which strips the W31 tags -- so they never reach
# [UNROLL-CAP-IN-REPORT] or _RUN_FAILURES (exit codes unchanged) -- and
# names the endpoint in the item's census (fo4_state._DIAG_W31).
# ---------------------------------------------------------------------------
# Every W31 taint tag starts with _W31_TAG; one tag per item (the sites are
# named in the census, the endpoints by the tag), so a frame's taint grows
# by at most three names.
_W31_TAG = "<W31"


# Item (a)'s structural cost guard: an enumerated read whose map holds more
# elements than this (before stack filtering -- a pure function of the
# frozen map, so shard- and memo-safe) keeps today's cap, LOUD through
# [PORT-CAP32]. Diagnostic knob LDE_W31_UNCAP_MAX (default 4096).
# item -> the item changed a walk in this process (the guard rule, below).
_W31_RAN = fo4_state.external_state_var("delay_w31", "_W31_RAN", lambda: {"uncap": False, "slice2d": False, "looplp": False,
            "slice1d": False, "portslice": False}, "clear_per_run", "transient_scaffold", "delay_walk")


_W31_ITEM_TAGS = (("uncap", "<W31-UNCAP"), ("slice2d", "<W31-SLICE2D"),
                  ("looplp", "<W31-LOOPLP"), ("slice1d", "<W31-SLICE1D"))


# R1 = (i) (ledger 50.43): the FALL tags -- a value W31 billed BELOW today's
# route for that read, by mechanism: P-4 (a false LoopBreak + spurious gate
# over a slice-written vector's merged / whole-bucket driver removed) and
# port-slice (a port slice read billed by the slice's own elements).
_W31_COVER_TAGS = (("cover_p4", "<W31-COVER-P4>"), ("cover_p4c", "<W31-COVER-P4C>"),
                   ("cover_ps", "<W31-COVER-PS>"))


# read name -> the keys of its base provably outside the read's selects.
_W31_OUTSIDE = fo4_state.external_state_var("delay_w31", "_W31_OUTSIDE", dict, "clear_per_run", "transient_scaffold", "delay_walk")


# Item (b): the map keys a localparam-substituted generate walk wrote (their
# nodes carry `__w31lp`, ast_extract._w31_stamp), and every key of a bucket
# whose base today's walk merged and the (b) walk does not (`__w31um`):
# today a read of it went through that merged driver -- a read of one now
# carries the P-4 fall tag (a superset: the engine cannot evaluate the
# merged driver that no longer exists).
_W31_LP_KEYS = fo4_state.external_state_var("delay_w31", "_W31_LP_KEYS", set, "clear_per_run", "shared_readonly", "delay_walk")


_W31_UM_KEYS = fo4_state.external_state_var("delay_w31", "_W31_UM_KEYS", set, "clear_per_run", "shared_readonly", "delay_walk")


_W31_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_$]*(?:\.[A-Za-z_][A-Za-z0-9_$]*)*")


def _w31_reset(gmap, em=None, services=None):
    """cli.py, once per run, before the delay loop (after the map is frozen
    and _ARRAY_BASE_INDEX is built); `em` = the elaborated instance map (the
    R2 census's parameter-evaluated selects, the parked markers'
    declarations)."""
    if services is not None:
        with delay_memo._ServicesScope(services):
            return _w31_reset(gmap, em)
    for _k in _W31_RAN:
        _W31_RAN[_k] = False
    _W31_OUTSIDE.clear()
    _W31_PS_CHAIN.clear()
    _W31_PM.clear()
    _W31_SIG.clear()
    _W31_SEEDIX.clear()
    _W31_R2_WD.clear()
    _W31_DSM_REC.clear()
    _W31_SG_REFS.clear()
    _W31_SG_LEAF.clear()
    _W31_SG_KR.clear()
    _W31_SG_OV.clear()
    _W31_DT.clear()
    _W31_DLEAF.clear()
    _W31_DOUT.clear()
    _W31_DOUT_STAT[:] = [0.0, 0]
    _W31_DK.clear()
    _W31_DREAD.clear()
    for _v in _W31_PARKED.values():
        _v.clear()
    _W31B.clear()
    _W31B_KEYS.clear()
    _W31C_MUTE[0] = 0
    if _W31_C_ON or _W31_D_ON:
        _w31b_build(gmap)
    if not _W31_OFF:
        _prev_em = fo4_state._R3_ELABMAP[0]
        if em is not None:
            fo4_state._R3_ELABMAP[0] = em
        try:
            _t0 = time.time()
            _w31_r2_static(gmap)
            _W31_R2_STAT[:] = [time.time() - _t0, len(_W31_SG_REFS)]
            _w31_parked_scan(gmap, em)
            if _W31_D_ON:
                _w31_dguard_build(gmap)
        finally:
            fo4_state._R3_ELABMAP[0] = _prev_em
    _W31_LP_KEYS.clear()
    _W31_UM_KEYS.clear()
    if _W31_B_ON and fo4_state._DIAG_W31["looplp_sites"]:
        _W31_LP_KEYS.update(k for k, v in gmap.items()
                            if isinstance(v, synth_ir.AST_NODE_TYPES) and v.get("__w31lp"))
        # every key of a bucket (b) un-merged: today read it through the
        # merged base driver
        for k in _W31_LP_KEYS:
            if gmap[k].get("__w31um") and '[' in k:
                _W31_UM_KEYS.update(fo4_state._ARRAY_BASE_INDEX.get(
                    k[:k.find('[') + 1], ()))


def _w31_um_read(name):
    """Item (b): a key of a bucket the (b) walk un-merged is walked -- today
    it was read through the merged base driver (a false LoopBreak + gate):
    the P-4 fall tag, the key a [W31-COVER] site."""
    s = fo4_state._DIAG_W31["cover_sites"]
    if name not in s:
        s[name] = "P-4"
    _w31_tag("<W31-COVER-P4>")


def _w31_lp_read(name):
    """Item (b): a key only a localparam-substituted generate walk wrote is
    being walked -- its readers carry "<W31-LOOPLP>"."""
    _w31_tag("<W31-LOOPLP>")
    _w31_ran("looplp")


def _w31_tag(tag):
    """The value being computed was raised by a W31 change: the tag into the
    current frame's taint slot (memo entries keep it, hits restore it) and
    into the terminal's taint set."""
    fo4_state._CAPPED_TAINT.add(tag)
    if fo4_state._TAINT_STACK:
        fo4_state._TAINT_STACK[-1][0].add(tag)


# [DYNSEL-MEMO] (ledger 50.57), PRE-EXISTING (W30 and earlier; W32): the
# dynamic-select result is memoised under one key per read NAME,
# extract_single_name(node) -- for a runtime index often the base's ('w[?]'
# for a ternary index), so in a multi-root run a runtime-indexed read reuses
# the result a read with a DIFFERENT index stored (tcv y[4] 10.2 multi-root
# vs 13.8 single-root, 50.56 FAIL 2). In every W31 run (as [DEPTHMEMO]) a
# dynamic-select memo HIT whose served entry was not stored by a read of the
# same text (_w31_dsm_text; an entry stored by any other route counts as
# different: a superset) tags "<W31-DYNSEL>" -- the round-5 taint machinery
# carries it through memo entries, hits and frame pops -- and cli.py names
# the terminal (fo4_state._DIAG_DYNSELMEMO) and strips the tag before the
# capped-taint snapshot. The entry is the read NAME's, so the identifier
# route reaches it too (`w[P ? 4 : 5]` with P a parameter is not runtime-
# indexed, yet names 'w[?]' like `w[s ? 2 : 3]`): its two ctx.memo lookups
# tag a hit on an entry the dynamic-select path stored unless a read of the
# same text stored it (_w31_dsm_ident) -- with the dynamic-select lookup,
# every lookup of ctx.memo, the only dict that path stores into.
# Bookkeeping only: nothing stored, served or billed changes.
_W31_DSM_ON = not _W31_OFF


_W31_DSM_TAG = "<W31-DYNSEL>"


# id(a stored dynamic-select stages list) -> (that list, the storing read's
# node); the list is held, so its id cannot be reused while recorded
_W31_DSM_REC = fo4_state.external_state_var("delay_w31", "_W31_DSM_REC", dict, "clear_per_run", "transient_scaffold", "delay_walk")


def _w31_dsm_store(node, stages):
    """[DYNSEL-MEMO]: a dynamic-select result `stages` was stored under its
    read's name by the read `node`."""
    _W31_DSM_REC[id(stages)] = (stages, node)


def _w31_dsm_hit(node, stages):
    """[DYNSEL-MEMO]: a dynamic-select memo hit served `stages` to the read
    `node` -- tag the value unless a read of the same text stored it."""
    rec = _W31_DSM_REC.get(id(stages))
    if rec is not None:
        if rec[1] is node:
            return
        t = _w31_dsm_text(rec[1])
        if t is not None and t == _w31_dsm_text(node):
            return
    _w31_tag(_W31_DSM_TAG)


def _w31_dsm_ident(node, stages):
    """[DYNSEL-MEMO]: an identifier-route memo hit served `stages` to the
    read `node` -- tag the value iff the dynamic-select path stored that
    entry from a read of a different text (an entry any other route stored
    is that route's own)."""
    rec = _W31_DSM_REC.get(id(stages))
    if rec is None or rec[1] is node:
        return
    t = _w31_dsm_text(rec[1])
    if t is None or t != _w31_dsm_text(node):
        _w31_tag(_W31_DSM_TAG)


def _w31_dsm_text(node):
    """[DYNSEL-MEMO]: a read node's structure as text -- kind, token text
    and children, keys sorted, trivia skipped (_canonical_ast's content),
    iterative, so a deep index cannot reach the interpreter's recursion
    limit inside a walk; None past 4,096 nodes (unknown: different)."""
    out, todo, n = [], [node], 0
    while todo:
        x = todo.pop()
        if type(x) is str:
            out.append(x)
            continue
        n += 1
        if n > 4096:
            return None
        if isinstance(x, synth_ir.AST_NODE_TYPES):
            out.append("%s{" % x.get("kind", ""))
            t = x.get("text")
            if isinstance(t, str):
                out.append("text:%r," % t)
            todo.append("}")
            for k in sorted((k for k, v in x.items() if k != "trivia"
                             and isinstance(v, synth_ir.AST_CONTAINER_TYPES)), reverse=True):
                todo.append(x[k])
                todo.append("%s:" % k)
        elif isinstance(x, list):
            out.append("[")
            todo.append("]")
            todo.extend(reversed(x))
    return "".join(out)


def _w31_ran(item):
    """Item `item` changed a walk in this process: from here on every
    terminal whose walk touches the depth guard is named by the item's guard
    rule (a memo state the item changed can move it -- D-DEPTHMEMO)."""
    if not _W31_RAN[item]:
        _W31_RAN[item] = True
        if not delay_memo._W30_BOOKL[0]:
            _w30_book_late()


def _w30_book_late():
    """Item (e): a W30 pass 2 or a W31 change met the guard bookkeeping
    unarmed (the pre-scan found no candidate): arm it from here on and
    poison this terminal (keys stored before have no bound, so every later
    hit on them counts as crossing -- complete, imprecise), counted LOUD in
    fo4_state._DIAG_W31["book_late"]."""
    delay_memo._W30_BOOKL[0] = True
    delay_memo._W30_HW[0] = 2 * fo4_state._DELAY_MAX_DEPTH + 2
    fo4_state._W30_GUARD[0] = True
    fo4_state._DIAG_W31["book_late"].add(fo4_state._CUR_ROOT[0])


def _w30_book_prescan(gmap):
    """Item (e): True iff some map key B[k] has an RHS root (parentheses
    off) with an & | ^ operand that is literally B[k-1] -- what every W30
    pass 2 needs (_w30_link_at's link)."""
    for key, node in gmap.items():
        if not isinstance(key, str) or not key.endswith("]"):
            continue
        m = _W30_KEY_RE.match(key)
        if m is None:
            continue
        inner = _w30_unparen(node)
        if _w30_opof(inner) not in _W30_OPS:
            continue
        kp = str(int(m.group(2)) - 1)
        base = m.group(1)
        if (_w30_is_self(inner.get("left"), base, kp)
                or _w30_is_self(inner.get("right"), base, kp)):
            return True
    return False


def _w31_close_terminal(signal_name, w30_tr):
    """cli.py, per terminal, right before the capped-taint snapshot: strip the
    W31 tags from fo4_state._CAPPED_TAINT and name the endpoint -- by tag
    (its value carries an item's raise), else by the item's guard rule
    (a DEPTH_LIMIT truncation in this walk, or a guard-crossing memo hit,
    after the item first changed a walk)."""
    ct = fo4_state._CAPPED_TAINT
    tags = [t for t in ct if t.startswith(_W31_TAG)] if ct else ()
    if tags:
        ct.difference_update(tags)
    guard = w30_tr or fo4_state._W30_GUARD[0]
    d = fo4_state._DIAG_W31
    if _W31_LP_KEYS and signal_name in _W31_LP_KEYS:
        d["looplp_eps"].add(signal_name)    # the root's own key
    if _W31_UM_KEYS and signal_name in _W31_UM_KEYS:
        d["cover_p4"].add(signal_name)      # ... a key of an un-merged base
    for item, tag in _W31_COVER_TAGS:
        if tags and tag in tags:
            d[item].add(signal_name)
    for item, pfx in _W31_ITEM_TAGS:
        if tags and any(t.startswith(pfx) for t in tags):
            d[item + "_eps"].add(signal_name)
        elif guard and _W31_RAN[item]:
            d[item + "_guard"].add(signal_name)


def _w31_uncap_walked(kind, base):
    """Item (a): an enumeration walked past the old cap -- counted per site
    (the wide-read cache's evidence: with the memo on, a wide read is walked
    once, not once per reader)."""
    _w31_ran("uncap")
    site = kind + ":" + base
    w = fo4_state._DIAG_W31["uncap_walks"]
    w[site] = w.get(site, 0) + 1


def _w31_uncap_hit(kind, base, n):
    """Item (a): an enumeration walked past the old cap and its worst element
    lies past it -- the site's value rose."""
    site = kind + ":" + base
    s = fo4_state._DIAG_W31["uncap_sites"]
    if site not in s:
        s[site] = n
    _w31_tag("<W31-UNCAP>")


def _w31_still_capped(kind, base, n):
    """Item (a): the read keeps today's cap (the structural guard tripped, or
    the capped elements produced nothing to extend) -- [PORT-CAP32] names
    it, LOUD, exactly as it names every capped read with W31 off."""
    _pc = fo4_state._DIAG_PORTCAP32
    if kind + ":" + base not in _pc:
        _pc[kind + ":" + base] = n


# R2 (ledger 50.43), WITHDRAWN TO W32 (ledger 50.57, ruling (D)): the ROOT
# SIBLING SEED. cli.py starts every root's walk with each key of the root's
# `base[` bucket on the stack, so that `pend_cnt_nx[g_id]` (symbolic) and
# `pend_cnt_nx[0]` (literal) -- two spellings of ONE element -- cannot
# re-enter each other (a duplicate Compound+Mux layer). It also cuts every
# PROVABLY DIFFERENT element: an internal chain-element root (acc[39] =
# acc[38] | x[39]) bills LoopBreak + one gate -- a possible UNDER-count. R2
# seeded only the siblings NOT provably distinct from the root
# (_provably_distinct_elems: both all-literal, a selector pair provably
# disjoint -- the acceptance spec of scripts/invariant_tests.py), under a
# static per-array depth guard whose W is not an upper bound of the walk
# (50.56). Withdrawn: every array keeps the OLD seed in every mode (HEAD's;
# the LDE_W31_R2_OFF=1 path of 50.56), and the arrays R2 would have
# narrowed are named by a LOUD structural census instead ([W31-SEED]
# r2_withdrawn= / [W31-SEED-WD], cli.py) -- W32's field target list.
_W31_SIG = fo4_state.external_state_var("delay_w31", "_W31_SIG", dict, "clear_per_run", "worker_private", "delay_walk")            # key -> _literal_elem_sig(key) (per run)


# The seed split per bucket (_w31_seed_split): prefix -> (bucket frozenset,
# keys with no literal signature, {literal signature: keys} when every
# literal key is a point select of one shape -- non-distinct iff equal --,
# else None: the pairwise rule).
_W31_SEEDIX = fo4_state.external_state_var("delay_w31", "_W31_SEEDIX", dict, "clear_per_run", "worker_private", "delay_walk")


# THE R2 CENSUS (ledger 50.57), computed by R2's STATIC per-array guard
# (ledger 50.47, ruling (B)), unchanged: for each array bucket B R2 would
# narrow (a root of B whose seed would leave a provably distinct sibling
# off), from the design alone, the sibling-dependency graph -- a link
# B[k] -> B[j] when B[j] is reachable from B[k]'s driver through signals
# that are not elements of B (structural driver walk, every signal's
# references resolved once); L = the longest chain of links, d = the
# largest number of walk levels one link spends beyond the identifier
# route's 2 (the driver expression's nesting along the link as the walk
# counts it: one level per nested expression node, one per parenthesis
# layer, plus the identifier route of every non-B signal the link
# crosses), and (ledger 50.49, ruling (B')) D_out(B) = the deepest walk of
# the cones B's chain elements read OUTSIDE B (levels to the operand's root
# + its D_out depth, _w31_dout; a chain element's own leaf level -- a read
# of a top input / undriven name at e + 1, a constant at its e -- included,
# 50.52 (2)); W = L x (2 + d) + D_out(B) (NOT an upper bound of the walk,
# 50.56: the numbers are W32's, not a decision). Computed once before the
# walk (_w31_reset), deterministic and independent of run composition, memo
# state, root order and sharding. A link's levels saturate at
# _DELAY_MAX_DEPTH + 1, so a d of _DELAY_MAX_DEPTH - 1 is a lower bound.
# _W31_R2_WD: prefix -> (L, d, D_out, W) for EVERY array R2 would narrow
# that has a sibling chain (L >= 1), whatever its W; an array with L = 0 is
# not listed (no element reaches a sibling, so withdrawing R2 changes
# nothing there).
_W31_R2_WD = fo4_state.external_state_var("delay_w31", "_W31_R2_WD", dict, "clear_per_run", "transient_scaffold", "delay_walk")


_W31_R2_STAT = fo4_state.external_state_var("delay_w31", "_W31_R2_STAT", lambda: [0.0, 0], "clear_per_run", "transient_scaffold", "delay_walk")  # the static guard's seconds, signals resolved


# D_out (ledger 50.49): the depth of the signal-dependency graph, a bounded
# STRUCTURAL estimate -- memoised per signal, computed once before the walk,
# never a delay walk (_w31_dout) -- over the driver references the static
# guard resolves (_w31_refs: no name extraction of its own); a signal's own
# driver levels count down to its leaves (top inputs, undriven names,
# constants; ledger 50.52 (2)); W is not an upper bound of the walk (50.56).
_W31_DOUT = fo4_state.external_state_var("delay_w31", "_W31_DOUT", dict, "clear_per_run", "worker_private", "delay_walk")            # signal -> depth, capped at _DELAY_MAX_DEPTH + 1


_W31_DOUT_STAT = fo4_state.external_state_var("delay_w31", "_W31_DOUT_STAT", lambda: [0.0, 0], "clear_per_run", "worker_private", "delay_walk")  # D_out's seconds, signals whose depth was computed


# ITEM (d) PER COVERED READ (ledger 50.49): W = 2 + d_r + D_out(r), d_r the
# levels the covering write's own expression spends beyond the identifier
# route, D_out(r) the deepest cone it reads (an operand's identifier route 2
# + its depth; a leaf of the write's own expression an operand with an
# empty cone), both the max over the read's covering writes; the 1-D
# covering rung applies iff W <= _DELAY_MAX_DEPTH, else the read takes
# today's non-covering route (the P-4 over-count kept), named LOUDLY
# ([W31-COVER-SKIP] d_not_applied=, cli.py; _DIAG_W31["dskip_sites"]).
_W31_DK = fo4_state.external_state_var("delay_w31", "_W31_DK", dict, "clear_per_run", "worker_private", "delay_walk")              # 1-D covering-write key -> (d_k, D_k), before the walk


_W31_DREAD = fo4_state.external_state_var("delay_w31", "_W31_DREAD", dict, "clear_per_run", "worker_private", "delay_walk")           # read name -> the rung reverted (static, cached)


# LOUD markers for three PRE-EXISTING under-counts the W31 fixtures found,
# PARKED BY NAME (ledger 50.47), each detected structurally where it occurs
# (one scan of every driver before the walk; cli.py prints one ERROR line
# per site + a header flag): kind -> {site: reads}.
#   U1 a parenthesised sibling index (o[(i-1)]): the name form loses the
#      index ('[?]'), so the read never resolves to its element;
#   U2 a per-element child instance in a generate-for: its OUTPUT lands on
#      ONE symbolic key ('o[i]': a PortCrossing from a child signal the
#      child drives, under a genvar index) and the child instance reads an
#      element of that same array (o[i-1]): the read resolves to no key, the
#      sibling chain collapses onto the one symbolic key;
#   U3 a bit read of an unpacked array element (m[59][0]) from outside the
#      array: the read reaches the element only through the whole-bucket
#      enumeration, every sibling blocked, so the element's chain is cut at
#      once (a constant / startpoint / one gate).
_W31_PARKED = fo4_state.external_state_var("delay_w31", "_W31_PARKED", lambda: {"U1": {}, "U2": {}, "U3": {}}, "clear_per_run", "transient_scaffold", "delay_walk")


_W31_IDENT_ONLY = re.compile(r"\[([A-Za-z_][A-Za-z0-9_]*)\]$")


_W31_PARKED_LEAF_KINDS = frozenset((
    "IntegerLiteralExpression", "IdentifierName", "RealLiteralExpression",
    "StringLiteralExpression", "UnbasedUnsizedLiteralExpression",
    "IntegerVectorExpression",
))


_W31_LIT_EXPR_KINDS = frozenset((
    "IntegerLiteralExpression",
    "UnbasedUnsizedLiteralExpression",
    "RealLiteralExpression",
    "StringLiteralExpression",
    "TimeLiteralExpression",
))


def _w31_parked_scan(gmap, em):
    """_W31_PARKED for the frozen map (see the block comment)."""
    unp = {}

    def unpacked(base):
        if base not in unp:
            r = False
            i = base.rfind('.')
            if em and i > 0 and base[:i] in em:
                try:
                    sym = em[base[:i]].find(base[i + 1:])
                    r = bool(getattr(getattr(sym, "type", None),
                                     "isUnpackedArray", False))
                except Exception:
                    r = False
            unp[base] = r
        return unp[base]

    def genvar_index(scope, ident):
        """`ident` is no member of the instance scope `scope`, or a genvar:
        a loop index the per-element instances did not unroll."""
        if not em or scope not in em:
            return False
        try:
            sym = em[scope].find(ident)
        except Exception:
            return False
        return sym is None or "Genvar" in str(getattr(sym, "kind", ""))

    sym2 = {}    # U2 candidates: array base -> (symbolic key, child scope)
    unres = {}   # array base -> the readers of an element resolving to no key
    sorted_keys = sorted(gmap)
    for key in sorted_keys:
        node = gmap[key]
        if not isinstance(node, synth_ir.AST_NODE_TYPES):
            continue
        m = _W31_IDENT_ONLY.search(key)
        src = (extract_single_name(node.get("expr") or {})
               if m and node.get("kind") == "PortCrossing" else None)
        if (src and src in gmap and isinstance(gmap[src], synth_ir.AST_NODE_TYPES)
                and gmap[src].get("kind") != "PortCrossing"
                and key.count('[') == 1 and '.' in key
                and genvar_index(key[:key.find('[')].rsplit('.', 1)[0],
                                 m.group(1))):
            sym2[key[:key.find('[')]] = (key, src.rsplit('.', 1)[0] + '.')
    dead_ids = set()
    for key in sorted_keys:
        node = gmap[key]
        if not isinstance(node, synth_ir.AST_NODE_TYPES):
            continue
        kbase = key.split('[')[0]
        local_hit = {}
        in_progress = set()
        val_stack = []
        cycle_flags = []
        frames = [(0, node)]
        while frames:
            st, n = frames.pop()
            if st == 0:
                nid = id(n)
                if nid in dead_ids:
                    val_stack.append(False)
                    continue
                if nid in local_hit:
                    val_stack.append(local_hit[nid])
                    continue
                if nid in in_progress:
                    val_stack.append(False)
                    if cycle_flags:
                        cycle_flags[-1] = True
                    continue
                self_hit = False
                ch = []
                if isinstance(n, list):
                    for it in n:
                        if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                            ch.append(it)
                elif isinstance(n, synth_ir.AST_NODE_TYPES):
                    k = n.get("kind")
                    if not k or k in _W31_PARKED_LEAF_KINDS or "text" in n:
                        ch = []
                    else:
                        if k == "IdentifierSelectName":
                            _raw_sels = n.get("selectors")
                            if (not sym2 and isinstance(_raw_sels, list)
                                    and len(_raw_sels) == 1
                                    and isinstance(_raw_sels[0], synth_ir.AST_NODE_TYPES)
                                    and _raw_sels[0].get("kind") == "ElementSelect"):
                                _es_sel = _raw_sels[0].get("selector")
                                if (isinstance(_es_sel, synth_ir.AST_NODE_TYPES)
                                        and _es_sel.get("kind") == "BitSelect"
                                        and isinstance(_es_sel.get("expr"), synth_ir.AST_NODE_TYPES)
                                        and _es_sel["expr"].get("kind") == "IntegerLiteralExpression"):
                                    local_hit[nid] = False
                                    dead_ids.add(nid)
                                    val_stack.append(False)
                                    continue
                            sels = [x for x in (_raw_sels or ())
                                    if isinstance(x, synth_ir.AST_NODE_TYPES)]
                            nm = extract_single_name(n) or ""
                            if nm and nm not in gmap:
                                base = nm.split('[')[0]
                                unres.setdefault(base, []).append(key)
                                if base in sym2:
                                    self_hit = True
                                for x in sels:
                                    sl = x.get("selector") or {}
                                    if (sl.get("kind") == "BitSelect"
                                            and (sl.get("expr") or {}).get("kind")
                                            == "ParenthesizedExpression" and '?' in nm):
                                        d = _W31_PARKED["U1"]
                                        d[nm] = d.get(nm, 0) + 1
                                        self_hit = True
                                        break
                                if len(sels) == 2:
                                    self_hit = True
                                    sl = sels[0].get("selector") or {}
                                    lit = (sl.get("expr") or {}) if sl.get("kind") == \
                                        "BitSelect" else {}
                                    if (lit.get("kind") == "IntegerLiteralExpression"
                                            and (sels[1].get("selector") or {}).get("kind")
                                            == "BitSelect" and base != kbase
                                            and "%s[%s]" % (base, get_text_safe(
                                                lit.get("literal"))) in gmap
                                            and unpacked(base)):
                                        d = _W31_PARKED["U3"]
                                        d[nm] = d.get(nm, 0) + 1
                        for kk, v in n.items():
                            if kk in _W31_PURE_TOKEN_KEYS:
                                continue
                            if isinstance(v, list):
                                ch.append(v)
                            elif isinstance(v, synth_ir.AST_NODE_TYPES):
                                _vk = v.get("kind")
                                if _vk and _vk not in _W31_PARKED_LEAF_KINDS and "text" not in v:
                                    ch.append(v)
                else:
                    val_stack.append(False)
                    continue
                if not ch:
                    local_hit[nid] = self_hit
                    if not self_hit:
                        dead_ids.add(nid)
                    val_stack.append(self_hit)
                    continue
                in_progress.add(nid)
                cycle_flags.append(False)
                frames.append((1, (nid, len(ch), self_hit)))
                for it in reversed(ch):
                    frames.append((0, it))
            else:
                nid, n_ch, self_hit = n
                in_progress.discard(nid)
                hit_cycle = cycle_flags.pop()
                if hit_cycle and cycle_flags:
                    cycle_flags[-1] = True
                vals = val_stack[len(val_stack) - n_ch:]
                del val_stack[len(val_stack) - n_ch:]
                sub_hit = self_hit or any(vals)
                if not hit_cycle:
                    local_hit[nid] = sub_hit
                    if not sub_hit:
                        dead_ids.add(nid)
                val_stack.append(sub_hit)
    for base, (key, scope) in sym2.items():
        n = sum(1 for r in unres.get(base, ()) if r.startswith(scope))
        if n:
            _W31_PARKED["U2"][key] = n


_W31_SG_REFS = fo4_state.external_state_var("delay_w31", "_W31_SG_REFS", dict, "clear_per_run", "worker_private", "delay_walk")        # signal -> its driver's references (see _w31_sg_refs)


_W31_SG_LEAF = fo4_state.external_state_var("delay_w31", "_W31_SG_LEAF", dict, "clear_per_run", "worker_private", "delay_walk")        # signal -> its driver's own leaf level (_w31_refs)


_W31_SG_KR = fo4_state.external_state_var("delay_w31", "_W31_SG_KR", dict, "clear_per_run", "worker_private", "delay_walk")          # bucket key -> its selects' ranges (_w31_sg_overlap)


_W31_SG_OV = fo4_state.external_state_var("delay_w31", "_W31_SG_OV", dict, "clear_per_run", "worker_private", "delay_walk")          # (bucket, read tail) -> the keys it touches


_W31_DT = fo4_state.external_state_var("delay_w31", "_W31_DT", dict, "clear_per_run", "worker_private", "delay_walk")             # signal -> D_out's edges (_w31_dtargets)


_W31_DLEAF = fo4_state.external_state_var("delay_w31", "_W31_DLEAF", dict, "clear_per_run", "worker_private", "delay_walk")          # signal -> D_out's leaf level (_w31_dtargets)


_W31_SG_EXPR = ("PortCrossing", "ArtificialMux", "InlinedStructReturn", "ArtificialCoverMax",
                 "ArtificialExprSelect", "ArtificialExprMember", "ArtificialDynWriteSel",
                 "ArtificialSeqGraph", "ArtificialSsaSlot")


_W31_SG_NAMES = ("IdentifierName", "IdentifierSelectName",
                 "MemberAccessExpression", "ElementSelectExpression",
                 "ScopedName")


_W31_PURE_TOKEN_KEYS = frozenset((
    "trivia", "operatorToken", "openBrace", "closeBrace",
    "openParen", "closeParen", "openBracket", "closeBracket",
    "comma", "question", "colon", "dot", "member_tag", "slot_tag",
    "semicolon", "equals", "keyword", "ifKeyword", "elseKeyword",
    "begin", "end", "forKeyword", "attributes", "label", "separator",
    "openParenthesis", "closeParenthesis",
))


def _w31_sg_refs(node, _sel_cache=None, _dag_cache=None):
    """The names a driver expression reads, each with the walk levels it
    sits at: (name, e) with e = the number of expression nodes from the
    driver's root (exclusive) to the name node (inclusive) -- iterative
    O(|V|+|E|) bottom-up DAG longest-path DP (cacheable across signals via
    `_dag_cache` when shared DAGs occur). A name node's own index
    expressions sit one level below it (a dynamic select's selector walk).
    Returns (names, deep): deep = the level of the deepest LEAF that is no
    name -- an expression node with no expression or name below it (a
    constant), at its e -- or of a name node with no name (at e + 1, its
    identifier route); -1 when there is none."""
    if not isinstance(node, synth_ir.AST_CONTAINER_TYPES):
        return [], -1

    sel_cache = _sel_cache if _sel_cache is not None else {}
    dag_cache = _dag_cache if _dag_cache is not None else {}
    sel_active = set()

    def _run_dag(root, in_sel_group=False):
        rid = id(root)
        if in_sel_group:
            cached = sel_cache.get(rid)
            if cached is not None:
                return cached
            if rid in sel_active:
                return False, -1, {}
            sel_active.add(rid)
        dc = dag_cache.get(rid)
        if dc is not None and dc[0] is root:
            res = dc[1]
            if in_sel_group:
                sel_active.discard(rid)
                sel_cache[rid] = (res[0], res[2], res[3])
            return (res[0], res[2], res[3]) if in_sel_group else res

        step_of = {}
        is_name = {}
        local_res = {}
        in_progress = set()
        cycle_flags = []
        frames = [(0, root)]
        while frames:
            st, cur = frames.pop()
            if st == 0:
                cid = id(cur)
                if cid in local_res:
                    continue
                d_ent = dag_cache.get(cid)
                if d_ent is not None and d_ent[0] is cur:
                    local_res[cid] = d_ent[1]
                    is_name[cid] = d_ent[2]
                    step_of[cid] = d_ent[3]
                    continue
                if cid in in_progress:
                    if cycle_flags:
                        cycle_flags[-1] = True
                    continue
                in_progress.add(cid)
                cycle_flags.append(False)
                if isinstance(cur, synth_ir.AST_NODE_TYPES):
                    k = cur.get("kind")
                    if not k or "text" in cur:
                        nm_flag = False
                        s_flag = 0
                        ch = []
                    elif k in _W31_SG_NAMES:
                        is_name[cid] = True
                        step_of[cid] = 0
                        in_progress.discard(cid)
                        cycle_flags.pop()
                        if k == "IdentifierName":
                            _id_d = cur.get("identifier")
                            nm = _id_d.get("text", "") if isinstance(_id_d, dict) else ""
                        else:
                            nm = extract_single_name(cur)
                        if nm:
                            local_nm = {nm: 0}
                            local_deep = -1
                        else:
                            local_nm = {}
                            local_deep = 1
                        for key in ("selectors", "select"):
                            v = cur.get(key)
                            if isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                                if (isinstance(v, list) and len(v) == 1
                                        and isinstance(v[0], synth_ir.AST_NODE_TYPES)
                                        and v[0].get("kind") == "ElementSelect"):
                                    _es_s = v[0].get("selector")
                                    if (isinstance(_es_s, synth_ir.AST_NODE_TYPES)
                                            and _es_s.get("kind") == "BitSelect"
                                            and isinstance(_es_s.get("expr"), synth_ir.AST_NODE_TYPES)
                                            and _es_s["expr"].get("kind") == "IntegerLiteralExpression"):
                                        if 1 > local_deep:
                                            local_deep = 1
                                        continue
                                sg_has, sg_deep, sg_nm = _run_dag(v, in_sel_group=True)
                                if sg_nm:
                                    if not local_nm:
                                        local_nm = {snm: se + 1 for snm, se in sg_nm.items()}
                                    else:
                                        for snm, se in sg_nm.items():
                                            nse = se + 1
                                            if nse > local_nm.get(snm, -1):
                                                local_nm[snm] = nse
                                if sg_has and sg_deep >= 0 and sg_deep + 1 > local_deep:
                                    local_deep = sg_deep + 1
                        val = (True, True, local_deep, local_nm)
                        local_res[cid] = val
                        if _dag_cache is not None:
                            dag_cache[cid] = (cur, val, True, 0)
                        continue
                    elif k in _W31_LIT_EXPR_KINDS:
                        is_name[cid] = False
                        step_of[cid] = 1
                        in_progress.discard(cid)
                        cycle_flags.pop()
                        val = (False, False, 0, {})
                        local_res[cid] = val
                        dag_cache[cid] = (cur, val, False, 1)
                        continue
                    else:
                        nm_flag = False
                        s_flag = 1 if (
                            isinstance(k, str)
                            and (k.endswith("Expression") or k in _W31_SG_EXPR)
                        ) else 0
                        ch = [
                            v for key, v in cur.items()
                            if key not in _W31_PURE_TOKEN_KEYS
                            and (
                                isinstance(v, list)
                                or (isinstance(v, synth_ir.AST_NODE_TYPES) and v.get("kind") and "text" not in v)
                            )
                        ]
                else:
                    nm_flag = False
                    s_flag = 0
                    ch = [x for x in cur if isinstance(x, synth_ir.AST_CONTAINER_TYPES)]
                is_name[cid] = nm_flag
                step_of[cid] = s_flag
                if not ch:
                    in_progress.discard(cid)
                    cycle_flags.pop()
                    val = (False, False, 0 if s_flag == 1 else -1, {})
                    local_res[cid] = val
                    dag_cache[cid] = (cur, val, False, s_flag)
                    continue
                frames.append((1, (cid, cur, s_flag, [id(x) for x in ch])))
                for x in reversed(ch):
                    frames.append((0, x))
            else:
                cid, cur, s_flag, ch_ids = cur
                in_progress.discard(cid)
                hit_cycle = cycle_flags.pop()
                if hit_cycle and cycle_flags:
                    cycle_flags[-1] = True
                saw_name = False
                has_en = False
                local_deep = -1
                non_empty = []
                for vc in ch_ids:
                    cres = local_res.get(vc)
                    if cres is None:
                        continue
                    c_saw, c_en, c_deep, c_nm = cres
                    if c_saw:
                        saw_name = True
                    if is_name.get(vc) or step_of.get(vc) == 1 or c_en:
                        has_en = True
                    if c_deep >= 0:
                        nd = c_deep + s_flag
                        if nd > local_deep:
                            local_deep = nd
                    if c_nm:
                        non_empty.append(c_nm)
                if s_flag == 1 and not has_en and 0 > local_deep:
                    local_deep = 0
                if not non_empty:
                    local_nm = {}
                elif len(non_empty) == 1 and s_flag == 0:
                    local_nm = non_empty[0]
                else:
                    local_nm = {}
                    for d_nm in non_empty:
                        for snm, se in d_nm.items():
                            nse = se + s_flag
                            if nse > local_nm.get(snm, -1):
                                local_nm[snm] = nse
                val = (saw_name, has_en, local_deep, local_nm)
                local_res[cid] = val
                if not hit_cycle:
                    dag_cache[cid] = (cur, val, False, s_flag)

        res = local_res.get(rid, (False, False, -1, {}))
        if in_sel_group:
            sel_active.discard(rid)
            out3 = (res[0], res[2], res[3])
            sel_cache[rid] = out3
            return out3
        return res

    _, _, deep, best_nm = _run_dag(node, in_sel_group=False)
    return list(best_nm.items()), deep


def _w31_sg_resolve(name, gmap):
    """Where a read of `name` goes, as the walk resolves it: [(key, hops)]
    for map keys (the exact / normalized key; a dotted-prefix field read; a
    stripped array base), or [("[", prefix, tail)] for an enumerated read of
    an array bucket; [] when nothing resolves (a startpoint)."""
    if name in gmap:
        return [(name, 1)]
    nn = _normalize_brackets(name) if '[' in name else name
    if nn in gmap:
        return [(nn, 1)]
    parts = name.split('.')
    for i in range(len(parts) - 1, 0, -1):
        pre = '.'.join(parts[:i])
        if pre in gmap:
            return [(pre, 2)]
    if '[' in name:
        base = name.split('[')[0]
        if base in gmap:
            return [(base, 1)]
        pfx = base + "["
        if pfx in fo4_state._ARRAY_BASE_INDEX:
            return [("[", pfx, name[len(base):])]
    elif (name + "[") in fo4_state._ARRAY_BASE_INDEX:
        return [("[", name + "[", "")]
    return []


def _w31_sg_overlap(pfx, tail, keys):
    """The bucket keys a read `pfx[:-1] + tail` can touch: every key whose
    selects overlap the read's (an unresolved select overlaps everything;
    a whole read touches all). The keys' own ranges are parsed once per
    key per run (_W31_SG_KR)."""
    rg = _w31_groups(tail) if tail else None
    if not rg:
        return list(keys)
    whole = keys is fo4_state._ARRAY_BASE_INDEX.get(pfx)
    if whole:
        hit = _W31_SG_OV.get((pfx, tail))
        if hit is not None:
            return hit
    pm = _w31_pm(pfx[:-1])
    rr = [_w31_range(g, pm) for g in rg]
    kr_of = _W31_SG_KR
    cut = len(pfx) - 1
    out = []
    for k in keys:
        krs = kr_of.get(k)
        if krs is None:
            kg = _w31_groups(k[cut:])
            krs = kr_of[k] = [_w31_range(g, pm) for g in (kg or ())]
        ok = True
        for r, kr in zip(rr, krs):
            if r is None:
                continue
            if kr is not None and (kr[1] < r[0] or kr[0] > r[1]):
                ok = False
                break
        if ok:
            out.append(k)
    if whole:
        _W31_SG_OV[(pfx, tail)] = out
    return out


def _w31_refs(sig, gmap, _sel_cache=None, _dag_cache=None):
    """`sig`'s driver references, resolved as the walk resolves them:
    [(target, e)] with target (key, hops) or ("[", prefix, tail) -- built once
    per signal per run (_W31_SG_REFS), shared by the static R2 guard and
    D_out (ledger 50.49: the third scan adds no name extraction of its own).
    The same pass records the driver's own leaf level for D_out
    (_W31_SG_LEAF): _w31_sg_refs' deep, and a name that resolves to nothing
    (a top input, an undriven name: a startpoint) at e + 1 -- the identifier
    route of a read whose cone is empty."""
    r = _W31_SG_REFS.get(sig)
    if r is None:
        node = gmap.get(sig)
        r = []
        deep = -1
        if isinstance(node, synth_ir.AST_NODE_TYPES):
            names, deep = _w31_sg_refs(node, _sel_cache=_sel_cache, _dag_cache=_dag_cache)
            for nm, e in names:
                res = _w31_sg_resolve(nm, gmap)
                if not res and e + 1 > deep:
                    deep = e + 1
                for t in res:
                    r.append((t, e))
        _W31_SG_REFS[sig] = r
        _W31_SG_LEAF[sig] = deep
    return r


def _w31_dtargets(sig, gmap):
    """D_out's edges out of `sig`: (signal, levels from sig's driver root to
    its root) -- an identifier read e + hops; a read of an array bucket the
    keys its selects can touch (_w31_sg_overlap: an unresolved select
    touches every key, a whole read all of them -- the static guard's rule
    for a bucket's own reads, 50.47), each e + 1. A self-read is the root's
    own LoopBreak (no level). Also records sig's leaf level (_W31_DLEAF,
    ledger 50.49 / 50.52 (2)): its driver's own (_W31_SG_LEAF) and a bucket
    read touching no key (an undriven element: a startpoint) at e + 1."""
    out = _W31_DT.get(sig)
    if out is not None:
        return out
    out = _W31_DT[sig] = []
    refs = _w31_refs(sig, gmap)
    leaf = _W31_SG_LEAF[sig]
    for t, e in refs:
        if t[0] == "[":
            keys = fo4_state._ARRAY_BASE_INDEX.get(t[1], ())
            hit = _w31_sg_overlap(t[1], t[2], keys)
            if not hit and e + 1 > leaf:
                leaf = e + 1
            for k in hit:
                if k != sig:
                    out.append((k, e + 1))
        elif t[0] != sig:
            out.append((t[0], e + t[1]))
    _W31_DLEAF[sig] = leaf
    return out


def _w31_dout(sig, gmap):
    """D_out's depth of `sig` (ledger 50.49): the levels of the deepest walk
    under sig's driver root -- the max of its own leaf level (_W31_DLEAF: a
    leaf driver over top inputs or constants counts its levels, ledger
    50.52 (2)) and, over its edges, levels + depth of the target; 0 with
    neither -- memoised per signal (_W31_DOUT), capped at
    _DELAY_MAX_DEPTH + 1 ('exceeds'); a signal that reaches a cycle of the
    dependency graph is 'exceeds' too. Iterative DFS: on a back edge every
    signal on the stack reaches the cycle. A structural estimate, never a
    delay walk."""
    dep = _W31_DOUT
    v = dep.get(sig)
    if v is not None:
        return v
    cap = fo4_state._DELAY_MAX_DEPTH + 1
    # frame: [signal, its edge iterator, best so far (from its leaf level),
    #         reaches a cycle, the levels of the edge its parent took to it]
    it = iter(_w31_dtargets(sig, gmap))
    stack = [[sig, it, min(max(_W31_DLEAF[sig], 0), cap), False, 0]]
    on = {sig}
    while stack:
        fr = stack[-1]
        pushed = False
        if fr[2] < cap and not fr[3]:
            for t, lv in fr[1]:
                v = dep.get(t)
                if v is not None:
                    if lv + v > fr[2]:
                        fr[2] = min(lv + v, cap)
                        if fr[2] >= cap:
                            break
                elif t in on:
                    for f in stack:
                        f[3] = True
                    break
                elif t in gmap:
                    on.add(t)
                    it = iter(_w31_dtargets(t, gmap))
                    stack.append([t, it, min(max(_W31_DLEAF[t], 0), cap),
                                  False, lv])
                    pushed = True
                    break
        if pushed:
            continue
        stack.pop()
        on.discard(fr[0])
        v = dep[fr[0]] = cap if fr[3] else fr[2]
        _W31_DOUT_STAT[1] += 1
        if stack:
            par = stack[-1]
            par[2] = min(max(par[2], fr[4] + v), cap)
    return dep[sig]


def _w31_r2_static(gmap):
    """_W31_R2_WD for the frozen map (the R2 census, see the block
    comment)."""
    cap = fo4_state._DELAY_MAX_DEPTH + 1
    _r2_sel_cache = {}
    _r2_dag_cache = {}
    _r2_refs_cache = {}

    def refs(sig):
        r = _r2_refs_cache.get(sig)
        if r is None:
            r = _w31_refs(sig, gmap, _sel_cache=_r2_sel_cache, _dag_cache=_r2_dag_cache)
            _r2_refs_cache[sig] = r
        return r

    for pfx in sorted(fo4_state._ARRAY_BASE_INDEX):
        keys = fo4_state._ARRAY_BASE_INDEX[pfx]
        if len(keys) < 2 or not any(_w31_seed_split(pfx, k)[1] for k in keys):
            continue            # R2 would narrow no root of this array
        bset = set(keys)
        reach = {}              # non-B signal -> {B key: levels from its root}
        state = {}              # 1 = on the DFS stack, 2 = done

        def targets(sig):
            """(B key, levels) and (non-B signal, levels to its root) a
            signal's driver reaches in one hop."""
            for t, e in refs(sig):
                if t[0] == "[":
                    hit = (_w31_sg_overlap(t[1], t[2], keys) if t[1] == pfx
                           else fo4_state._ARRAY_BASE_INDEX.get(t[1], ()))
                    for k in hit:
                        yield k, e + 1
                else:
                    yield t[0], e + t[1]

        def reach_of(sig):
            """{B key: max levels} from `sig`'s driver root through non-B
            signals (iterative two-phase post-order DFS; a signal still on
            the stack is a cut, as the walk's revisit LoopBreak)."""
            todo = [(sig, False)]
            while todo:
                cur, done = todo.pop()
                if done:
                    a = {}
                    for t, lv in targets(cur):
                        if t in bset:
                            if lv > a.get(t, -1):
                                a[t] = min(lv, cap)
                        elif t in reach:
                            for bk, bl in reach[t].items():
                                v = min(lv + bl, cap)
                                if v > a.get(bk, -1):
                                    a[bk] = v
                    reach[cur] = a
                    state[cur] = 2
                    continue
                if cur in reach or state.get(cur) == 1:
                    continue
                state[cur] = 1
                todo.append((cur, True))
                for t, _lv in targets(cur):
                    if (t not in bset and t in gmap and t not in reach
                            and state.get(t) != 1):
                        todo.append((t, False))
            return reach.get(sig, {})

        links = {}
        dmax = 0
        for k in sorted(keys):
            lk = {}
            for t, lv in targets(k):
                if t in bset:
                    if lv > lk.get(t, -1):
                        lk[t] = min(lv, cap)
                elif t in gmap:
                    for bk, bl in reach_of(t).items():
                        v = min(lv + bl, cap)
                        if v > lk.get(bk, -1):
                            lk[bk] = v
            lk.pop(k, None)
            links[k] = lk
            for v in lk.values():
                dmax = max(dmax, v - 2)
        # L: the longest chain of links (iterative DFS; a cycle is cut)
        lp, st = {}, {}
        for k0 in sorted(keys):
            if k0 in lp:
                continue
            stack = [(k0, iter(sorted(links[k0])))]
            st[k0] = 1
            best = {k0: 0}
            while stack:
                cur, it = stack[-1]
                pushed = False
                for t in it:
                    if t in lp:
                        best[cur] = max(best[cur], 1 + lp[t])
                    elif st.get(t) != 1:
                        st[t] = 1
                        best[t] = 0
                        stack.append((t, iter(sorted(links[t]))))
                        pushed = True
                        break
                if pushed:
                    continue
                stack.pop()
                st[cur] = 2
                lp[cur] = best[cur]
                if stack:
                    par = stack[-1][0]
                    best[par] = max(best[par], 1 + lp[cur])
        L = max(lp.values()) if lp else 0
        if not L:
            continue            # no sibling chain: withdrawing R2 changes nothing
        # D_out(B) (ledger 50.49): the deepest cone a chain element (a key
        # with a link, or one a link reaches) reads outside B -- its own
        # leaf level included (an input-only sub-expression, 50.52 (2))
        chain = {k for k in keys if links[k]}
        for lk in links.values():
            chain.update(lk)
        dout = 0
        _t0 = time.time()
        for k in sorted(chain):
            for t, lv in _w31_dtargets(k, gmap):
                if t not in bset:
                    dout = max(dout, min(lv + _w31_dout(t, gmap), cap))
            dout = max(dout, min(_W31_DLEAF[k], cap))
        _W31_DOUT_STAT[0] += time.time() - _t0
        _W31_R2_WD[pfx] = (L, dmax, dout, L * (2 + dmax) + dout)
    # the cones of item (d)'s covering writes (ledger 50.49): their
    # reference lists are resolved here, by this first scan, so D_out (the
    # third) builds none of its own
    todo = [k for pfx in sorted(_W31B) if _W31B[pfx][1] < 2
            for lst in _W31B[pfx][0].values() for _a, _b, k in lst]
    seen = set()
    while todo:
        sig = todo.pop()
        if sig not in seen:
            seen.add(sig)
            todo.extend(t for t, _lv in _w31_dtargets(sig, gmap)
                        if t not in seen and t in gmap)


def _w31_dguard_build(gmap):
    """_W31_DK for every key of every 1-D covering base (item (d), ledger
    50.49): its d_k and D_k, before the walk. The key's own leaf level
    (_W31_DLEAF, 50.52 (2)) counts as an operand with an empty cone."""
    cap = fo4_state._DELAY_MAX_DEPTH + 1
    _t0 = time.time()
    for pfx in sorted(_W31B):
        rows, dims = _W31B[pfx]
        if dims >= 2:
            continue
        for lst in rows.values():
            for _a, _b, k in lst:
                dk = Dk = 0
                for t, lv in _w31_dtargets(k, gmap):
                    dk = max(dk, lv - 2)
                    Dk = max(Dk, min(2 + _w31_dout(t, gmap), cap))
                if _W31_DLEAF[k] >= 0:
                    dk = max(dk, _W31_DLEAF[k] - 2)
                    Dk = max(Dk, 2)
                _W31_DK[k] = (dk, Dk)
    _W31_DOUT_STAT[0] += time.time() - _t0


def _w31_dskip(name, keys):
    """Item (d)'s static guard for one covered read (see _W31_DK): True =
    W > _DELAY_MAX_DEPTH, the read takes today's non-covering route (named
    in _DIAG_W31["dskip_sites"] the first time it is met)."""
    r = _W31_DREAD.get(name)
    if r is None:
        d = max(_W31_DK[k][0] for k in keys)
        D = max(_W31_DK[k][1] for k in keys)
        W = 2 + d + D
        r = _W31_DREAD[name] = W > fo4_state._DELAY_MAX_DEPTH
        if r:
            fo4_state._DIAG_W31["dskip_sites"][name] = (d, D, W)
    return r


def _w31_seed_split(prefix, root):
    """The root seed R2 would give `root` (the R2 census's eligibility test,
    ledger 50.57): (the keys of `root`'s bucket that are NOT provably
    distinct from it, whether any key was left off).
    Same answer as _provably_distinct_elems over every pair, without the
    pairwise loop for a bucket of point selects of one shape."""
    ix = _W31_SEEDIX.get(prefix)
    keys = fo4_state._ARRAY_BASE_INDEX.get(prefix, ())
    if ix is None:
        nonlit, by, shape = [], {}, None
        for k in keys:
            sg = _w31_sig(k)
            if sg is None:
                nonlit.append(k)
                continue
            toks = _W31_SIGTOK.findall(sg)
            sh = tuple(p if p else None for p, r in toks)
            if by is not None and (any(':' in r for p, r in toks if not p)
                                   or (shape is not None and sh != shape)):
                by = None
            elif by is not None:
                shape = sh
                by.setdefault(sg, []).append(k)
        ix = _W31_SEEDIX[prefix] = (frozenset(keys), tuple(nonlit), by)
    bucket, nonlit, by = ix
    rs = _w31_sig(root)
    if rs is None:
        return keys, False
    if by is not None and rs in by:
        seed = list(nonlit) + by[rs]
        return seed, len(seed) < len(keys)
    seed = [k for k in keys if k == root or not _provably_distinct_elems(k, root)]
    return seed, len(seed) < len(keys)


def _literal_elem_sig(key):
    """The canonical all-literal selector signature of a key (`x[1-1]` ->
    `x[0]`, `v[2:2]` -> `v[2]`, `s.f[3-2]` -> `s.f[1]`), or None for
    anything not provably literal: no bracket, a nested or symbolic select,
    a based literal, a negative index, an indexed part-select."""
    if not key or '[' not in key:
        return None
    br = key.find('[')
    out, i, n = [key[:br]], br, len(key)
    while i < n:
        c = key[i]
        if c == '[':
            j = key.find(']', i)
            if j < 0:
                return None
            t = key[i + 1:j]
            if '[' in t or '+:' in t or '-:' in t:
                return None
            if ':' in t:
                h, _, l = t.partition(':')
                h, l = delay_width._fold_literal_int(h), delay_width._fold_literal_int(l)
                if h is None or l is None:
                    return None
                out.append('[%s]' % h if h == l else '[%s:%s]' % (h, l))
            else:
                v = delay_width._fold_literal_int(t)
                if v is None:
                    return None
                out.append('[%s]' % v)
            i = j + 1
        elif c == '.':
            j = i + 1
            while j < n and key[j] not in '[.':
                j += 1
            out.append(key[i:j])
            i = j
        else:
            return None
    return ''.join(out)


def _w31_sig(key):
    s = _W31_SIG.get(key, _W30_MISS)
    if s is _W30_MISS:
        s = _W31_SIG[key] = _literal_elem_sig(key)
    return s


def _provably_distinct_elems(a, b):
    """True only when keys `a` and `b` are provably DIFFERENT elements: both
    all-literal, the same path, and some selector pair (at the same depth)
    provably disjoint. Aliases (`v[2]` / `v[2:2]`), containment (`r[0]` /
    `r[0][1]`, `arr[0]` / `arr[0].f`), overlap (`v[1:0]` / `v[0]`) and any
    symbolic spelling are NOT -- the blocking must stand there."""
    sa, sb = _w31_sig(a), _w31_sig(b)
    if sa is None or sb is None:
        return False
    ta, tb = _W31_SIGTOK.findall(sa), _W31_SIGTOK.findall(sb)
    for (pa, ra), (pb, rb) in zip(ta, tb):
        if pa or pb:
            if pa != pb:
                return False
            continue
        la, _, ha = ra.partition(':')
        lb, _, hb = rb.partition(':')
        a0, a1 = sorted((int(la), int(ha or la)))
        b0, b1 = sorted((int(lb), int(hb or lb)))
        if a1 < b0 or b1 < a0:
            return True
    return False


_W31_SIGTOK = re.compile(r"([^\[\]]+)|\[([^\]]*)\]")


# Item (a)'s enumerations (and (c)'s rung entry and ancestor markers) live in
# these helpers, NOT in the walk functions that call them: W31 adds no local
# to _calculate_tree_delay_impl, _w4_walk_signal or _aggregate_elem_max,
# whose frames sit tens to hundreds deep on the recursion stack (measured:
# nine extra locals in the impl and one in _w4_walk_signal, with no other
# change, added +2.15 % instructions and +1.07M page reclaims on deep-recursion benchmarks --
# the interpreter's frame stack re-crossing its chunk boundaries).
def _w31_uncap(n_struct):
    """Item (a): walk every element of an enumeration over `n_struct` map
    elements (structural guard; False = today's cap)."""
    return _W31_A_ON and n_struct <= _W31_UNCAP_MAX


# Item (c)'s ancestor markers pushed by _w4_walk_signal: the marker added
# for each eligible key walked, or None where it was already on the stack.
_W31B_MSTACK = fo4_state.external_state_var("delay_w31", "_W31B_MSTACK", list, "clear_per_run", "transient_scaffold", "delay_walk")


def _w31b_enter(name, ctx):
    m = _W31B_ANC + name
    if set.__contains__(ctx.current_path, m):
        _W31B_MSTACK.append(None)
    else:
        ctx.current_path.add(m)
        _W31B_MSTACK.append(m)


def _w31b_exit(ctx):
    m = _W31B_MSTACK.pop()
    if m is not None:
        ctx.current_path.discard(m)


def _w31b_unmarked(keys, current_path):
    """An enumeration of an eligible base's bucket skips the keys whose
    ancestor marker is on the stack: the covering rung walks a key unpushed
    (its marker instead), and today's enumeration skips the keys on the
    path -- an ancestor is skipped the same way (one lap round a cycle)."""
    return [k for k in keys if (_W31B_ANC + k) not in current_path]


def _w31_groups(tail):
    """'[a][b:c]...' -> ['a', 'b:c', ...] (balanced brackets: a nested
    select stays inside its group's text), None if `tail` is not exactly a
    run of bracket groups."""
    out, i, n = [], 0, len(tail)
    while i < n:
        if tail[i] != '[':
            return None
        depth, j = 0, i
        while j < n:
            if tail[j] == '[':
                depth += 1
            elif tail[j] == ']':
                depth -= 1
                if depth == 0:
                    break
            j += 1
        if j >= n:
            return None
        out.append(tail[i + 1:j])
        i = j + 1
    return out


# W31 constant evaluator (item (b)'s generate-scope localparams, ast_extract;
# item (a)'s read bounds, _w31_int): $clog2, **, SV truncating / and %,
# shifts, comparisons, ternary -- never a guess.
def _w31_int(txt, pm):
    """The value of a select expression: literal + - * arithmetic
    (_fold_literal_int), else _w31_ceval (/ % ** $clog2 >> ...) with the
    identifiers from the instance's elaborated parameters `pm` (_w31_pm: a
    dotted name by its last component); None when anything does not
    resolve -- never a guess."""
    t = txt.strip()
    v = delay_width._fold_literal_int(t)
    if v is not None:
        return int(v)
    return _w31_ceval(t, pm)


def _w31_range(txt, pm):
    """(lo, hi) of one select (N, h:l, a+:w, a-:w), None if not resolved."""
    if '::' in txt or '?' in txt:
        return None
    for sep in ("+:", "-:"):
        if sep in txt:
            a, _, w = txt.partition(sep)
            a, w = _w31_int(a, pm), _w31_int(w, pm)
            if a is None or w is None or w < 1:
                return None
            return (a, a + w - 1) if sep == "+:" else (a - w + 1, a)
    if ':' in txt:
        h, _, l = txt.partition(':')
        h, l = _w31_int(h, pm), _w31_int(l, pm)
        if h is None or l is None:
            return None
        return (min(h, l), max(h, l))
    v = _w31_int(txt, pm)
    return None if v is None else (v, v)


# Item (c), D-SLICEKEY2D (ledger 50.40 (c), 50.41 decision 5). A 2-D packed
# array's writes are registered under their literal spellings only
# (stage_out[1][0+:1]); a read whose slice differs (a +:2w read over two +:w
# writes, a 1-bit read of a whole-row write) matches no key, and today only
# the whole-bucket Bug-3b rung -- under the sibling blocks -- can reach it
# (it truncates). The COVERING-WRITE rung, placed just before Bug-3b,
# resolves such a read of an ELIGIBLE base (every key all-literal: D >= 2
# bracket groups, or D-1 for a whole-row write, never both in one row, the
# slices of a row pairwise disjoint) to the writes of its row that overlap
# its bits: each walked even when a sibling block holds it, except one whose
# ANCESTOR marker is on the stack (its own RHS is being walked: a real
# cycle; marker pushed by _w4_walk_signal and cli's root seed). G1 FLOOR,
# at the OUTERMOST rung only (the floor never feeds the cover chain: a read
# met inside a covering walk -- the marker _W31B_INM on the stack, a DepSet
# test -- bills its cover as is): today's resolution of the same read is
# walked too, with the rung off (the marker _W31B_OFFM on the stack -- a
# DepSet test, so the memo keeps the contexts apart) and its truncations
# NOT booked (_W31C_MUTE); the read bills the cover only where it is
# strictly above that floor (tagged "<W31-SLICE2D>"), or below it over a
# false cut (P-4), else today's result byte for byte. Hot path: one dict
# truth test per rung visit and one set truth test per walk while no base is
# eligible (the index is built only for buckets holding a 2-group key).
_W31B = fo4_state.external_state_var("delay_w31", "_W31B", dict, "clear_per_run", "transient_scaffold", "delay_walk")           # 'base[' -> {row tuple: [(lo, hi, key), ...]}, D


_W31B_KEYS = fo4_state.external_state_var("delay_w31", "_W31B_KEYS", set, "clear_per_run", "shared_readonly", "delay_walk")   # every key of an eligible base


_W31B_ANC = "\x01w31anc:"


_HOLD_PAR_ACTIVE = "\x01holdpar:"


_W31B_OFFM = "\x01w31off"


_W31B_INM = "\x01w31in"


_W31C_MUTE = fo4_state.external_state_var("delay_w31", "_W31C_MUTE", lambda: [0], "clear_per_run", "transient_scaffold", "delay_walk")


def _w31b_build(gmap):
    """The eligible bases of the frozen map (see the block comment): D >= 2
    for item (c), D = 1 for item (d) -- a 1-D vector whose bare base is no
    key (a merged base is read through today's strip route)."""
    big = 1 << 30
    for pfx, keys in fo4_state._ARRAY_BASE_INDEX.items():
        cut = len(pfx) - 1
        two = any(k.find('][', cut) >= 0 for k in keys)
        if (not _W31_C_ON) if two else (not _W31_D_ON or pfx[:-1] in gmap):
            continue
        parsed = []
        for k in keys:
            g = _w31_groups(k[cut:])
            if not g:
                break
            parsed.append((k, g))
        else:
            dims = max(len(g) for _, g in parsed)
            rows = {}
            ok = dims >= 2 if two else dims == 1
            for k, g in parsed:
                if not ok:
                    break
                if len(g) == dims:
                    rw = [_w31_int(t, None) for t in g[:-1]]
                    rg = _w31_range(g[-1], None)
                    if rg is None or None in rw:
                        ok = False
                        break
                    rows.setdefault(tuple(rw), []).append((rg[0], rg[1], k))
                elif len(g) == dims - 1:
                    rw = [_w31_int(t, None) for t in g]
                    if None in rw:
                        ok = False
                        break
                    rows.setdefault(tuple(rw), []).append((0, big, k))
                else:
                    ok = False
            if ok:
                for lst in rows.values():
                    lst.sort()
                    if any(c <= b for (_a, b, _k), (c, _d, _k2)
                           in zip(lst, lst[1:])):
                        ok = False
                        break
            if ok:
                _W31B[pfx] = (rows, dims)
                _W31B_KEYS.update(keys)


def _w31b_cover(name):
    """(the covering writes of a read of an eligible base, in bit order, the
    base's D), or None: same group count as the base, literal row, a literal
    last select overlapping at least one write of that row."""
    br = name.find('[')
    if br < 0:
        return None
    ent = _W31B.get(name[:br + 1])
    if ent is None:
        return None
    rows, dims = ent
    g = _w31_groups(name[br:])
    if not g or len(g) != dims:
        return None
    rw = [_w31_int(t, None) for t in g[:-1]]
    rg = _w31_range(g[-1], None)
    if rg is None or None in rw:
        return None
    lst = rows.get(tuple(rw))
    if not lst:
        return None
    lo, hi = rg
    cov = [k for a, b, k in lst if a <= hi and b >= lo]
    if cov and sum(min(b, hi) - max(a, lo) + 1
                   for a, b, k in lst if a <= hi and b >= lo) < hi - lo + 1:
        fo4_state._DIAG_W31["slice2d_partial"].add(name)
    return (cov, dims) if cov else None


def _w31_false_cut(stage):
    """A chain's first stage is a false cut: a LoopBreak, or a startpoint
    whose name did not resolve (stop class TRUNCATION) -- never a real
    input port or flop Q."""
    op = stage.get("operator")
    return op == "LoopBreak" or (
        op == "Startpoint" and (stage.get("_stop") or {}).get("cls") == "TRUNCATION")


def _w31_sel_tail(name, base, node):
    """The bracket groups of a read `name` of `base`: the name's own, or --
    where the name printer dropped an expression ('?', 'func(...)') -- the
    read node's token text; None if neither is usable."""
    t = name[len(base):]
    if '?' not in t and '(...)' not in t:
        return t
    s = _syntax_text(node) if node is not None else ""
    return s[len(base):] if s.startswith(base + "[") else None


def _w31_in_range(name, base, indexed, enum_keys, node):
    """Item (a), RANGE-RESTRICTED enumeration (ledger 50.41 decision 2): the
    port-agg walk of a SELECT read of `base` walks today's first 32 elements
    (the G1 floor: max over a superset of today's walk) plus every later
    element not provably outside the read's selects -- the module's
    parameters evaluated in the read's index (_w31_pm: module scope only;
    _w31_ceval folds / % ** $clog2 >>), a key outside the range only when
    both selects resolve and are disjoint. A whole-vector read walks
    everything."""
    if '[' not in name:
        return enum_keys
    tail = _w31_sel_tail(name, base, node)
    if tail is None:
        return enum_keys
    out = _W31_OUTSIDE.get(base + tail)
    if out is None:
        out = frozenset()
        rg = _w31_groups(tail)
        if rg:
            pm = _w31_pm(base)
            rr = [_w31_range(g, pm) for g in rg]
            if any(r is not None for r in rr):
                o = []
                for k in indexed:
                    kg = _w31_groups(k[len(base):])
                    if not kg:
                        continue
                    for r, g in zip(rr, kg):
                        if r is None:
                            continue
                        kr = _w31_range(g, pm)
                        if kr is not None and (kr[1] < r[0] or kr[0] > r[1]):
                            o.append(k)
                            break
                out = frozenset(o)
        _W31_OUTSIDE[base + tail] = out
    if not out:
        return enum_keys
    return enum_keys[:32] + [k for k in enum_keys[32:] if k not in out]


_W31_PM = fo4_state.external_state_var("delay_w31", "_W31_PM", dict, "clear_per_run", "worker_private", "delay_walk")         # instance path -> _w31_pm's parameters (per run)


def _w31_pm(base):
    """The elaborated MODULE-scope parameters of `base`'s instance, minus
    every name a generate scope of its body declares as a parameter: a
    read's bracket identifier is printed module-prefixed whatever scope
    declared it, so a shadowing generate localparam must not be evaluated
    as the module parameter (it stays unresolved: the read walks every
    element). None if the instance body is unknown."""
    _ip_svc = delay_memo._ACTIVE_SERVICES[0].inst_params
    if ('.' not in base or _ip_svc is None
            or fo4_state._R3_ELABMAP[0] is None):
        return None
    ip = base.rsplit('.', 1)[0]
    if ip in _W31_PM:
        return _W31_PM[ip]
    em = fo4_state._R3_ELABMAP[0]
    body = em.get(ip)
    if body is None:
        body = fo4_state._PSIG_WIDTH_BODIES.get(ip)
    pm = None
    if body is not None:
        inst_p = _ip_svc(ip, em)
        if not inst_p:
            _W31_PM[ip] = {}
            return {}
        try:
            import pyslang.ast as _pa
            _sym_cls = _pa.Symbol
            _gb_cls = _pa.GenerateBlockSymbol
            _gba_cls = _pa.GenerateBlockArraySymbol
            _p_cls = _pa.ParameterSymbol
            _tp_cls = _pa.TypeParameterSymbol
        except Exception:
            _sym_cls = _gb_cls = _gba_cls = _p_cls = _tp_cls = None
        gen, stack = set(), [(m, False) for m in body]
        while stack:
            sym, ingen = stack.pop()
            tp = type(sym)
            if tp is _gb_cls:
                if not getattr(sym, "isUninstantiated", False):
                    stack.extend((m, True) for m in sym)
            elif tp is _gba_cls:
                if not getattr(sym, "isUninstantiated", False):
                    for _ge in sym.entries:
                        if not getattr(_ge, "isUninstantiated", False):
                            stack.extend((m, True) for m in _ge)
            elif tp is _p_cls or tp is _tp_cls:
                if ingen:
                    gen.add(str(sym.name))
            elif _sym_cls is None or not isinstance(sym, _sym_cls):
                k = str(getattr(sym, "kind", ""))
                if k.endswith(("GenerateBlock", "GenerateBlockArray")):
                    stack.extend((m, True) for m in sym)
                elif ingen and k.endswith("Parameter"):
                    gen.add(str(sym.name))
        pm = {n: v for n, v in inst_p.items() if n not in gen}
    _W31_PM[ip] = pm
    return pm


# Item (4), PORT SLICE (ledger 50.43 pre-ship, a DIRECTION CHANGE). A
# parent's slice read of a child port (`o[7:0]`, o wired to the child's
# `out`, `out = v`, v written per element) strips to the whole name and
# reaches Bug-3b's whole-bucket enumeration of v: since (a) uncapped it, the
# read billed the WHOLE child vector's worst element (the capped W31-off
# build did the same over its first 32 elements). The strip route now
# carries the slice through bare whole-name aliases only (PortCrossing /
# IdentifierName, at most 8 hops) to a 1-D bucket whose every key is one
# resolved element (literal, or the instance's parameters), every name of
# the chain declared with the same range: the read bills the worst
# of the slice's own elements (walked under Bug-3b's blocks; today's cap
# kept when (a) is off) wherever that is BELOW today's whole-name result --
# a fall, named 'port-slice' by [W31-COVER] -- else today's result byte for
# byte. LDE_W31_PS_OFF=1 restores today's route.
_W31_PS_CHAIN = fo4_state.external_state_var("delay_w31", "_W31_PS_CHAIN", dict, "clear_per_run", "worker_private", "delay_walk")   # strip base -> (bucket, {index: key}, decl range) | None


def _w31_decl_range(abs_name, inst_map):
    """(lower, upper) of a packed declaration from the elaborated scope,
    None when it does not resolve -- never a guess."""
    i = abs_name.rfind('.')
    if i < 0 or not inst_map or abs_name[:i] not in inst_map:
        return None
    try:
        sym = inst_map[abs_name[:i]].find(abs_name[i + 1:])
        r = getattr(getattr(sym, "type", None), "range", None)
        return None if r is None else (int(r.lower), int(r.upper))
    except Exception:
        return None


def _w31_ps_chain(base, gmap, inst_map):
    """The bucket a strip base aliases (see the block comment), cached."""
    if base in _W31_PS_CHAIN:
        return _W31_PS_CHAIN[base]
    out = None
    names, node = [base], gmap[base]
    for _ in range(8):
        cur = names[-1]
        if (fo4_state._ARRAY_BASE_INDEX.get(cur + "[", ())
                or cur in fo4_state._DOT_CHILD_BASES
                or fo4_state._STRUCT_MEMBER_CHILDREN.get(cur, ())
                or cur in fo4_state._OPTIONAL_WRITE_KEYS):
            break
        if node.get("kind") == "PortCrossing":
            node = node.get("expr") or {}
        if node.get("kind") != "IdentifierName":
            break
        nm = extract_single_name(node)
        if not nm or '[' in nm or nm in names:
            break
        names.append(nm)
        if nm in gmap:
            node = gmap[nm]
            continue
        idx, pm = {}, _w31_pm(nm)
        for key in fo4_state._ARRAY_BASE_INDEX.get(nm + "[", ()):
            g = _w31_groups(key[len(nm):])
            v = _w31_range(g[0], pm) if g and len(g) == 1 else None
            if v is None or v[0] != v[1] or v[0] in idx:
                idx = None
                break
            idx[v[0]] = key
        if idx:
            rg = {_w31_decl_range(n, inst_map) for n in names}
            if len(rg) == 1 and None not in rg:
                indexed = fo4_state._ARRAY_BASE_INDEX[nm + "["]
                out = (nm, idx, rg.pop(), names,
                       frozenset(names).union(indexed))
        break
    _W31_PS_CHAIN[base] = out
    return out


def _diag_record_outcome(outcome, name, ladder_cls=None,
                         global_signal_map=None, fold=""):
    """ITEM-2 (a)/(b): count what the walk actually DID at this leaf, as
    opposed to what the ladder heuristic guessed. 'truncation' is the only
    class that cuts a cone and therefore under-reports a total, so it also
    keeps a named roster (full name, scope, endpoint) for the LOUD line.
    W31(c): nothing is booked for a truncation inside the covering-write
    rung's floor sub-walk (_W31C_MUTE) -- it re-walks today's resolution
    only to compare against."""
    if _W31C_MUTE[0] and outcome == "truncation":
        return
    fo4_state._DIAG_MISS_OUTCOME[outcome] = \
        fo4_state._DIAG_MISS_OUTCOME.get(outcome, 0) + 1
    if outcome != "truncation":
        return
    _sub = ladder_cls or "?"
    if _sub == "OTHER" and global_signal_map is not None:
        _sub = delay_width._other_subclass(name, global_signal_map)
        fo4_state._DIAG_OTHER_SPLIT[_sub] = \
            fo4_state._DIAG_OTHER_SPLIT.get(_sub, 0) + 1
    _l = fo4_state._DIAG_TRUNC_LADDER
    _l[_sub] = _l.get(_sub, 0) + 1
    _nm = name or ""
    _scope = _nm.rsplit('.', 1)[0] if '.' in _nm else ""
    _sites = fo4_state._DIAG_TRUNC_SITES
    if len(_sites) < 40:
        _sites.append((_nm, _scope, fo4_state._CUR_ROOT[0], _sub))
    # W11 (opt-in): the FULL roster, uncapped and undeduped. Each record
    # carries the exact lookup string, its normalized form, the bracket-
    # stripped base, and the same-leaf keys that DO exist in the map --
    # i.e. the lookup-vs-registered-key diff, which is what identifies
    # the family. (Nothing here changes billing.)
    if fo4_state._MISS_DUMP is not None and global_signal_map is not None:
        _rec = delay_width._miss_dump_common(_nm, global_signal_map)
        # ITEM-1: `fold` names why the literal-fold rung did NOT rescue this
        # site (arrayrow / nohit / nofold), so the remaining name-form
        # families are sizeable straight out of the dump.
        _rec.update({"outcome": outcome, "ladder": ladder_cls or "",
                     "reason": _sub, "accepted_key": "", "fold": fold or ""})
        fo4_state._MISS_RECORDS.append(_rec)


_W30_KEY_RE = re.compile(r'^(.*)\[(\d+)\]$')


# op -> (label, per-level LD = op_fo4(op, 1), identity element)
_W30_OPS = fo4_state.external_state_var("delay_w31", "_W30_OPS", lambda: {"|": ("Or", 1.0, 0), "&": ("And", 1.0, 1), "^": ("Xor", 1.6, 0)}, "preserve_across_runs", "shared_readonly", "delay_walk")


_W30_MISS = object()


# The hook's inline pre-check reads fo4_state's two W-4b slots through
# these bindings (both lists are only ever mutated in place); _W30_PI holds
# the inner node the Parenthesized handler last reached from the RHS root
# (possibly stale -- the hook re-checks the exact identity before calling).
_W30_RR = fo4_state.external_state_var("delay_w31", "_W30_RR", lambda: fo4_state._W4_RHS_ROOT, "clear_per_run", "transient_scaffold", "delay_walk", alias=True)


_W30_LHS = fo4_state.external_state_var("delay_w31", "_W30_LHS", lambda: fo4_state._W4_LHS, "clear_per_run", "transient_scaffold", "delay_walk", alias=True)


_W30_PI = fo4_state.external_state_var("delay_w31", "_W30_PI", lambda: [None], "clear_per_run", "transient_scaffold", "delay_walk")


def _w30_bail(reason):
    fo4_state._DIAG_W30["bails"][reason] += 1
    return None


def _w30_unparen(n):
    """Pure parentheses off (the W-4b RHS-root identity precedent)."""
    for _ in range(8):
        if (isinstance(n, synth_ir.AST_NODE_TYPES) and n.get("kind") == "ParenthesizedExpression"
                and isinstance(n.get("expression"), synth_ir.AST_NODE_TYPES)):
            n = n["expression"]
        else:
            break
    return n


def _w30_unparen_n(n):
    """_w30_unparen, plus the layers stripped (each one is a recursion
    level today's Parenthesized handler spends) and the `__capped` sites of
    the nodes walked through, innermost first (the order today's wrappers
    stamp the result)."""
    p, tags = 0, []
    for _ in range(9):
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            if n.get("__capped"):
                tags.append(n["__capped"])
            if (p < 8 and n.get("kind") == "ParenthesizedExpression"
                    and isinstance(n.get("expression"), synth_ir.AST_NODE_TYPES)):
                n = n["expression"]
                p += 1
                continue
        break
    tags.reverse()
    return n, p, tuple(tags)


def _w30_opof(n):
    """The binary operator token of `n` ('' if `n` is not binary)."""
    if not isinstance(n, synth_ir.AST_NODE_TYPES) or not n.get("left") or not n.get("right"):
        return ""
    return get_text_safe(n.get("operatorToken", {})) or n.get("operator", "")


def _w30_is_self(o, base, kp):
    """`o` is literally base[kp]: one bit-select by a decimal literal (plain
    dict reads -- no hotspot-wrapped helper)."""
    if not isinstance(o, synth_ir.AST_NODE_TYPES) or o.get("kind") != "IdentifierSelectName":
        return False
    idt = o.get("identifier")
    if not isinstance(idt, dict) or idt.get("text") != base:
        return False
    sels = o.get("selectors")
    if not isinstance(sels, list) or len(sels) != 1:
        return False
    s0 = sels[0]
    if not isinstance(s0, dict) or s0.get("kind") != "ElementSelect":
        return False
    bs = s0.get("selector")
    if not isinstance(bs, dict) or bs.get("kind") != "BitSelect":
        return False
    ex = bs.get("expr")
    if not isinstance(ex, dict) or ex.get("kind") != "IntegerLiteralExpression":
        return False
    lit = ex.get("literal")
    return isinstance(lit, dict) and lit.get("text") == kp


def _w30_mentions(n, leaf):
    """Any identifier in `n` whose last dotted component is `leaf` (a local
    walk, like utils.mux_trace_idents: no pinned helper)."""
    stack = [n]
    seen = set()
    while stack:
        x = stack.pop()
        if isinstance(x, synth_ir.AST_NODE_TYPES):
            xid = id(x)
            if xid in seen:
                continue
            seen.add(xid)
            idt = x.get("identifier")
            if isinstance(idt, dict):
                t = idt.get("text", "")
                if isinstance(t, str) and t.rsplit(".", 1)[-1] == leaf:
                    return True
            stack.extend(v for v in x.values() if isinstance(v, synth_ir.AST_CONTAINER_TYPES))
        elif isinstance(x, list):
            xid = id(x)
            if xid in seen:
                continue
            seen.add(xid)
            stack.extend(v for v in x if isinstance(v, synth_ir.AST_CONTAINER_TYPES))
    return False


def _w30_link(node, op, base, k):
    """Pass 1, one element: `node` (parentheses off) as base[k-1] OP x with
    exactly the two operands today's walk bills (the & | flatten sees no
    third; ^ is never flattened) and a leaf x that does not read the base.
    Returns [self_node, leaf_node, next_key, leaf_canon, names, parens,
    rhs_tags, self_tag, inner_node] for a link (parens / rhs_tags filled by
    _w30_link_at), 'shape' for a root that reads base[k-1] in any other
    shape, None when no operand is base[k-1] (not a candidate)."""
    if _w30_opof(node) != op:
        return None
    l, r = node.get("left"), node.get("right")
    kp = str(k - 1)
    ls, rs = _w30_is_self(l, base, kp), _w30_is_self(r, base, kp)
    if ls == rs:
        return "shape" if ls else None
    sn, lf = (l, r) if ls else (r, l)
    if op != "^" and isinstance(lf, synth_ir.AST_NODE_TYPES) and (
            get_text_safe(lf.get("operatorToken", {}))
            or lf.get("operator", "")) == op:
        return "shape"
    if _w30_mentions(lf, base.rsplit(".", 1)[-1]):
        return "shape"
    return [sn, lf, "%s[%s]" % (base, kp), _canonical_ast(lf), None, 0, (),
            sn.get("__capped"), node]


def _w30_link_at(key, op, gmap):
    """Cached pass-1 link of map key `key` under `op` (None off the map)."""
    if key not in gmap:
        return None
    ck = (key, op)
    lk = fo4_state._W30_LINK_CACHE.get(ck, _W30_MISS)
    if lk is _W30_MISS:
        lk = None
        m = _W30_KEY_RE.match(key)
        if m:
            inner, parens, tags = _w30_unparen_n(gmap[key])
            lk = _w30_link(inner, op, m.group(1), int(m.group(2)))
            if isinstance(lk, list):
                lk[5], lk[6] = parens, tags
        fo4_state._W30_LINK_CACHE[ck] = lk
    return lk


def _w30_summary(key, op, gmap):
    """Pass-1 chain summary of link key `key`: (links down to the natural
    seed, every leaf pairwise distinct (canonical AST), the natural seed is
    the op's constant identity, {leaf canon: lowest index}). Built bottom-up
    once per key; a chain whose bottom key is not (yet) on the map while
    lazy sites can still splice is summarised but not cached."""
    cache = fo4_state._W30_CHAIN_CACHE
    path = []
    cur = key
    below = None
    provisional = False
    while True:
        below = cache.get((cur, op))
        if below is not None:
            break
        lk = _w30_link_at(cur, op, gmap)
        if not isinstance(lk, list):
            if (cur not in gmap and fo4_state._LAZY_SITES
                    and not fo4_state._LAZY_FROZEN[0]):
                provisional = True
            break
        path.append((cur, lk))
        cur = lk[2]
    if below is None:
        ident = (cur in gmap and _eval_const_int(_w30_unparen(gmap[cur]))
                 == _W30_OPS[op][2])
        below = (0, True, ident, {})
    nl, dupfree, ident, canons = below
    top = int(_W30_KEY_RE.match(key).group(2))
    out = below
    for i in range(len(path) - 1, -1, -1):
        ck, lk = path[i]
        idx = top - i
        nl += 1
        first = canons.get(lk[3])
        if first is None:
            canons[lk[3]] = idx
        elif first < idx:
            dupfree = False
        out = (nl, dupfree, ident, canons)
        if not provisional:
            cache[(ck, op)] = out
    return out


def _w30_names(lk):
    """(name, norm) of the element read by link `lk`, exactly as the
    identifier route spells them (cached in the link)."""
    nm = lk[4]
    if nm is None:
        name = extract_single_name(lk[0])
        norm = _normalize_brackets(name) if name and '[' in name else name
        nm = lk[4] = (name, norm)
    return nm


def _w30_pop(frame):
    """Pop a pass-2 element frame and merge it into the caller's, as the
    calculate_tree_delay wrapper does (a copy, never an alias)."""
    stack = fo4_state._TAINT_STACK
    if not stack or stack[-1] is not frame:
        return
    stack.pop()
    if stack:
        p = stack[-1]
        p[0] |= frame[0]
        p[1] |= frame[1]
        p[2] = p[2] or frame[2]
        p[3] = max(p[3], frame[3])


def _w30_agg_get(key, cp, depth):
    """(aggregate, E, N) stored for chain element `key`, or None: _memo_lookup's
    knob-off rule verbatim (E <= S, S disjoint from N, the depth-span
    refusal, taint restored, E and N merged into the current frame's TESTED)
    on fo4_state._W30_AGG_MEMOS, counting nothing. A hit also does the guard
    bookkeeping with the entry's own extent bound (as _w30x_hit does with a
    key's)."""
    entries = fo4_state._W30_AGG_MEMOS.get(key)
    if not entries:
        return None
    maxd = fo4_state._DELAY_MAX_DEPTH
    stack = fo4_state._TAINT_STACK
    for value, e_set, n_set, taint, span, xspan in entries:
        if e_set <= cp and cp.isdisjoint(n_set):
            if depth + span > maxd:
                continue
            if taint:
                fo4_state._CAPPED_TAINT.update(taint)
            if _W31_E_ON:
                _w31_tag(delay_memo._W30_MARK)
            if stack:
                f = stack[-1]
                if taint:
                    f[0] |= taint
                f[1] |= e_set
                f[1] |= n_set
            b = depth + xspan
            if b > maxd:
                fo4_state._W30_GUARD[0] = True
            if b > delay_memo._W30_HW[0]:
                delay_memo._W30_HW[0] = b
            return value, e_set, n_set
    return None


def _w30_agg_put(key, value, cp, depth, frame, own=None):
    """_memo_store's knob-off rule verbatim for one aggregate (refused on a
    depth truncation or an oversized TESTED, E/N by C-level set algebra,
    span from the frame, FIFO per-key cap), counting nothing. `own` = the
    root's own key, still on the stack when the hook stores its root (the
    identifier route stores after its discard): recorded as tested and
    kept in N, exactly as that route's entry has it. The entry also keeps
    an extent bound, as _memo_store_x records one: the terminal's
    high-water mark (raised to the frame's max_depth_seen) minus `depth`."""
    _taint, _tested, _trunc, _maxd = frame
    if own is not None:
        _tested = set(_tested)
        _tested.add(own)
    if _trunc or len(_tested) > delay_memo._O1_TESTED_CAP:
        return
    ft = frozenset(_tested)
    e_set = ft.intersection(cp)
    if own is not None:
        e_set = e_set.difference((own,))
    hw = delay_memo._W30_HW[0]
    if _maxd > hw:
        hw = delay_memo._W30_HW[0] = _maxd
    entry = (value, e_set, ft.difference(e_set), frozenset(_taint),
             _maxd - depth, hw - depth)
    lst = fo4_state._W30_AGG_MEMOS.get(key)
    if lst is None:
        fo4_state._W30_AGG_MEMOS[key] = [entry]
    else:
        lst.append(entry)
        if len(lst) > delay_memo._O1_MEMO_CAP:
            del lst[0]


def _w30_stamp(st, tag):
    """A wrapper's `__capped` stamp: the first stage, unless stamped."""
    if tag and st and not st[0].get("_capped"):
        return [dict(st[0], _capped=tag)] + list(st[1:])
    return st


def _w30_opnd(st, name, tag):
    """An element's RHS result as the element above reads it: the
    identifier route's retag to the read spelling, then the read node's own
    wrapper stamp."""
    return _w30_stamp(delay_width._with_signal(st, name), tag)


def _w30_width_diag(op, width, l_w, r_w, node, sig):
    """The generic binary path's [WIDTH-DIAG] capture (first 5 binary-op
    widths > 64), as today's walk runs it for one element."""
    def _probe_shape(n):
        if not isinstance(n, synth_ir.AST_NODE_TYPES): return None
        names = extract_signals(n) if 'extract_signals' in globals() else []
        return {
            "kind": n.get("kind"),
            "left_kind": (n.get("left") or {}).get("kind") if isinstance(n.get("left"), synth_ir.AST_NODE_TYPES) else None,
            "right_kind": (n.get("right") or {}).get("kind") if isinstance(n.get("right"), synth_ir.AST_NODE_TYPES) else None,
            "names": names[:2],
        }
    fo4_state._WIDTH_DIAG["samples"].append({
        "op": op,
        "width": width,
        "l_w": l_w, "r_w": r_w,
        "left":  _probe_shape(node.get("left")),
        "right": _probe_shape(node.get("right")),
        "sig": sig.render()[:80],
    })
    fo4_state._WIDTH_DIAG["hits"] += 1


def _w30_step(op, node, sn, o, x, gmap, inst_map):
    """Today's 2-operand gate for one chain element `node` (parentheses
    off; `sn` its operand reading the element below), applied to the
    operand chains o = (delay, stages, const-only) of the element below and
    x = (delay, stages) of its leaf. Built exactly as today's walk builds
    it -- for & | the flatten path (operands in order, the all-const fold,
    the first strict worst, max(0, .), op_fo4 at _node_width(node), a plain
    label, _sig_tree), for ^ the generic path (the all-const fold, the
    operand-width ladder, [WIDTH-DIAG], `l_d >= r_d`, _sig_binary). Returns
    (delay, stages, const-only, width or None)."""
    left, right = node.get("left"), node.get("right")
    xc = delay_memo._is_const_only(x[1])
    if left is sn:
        l, r, lc, rc = o, x, o[2], xc
    else:
        l, r, lc, rc = x, o, xc, o[2]
    if op != "^":
        if lc and rc:
            return (0.0, [_make_stage(0.0, "Const/Param",
                                      signal=f"[const-{op}-tree]")], True, None)
        worst_d, worst_st = -1.0, []
        for d, st in ((l[0], l[1]), (r[0], r[1])):
            if d > worst_d:
                worst_d, worst_st = d, st
        worst_d = max(0.0, worst_d)
        width = delay_width._node_width(node, gmap, inst_map)
        layer_delay = max(1, _log2_ceil(2)) * delay_memo.op_fo4(op, width)
        out = list(worst_st) if worst_st else [_make_stage(0.0, "Empty", signal="[empty tree]")]
        out.append(_make_stage(layer_delay, delay_width._op_label(op), bit_width=width,
                               signal=LazySignal(delay_width._sig_tree, [left, right], op)))
        return (worst_d + layer_delay, out, False, width)
    sig = LazySignal(delay_width._sig_binary, left, right, op)
    if lc and rc:
        return (0.0, [_make_stage(0.0, "Const/Param", signal=sig)], True, None)
    l_const = lc or delay_width._w19_is_enum_const(left)
    r_const = rc or delay_width._w19_is_enum_const(right)
    l_w = delay_width._node_width(left, gmap, inst_map) if not l_const else 0
    r_w = delay_width._node_width(right, gmap, inst_map) if not r_const else 0
    if l_w > 0 and r_w > 0:
        width = max(l_w, r_w)
    elif l_w > 0:
        width = l_w
    elif r_w > 0:
        width = r_w
    else:
        width = delay_width._node_width(node, gmap, inst_map)
    if width > 64 and fo4_state._WIDTH_DIAG["hits"] < 5:
        _w30_width_diag(op, width, l_w, r_w, node, sig)
    op_delay = delay_memo.op_fo4(op, width)
    out = list(l[1]) if l[0] >= r[0] else list(r[1])
    out.append(_make_stage(op_delay, delay_width._op_label(op), bit_width=width, signal=sig))
    return (max(l[0], r[0]) + op_delay, out, False, width)


def _w30_sig(cons, op):
    """`(seed op x1 op ... op xk)`: the Prefix stage's leaves, bottom-up."""
    ops = []
    while cons is not None:
        ops.append(cons[0])
        cons = cons[1]
    ops.reverse()
    return delay_width._sig_tree(ops, op)
