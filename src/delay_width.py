"""Move-only split from src/delay_calc.py (Wave A1a)."""

import re
import ast as _pyast
import time
import logging
import fo4_state
import synth_ir
import delay_memo
from types import MappingProxyType
from comb_models import _eval_safe_const_int
from const_eval import (
    _eval_const_int, _extract_sys_name, _r3_eval, _r3_expr_text, _unwrap_prop_seq_expr,
    contains_unsized_fill_one, eval_safe_unsigned_leaf_int, is_safe_zero_leaf,
)
from type_algebra import Signedness, infer_signedness
from utils import (
    _normalize_brackets, extract_signals, extract_single_name, get_node_name, get_text_safe,
    strip_top_level_brackets,
)

_LIT_ONLY_RE = re.compile(r"^[\s0-9+\-*()]+$")


def _fold_literal_int(txt):
    """ITEM-1 (i) (ruled 2026-08-11): the VALUE of a bracket expression
    whose every operand is an INTEGER LITERAL, as a decimal string, or
    None. Anything symbolic (`WCnt-1`, `mod.N-1`, a based literal `2'd1`)
    returns None -- the deliberate preservation of SYMBOLIC arithmetic is
    untouched. `/` and `%` are refused on purpose: SV integer division and
    Python's disagree on negative operands, and the family in evidence
    needs only `+ - *`. Negative results are refused (no registered key
    has a negative index)."""
    if not txt:
        return None
    t = txt.strip()
    if not _LIT_ONLY_RE.match(t) or not any(c.isdigit() for c in t):
        return None
    if t.isdigit():
        # Fast path: a plain decimal index is by far the commonest bracket
        # content, and it needs no parse at all.
        return str(int(t))
    try:
        tree = _pyast.parse(t, mode="eval")
    except (SyntaxError, ValueError, MemoryError, RecursionError):
        return None

    def _ev(n):
        if isinstance(n, _pyast.Expression):
            return _ev(n.body)
        if isinstance(n, _pyast.Constant):
            return n.value if (isinstance(n.value, int)
                               and not isinstance(n.value, bool)) else None
        if isinstance(n, _pyast.UnaryOp) and isinstance(
                n.op, (_pyast.UAdd, _pyast.USub)):
            v = _ev(n.operand)
            if v is None:
                return None
            return v if isinstance(n.op, _pyast.UAdd) else -v
        if isinstance(n, _pyast.BinOp) and isinstance(
                n.op, (_pyast.Add, _pyast.Sub, _pyast.Mult)):
            a, b = _ev(n.left), _ev(n.right)
            if a is None or b is None:
                return None
            if isinstance(n.op, _pyast.Add):
                return a + b
            return a - b if isinstance(n.op, _pyast.Sub) else a * b
        return None

    v = _ev(tree)
    if v is None or v < 0:
        return None
    return str(v)


def _agg_sig(key):
    """W15 sizing instrument: the fully-folded LITERAL selector signature of
    a map key, or None if ANY part of the selector chain is not decidable.

    Built on _fold_brackets (below) DELIBERATELY: that helper already applies
    the `[N:N] -> [N]` collapse whose absence was S1 -- the round-2 defect
    where two functions in one file disagreed about the same normalisation.
    Reusing it sidesteps S1 rather than re-deriving it.

    None is returned for: nested selectors (`acc[idx[0]]` -- the round-1
    hole), symbolic indices, based literals, indexed part-selects. All of
    those land in the UNDECIDABLE bucket, which is the default."""
    if not key:
        return None
    _c = fo4_state._AGG_SIG_CACHE
    if key in _c:
        return _c[key]
    if '[' not in key:
        _c[key] = key
        return key
    _d = 0
    for _ch in key:                     # any nesting at all is undecidable
        if _ch == '[':
            _d += 1
            if _d > 1:
                _c[key] = None
                return None
        elif _ch == ']':
            _d -= 1
    out = _fold_brackets(key)
    for _m in fo4_state._BRACKET_RE.finditer(out):
        _t = _m.group(1).strip()
        if not re.fullmatch(r"\d+(?::\d+)?", _t):
            out = None                  # symbolic / +: / based literal / ...
            break
    _c[key] = out
    return out


def _agg_tokens(sig):
    """(literal-text, (lo, hi)) pairs for a folded signature, or None."""
    if sig is None:
        return None
    toks, pos = [], 0
    for _m in fo4_state._BRACKET_RE.finditer(sig):
        _t = _m.group(1).strip()
        if ':' in _t:
            _a, _, _b = _t.partition(':')
            _lo, _hi = int(_a), int(_b)
            if _lo > _hi:
                _lo, _hi = _hi, _lo
        else:
            _lo = _hi = int(_t)
        toks.append((sig[pos:_m.start()], (_lo, _hi)))
        pos = _m.end()
    return toks, sig[pos:]


def _fold_brackets(name):
    """ITEM-1 (i)+(ii): fold ALL-LITERAL bracket arithmetic and collapse a
    single-bit part-select to a bit-select. `tgt_sel[0][1-1:0]` -> `[0:0]`
    -> `[0]`, which is the form the design actually REGISTERS. `+:` / `-:`
    indexed part-selects are never touched (their two halves are a base and
    a WIDTH, not two endpoints). Pure string transform -- no map access, no
    acceptance decision; the caller does both.

    PRECISION (adversarial review): rung (i) never evaluates a symbolic
    operand -- that is the W12-A family and stays verbatim. Rung (ii) is
    orthogonal to symbol-vs-literal and DOES apply to a symbolic endpoint
    pair: `[n:n]` -> `[n]`. That is deliberate and value-preserving (a
    part-select whose two endpoints are the SAME expression selects exactly
    the bit that the bit-select selects); the collapse fires only on
    TEXTUAL equality of the two sides, so `[n:m]` with n and m spelled
    differently is left alone even if they happen to be equal."""
    if not name or '[' not in name:
        return name

    def _item(p):
        p = p.strip()
        if '+:' in p or '-:' in p:
            return p                       # indexed part-select: leave alone
        if ':' in p:
            _l, _sep, _r = p.partition(':')
            if ':' in _r:
                return p                   # not a 2-part range: leave alone
            _lf = _fold_literal_int(_l)
            _rf = _fold_literal_int(_r)
            _l2 = _lf if _lf is not None else _l.strip()
            _r2 = _rf if _rf is not None else _r.strip()
            if _l2 == _r2:
                return _l2                 # (ii) [N:N] -> [N]
            return _l2 + ':' + _r2
        _f = _fold_literal_int(p)
        return _f if _f is not None else p

    def _repl(m):
        return '[' + ','.join(_item(x) for x in m.group(1).split(',')) + ']'

    return fo4_state._BRACKET_RE.sub(_repl, name)


def _strip_trailing_bracket_group(s):
    """Strip the final balanced `[...]` group from `s`, or return None."""
    if not s or not s.endswith(']'):
        return None
    depth = 0
    for idx in range(len(s) - 1, -1, -1):
        ch = s[idx]
        if ch == ']':
            depth += 1
        elif ch == '[':
            depth -= 1
            if depth == 0:
                return s[:idx] if idx > 0 else None
    return None


def _miss_rescue_nameform(name, global_signal_map):
    """ITEM-1 (ruled 2026-08-11): the 122 were NAME-FORM misses on COMPOSED
    instances -- the design registers `tgt_sel[0][0]` while the reader's
    text is `tgt_sel[0][1-1:0]`. Returns (key, status):
      'hit'      -- the folded name IS a registered key: rescued, walk it.
      'arrayrow' -- the folded name is a ROW of a registered array (only
                    `<cand>[...]` keys exist, e.g. `tgt_sel[1-1]` over
                    `tgt_sel[0][*]`). Row semantics is a SEPARATE question
                    per the ruling: counted named, never guessed (M4-P1b).
      'ambiguous'-- the raw and bracket-normalized forms fold to two
                    DIFFERENT registered keys; picking one is a guess.
      'nohit'    -- folded, nothing matches.
      'nofold'   -- nothing to fold.
    Membership in the map is the only acceptance test; nothing is ever
    fabricated, and a non-'hit' status keeps the pre-wave behaviour."""
    if not name or '[' not in name:
        return (None, "nofold")
    _skip = {name}
    _norm = _normalize_brackets(name)
    _skip.add(_norm)
    _cands = []
    for _n in (name, _norm):
        _f = _fold_brackets(_n)
        if _f and _f not in _skip and _f not in _cands:
            _cands.append(_f)
    if not _cands:
        return (None, "nofold")
    # "unique exact hit" taken literally: the raw name and its
    # bracket-normalized form can fold to two DIFFERENT registered keys, and
    # picking one of those would be a guess.
    _hits = [_c for _c in _cands if _c in global_signal_map]
    if len(_hits) > 1:
        return (None, "ambiguous")
    if _hits:
        return (_hits[0], "hit")
    _rows = fo4_state._MAP_ROW_PARENTS[0]
    if _rows is None:
        _rows = {k.rsplit('[', 1)[0] for k in global_signal_map if '[' in k}
        fo4_state._MAP_ROW_PARENTS[0] = _rows
    for _c in _cands:
        if _c in _rows:
            return (None, "arrayrow")
    return (None, "nohit")


def _miss_rescue_nx(name, global_signal_map):
    """W12-B (ruled): the Q side of a STRUCT-typed flop carries no key of
    its own -- only `<base>_nx.<field>` is registered -- so the walk could
    not recognise a legitimate flop-Q boundary and truncated instead of
    billing the FF launch. `<base>_nx<rest>` EXISTING is the proof that
    `<base><rest>` is that boundary, exactly as the `_dpin` rung already
    treats its own suffix. Returns the proving key or None. Membership in
    the map is the guard: nothing is fabricated."""
    if not name:
        return None
    # ADVERSARIAL-REVIEW FIX (confirmed defect): a `_nx` sibling is a
    # NAMING CONVENTION, not evidence of a register. Reviewer's repro: a
    # design with NO always_ff anywhere, `assign a_nx = b ^ 4'h5` and a
    # top input `a`, billed a fabricated 2.0 FF launch on `a`; and on the
    # standard `cur_q <= cur_nx` pair the heuristic fired on the COMB
    # `cur` while missing the genuine Q. So require STRUCTURAL proof of
    # flop-ness first -- _p1_is_ff_q resolves a real `_dpin` key through
    # the same probe ladder the QPIN classifier uses. The `_nx` key then
    # only says WHICH register; it never decides THAT it is one.
    if not _p1_is_ff_q(name, global_signal_map):
        return None
    _segs = name.split('.')
    # Longest prefix first so the innermost register wins. The bracket
    # split must be taken on the LAST SEGMENT of the head (the reviewer
    # found that splitting the whole head at its first bracket collapsed
    # every iteration onto the same outermost candidate, which is the one
    # the comment warns against).
    for _i in range(len(_segs), 0, -1):
        _head = '.'.join(_segs[:_i])
        _rest = name[len(_head):]
        _last = _segs[_i - 1]
        _lbase = _last.split('[', 1)[0]
        _lsel = _last[len(_lbase):]
        _cand = ('.'.join(_segs[:_i - 1] + [_lbase + "_nx" + _lsel])
                 + _rest)
        if _cand != name and _cand in global_signal_map:
            return _cand
    return None


def _miss_rescue_symbolic(name, global_signal_map):
    """W12-A (ruled, conservative): a loop body reads `x[n-1]` while the
    registration for the same array carries the UNDECREMENTED SYMBOLIC
    form `x[n]` (n is a loop variable with no single value, so this is
    NOT a folding problem). Strip the arithmetic off each bracket down to
    its leading identifier and accept the result ONLY if that exact key
    exists. A bracket with no leading identifier (a literal index) is
    left alone; zero matches keep the current behaviour. Returns the key
    or None -- never a fabricated one."""
    if not name or '[' not in name:
        return None
    import re as _re

    def _strip(m):
        # ADVERSARIAL-REVIEW FIX: the first cut took "the leading
        # identifier", which also rewrote x[n+1] (a FORWARD reference),
        # x[a+b], x[i*2], x[s.f], x[n?1:2] and x[HI:LO] (a part-select
        # turned into a bit-select) -- all of them a different bit or a
        # different element. Restrict to the RULED shape and nothing
        # else: an identifier minus a LITERAL offset, optionally with a
        # `:0` tail (`[n-1]`, `[w-1]`, `[g_idx-1:0]`).
        _txt = m.group(1)
        _m = _re.fullmatch(r"\s*([A-Za-z_]\w*)\s*-\s*\d+\s*(?::\s*0\s*)?",
                           _txt)
        if not _m:
            return '[' + _txt + ']'
        return '[' + _m.group(1) + ']'
    _cand = fo4_state._BRACKET_RE.sub(_strip, name)
    if _cand != name and _cand in global_signal_map:
        return _cand
    return None


def _other_subclass(name, global_signal_map):
    """ITEM-2 (c): name the old catch-all OTHER bucket. An unnamed class is
    the same silent-skip pattern the project keeps removing, so every miss
    that lands there is split by two cheap, decidable facts: does ANY key
    in the map carry this leaf (prefix/scope drift -- actionable), and is
    the reference hierarchical or bare. The leaf index is built ONCE per
    run (the per-miss alternative is an O(map) scan)."""
    idx = fo4_state._MAP_LEAF_INDEX[0]
    if idx is None:
        idx = {k.rsplit('.', 1)[-1].split('[')[0] for k in global_signal_map}
        fo4_state._MAP_LEAF_INDEX[0] = idx
    leaf = (name or "").rsplit('.', 1)[-1].split('[')[0]
    where = "leaf-elsewhere" if leaf in idx else "leaf-absent"
    shape = "hier" if "." in (name or "") else "bare"
    return f"other-{where}-{shape}"


def _miss_dump_common(name, global_signal_map):
    """Shared record skeleton for the LDE_MISS_DUMP roster. One shape for
    every outcome so the JSONL stays uniform for downstream tooling."""
    _nm = name or ""
    _norm = _normalize_brackets(_nm) if '[' in _nm else _nm
    _base = _nm.split('[', 1)[0]
    _leaf = _base.rsplit('.', 1)[-1]
    _near = []
    for _k in global_signal_map:
        if _k.rsplit('.', 1)[-1].split('[')[0] == _leaf:
            _near.append(_k)
            if len(_near) >= 8:
                break
    return {
        "name": _nm,
        "normalized": _norm,
        "base": _base,
        "leaf": _leaf,
        "scope": _nm.rsplit('.', 1)[0] if '.' in _nm else "",
        "endpoint_cut": fo4_state._CUR_ROOT[0],
        "same_leaf_keys": sorted(_near),
        "base_in_map": _base in global_signal_map,
        "norm_in_map": _norm in global_signal_map,
        "base_dpin_in_map": (_base + "_dpin") in global_signal_map,
    }


def _diag_record_rescue(kind, name, key, global_signal_map):
    """ITEM-3 (ruled 2026-08-11): close the residual I named at the end of
    W12 -- a RESCUED site left the truncation roster AND the MISS_DUMP, so
    the LOUD ledger went blind on exactly the sites a rescue can mis-bill
    (measured gap 214 - 183 = 31). Rescues are now written into the same
    dump under outcome='rescued', carrying the kind and the key that was
    accepted, so every accepted key is auditable by name."""
    if fo4_state._MISS_DUMP is None or global_signal_map is None:
        return
    _rec = _miss_dump_common(name, global_signal_map)
    _rec.update({"outcome": "rescued", "ladder": "", "reason": kind,
                 "accepted_key": key or "", "fold": ""})
    fo4_state._MISS_RECORDS.append(_rec)


def _note_rescue(kind, name, key, global_signal_map):
    """The ONE place a rescue is booked: dedupe, count, sample, dump.

    ADVERSARIAL-REVIEW FIX (confirmed defect). The first cut booked every
    VISIT. A truncation result is memoized, so it is booked once per NAME;
    the two loop-cut branches are deliberately NOT memoized (a loop verdict
    is path-dependent), so their sites were booked TWICE and the ledger
    over-counted -- measured on w13_nameform as `3 truncation + 2 rescued`
    = 5 against a pre-wave roster of 4, and on w12_nxq as 1 + 4 = 5 against
    4. Rescues are now deduped by (name, kind, key): a repeat visit to the
    same site under the same verdict is booked once, while a site that
    genuinely resolves DIFFERENTLY in two contexts still shows both,
    because that is a real signal and not a double count."""
    _seen = fo4_state._RESCUED_SEEN
    _k = (name or "", kind, key or "")
    if _k in _seen:
        return
    _seen.add(_k)
    _mf = fo4_state._DIAG_MISS_FIX
    _mf[kind] += 1
    if len(_mf["samples"]) < 20:
        _mf["samples"].append((kind, name, key))
    _diag_record_rescue(kind.replace("_", "-"), name, key, global_signal_map)


def _qpin_probe_candidates(name):
    """EPSILON R2/R3 name forms whose _dpin flop key the raw probe cannot see:
    the raw name, its bracket-normalized form, and both again after stripping a
    trailing struct-field path (segments after the last ']', or one trailing
    dotted segment for unbracketed struct-flop reads)."""
    cands = [name]
    if '[' in name:
        _norm = _normalize_brackets(name)
        if _norm != name:
            cands.append(_norm)
    _rb = name.rfind(']')
    if _rb >= 0:
        if '.' in name[_rb:]:
            _base = name[:_rb + 1]
            cands.append(_base)
            _bn = _normalize_brackets(_base)
            if _bn != _base:
                cands.append(_bn)
    elif '.' in name:
        cands.append(name.rsplit('.', 1)[0])
    return cands


# W8-W1: operators whose FO4 model actually scales with width. A defaulted
# width on anything outside this set cannot move a number (`&`/`|` are flat
# 1.0, `^` flat 1.6, mux flat 1.7) -- keeping the LOUD line to this subset is
# what stops ~400 harmless corpus sites from drowning the signal.
_WIDTH_SENSITIVE_OPS = frozenset((
    "+", "-", "*", "/", "%", "<<", ">>", "<<<", ">>>",
    "==", "!=", "===", "!==", "==?", "!=?", "<", ">", "<=", ">=",
))


def _r2_norm_operand(nm):
    """W8-W R2b: strip, inside every bracket, prefixes that match the
    operand's own scope chain (prefix_identifiers prefixes params INSIDE
    selector brackets -- the E1 dump corruption). Pure string transform,
    no pinned helper involved. Returns (normalized, base, select_text)."""
    base = nm.split("[", 1)[0]
    parts = base.split(".")
    prefixes = [".".join(parts[:k]) + "."
                for k in range(len(parts) - 1, 0, -1)]
    out, buf, depth = [], [], 0
    for ch in nm:
        if ch == "[":
            depth += 1
            (out if depth == 1 else buf).append(ch)
            continue
        if ch == "]":
            depth -= 1
            if depth < 0:
                return nm, base, nm[len(base):]
            if depth == 0:
                content = "".join(buf)
                for _p in prefixes:
                    content = content.replace(_p, "")
                out.append(content)
                out.append(ch)
                buf = []
            else:
                buf.append(ch)
            continue
        (buf if depth >= 1 else out).append(ch)
    if depth != 0:
        return nm, base, nm[len(base):]
    norm = "".join(out)
    nbase = norm.split("[", 1)[0]
    return norm, nbase, norm[len(nbase):]


def _r3_sel_width(sel_text, mod):
    """Width of one bracket-select TEXT: int for ranges/+:N/-:N (bounds via
    the module's elaborated params, then the global scalar table), None for
    a single index, 'UNEVAL' when bounds do not evaluate."""
    pm = dict(_uncollided_global_params() or {})
    pm.update(fo4_state._R3_PARAMS.get("<packages>", {}))
    pm.update(fo4_state._R3_PARAMS.get(mod, {}))
    # W23-C (ledger 45.0 part C): layer the CURRENT instance's ELABORATED
    # parameters (header + body localparams alike) over the module-default
    # table above -- an instance override wins where the syntax-default
    # text fold left the name unresolved or silently folded the default.
    # fo4_state._R3_INST[0] is set by _r3_resolve from the SAME instance
    # prefix this sel_text's operand was scoped under; '' / no injected
    # service / no elaborator map means no overlay (unchanged behavior).
    st = sel_text.strip()
    if fo4_state._R3_INST[0]:
        # prefix_identifiers prepends the instance path onto EVERY
        # identifier in an RHS subtree, including ones inside a bracket
        # select ('WP' -> 'top.u16.WP') -- strip it so a bare-name lookup
        # (either table) matches. A no-op when st carries no such prefix.
        st = st.replace(fo4_state._R3_INST[0] + ".", "")
    _ovs = ()
    if fo4_state._R3_INST[0] and fo4_state._R3_ELABMAP[0] is not None:
        _svcs = delay_memo._ACTIVE_SERVICES[0]
        if _svcs.inst_all_params is not None:
            _ovs = _svcs.inst_all_params(fo4_state._R3_INST[0], fo4_state._R3_ELABMAP[0]) or ()
        elif _svcs.inst_params is not None:
            _ov0 = _svcs.inst_params(fo4_state._R3_INST[0], fo4_state._R3_ELABMAP[0])
            _ovs = (_ov0,) if _ov0 else ()
    if len(_ovs) > 1:
        _rk = tuple(sorted(set(fo4_state._IDENT_RE.findall(st))))
        if _rk:
            _seen_ov = set()
            _dedup_ovs = []
            for _ovi in _ovs:
                _ok = tuple(_ovi.get(k) for k in _rk)
                if _ok not in _seen_ov:
                    _seen_ov.add(_ok)
                    _dedup_ovs.append(_ovi)
            _ovs = tuple(_dedup_ovs)
        else:
            _ovs = _ovs[:1]
    _ov_pms = []
    if _ovs:
        for _ovi in _ovs:
            _pmi = dict(pm)
            _pmi.update(_ovi)
            _ov_pms.append((_ovi, _pmi))
    else:
        _ov_pms.append((None, pm))
    if "+:" in st or "-:" in st:
        _bt = st.split("+:" if "+:" in st else "-:")[1]
        _best_n = None
        _best_ov = None
        for _ovi, _pmi in _ov_pms:
            _n = _r3_eval(_bt, _pmi)
            if _n is not None and (_best_n is None or _n > _best_n):
                _best_n = _n
                _best_ov = _ovi
        # W25-C (ledger 47.2 part C): census reference recording -- `mod`
        # is already this function's formal parameter, so no extra lookup
        # is needed.
        fo4_state._census_record_ref(
            fo4_state._PARAM_REF_WIDTH, "sel-width", mod, _bt, _best_n is None)
        if _best_n is not None:
            # W24-C (hygiene C.i): census-mark by name, only the
            # identifiers THIS successful eval actually consumed FROM the
            # overlay (never the module-default table above).
            fo4_state._census_mark_overlay(_best_ov, fo4_state._R3_INST[0],
                                            fo4_state._IDENT_RE.findall(_bt))
        return _best_n if _best_n is not None else "UNEVAL"
    if ":" in st:
        a_t, b_t = st.split(":", 1)
        _best_w = None
        _best_ov = None
        _any_a = False
        _any_b = False
        for _ovi, _pmi in _ov_pms:
            _a = _r3_eval(a_t, _pmi)
            _b = _r3_eval(b_t, _pmi)
            if _a is not None:
                _any_a = True
            if _b is not None:
                _any_b = True
            if _a is not None and _b is not None:
                _w = abs(_a - _b) + 1
                if _best_w is None or _w > _best_w:
                    _best_w = _w
                    _best_ov = _ovi
        _pair_unres = (_best_w is None and _any_a and _any_b)
        fo4_state._census_record_ref(
            fo4_state._PARAM_REF_WIDTH, "sel-width", mod, a_t, not _any_a or _pair_unres)
        fo4_state._census_record_ref(
            fo4_state._PARAM_REF_WIDTH, "sel-width", mod, b_t, not _any_b or _pair_unres)
        if _best_w is None:
            return "UNEVAL"
        fo4_state._census_mark_overlay(
            _best_ov, fo4_state._R3_INST[0],
            fo4_state._IDENT_RE.findall(a_t) + fo4_state._IDENT_RE.findall(b_t))
        return _best_w
    return None


def _r3_lookup_type(tname, mod):
    """_R3_TYPES entry for tname: module scope first, then <packages>."""
    if not tname:
        return None
    for sc in (mod, "<packages>"):
        if not sc:
            continue
        t = fo4_state._R3_TYPES.get(sc, {}).get(tname)
        if t is not None:
            return t
    return None


def _r3_type_width(tname, mod, depth=0):
    """Effective packed width of a NAMED type (alias chains followed,
    struct = sum of members, union = max). None when anything in the
    chain does not resolve (never-guess)."""
    if depth > 8:
        return None
    t = _r3_lookup_type(tname, mod)
    if t is None:
        return None
    if t.get("upd"):
        return None       # typedef'd unpacked array: total is unknowable
    k = t.get("k")
    if k == "alias":
        base_w = 1
        if t.get("base"):
            base_w = _r3_type_width(t["base"], mod, depth + 1)
            if base_w is None:
                return None
        dims = t.get("dims")
        if dims is None:
            return None
        w = base_w
        for x in dims:
            w *= x
        return w
    if k in ("struct", "union"):
        total, mx = 0, 0
        for me in t.get("members", {}).values():
            mw = _r3_entry_width(me, mod, depth + 1)
            if mw is None:
                return None
            total += mw
            mx = max(mx, mw)
        base_w = mx if k == "union" else total
        if "dims" in t:
            dims = t["dims"]
            if dims is None:
                return None
            for x in dims:
                base_w *= x
        return base_w
    return None                    # "conflict" sentinel


def _r3_entry_width(entry, mod, depth=0):
    """Effective packed width of a (dims, upd, tname) entry. An unpacked
    dimension makes the TOTAL unknowable (only the dim COUNT is stored),
    so upd > 0 resolves to None here."""
    dims, upd, tname = entry
    if depth > 8 or dims is None or upd > 0:
        return None
    w = 1
    if tname is not None:
        tw = _r3_type_width(tname, mod, depth + 1)
        if tw is None:
            return None
        w = tw
    for x in dims:
        w *= x
    return w


def _r3_materialize(state, mod):
    """Expand ALIAS levels of state's type into indexable dims. R3c: a
    typedef's OWN unpacked dims (`typedef ctl_t ctl_arr_t[4]`) transfer
    into the state's upd -- both for alias levels and for a struct/union
    typedef reached at the end (the S1 over-indexed death). None when an
    alias level does not resolve."""
    dims, upd, tname = state
    depth = 0
    while (not dims) and upd == 0 and tname is not None and depth < 8:
        t = _r3_lookup_type(tname, mod)
        if t is None:
            break
        if t.get("k") != "alias":
            upd = t.get("upd", 0)     # struct/union typedef'd as an array
            break
        adims = t.get("dims")
        if adims is None:
            return None
        dims = list(adims)
        upd = t.get("upd", 0)
        tname = t.get("base")
        depth += 1
    return (dims, upd, tname)


def _r3_to_struct(tname, mod):
    """Follow dimension-free alias levels to a struct/union type entry,
    else None. A type level carrying its own unpacked dims cannot be
    descended without an index."""
    depth = 0
    while depth < 8:
        t = _r3_lookup_type(tname, mod)
        if t is None or t.get("upd"):
            return None
        k = t.get("k")
        if k in ("struct", "union"):
            return t
        if k == "alias" and not t.get("dims") and t.get("base"):
            tname = t["base"]
            depth += 1
            continue
        return None
    return None


def _r3_consume_index(dims, upd, tname, mod):
    """One single-index consumption step (materializing alias/typedef
    dims on demand). -> (dims, upd, tname, None) or (None,)*3+(reason,)."""
    if upd == 0 and not dims:
        mat = _r3_materialize((dims, upd, tname), mod)
        if mat is None:
            return None, None, None, "dims-unresolved"
        dims, upd, tname = list(mat[0]), mat[1], mat[2]
    if upd > 0:
        return dims, upd - 1, tname, None
    if dims:
        return dims[1:], upd, tname, None
    return None, None, None, "over-indexed"


def _r3_apply_indexes(state, sels, mod):
    """Consume INDEX selects mid-chain (unpacked dims first, then packed,
    alias dims materialized on demand). Range selects are unruled before
    a member step. -> (state, None) or (None, reason)."""
    dims, upd, tname = state
    if dims is None:
        return None, "dims-unresolved"
    dims = list(dims)
    for st in sels:
        sw = _r3_sel_width(st, mod)
        if sw == "UNEVAL":
            return None, "select-unresolved"
        if isinstance(sw, int):
            return None, "range-mid-chain"
        dims, upd, tname, reason = _r3_consume_index(dims, upd, tname, mod)
        if reason is not None:
            return None, reason
    return (dims, upd, tname), None


def _r3_apply(state, sels, mod):
    """Terminal width of state after its selects: a RANGE/+:N select is
    exact and final; indexes consume dims. -> (width, None) or
    (None, reason)."""
    dims, upd, tname = state
    if dims is None:
        return None, "dims-unresolved"
    dims = list(dims)
    for st in sels:
        sw = _r3_sel_width(st, mod)
        if sw == "UNEVAL":
            return None, "select-unresolved"
        if isinstance(sw, int):
            return sw, None
        dims, upd, tname, reason = _r3_consume_index(dims, upd, tname, mod)
        if reason is not None:
            return None, reason
    if upd > 0:
        return None, "unpacked-array-read"
    w = _r3_entry_width((tuple(dims), 0, tname), mod)
    if w is None:
        return None, "type-unresolved"
    return w, None


def _r3_chain_from(state, data, mod):
    """Descend a DATA-segment chain [(name, [sels])...] from an already-
    resolved base state: per-segment select consumption, struct-member
    descent. -> (width, None) or (None, reason)."""
    idx = 0
    while True:
        sels = data[idx][1]
        if idx == len(data) - 1:
            return _r3_apply(state, sels, mod)
        state, reason = _r3_apply_indexes(state, sels, mod)
        if state is None:
            return None, reason
        dims, upd, tname = state
        if upd > 0:
            return None, "member-of-unpacked"
        if dims:
            return None, "member-of-packed-array"
        t = _r3_to_struct(tname, mod)
        if t is None:
            return None, "member-not-in-type" if tname else "type-unresolved"
        idx += 1
        member = t.get("members", {}).get(data[idx][0])
        if member is None:
            return None, "member-not-in-type"
        state = (member[0], member[1], member[2])


def _r3_chain(mod, data, services=None):
    """Resolve a DATA-segment chain in module scope: base DECLARATION,
    then _r3_chain_from. -> (width, None) or (None, reason)."""
    if services is not None:
        with delay_memo._ServicesScope(services):
            return _r3_chain(mod, data)
    entry = fo4_state._R3_DECL.get(mod, {}).get(data[0][0])
    if entry is None:
        return None, "base-not-found"
    if entry == "__CONFLICT__":
        return None, "module-decl-conflict"
    return _r3_chain_from((entry[0], entry[1], entry[2]), data, mod)


def _r3_member_chain(data):
    """R3c S2: resolve a dotted chain whose BASE is itself a struct
    MEMBER (the dropped-formal residue, e.g. enc.reenc_opc): every
    global candidate for the base descends the full chain in its HOME
    scope; a single resolved width wins (never-guess).
    -> (width>1, None) or (None, reason)."""
    cands = fo4_state._R3_MEMBER.get(data[0][0])
    if not cands:
        return None, "member-chain-no-candidate"
    ws = set()
    for (dims, upd, tname, home) in cands:
        w, _r = _r3_chain_from((dims, upd, tname), data, home)
        if w is None:
            return None, "member-chain-unresolvable"
        ws.add(w)
    if len(ws) != 1:
        return None, "member-chain-conflict"
    w = ws.pop()
    return (w, None) if w > 1 else (None, "member-chain-declared-1b")


def _r3_1b_reason(parsed, mod, home=None):
    """R3-E: a width-1 verdict is only 'declared-1b' when the SOURCE says
    one bit -- a scalar declaration, a literal [n:n] range, or an index
    select into a vector (an element is one bit by construction). When the
    1 was COMPUTED from an expression range (parameters, arithmetic,
    $clog2 ...) it gets its own reason and is reported LOUD: conflating
    "genuinely one bit" with "my arithmetic landed on 1" is exactly the
    silent-skip failure mode this project has been removing."""
    import re as _re
    _indexed = False
    for _leaf, sels in parsed:
        for st in sels:
            if ":" in (st or "") or "+:" in (st or "") or "-:" in (st or ""):
                # A range whose bounds are not plain integers was COMPUTED.
                if not _re.fullmatch(r"[\d\s:]+", st or ""):
                    return "computed-1b-from-expr-range"
            else:
                _indexed = True
    if _indexed:
        # An INDEX select into a vector yields one bit BY CONSTRUCTION --
        # `num_nx[NEnt]` is the ruled example of a correct declared-1b,
        # however the declaration's own bounds were written.
        return "declared-1b"
    scope = home if home is not None else mod
    if scope and fo4_state._R3_EXPRDIM.get((scope, parsed[0][0])):
        return "computed-1b-from-expr-range"
    return "declared-1b"


def _r3_note_computed_1b(operand, reason, mod):
    """Roster the LOUD class so cli can name every site (uncapped operand
    text -- the 60-char sample truncation hid exactly this evidence once)."""
    if reason != "computed-1b-from-expr-range":
        return
    _c = fo4_state._DIAG_R3["computed1b"]
    if len(_c) < 40:
        _c.append((operand, mod or "(scope unresolved)"))


def _r3_unique(cands, sels, which):
    """Width via a GLOBAL uniqueness table (bare-name / struct-member).
    Uniqueness is judged on the RESOLVED widths, each candidate resolved
    in its HOME scope -- two textually different declarations that agree
    on width still count as unique. -> (width>1, None) or (None, reason)."""
    if not cands:
        return None, which + "-no-candidate"
    ws = set()
    for (dims, upd, tname, home) in cands:
        w, _r = _r3_apply((dims, upd, tname), sels, home)
        if w is None:
            return None, which + "-unresolvable"
        ws.add(w)
    if len(ws) != 1:
        return None, which + "-conflict"
    w = ws.pop()
    if w > 1:
        return w, None
    _home = next(iter(cands))[3] if cands else None
    _leaf = None
    for (_d, _u, _t, _h) in cands:
        _home = _h
        break
    _r = _r3_1b_reason([("", sels)], None, _home)
    return None, which + "-" + _r


def _r3_scope_module():
    """Defining module of the CURRENT endpoint (its instance-path prefix
    walked through inst_map) -- the scope a BARE operand belongs to, per
    the endpoint-scope rule R2's dump/joiner validated. '' = unknown."""
    cur = fo4_state._R3_TOP[0]
    if not cur:
        return ""
    segs = [x.split("[", 1)[0]
            for x in fo4_state._R3_SCOPE[0].split(".") if x]
    if segs and segs[0] == cur:
        segs = segs[1:]
    for sg in segs:
        nxt = None
        for _inst in fo4_state._R3_INSTMAP.get(cur, []):
            if _inst.get("name") == sg:
                nxt = _inst.get("type")
                break
        if nxt is None:
            return ""
        cur = nxt
    return cur


def _r3_resolve(full_name):
    """-> (width, kind, None) or (None, None, reason)."""
    if not full_name:
        return None, None, "empty-operand"
    norm, _base, _sel = _r2_norm_operand(full_name)
    segs, buf, depth = [], [], 0
    for ch in norm:
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
        if ch == "." and depth == 0:
            segs.append("".join(buf))
            buf = []
        else:
            buf.append(ch)
    if buf:
        segs.append("".join(buf))
    if not segs:
        return None, None, "empty-operand"
    import re as _re
    parsed = []
    for sg in segs:
        m = _re.match(r"(\w+)", sg)
        if not m:
            return None, None, "unparsed-segment"
        sels = []
        pos = m.end()
        slen = len(sg)
        while pos < slen:
            if sg[pos] != "[":
                return None, None, "unparsed-segment"
            depth = 1
            start = pos + 1
            pos += 1
            while pos < slen and depth > 0:
                if sg[pos] == "[":
                    depth += 1
                elif sg[pos] == "]":
                    depth -= 1
                pos += 1
            if depth != 0:
                return None, None, "unparsed-segment"
            sels.append(sg[start:pos - 1])
        parsed.append((m.group(1), sels))
    # Phase A: greedily consume an instance-path prefix (the LAST segment
    # is always data). R3b: a walk miss no longer aborts -- the remaining
    # segments are retried as a DATA chain in the best-known module.
    top = fo4_state._R3_TOP[0]
    cur, i = top, 0
    if len(parsed) > 1 and parsed[0][0] == top:
        i = 1
    while i < len(parsed) - 1:
        nxt = None
        for _inst in fo4_state._R3_INSTMAP.get(cur, []):
            if _inst.get("name") == parsed[i][0]:
                nxt = _inst.get("type")
                break
        if nxt is None:
            break
        cur = nxt
        i += 1
    if i > 0:
        mod, kind0 = cur, "scoped"
        # W23-C: the instance-path PREFIX just walked (NAME segments only,
        # indices dropped -- same normalization _R3_SCOPE below uses),
        # absolute from the design top exactly like elab_inst_map's keys.
        fo4_state._R3_INST[0] = ".".join(sg[0] for sg in parsed[:i])
    else:
        mod, kind0 = _r3_scope_module(), "endpoint-scoped"
        # W23-C: a BARE operand belongs to the endpoint's own instance --
        # _R3_SCOPE[0] is already that absolute, index-stripped prefix.
        fo4_state._R3_INST[0] = fo4_state._R3_SCOPE[0]
    data = parsed[i:]
    if mod:
        w, reason = _r3_chain(mod, data)
        if w is not None and w > 1:
            return w, kind0, None
        if w is not None:
            reason = _r3_1b_reason(data, mod)
            _r3_note_computed_1b(norm, reason, mod)
    else:
        reason = "module-unresolved"
    # R3c S2 leg (a): package-scoped declarations -- FORMALS of PACKAGE
    # functions land in _R3_DECL["<packages>"] (package-function formal parameters), a
    # scope the module chain never consulted. Deterministic, collision-
    # poisoned namespace: not a guess.
    wp, rp = _r3_chain("<packages>", data)
    if wp is not None and wp > 1:
        return wp, "package-scoped", None
    # Global fallbacks (v1 ladder, now type-aware and home-scoped).
    if len(parsed) == 1:
        w2, r2 = _r3_unique(fo4_state._R3_GLOBAL.get(parsed[0][0]),
                            parsed[0][1], "bare")
        if w2 is not None:
            return w2, "bare-unique", None
    else:
        r2 = None
    lf, lsels = parsed[-1]
    w3, r3 = _r3_unique(fo4_state._R3_MEMBER.get(lf), lsels, "member")
    if w3 is not None:
        return w3, "member-unique", None
    # R3c S2 leg (b): the chain's BASE resolved as a UNIQUE-width struct
    # member (the dropped-formal residue enc.reenc_opc).
    if len(parsed) > 1:
        w4, r4 = _r3_member_chain(data)
        if w4 is not None:
            return w4, "member-chain", None
    else:
        r4 = None
    return None, None, reason or r2 or r3 or r4


def _w2_sized_literal_width(node):
    """W-2: size of a sized literal that IS one whole direct operand
    (`x == 2'd1` -> 2). SV max-of-operands semantics make that size a
    LOWER BOUND on the operation width: UP versus the width-1 default,
    never above truth. STRUCTURAL on purpose (adversarial-review fix):
    a whole-subtree text scan leaked SELF-DETERMINED literals -- index
    bounds (`x[2'd1]`), replication counts, shift amounts -- which do
    NOT widen the operation. Only the direct left/right operands are
    inspected, each stripped of outer parens, and only a FULL-match
    sized literal counts. Local token-text only (no pinned helpers)."""
    import re as _re
    best = 0
    for side in ("left", "right"):
        txt = (_r3_expr_text(node.get(side)) or "").strip()
        while txt.startswith("(") and txt.endswith(")"):
            txt = txt[1:-1].strip()
        m = _re.fullmatch(r"(\d+)\s*'\s*[sS]?[dDhHbBoO]\s*"
                          r"[0-9a-fA-F_xzXZ?]+", txt)
        if m:
            best = max(best, int(m.group(1)))
    return best if best > 1 else None


def _w19_enum_const_name(n):
    """W19 item 3: the normalized text of a direct operand that is a bare
    or scoped NAME (parens unwrapped). Local token-text only -- calls no
    pinned hotspot helper (same discipline as _w2_sized_literal_width)."""
    while isinstance(n, synth_ir.AST_NODE_TYPES) and n.get("kind") == "ParenthesizedExpression":
        n = n.get("expression") or n.get("expr")
    if not isinstance(n, synth_ir.AST_NODE_TYPES):
        return None
    if n.get("kind") not in ("IdentifierName", "ScopedName"):
        return None
    # RAW text: '::' is the discriminator between a genuinely
    # package-SCOPED reference and a dotted hierarchical read (W19c
    # verifier F1: an INSTANCE named like a package makes the two
    # indistinguishable after normalization -- 'p1.kGo' the hierarchical
    # field read leaked the enum width). Keep the raw form.
    txt = (_r3_expr_text(n) or "").strip()
    return txt or None


def _w19_decl_leaf_blocklist():
    """Lazy union of every leaf name declared as a SIGNAL in any module's
    R3 decl table. The BARE enum-member key must never fire for a name
    that is also a declared signal anywhere in the corpus -- the bugb
    genvar-collision lesson (a global leaf-set matching a bare name
    misclassified real signals). Built once per run, invalidated by the
    run-state reset (the cache lives beside the tables it derives from)."""
    bl = fo4_state.__dict__.get("_W19_DECL_LEAVES")
    if bl is None:
        bl = set()
        for _m in fo4_state._R3_DECL.values():
            if isinstance(_m, dict):
                bl.update(_m.keys())
        # W19 review fix (BLOCKING): parameters/localparams join the
        # blocklist -- a same-named param must never inherit a foreign
        # enum's base width (measured over-bill above SV truth).
        bl.update(fo4_state._W19_PARAM_LEAVES)
        fo4_state._W19_DECL_LEAVES = bl
    return bl


def _w19_enum_lookup(n):
    """-> the registered enum-member width (int) or None. Exact scoped
    key first (collision-safe: the full dotted text must match); the
    BARE leaf only under TWO never-guess guards -- the table's own
    width-conflict marker AND the declared-signal blocklist above."""
    txt = _w19_enum_const_name(n)
    if not txt:
        return None
    tab = fo4_state._ENUM_MEMBER_W
    if "::" in txt:
        # GENUINELY SCOPED reference (the '::' is preserved from the raw
        # token text; the walker's dotted module-path prefix may precede
        # it -- measured 't5_a.t5_pkg::kCollide'). The <pkg>::<member>
        # pair around the LAST '::' is the exact key; explicit scoping
        # needs no blocklist. A dotted-only text NEVER takes this
        # channel (W19c verifier F1: 'p1.kGo' the hierarchical FIELD
        # read of an instance named like a package must not match).
        _pre, _mem = txt.rsplit("::", 1)
        _scope = _pre.split(".")[-1]
        w = tab.get(f"{_scope}.{_mem}")
        if isinstance(w, int):
            return w
        leaf = _mem
    elif "." in txt:
        leaf = txt.rsplit(".", 1)[1]
    else:
        leaf = txt
    w = tab.get(leaf)
    if isinstance(w, int) and leaf not in _w19_decl_leaf_blocklist():
        return w
    return None


def _w19_is_enum_const(n):
    """W19 item 3 (ruled): scoped/imported enum members ARE constants.
    The bare form already classified const via the param-leaf index; the
    scoped/dotted form walked as a signal, was width-probed, defaulted,
    and defaulted to 1-bit width. Additive-only:
    can only turn a not-recognized constant INTO a constant."""
    return _w19_enum_lookup(n) is not None


def _w19_enum_const_width(n):
    """W19 item 3: the enum base width as the operation-width floor --
    the W-2 analogue for enum constants. SV max-of-operands semantics
    make the member's self-determined width (its enum's base width) a
    LOWER BOUND on the comparison width: UP versus the width-1 default,
    never above truth. Widths <= 1 return None (no useful floor)."""
    w = _w19_enum_lookup(n)
    return w if isinstance(w, int) and w > 1 else None


def _w4_shift_data_width(node, l_w, l_const, l_defaulted):
    """W-4 (T4, ruled): the width that feeds a shift's C7 barrel model
    is the DATA operand's (left), never the AMOUNT's. Ladder: MEASURED
    left width (a DEFAULTED probe is NOT a measurement -- adversarial-
    review finding 2 -- it falls through to the declaration rung) ->
    sized-literal const data (33'd1 << idx: the decoder idiom; size>1
    only, and the CALLER clamps it to max(size, old) -- SV 11.6.1
    context widening means a lexically narrow literal must never LOWER
    the billing, review finding 1) -> R3 declaration fallback on the
    left operand text (funnel site "shift"; junk dies as
    unparsed-segment). -> (width, how) or (None, None) = UNRESOLVED
    (caller keeps the pre-W-4 billing verbatim -- never-guess)."""
    if not l_const and not l_defaulted and l_w > 0:
        return l_w, "data_measured"
    import re as _re
    txt = (_r3_expr_text(node.get("left")) or "").strip()
    while txt.startswith("(") and txt.endswith(")"):
        txt = txt[1:-1].strip()
    m = _re.fullmatch(r"(\d+)\s*'\s*[sS]?[dDhHbBoO]\s*"
                      r"[0-9a-fA-F_xzXZ?]+", txt)
    if m and int(m.group(1)) > 1:
        return int(m.group(1)), "data_const_literal"
    if not l_const and txt:
        w, _k = _r3_width_fallback(txt, "shift")
        if w:
            return w, "data_decl_fallback"
        return None, "lhs-skip-nonconst-data"
    # W-4b (ruled follow-up): CONST data (`1'b1 << amt` -- the real
    # one-hot-decoder idiom; the size<=1 guard above correctly refuses
    # its lexical width) takes its width from the ASSIGNMENT CONTEXT
    # (SV 11.6.1). The current assignment target is exact (_W4_LHS, set
    # at every walk descent), and its DECLARED width comes from the R3
    # machinery. Scoped to the shift-data rung: the general
    # context-width blindness stays FILED.
    if l_const:
        # Review fix (CONFIRMED regression): SV 11.6.1 propagation stops
        # at SELF-DETERMINED operands -- a const-data shift inside a
        # concat/replication member, a shift AMOUNT, a ?: condition, a
        # call argument or an assignment-pattern member does NOT take
        # the target's width (the reviewer measured 6x over-bills, some
        # of them regressions vs W-4). Fire only where the shift IS the
        # whole RHS of the current assignment -- an identity check
        # against the walked root, never an inference about position.
        _root = fo4_state._W4_RHS_ROOT[0]
        # Pure parentheses are the ONLY pass-through unwrapped here: they
        # carry no width semantics. A CAST (`33'(x)`) deliberately does,
        # so it is never unwrapped -- its width is the cast's, not the
        # target's.
        for _ in range(8):
            if (isinstance(_root, synth_ir.AST_NODE_TYPES)
                    and _root.get("kind") == "ParenthesizedExpression"
                    and isinstance(_root.get("expression"), synth_ir.AST_NODE_TYPES)):
                _root = _root["expression"]
            else:
                break
        if node is not _root:
            return None, "lhs-not-rhs-root"
        lhs = fo4_state._W4_LHS[0]
        if not lhs:
            return None, "lhs-unknown"
        w, _k = _r3_width_fallback(lhs, "shift-lhs")
        if w:
            return w, "data_lhs_context"
        # Registered targets carry the tool's synthetic D-pin suffix
        # (`oh <= ...` registers oh_dpin); the DECLARED context is the
        # flop's own signal. Exact suffix strip, never a fuzzy match.
        if lhs.endswith("_dpin"):
            w, _k = _r3_width_fallback(lhs[:-5], "shift-lhs")
            if w:
                return w, "data_lhs_context"
        return None, "lhs-unresolved"
    return None, "no-rung"


def _r3_width_fallback(full_name, site):
    """W8-W R3 (R3b coverage fix): AST-declaration width fallback for the
    two instrumented default-to-1 consumer sites. Resolution ladder:
    instance-path-scoped declaration chain (struct-member descent through
    _R3_TYPES) -> endpoint-scoped chain for BARE operands -> bare-name
    global-unique -> struct-member unique. Select arithmetic per segment
    (range/+:N exact via that scope's elaborated params; single index
    consumes one dim, alias dims materialized). NEVER-GUESS: conflicts
    and unevaluable bounds skip, with the death reason counted in the
    per-hook funnel (site is "red" or "op").
    Returns (width>1, kind) or (None, None)."""
    hooks = fo4_state._DIAG_R3["hooks"][site]
    hooks["attempted"] += 1
    w, kind, reason = _r3_resolve(full_name)
    if w is not None:
        hooks["resolved"] += 1
        kd = fo4_state._DIAG_R3["kinds"]
        kd[kind] = kd.get(kind, 0) + 1
        return w, kind
    reason = reason or "no-candidate"
    hooks["skips"][reason] = hooks["skips"].get(reason, 0) + 1
    if len(fo4_state._DIAG_R3["skip_samples"]) < 8:
        fo4_state._DIAG_R3["skip_samples"].append(
            (site, (full_name or "")[:60], reason))
    return None, None


_GEN_MANGLED_HEAD_RE = re.compile(r"^S\d+_(?:[NB]\d+_|[ACK]\d+_)")


_GENBLK_ANON_RE = re.compile(r"^genblk\d+$")


def _parse_gen_mangled_leaf(leaf):
    """Parse S<d>_(N<len>_<lbl>|B<len>_<lbl>|[ACK]<seq>)_<idx>_..._<sig> into (steps, sig_name)."""
    if not leaf or not _GEN_MANGLED_HEAD_RE.match(leaf):
        return None
    n_len = len(leaf)
    pos = 1
    d_start = pos
    while pos < n_len and leaf[pos].isdigit():
        pos += 1
    if pos == d_start or pos >= n_len or leaf[pos] != "_":
        return None
    depth_cnt = int(leaf[d_start:pos])
    if depth_cnt < 1:
        return None
    pos += 1
    steps = []
    for _ in range(depth_cnt):
        if pos >= n_len:
            return None
        tag = leaf[pos]
        pos += 1
        if tag in ("N", "B"):
            step_kind = "arr" if tag == "N" else "blk"
            ls = pos
            while pos < n_len and leaf[pos].isdigit():
                pos += 1
            if pos == ls or pos >= n_len or leaf[pos] != "_":
                return None
            lbl_len = int(leaf[ls:pos])
            pos += 1
            lbl_end = pos + lbl_len
            if lbl_len < 1 or lbl_end >= n_len or leaf[lbl_end] != "_":
                return None
            label = leaf[pos:lbl_end]
            pos = lbl_end + 1
        elif tag in ("A", "C", "K"):
            step_kind = "arr" if tag == "A" else ("kblk" if tag == "K" else "blk")
            as_ = pos
            while pos < n_len and leaf[pos].isdigit():
                pos += 1
            if pos == as_ or pos >= n_len or leaf[pos] != "_":
                return None
            label = None
            pos += 1
        else:
            return None
        neg = False
        if pos < n_len and leaf[pos] == "m":
            neg = True
            pos += 1
        ix_s = pos
        while pos < n_len and leaf[pos].isdigit():
            pos += 1
        if pos == ix_s or pos >= n_len or leaf[pos] != "_":
            return None
        idx_val = int(leaf[ix_s:pos])
        if neg:
            idx_val = -idx_val
        steps.append((step_kind, label, idx_val))
        pos += 1
    if pos >= n_len:
        return None
    # Collapse runs of synthetic K<seq> wrappers (IEEE 1800 sec. 27.5: directly
    # nested if/case generates share one GenerateBlock): drop all leading K
    # steps before a B/C block and collapse adjacent K steps to one.
    norm_steps = []
    for st in steps:
        if st[0] == "blk":
            while norm_steps and norm_steps[-1][0] == "kblk":
                norm_steps.pop()
            norm_steps.append(st)
        elif st[0] == "kblk":
            if not norm_steps or norm_steps[-1][0] != "kblk":
                norm_steps.append(st)
        else:
            norm_steps.append(st)
    return norm_steps, leaf[pos:]


def _is_gen_block_array(sym):
    tp_name = type(sym).__name__
    if "GenerateBlockArray" in tp_name:
        return True
    return "GenerateBlockArray" in str(getattr(sym, "kind", ""))


def _is_gen_block(sym):
    tp_name = type(sym).__name__
    if "GenerateBlock" in tp_name:
        return "GenerateBlockArray" not in tp_name
    mkind = str(getattr(sym, "kind", ""))
    return "GenerateBlock" in mkind and "GenerateBlockArray" not in mkind


def _is_var_or_net(sym):
    tp_name = type(sym).__name__
    if "Variable" in tp_name or "Net" in tp_name:
        return True
    mkind = str(getattr(sym, "kind", ""))
    return "Variable" in mkind or "Net" in mkind


def _slot_at_gen_index(gba, target_idx):
    """Return the instantiated GenerateBlock entry of `gba` matching `target_idx`."""
    if getattr(gba, "isUninstantiated", False):
        return None
    cache = fo4_state._GEN_SLOT_INDEX_CACHE
    gid = id(gba)
    cent = cache.get(gid)
    if cent is not None and cent[0] is gba:
        return cent[1].get(target_idx)
    entries = getattr(gba, "entries", None)
    if entries is None:
        try:
            entries = [e for e in gba if _is_gen_block(e) and not getattr(e, "isUninstantiated", False)]
        except TypeError:
            return None
    idx_map = {}
    for ent in entries:
        if getattr(ent, "isUninstantiated", False):
            continue
        try:
            ai = int(ent.arrayIndex)
        except (AttributeError, TypeError, ValueError):
            continue
        if ai not in idx_map:
            idx_map[ai] = ent
    cache[gid] = (gba, idx_map)
    return idx_map.get(target_idx)


def _find_gen_slot_scopes(scope, steps, step_idx=0, _depth=0):
    """Walk elaborated generate block scopes according to parsed mangling steps."""
    if scope is None or _depth > 16:
        return []
    if step_idx >= len(steps):
        return [scope]
    step_kind, label, target_idx = steps[step_idx]
    if step_kind in ("blk", "kblk"):
        if step_kind == "blk" and label is not None:
            if hasattr(scope, "find"):
                try:
                    m = scope.find(label)
                except Exception:
                    m = None
                if m is not None and _is_gen_block(m):
                    if getattr(m, "isUninstantiated", False):
                        return []
                    return _find_gen_slot_scopes(m, steps, step_idx + 1, _depth + 1)
            out = []
            try:
                members = list(scope)
            except TypeError:
                return out
            for m in members:
                if _is_gen_block(m) and not getattr(m, "isUninstantiated", False):
                    out.extend(_find_gen_slot_scopes(m, steps, step_idx, _depth + 1))
            return out
        genblk_hits = []
        other_hits = []
        try:
            members = list(scope)
        except TypeError:
            return []
        for m in members:
            if _is_gen_block(m) and not getattr(m, "isUninstantiated", False):
                res = _find_gen_slot_scopes(m, steps, step_idx + 1, _depth + 1)
                if res:
                    if _GENBLK_ANON_RE.match(str(getattr(m, "name", ""))):
                        genblk_hits.extend(res)
                    else:
                        other_hits.extend(res)
        if genblk_hits:
            return genblk_hits
        if other_hits:
            return other_hits
        if step_kind == "kblk":
            return _find_gen_slot_scopes(scope, steps, step_idx + 1, _depth + 1)
        return []
    if label is not None:
        if hasattr(scope, "find"):
            try:
                m = scope.find(label)
            except Exception:
                m = None
            if m is not None and _is_gen_block_array(m):
                slot = _slot_at_gen_index(m, target_idx)
                if slot is None:
                    return []
                return _find_gen_slot_scopes(slot, steps, step_idx + 1, _depth + 1)
        out = []
        try:
            members = list(scope)
        except TypeError:
            return out
        for m in members:
            if _is_gen_block(m) and not getattr(m, "isUninstantiated", False):
                out.extend(_find_gen_slot_scopes(m, steps, step_idx, _depth + 1))
        return out
    genblk_hits = []
    other_hits = []
    try:
        members = list(scope)
    except TypeError:
        return []
    for m in members:
        if getattr(m, "isUninstantiated", False):
            continue
        if _is_gen_block_array(m):
            slot = _slot_at_gen_index(m, target_idx)
            if slot is not None:
                res = _find_gen_slot_scopes(slot, steps, step_idx + 1, _depth + 1)
                if res:
                    if _GENBLK_ANON_RE.match(str(getattr(m, "name", ""))):
                        genblk_hits.extend(res)
                    else:
                        other_hits.extend(res)
        elif _is_gen_block(m):
            sub = _find_gen_slot_scopes(m, steps, step_idx, _depth + 1)
            if sub:
                other_hits.extend(sub)
    return genblk_hits if genblk_hits else other_hits


def _find_var_in_gen_slot(slot_scope, sig_name, _depth=0):
    """Locate Variable/Net `sig_name` within `slot_scope` (descending into GenerateBlocks only)."""
    if slot_scope is None or _depth > 16:
        return None
    if hasattr(slot_scope, "find"):
        try:
            sym = slot_scope.find(sig_name)
        except Exception:
            sym = None
        if sym is not None and _is_var_or_net(sym):
            return sym
    try:
        members = list(slot_scope)
    except TypeError:
        return None
    for m in members:
        if _is_gen_block(m) and not getattr(m, "isUninstantiated", False):
            found = _find_var_in_gen_slot(m, sig_name, _depth + 1)
            if found is not None:
                return found
    return None


def _type_bit_width_for_mangled(sym, member_tail, nesting, saw_range):
    """Resolve bit width of `sym` after member drill and trailing index unwraps."""
    t = getattr(sym, "type", None)
    if t is None:
        return None
    rem = nesting
    for nm in member_tail:
        ct = getattr(t, "canonicalType", t)
        while True:
            is_array = getattr(ct, "isPackedArray", False) or getattr(ct, "isUnpackedArray", False)
            if not is_array:
                break
            elem = getattr(ct, "arrayElementType", None) or getattr(ct, "elementType", None)
            if elem is None:
                break
            if rem > 0:
                rem -= 1
            t = elem
            ct = getattr(t, "canonicalType", t)
        found = False
        try:
            for m in ct:
                if getattr(m, "name", "") == nm:
                    t = getattr(m, "type", t)
                    found = True
                    break
        except Exception:
            pass
        if not found:
            return None
    for _ in range(rem):
        ct = getattr(t, "canonicalType", t)
        elem = (
            getattr(ct, "arrayElementType", None)
            or getattr(ct, "elementType", None)
            or getattr(t, "arrayElementType", None)
            or getattr(t, "elementType", None)
        )
        if elem is None:
            _bw = getattr(ct, "bitWidth", None)
            if _bw is None:
                _bw = getattr(t, "bitWidth", None)
            if (
                not saw_range
                and _bw is not None
                and int(_bw) >= 1
                and (getattr(ct, "isIntegral", False) or getattr(t, "isIntegral", False))
            ):
                return 1
            return None
        t = elem
    bw = getattr(t, "bitWidth", None)
    return int(bw) if bw is not None else None


def _gen_mangled_r3_width(nm, elaborator_inst_map=None):
    """Resolve width of a generate-mangled local signal from the exact elaborated slot first."""
    if not nm or "S" not in nm:
        return 0
    cleaned, nesting, saw_range = strip_top_level_brackets(nm)
    cache = fo4_state._GEN_MANGLED_WIDTH_CACHE
    ck = (
        id(elaborator_inst_map),
        fo4_state._W1_GENERATION[0],
        cleaned,
        nesting,
        saw_range,
        fo4_state._R3_SCOPE[0],
        fo4_state._R3_TOP[0],
    )
    if ck in cache:
        cv = cache[ck]
        if cv is not None:
            return cv
        w, _k, _r = _r3_resolve(nm)
        return w if isinstance(w, int) and w > 1 else 0
    parts = cleaned.split(".")
    parsed = None
    m_idx = -1
    for k in range(len(parts) - 1, -1, -1):
        cand = _parse_gen_mangled_leaf(parts[k])
        if cand is not None:
            parsed = cand
            m_idx = k
            break
    if parsed is None:
        cache[ck] = 0
        return 0
    steps, sig_name = parsed
    inst_path = ".".join(parts[:m_idx]) or fo4_state._R3_SCOPE[0] or fo4_state._R3_TOP[0]
    member_tail = parts[m_idx + 1:]
    primary_body = None
    if inst_path:
        if elaborator_inst_map is not None:
            primary_body = elaborator_inst_map.get(inst_path)
        if primary_body is None:
            primary_body = fo4_state._PSIG_WIDTH_BODIES.get(inst_path)
    bodies = []
    pdname = ""
    if primary_body is not None:
        bodies.append(primary_body)
        seen_ids = {id(primary_body)}
        _pdefn = getattr(primary_body, "definition", None)
        pdname = getattr(_pdefn, "name", "") if _pdefn is not None else ""
        _alts = fo4_state._SITEFOLD_ALT_BODIES.get(inst_path)
        _path_bodies = fo4_state._PATH_PSIG_BODIES.get((inst_path, pdname)) if pdname else None
        for _src in (_alts or (), _path_bodies or ()):
            for _b in _src:
                if _b is None or id(_b) in seen_ids:
                    continue
                if pdname:
                    _bdn = getattr(getattr(_b, "definition", None), "name", "")
                    if _bdn and _bdn != pdname:
                        continue
                seen_ids.add(id(_b))
                bodies.append(_b)
    if bodies:
        all_named = all(lbl is not None for _kt, lbl, _ix in steps)
        resolved_widths = []
        for _b in bodies:
            b_ws = []
            for slot_scope in _find_gen_slot_scopes(_b, steps):
                sym = _find_var_in_gen_slot(slot_scope, sig_name)
                if sym is not None:
                    bw = _type_bit_width_for_mangled(sym, member_tail, nesting, saw_range)
                    if bw is not None:
                        b_ws.append(bw)
            if not b_ws:
                continue
            if all_named:
                resolved_widths.append(max(b_ws))
            elif len(set(b_ws)) == 1:
                resolved_widths.append(b_ws[0])
        if resolved_widths:
            w = max(resolved_widths)
            res_w = w if w > 1 else 0
            cache[ck] = res_w
            return res_w
        if pdname:
            if pdname in fo4_state._PSIG_LAZY_RECIPES:
                cache[ck] = 0
                return 0
            spec_cnt = sum(
                1 for _k in fo4_state._PSIG_MODULE_MAP
                if isinstance(_k, tuple) and _k and _k[0] == pdname
            )
            if spec_cnt > 1:
                cache[ck] = 0
                return 0
    cache[ck] = None
    w, _k, _r = _r3_resolve(nm)
    return w if isinstance(w, int) and w > 1 else 0


def _p1_is_ff_q(name, global_signal_map):
    """W2-C1 (P1 billing split): is this startpoint signal a flop Q? Fast
    path is the exact self+'_dpin' probe; otherwise reuse the QPIN probe
    ladder (bracket / struct-field / array-base aware) so billing agrees
    with the miss classifier's notion of "flop Q read"."""
    if not name:
        return False
    if (name + "_dpin") in global_signal_map:
        return True
    return _classify_miss_new(name, global_signal_map) == "QPIN"


def _classify_miss_new(name, global_signal_map):
    """EPSILON refined classifier (log-only; A3). Precedence:
    QPIN (bracket/struct-field-aware) > INPUT_PORT > STARTPOINT (incl.
    input-struct-field, and above NAMEFORM) > NAMEFORM > OTHER."""
    for _cand in _qpin_probe_candidates(name):
        if (_cand + "_dpin") in global_signal_map:
            return "QPIN"                      # normalized / field-stripped exact
        _base = _cand.split('[')[0]
        if (_base + "_dpin") in global_signal_map:
            return "QPIN"                      # brackets-stripped scalar flop
        if _base in fo4_state._DPIN_ARRAY_BASES:
            return "QPIN"                      # base[gv]_dpin sibling (symbolic site)
    _leaf = name.rsplit('.', 1)[-1].split('[')[0]
    if _leaf and _leaf in fo4_state._INPUT_PORT_LEAVES and _leaf not in fo4_state._TOP_INPUT_LEAVES:
        return "INPUT_PORT"
    if _leaf and _leaf in fo4_state._TOP_INPUT_LEAVES:
        return "STARTPOINT"                    # R1: above NAMEFORM
    # R4: input-struct-field -- the FIELD leaf misses the port sets, but a
    # base segment (up to 3 trailing segments stripped) is a top input port.
    _head = name
    for _ in range(3):
        if '.' not in _head:
            break
        _head = _head.rsplit('.', 1)[0]
        _hleaf = _head.rsplit('.', 1)[-1].split('[')[0]
        if _hleaf and _hleaf in fo4_state._TOP_INPUT_LEAVES:
            return "STARTPOINT"
    if fo4_state._NAMEFORM_RE.search(name):
        return "NAMEFORM"
    return "OTHER"


def _make_signed_lookup(elaborator_inst_map, path_cache=None, ssa_memo=None):
    """Build a fail-closed IEEE 1800 signedness lookup from elaborated symbols."""
    def _compute(path):
        cleaned, nesting, _saw_rng = strip_top_level_brackets(path)
        if _saw_rng:
            return Signedness.UNSIGNED
        parts = cleaned.split(".")
        if len(parts) < 2:
            return Signedness.UNKNOWN
        for split_at in range(len(parts) - 1, 0, -1):
            inst_path = ".".join(parts[:split_at])
            member_path = parts[split_at:]
            body = elaborator_inst_map.get(inst_path)
            if body is None:
                body = fo4_state._PSIG_WIDTH_BODIES.get(inst_path)
            if body is None:
                continue
            try:
                sym = body.find(member_path[0])
                if sym is None:
                    continue
                t = getattr(sym, "type", None)
                if t is None:
                    continue
                rem = nesting
                for nm in member_path[1:]:
                    ct = getattr(t, "canonicalType", t)
                    while getattr(ct, "isPackedArray", False) or getattr(ct, "isUnpackedArray", False):
                        elem = getattr(ct, "arrayElementType", None) or getattr(ct, "elementType", None)
                        if elem is None:
                            return Signedness.UNKNOWN
                        if rem > 0:
                            rem -= 1
                        t = elem
                        ct = getattr(t, "canonicalType", t)
                    found = False
                    for mem in ct:
                        if getattr(mem, "name", "") == nm:
                            t = getattr(mem, "type", t)
                            found = True
                            break
                    if not found:
                        return Signedness.UNKNOWN
                ct = getattr(t, "canonicalType", t)
                while rem > 0:
                    if getattr(ct, "isUnpackedArray", False):
                        elem = getattr(ct, "arrayElementType", None) or getattr(ct, "elementType", None)
                        if elem is None:
                            return Signedness.UNKNOWN
                        rem -= 1
                        t = elem
                        ct = getattr(t, "canonicalType", t)
                    elif getattr(ct, "isPackedArray", False):
                        return Signedness.UNSIGNED
                    else:
                        return Signedness.UNKNOWN
                if getattr(ct, "isIntegral", False):
                    is_s = getattr(ct, "isSigned", None)
                    if is_s is True:
                        return Signedness.SIGNED
                    if is_s is False:
                        return Signedness.UNSIGNED
                return Signedness.UNKNOWN
            except Exception:
                return Signedness.UNKNOWN
        return Signedness.UNKNOWN

    _active_sids = set()

    def _lookup(node_or_name):
        if isinstance(node_or_name, synth_ir.AST_NODE_TYPES) and node_or_name.get("kind") == "ArtificialSsaSlot":
            _sid = (node_or_name.get("slot_tag") or {}).get("text", "")
            if _sid and ssa_memo is not None:
                _sc = ssa_memo.get(("__slot__", _sid))
                if _sc is not None:
                    return _sc
            if _sid and _sid not in _active_sids:
                for _env in reversed(fo4_state._SSA_EXPR_STACK):
                    if _sid in _env:
                        _active_sids.add(_sid)
                        try:
                            _sres = infer_signedness(_env[_sid], signed_lookup=_lookup, _memo=ssa_memo)
                        finally:
                            _active_sids.discard(_sid)
                        if ssa_memo is not None and len(ssa_memo) < 4096:
                            ssa_memo[("__slot__", _sid)] = _sres
                        return _sres
            _ds = node_or_name.get("__decl_signed")
            if _ds is True:
                return Signedness.SIGNED
            if _ds is False:
                return Signedness.UNSIGNED
            return Signedness.UNKNOWN
        path = node_or_name if isinstance(node_or_name, str) else extract_single_name(node_or_name)
        if not path or "[?]" in path or not elaborator_inst_map:
            return Signedness.UNKNOWN
        if path_cache is not None:
            cached = path_cache.get(path)
            if cached is not None:
                return cached
        res = _compute(path)
        if path_cache is not None and len(path_cache) < 16384:
            path_cache[path] = res
        return res

    return _lookup


def _safe_param_map():
    """Return global param map excluding collided, overridable, signal, non-param, and port names."""
    cm = fo4_state._GLOBAL_PARAM_VALUES
    coll = fo4_state._PARAM_COLLISION_DEFAULTED
    over = fo4_state._OVERRIDABLE_PARAM_NAMES
    nonp = fo4_state._NONPARAM_LEAF_NAMES
    sigs = fo4_state._SIGNAL_LEAF_NAMES
    ports = fo4_state._KNOWN_PORTS
    if not coll and not over and not nonp and not sigs and not ports:
        return cm
    key = (
        id(cm), len(cm),
        id(coll), len(coll),
        id(over), len(over),
        id(nonp), len(nonp),
        id(sigs), len(sigs),
        id(ports), len(ports),
    )
    cache = fo4_state._SAFE_PARAM_MAP_CACHE
    if cache.get("key") == key:
        return cache["map"]
    excl = coll | over | nonp | sigs | ports
    res = {k: v for k, v in cm.items() if k not in excl and k.rsplit(".", 1)[-1] not in excl}
    cache["key"] = key
    cache["map"] = res
    return res


def _uncollided_global_params():
    """Return global param map excluding collided parameter names (KEEP-56)."""
    cm = fo4_state._GLOBAL_PARAM_VALUES
    coll = fo4_state._PARAM_COLLISION_DEFAULTED
    if not coll:
        return cm
    key = (id(cm), len(cm), id(coll), len(coll))
    cache = fo4_state._SAFE_PARAM_MAP_CACHE
    if cache.get("uncollided_key") == key:
        return cache["uncollided_map"]
    res = {k: v for k, v in cm.items() if k not in coll and k.rsplit(".", 1)[-1] not in coll}
    cache["uncollided_key"] = key
    cache["uncollided_map"] = res
    return res


def _eval_const_int_scoped(node):
    """Evaluate a constant int expression via safe global map, instance overlay, then uncollided global."""
    safe_pm = _safe_param_map()
    val = _eval_const_int(node, safe_pm)
    if val is not None:
        return val
    if isinstance(node, synth_ir.AST_NODE_TYPES) and node.get("kind") == "IdentifierName":
        nm = get_text_safe(node.get("identifier", {}))
        leaf = nm.rsplit(".", 1)[-1] if "." in nm else nm
        if (leaf not in fo4_state._GLOBAL_PARAM_VALUES
                and leaf not in fo4_state._PARAM_COLLISION_DEFAULTED
                and leaf not in fo4_state._OVERRIDABLE_PARAM_NAMES):
            return None
    pm = _inst_overlay_pm_for_node(node)
    if pm is not None:
        val = _eval_const_int(node, pm)
        if val is not None:
            return val
    ugp = _uncollided_global_params()
    if ugp is not safe_pm:
        return _eval_const_int(node, ugp)
    return None


def _safe_const_int(node):
    """Evaluate unsigned leaf const int failing closed on '1, casts, signed, compound, and excluded params."""
    return eval_safe_unsigned_leaf_int(node, _safe_param_map())


def _all_literal_int_brackets(suffix):
    """True iff suffix consists solely of canonical decimal integer bracket groups."""
    return bool(suffix) and re.fullmatch(r"(?:\[(?:0|[1-9][0-9]*)\])+", suffix) is not None


_LIT_ZERO_CAND_KINDS = frozenset((
    "UnbasedUnsizedLiteralExpression",
    "IntegerLiteralExpression",
    "IntegerVectorExpression",
    "IdentifierName",
    "ParenthesizedExpression",
    "OrderedArgument",
    "SimplePropertyExpr",
    "SimpleSequenceExpr",
))


def _is_lit_zero_node(n):
    """True only for literal '0 or a safe unsigned leaf const equal to 0."""
    if not isinstance(n, synth_ir.AST_NODE_TYPES) or n.get("kind", "") not in _LIT_ZERO_CAND_KINDS:
        return False
    return is_safe_zero_leaf(n, _safe_param_map())


def _has_partial_or_member_override(nm, global_signal_map):
    """True when any element ([...]) or struct-member (.field) override exists for `nm`."""
    if fo4_state._ARRAY_BASE_INDEX.get(nm + "[") or (nm in fo4_state._DOT_CHILD_BASES):
        return True
    if not fo4_state._ARRAY_BASE_INDEX and not fo4_state._DOT_CHILD_BASES:
        pfx_a = nm + "["
        pfx_s = nm + "."
        return any(
            not k.endswith("_dpin") and (k.startswith(pfx_a) or k.startswith(pfx_s))
            for k in global_signal_map
        )
    return False


def _leading_int_brackets(tail):
    """Parse consecutive leading [nonneg_int] tokens from `tail` -> (tuple_of_ints, rest)."""
    idxs = []
    pos = 0
    n = len(tail)
    while pos < n and tail[pos] == "[":
        close = tail.find("]", pos + 1)
        if close < 0:
            break
        tok = tail[pos + 1:close].strip()
        if not tok.isdigit():
            break
        idxs.append(int(tok))
        pos = close + 1
    return tuple(idxs), tail[pos:]


def _has_conflicting_signal_map_write(nm, global_signal_map):
    """True when any descendant, non-zero ancestor, or overlapping non-zero sibling exists."""
    if _has_partial_or_member_override(nm, global_signal_map):
        return True
    # Ancestor check: walk '.' and '[' boundaries at bracket depth 0.
    depth = 0
    first_br = -1
    br_sites = []
    idx_active = bool(fo4_state._ARRAY_BASE_INDEX)
    dot_active = bool(fo4_state._DOT_CHILD_BASES)
    for i, ch in enumerate(nm):
        if ch == "[":
            if depth == 0:
                if first_br < 0:
                    first_br = i
                br_sites.append(i)
                anc = nm[:i]
                if anc in global_signal_map:
                    anc_drv = global_signal_map[anc]
                    if not (isinstance(anc_drv, synth_ir.AST_NODE_TYPES) and _is_lit_zero_node(anc_drv)):
                        return True
                if dot_active:
                    if anc in fo4_state._DOT_CHILD_BASES:
                        pfx_d = anc + "."
                        for k, v in global_signal_map.items():
                            if (not k.endswith("_dpin") and k.startswith(pfx_d)
                                    and not (isinstance(v, synth_ir.AST_NODE_TYPES) and _is_lit_zero_node(v))):
                                return True
                else:
                    pfx_d = anc + "."
                    if any(
                        not k.endswith("_dpin") and k.startswith(pfx_d)
                        and not (isinstance(v, synth_ir.AST_NODE_TYPES) and _is_lit_zero_node(v))
                        for k, v in global_signal_map.items()
                    ):
                        return True
            depth += 1
        elif ch == "]":
            if depth > 0:
                depth -= 1
        elif ch == "." and depth == 0:
            anc = nm[:i]
            if anc in global_signal_map:
                anc_drv = global_signal_map[anc]
                if not (isinstance(anc_drv, synth_ir.AST_NODE_TYPES) and _is_lit_zero_node(anc_drv)):
                    return True
            anc_pfx = anc + "["
            if idx_active:
                _abi_key = anc[:anc.index("[") + 1] if "[" in anc else anc_pfx
                anc_entries = (
                    k for k in fo4_state._ARRAY_BASE_INDEX.get(_abi_key, ())
                    if k.startswith(anc_pfx)
                )
            else:
                anc_entries = (k for k in global_signal_map if k.startswith(anc_pfx))
            for k in anc_entries:
                if k.endswith("_dpin"):
                    continue
                k_drv = global_signal_map.get(k)
                if not (isinstance(k_drv, synth_ir.AST_NODE_TYPES) and _is_lit_zero_node(k_drv)):
                    return True
    if first_br < 0:
        return False
    # Sibling check for every array prefix in `nm`.
    for br_i in br_sites:
        arr_base = nm[:br_i]
        nm_tail = nm[br_i:]
        nm_idxs, _ = _leading_int_brackets(nm_tail)
        if idx_active:
            entries = fo4_state._ARRAY_BASE_INDEX.get(nm[:first_br + 1], ())
        else:
            pfx_a = arr_base + "["
            entries = [k for k in global_signal_map if k.startswith(pfx_a)]
        arr_pfx = arr_base + "["
        for k in entries:
            if k == nm or k.endswith("_dpin") or not k.startswith(arr_pfx):
                continue
            k_drv = global_signal_map.get(k)
            if isinstance(k_drv, synth_ir.AST_NODE_TYPES) and _is_lit_zero_node(k_drv):
                continue
            if (
                k.startswith(nm + "[")
                or k.startswith(nm + ".")
                or nm.startswith(k + "[")
                or nm.startswith(k + ".")
            ):
                return True
            k_tail = k[br_i:]
            k_idxs, _ = _leading_int_brackets(k_tail)
            if not any(a != b for a, b in zip(nm_idxs, k_idxs)):
                return True
    return False


def _is_proven_const_zero(expr, st, global_signal_map):
    """True when expr is proven identically zero (literal '0/0 or literal-0 driver)."""
    if _is_lit_zero_node(expr):
        return True
    if not delay_memo._is_const_only(st):
        return False
    if (len(st) == 1 and isinstance(st[0], synth_ir.AST_NODE_TYPES)
            and st[0].get("operator") == "Const/Param"
            and st[0].get("signal") == "[high-slice-0]"):
        return True
    cur = _unwrap_parens_shallow(expr)
    if not isinstance(cur, synth_ir.AST_NODE_TYPES) or cur.get("kind") not in (
        "IdentifierName", "IdentifierSelectName",
        "MemberAccessExpression", "ElementSelectExpression", "ScopedName",
    ):
        return False
    nm = get_node_name(cur)
    if nm and nm in global_signal_map:
        if _has_conflicting_signal_map_write(nm, global_signal_map):
            return False
        drv = global_signal_map.get(nm)
        return isinstance(drv, synth_ir.AST_NODE_TYPES) and _is_lit_zero_node(drv)
    if nm and "[" in nm and "[?]" not in nm:
        base = nm.split("[", 1)[0]
        blen = len(base)
        if not _all_literal_int_brackets(nm[blen:]):
            return False
        if _has_conflicting_signal_map_write(nm, global_signal_map):
            return False
        drv = global_signal_map.get(base)
        if isinstance(drv, synth_ir.AST_NODE_TYPES) and _is_lit_zero_node(drv):
            return True
    return False


def _is_proven_1b(expr_node, elaborator_inst_map):
    """True iff expr_node is an elaborated 1-bit signal (not a defaulted probe)."""
    cur = expr_node
    for _ in range(6):
        cur = _unwrap_prop_seq_expr(cur)
        if isinstance(cur, synth_ir.AST_NODE_TYPES) and cur.get("kind") == "ParenthesizedExpression":
            nxt = cur.get("expression") or cur.get("expr")
            if isinstance(nxt, synth_ir.AST_NODE_TYPES):
                cur = nxt
                continue
        break
    if not isinstance(cur, synth_ir.AST_NODE_TYPES):
        return False
    if cur.get("kind") in ("IdentifierSelectName", "ElementSelectExpression") and _has_part_select(cur):
        return False
    if cur.get("kind") not in (
            "IdentifierName", "IdentifierSelectName",
            "MemberAccessExpression", "ScopedName", "ElementSelectExpression"):
        return False
    nm = extract_single_name(cur)
    if not nm or "[?]" in nm or ":" in nm:
        return False
    w = delay_memo._ACTIVE_SERVICES[0].get_bit_width_from_elaborator(elaborator_inst_map, nm)
    return bool(w == 1 and not fo4_state._LAST_WIDTH_DEFAULTED[0])


def _is_self_q_expr(arm, current_path):
    """True iff arm directly reads this root endpoint's own register Q."""
    an = arm
    for _ in range(6):
        an = _unwrap_prop_seq_expr(an)
        if isinstance(an, synth_ir.AST_NODE_TYPES) and an.get("kind") == "ParenthesizedExpression":
            an = an.get("expression") or an.get("expr") or {}
        else:
            break
    if isinstance(an, synth_ir.AST_NODE_TYPES) and an.get("kind") in (
            "IdentifierName", "IdentifierSelectName",
            "MemberAccessExpression", "ScopedName"):
        xn = extract_single_name(an)
        if xn and (xn + "_dpin") in current_path:
            return True
    return False


def _has_incomplete_stop(st):
    """True iff stage chain contains LoopBreak or any non-INPUT_PORT stop."""
    if not st:
        return False
    s = st[0]
    if not isinstance(s, synth_ir.AST_NODE_TYPES):
        return False
    if s.get("operator") == "LoopBreak":
        return True
    stop = s.get("stop")
    return isinstance(stop, synth_ir.AST_NODE_TYPES) and stop.get("cls") != "INPUT_PORT"


def _has_loopbreak_or_trunc(st):
    """True iff stage chain contains LoopBreak or TRUNCATION/LOOP_BREAK/TIMEOUT stop."""
    if not st:
        return False
    s = st[0]
    if not isinstance(s, synth_ir.AST_NODE_TYPES):
        return False
    if s.get("operator") == "LoopBreak":
        return True
    stop = s.get("stop")
    return isinstance(stop, synth_ir.AST_NODE_TYPES) and stop.get("cls") in ("TRUNCATION", "LOOP_BREAK", "TIMEOUT")


_INTRINSIC_1B_KINDS = frozenset((
    "EqualityExpression", "InequalityExpression",
    "CaseEqualityExpression", "CaseInequalityExpression",
    "WildcardEqualityExpression", "WildcardInequalityExpression",
    "LessThanExpression", "GreaterThanExpression",
    "LessThanEqualExpression", "GreaterThanEqualExpression",
    "LogicalAndExpression", "LogicalOrExpression",
    "LogicalImplicationExpression", "LogicalEquivalenceExpression",
    "UnaryLogicalNotExpression",
    "UnaryBitwiseAndExpression", "UnaryBitwiseOrExpression",
    "UnaryBitwiseXorExpression", "UnaryBitwiseNandExpression",
    "UnaryBitwiseNorExpression", "UnaryBitwiseXnorExpression",
))


_INTRINSIC_1B_BINOPS = frozenset(("==", "!=", "===", "!==", "==?", "!=?", "<", ">", "<=", ">=", "&&", "||", "->", "<->"))


_INTRINSIC_1B_UNOPS = frozenset(("!", "|", "&", "^", "~|", "~&", "~^", "^~"))


def _make_strict_width_fn(global_signal_map, elaborator_inst_map):
    """Width lookup immune to stale defaulted flags on _NODE_WIDTH_CACHE hits (D1)."""
    def _w(_nd):
        cur = _unwrap_parens_shallow(_nd)
        if not isinstance(cur, synth_ir.AST_NODE_TYPES):
            return None
        ck = cur.get("kind", "")
        if ck == "IntegerVectorExpression":
            sz = cur.get("size")
            stxt = (sz.get("text", "") if isinstance(sz, dict) else "").strip()
            return int(stxt) if (stxt.isdigit() and int(stxt) > 0) else None
        if ck in _INTRINSIC_1B_KINDS:
            return 1
        tok = cur.get("operatorToken")
        op_txt = (get_text_safe(tok) if isinstance(tok, dict) else (cur.get("operator") or "")).strip()
        if isinstance(cur.get("left"), synth_ir.AST_NODE_TYPES) and isinstance(cur.get("right"), synth_ir.AST_NODE_TYPES) and op_txt in _INTRINSIC_1B_BINOPS:
            return 1
        if isinstance(cur.get("operand"), synth_ir.AST_NODE_TYPES) and cur.get("left") is None and cur.get("right") is None and op_txt in _INTRINSIC_1B_UNOPS:
            return 1
        if ck in (
            "IdentifierName", "IdentifierSelectName",
            "MemberAccessExpression", "ScopedName", "ElementSelectExpression",
        ):
            nm = extract_single_name(cur)
            if nm and "[?]" not in nm and ":" not in nm and not _has_part_select(cur):
                ew = delay_memo._ACTIVE_SERVICES[0].get_bit_width_from_elaborator(elaborator_inst_map, nm)
                if ew > 0 and not fo4_state._LAST_WIDTH_DEFAULTED[0]:
                    return ew
            return 1 if _is_proven_1b(cur, elaborator_inst_map) else None
        w = _node_width(cur, global_signal_map, elaborator_inst_map)
        if w >= 2:
            return w
        if w == 1 and _is_proven_1b(cur, elaborator_inst_map):
            return 1
        return None
    return _w


def _expr_exact_width(node, strict_w_fn):
    """Return exact self-determined bit-width for literals, concats, and signals."""
    n = _unwrap_parens_shallow(node)
    if not isinstance(n, synth_ir.AST_NODE_TYPES):
        return None
    if contains_unsized_fill_one(n):
        return None
    k = n.get("kind", "")
    if k == "IntegerVectorExpression":
        sz = n.get("size")
        stxt = (sz.get("text", "") if isinstance(sz, dict) else "").strip()
        if stxt.isdigit() and int(stxt) > 0:
            return int(stxt)
        return None
    if k == "ConcatenationExpression":
        total = 0
        items = [
            e for e in (n.get("expressions") or [])
            if isinstance(e, synth_ir.AST_NODE_TYPES) and e.get("kind") not in ("Comma", "CommaToken")
        ]
        if not items:
            return None
        for e in items:
            ew = _expr_exact_width(e, strict_w_fn)
            if ew is None:
                return None
            total += ew
        return total if total > 0 else None
    return strict_w_fn(n)


def _is_lsb0_packed_vector(elaborator_inst_map, nm):
    """Return (True, width) iff nm resolves to a simple LSB-0 packed [W-1:0] vector."""
    if not nm or not elaborator_inst_map or "[" in nm or "." not in nm:
        return (False, 0)
    _lkey = (id(elaborator_inst_map), fo4_state._W1_GENERATION[0], nm)
    _lc = fo4_state._LSB0_VEC_CACHE.get(_lkey)
    if _lc is not None and _lc[0] is elaborator_inst_map:
        return _lc[1]
    res = (False, 0)
    inst_path, sig = nm.rsplit(".", 1)
    body = elaborator_inst_map.get(inst_path)
    if body is not None:
        try:
            sym = body.find(sig)
            if sym is not None:
                t = getattr(sym, "type", None)
                if t is not None and getattr(t, "isIntegral", False) and getattr(t, "isSimpleBitVector", False):
                    fr = getattr(t, "fixedRange", None)
                    if fr is not None:
                        left = getattr(fr, "left", None)
                        right = getattr(fr, "right", None)
                        lower = getattr(fr, "lower", None)
                        if (
                            isinstance(left, int)
                            and isinstance(right, int)
                            and isinstance(lower, int)
                            and right == 0
                            and lower == 0
                            and left >= 0
                        ):
                            res = (True, left + 1)
        except Exception:
            res = (False, 0)
    fo4_state._LSB0_VEC_CACHE[_lkey] = (elaborator_inst_map, res)
    return res


def _parse_static_bit_select(name):
    """Parse `base[k]` with canonical decimal int k; return (base, k) or None."""
    if not name or "[" not in name or not name.endswith("]"):
        return None
    base, rest = name.split("[", 1)
    m = re.fullmatch(r"(0|[1-9][0-9]*)\]", rest)
    if not m or not base:
        return None
    return (base, int(m.group(1)))


def _parse_static_slice_bounds(name):
    """Parse `base[hi:lo]` or `base[k]` with canonical decimal ints; return (base, hi, lo) or None."""
    if not name or "[" not in name or not name.endswith("]"):
        return None
    base, rest = name.split("[", 1)
    if not base:
        return None
    inner = rest[:-1]
    if ":" not in inner:
        if inner and inner.isascii() and inner.isdigit() and (len(inner) == 1 or inner[0] != "0"):
            b = int(inner)
            return (base, b, b)
        return None
    hi_s, sep, lo_s = inner.partition(":")
    if (sep and ":" not in lo_s
            and hi_s and hi_s.isascii() and hi_s.isdigit() and (len(hi_s) == 1 or hi_s[0] != "0")
            and lo_s and lo_s.isascii() and lo_s.isdigit() and (len(lo_s) == 1 or lo_s[0] != "0")):
        hi, lo = int(hi_s), int(lo_s)
        if hi >= lo:
            return (base, hi, lo)
    return None


def _unwrap_parens_shallow(node, limit=6):
    cur = node
    for _ in range(limit):
        cur = _unwrap_prop_seq_expr(cur)
        if isinstance(cur, synth_ir.AST_NODE_TYPES) and cur.get("kind") == "ParenthesizedExpression":
            nxt = cur.get("expression") or cur.get("expr")
            if isinstance(nxt, synth_ir.AST_NODE_TYPES):
                cur = nxt
                continue
        break
    return cur


_FLIP_CMP_OP = MappingProxyType({
    "<": ">",
    "<=": ">=",
    ">": "<",
    ">=": "<=",
    "==": "==",
    "!=": "!=",
})


def _match_add_const_cmp(op, left, right, const_map):
    """Match `(x + C1) <op> C2` (or commutative/flipped) with safe unsigned consts."""
    if op not in _FLIP_CMP_OP:
        return None
    l_c = _eval_safe_const_int(left, const_map, allow_signed=False)
    r_c = _eval_safe_const_int(right, const_map, allow_signed=False)
    if r_c is not None and l_c is None:
        add_n, c2_n, c2, eff_op = _unwrap_parens_shallow(left), right, r_c, op
    elif l_c is not None and r_c is None:
        add_n, c2_n, c2, eff_op = _unwrap_parens_shallow(right), left, l_c, _FLIP_CMP_OP[op]
    else:
        return None
    if not isinstance(add_n, synth_ir.AST_NODE_TYPES):
        return None
    a_tok = add_n.get("operatorToken")
    a_op = (get_text_safe(a_tok) if isinstance(a_tok, dict) else (add_n.get("operator") or "")).strip()
    if a_op != "+":
        return None
    al = add_n.get("left")
    ar = add_n.get("right")
    if not isinstance(al, synth_ir.AST_NODE_TYPES) or not isinstance(ar, synth_ir.AST_NODE_TYPES):
        return None
    alc = _eval_safe_const_int(al, const_map, allow_signed=False)
    arc = _eval_safe_const_int(ar, const_map, allow_signed=False)
    if arc is not None and alc is None:
        return (add_n, al, ar, arc, c2_n, c2, eff_op)
    if alc is not None and arc is None:
        return (add_n, ar, al, alc, c2_n, c2, eff_op)
    return None


def _is_bool_or_1b_en(pred_node, elaborator_inst_map, global_signal_map):
    """True iff pred_node is proven 1-bit or a boolean predicate expression."""
    p = _unwrap_parens_shallow(pred_node)
    if not isinstance(p, synth_ir.AST_NODE_TYPES):
        return False
    if _is_proven_1b(p, elaborator_inst_map):
        return True
    pk = p.get("kind", "")
    if pk in ("EqualityExpression", "InequalityExpression", "LogicalAndExpression", "LogicalOrExpression"):
        return True
    tok = p.get("operatorToken")
    op = (get_text_safe(tok) if isinstance(tok, dict) else (p.get("operator") or "")).strip()
    if op in ("==", "!=", "===", "!==", "<", "<=", ">", ">=", "&&", "||", "!"):
        return True
    return _make_strict_width_fn(global_signal_map, elaborator_inst_map)(p) == 1


def _ssa_width_sig_update(parent_sig, fnarg_items):
    """Update top entry of fo4_state._SSA_WIDTH_SIG from parent_sig and __fnarg_ bindings."""
    if not fo4_state._SSA_WIDTH_SIG or not fnarg_items:
        return
    if len(fnarg_items) <= 32 and len(fo4_state._SSA_WIDTH_CANON) < 4096:
        ckey = (parent_sig, fnarg_items)
        sig = fo4_state._SSA_WIDTH_CANON.get(ckey)
        if sig is None:
            fo4_state._SSA_WIDTH_SEQ[0] += 1
            sig = fo4_state._SSA_WIDTH_SEQ[0]
            fo4_state._SSA_WIDTH_CANON[ckey] = sig
    else:
        fo4_state._SSA_WIDTH_SEQ[0] += 1
        sig = fo4_state._SSA_WIDTH_SEQ[0]
    fo4_state._SSA_WIDTH_SIG[-1] = sig


def _collect_dyn_sels_from_sel(sel_node, depth=0):
    """Unwrap nested selector AST nodes and return potentially dynamic index expressions."""
    if depth > 8 or not isinstance(sel_node, synth_ir.AST_NODE_TYPES):
        return []
    sk = sel_node.get("kind", "")
    if sk in ("BitSelect", "ElementSelect"):
        inner = sel_node.get("expr") or sel_node.get("selector") or {}
        return _collect_dyn_sels_from_sel(inner, depth + 1)
    if sk in ("AscendingRangeSelect", "DescendingRangeSelect"):
        l = sel_node.get("left", {})
        return [l] if isinstance(l, synth_ir.AST_NODE_TYPES) else []
    if sk in ("SimpleRangeSelect", "RangeSelect"):
        return []
    return [sel_node]


# ---------------------------------------------------------------------------
# Lazy-splice composition (P2 walk-only-selected, lazy variant).
#
# Generate-nested instance sites are NOT composed at hierarchy-build time.
# Composing them eagerly registers every such site's module internals into
# global_signal_map -- on a real design that multiplies utility-module
# internals across tens of thousands of sites (observed 7071 -> 84316 signals)
# and turns child-internal signals into report endpoints. Instead:
#   - build_hybrid_hierarchy registers the site's PortCrossings as usual but
#     DEFERS the recursive composition, parking the exact recursion args in
#     fo4_state._LAZY_SITES keyed by the child instance path;
#   - when calculate_tree_delay first touches a signal underneath a deferred
#     site (identifier lookup miss), _lazy_splice_for composes that one site
#     by invoking the SAME build_hybrid_hierarchy call that eager composition
#     would have made -- so spliced values are identical to eager values --
#     then the lookup is retried;
#   - sites whose every elaborated occurrence is an UninstantiatedDef
#     (globally-unselected generate branch, per fo4_state._SITE_OCC) are parked as None:
#     never composed, the port stays a leaf/startpoint exactly as in the
#     pre-descent baseline. This also stops the unselected-branch cone from
#     leaking into real wires through the output PortCrossing + mux merge.
# Because the delay loop's `roots` snapshot is taken before tracing, spliced
# child-internal keys never become report endpoints.
# child instance path -> build_hybrid_hierarchy args, or None (blocked)


# (parent def name, child inst name) -> [n_concrete, n_uninstantiated]


# Defs reachable WITHOUT generate descent (the pre-descent baseline rule).
# Lazy deferral applies ONLY to types outside this set -- i.e. exactly the
# defs that generate descent newly admits. Sites of plain-reachable types
# keep the baseline's eager composition (including its endpoint set: e.g. a
# flop _dpin inside a generate-nested instance of a plain-reachable module
# was a report root at baseline and must stay one). This makes lazy-splice
# strictly additive over the baseline universe.


def _decl_node_width(n):
    """Return declared packed bit-width stamped on AST dict `n`, or 0 when absent/unresolved."""
    if not isinstance(n, synth_ir.AST_NODE_TYPES):
        return 0
    dw = n.get("__decl_width")
    if isinstance(dw, int) and not isinstance(dw, bool) and dw > 0:
        return dw
    dt = n.get("__decl_type")
    if isinstance(dt, tuple) and len(dt) == 3:
        mod, tname, mult = dt
        tw = _r3_type_width(tname, mod)
        if isinstance(tw, int) and tw > 0 and isinstance(mult, int) and mult > 0:
            return tw * mult
    return 0


def _decl_field_width(n, m_tag):
    """Resolve bit-width of dotted field `m_tag` from `__decl_type` via _R3_TYPES, else 0."""
    if not m_tag or not isinstance(n, synth_ir.AST_NODE_TYPES):
        return 0
    dt = n.get("__decl_type")
    if not (isinstance(dt, tuple) and len(dt) == 3):
        return 0
    mod, tname, _ = dt
    cur_t = _r3_lookup_type(tname, mod)
    if cur_t is None:
        return 0
    segs = [s for s in m_tag.split(".") if s]
    for idx, seg in enumerate(segs):
        if cur_t is None or cur_t.get("k") not in ("struct", "union"):
            return 0
        me = (cur_t.get("members") or {}).get(seg)
        if me is None:
            return 0
        if idx == len(segs) - 1:
            mw = _r3_entry_width(me, mod)
            return mw if isinstance(mw, int) and mw > 0 else 0
        _, upd, next_tn = me
        if upd > 0 or not next_tn:
            return 0
        cur_t = _r3_lookup_type(next_tn, mod)
    return 0


def _decl_field_select_width(n, m_tag, n_sels):
    """Resolve bit-width of indexed member `m_tag[...]` after peeling `n_sels` dims, else 0."""
    if not m_tag or n_sels <= 0 or not isinstance(n, synth_ir.AST_NODE_TYPES):
        return 0
    dt = n.get("__decl_type")
    if not (isinstance(dt, tuple) and len(dt) == 3):
        return 0
    mod, tname, _ = dt
    cur_t = _r3_lookup_type(tname, mod)
    if cur_t is None:
        return 0
    segs = [s for s in m_tag.split(".") if s]
    for idx, seg in enumerate(segs):
        if cur_t is None or cur_t.get("k") not in ("struct", "union"):
            return 0
        me = (cur_t.get("members") or {}).get(seg)
        if me is None:
            return 0
        dims, upd, next_tn = me
        if idx == len(segs) - 1:
            if dims is None or upd > 0:
                return 0
            all_dims = list(dims)
            cur_tn = next_tn
            _d = 0
            while cur_tn and _d < 8:
                nt = _r3_lookup_type(cur_tn, mod)
                if nt is None or nt.get("k") != "alias":
                    break
                if nt.get("dims") is None or nt.get("upd"):
                    return 0
                all_dims.extend(nt.get("dims") or ())
                cur_tn = nt.get("base")
                _d += 1
            if n_sels <= len(all_dims):
                rem_w = 1
                if cur_tn:
                    tw = _r3_type_width(cur_tn, mod)
                    if not (isinstance(tw, int) and tw > 0):
                        return 0
                    rem_w = tw
                for dm in all_dims[n_sels:]:
                    rem_w *= dm
                return rem_w if rem_w > 0 else 0
            return 1
        if upd > 0 or not next_tn:
            return 0
        cur_t = _r3_lookup_type(next_tn, mod)
    return 0


def _member_width_from_expr(expr, m_tag, elaborator_inst_map, bare_fallback=True):
    """Resolve bit width of dotted member `m_tag` on `expr` via elaborated symbol types.

    Returns exact bitWidth >= 1 (including 1 for 1-bit fields) on elaborated hit,
    or 0 when unknown (never falling back to the parent struct's full width)."""
    if not m_tag or not isinstance(expr, synth_ir.AST_NODE_TYPES):
        return 0
    _LEAF_KINDS = frozenset((
        "IdentifierName", "IdentifierSelectName", "MemberAccessExpression",
        "ElementSelectExpression", "ElementSelect", "ScopedName",
    ))
    _SKIP_KEYS = frozenset((
        "kind", "operator", "operatorToken", "attributes", "type",
        "selector", "selectors", "selects", "predicate", "conditions", "condition",
        "name", "key", "port", "port_name",
    ))
    first_nm = ""
    stack = [expr]
    seen = set()
    while stack:
        cur = stack.pop()
        if not isinstance(cur, synth_ir.AST_NODE_TYPES):
            continue
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        if cur.get("kind", "") in _LEAF_KINDS:
            nm = get_node_name(cur)
            if nm:
                first_nm = nm
                break
            continue
        children = []
        for kk, vv in cur.items():
            if kk in _SKIP_KEYS:
                continue
            if isinstance(vv, synth_ir.AST_NODE_TYPES):
                children.append(vv)
            elif isinstance(vv, list):
                for it in vv:
                    if isinstance(it, synth_ir.AST_NODE_TYPES):
                        children.append(it)
        for ch in reversed(children):
            stack.append(ch)
    if first_nm and elaborator_inst_map:
        cleaned, nesting, _saw_rng = strip_top_level_brackets(first_nm)
        if _saw_rng:
            nesting = -1
        parts = cleaned.split(".")
        if nesting >= 0 and len(parts) >= 2:
            for split_at in range(len(parts) - 1, 0, -1):
                inst_path = ".".join(parts[:split_at])
                mem_path = parts[split_at:]
                body = elaborator_inst_map.get(inst_path)
                if body is None:
                    body = fo4_state._PSIG_WIDTH_BODIES.get(inst_path)
                if body is None:
                    continue
                try:
                    sym = body.find(mem_path[0])
                    if sym is None:
                        continue
                    t = getattr(sym, "type", None)
                    if t is None:
                        continue
                    rem = nesting
                    for seg in mem_path[1:]:
                        ct = getattr(t, "canonicalType", t)
                        while getattr(ct, "isPackedArray", False) or getattr(ct, "isUnpackedArray", False):
                            if rem <= 0:
                                break
                            elem = getattr(ct, "arrayElementType", None) or getattr(ct, "elementType", None)
                            if elem is None:
                                break
                            t = elem
                            ct = getattr(t, "canonicalType", t)
                            rem -= 1
                        fld = ct.find(seg) if hasattr(ct, "find") else None
                        if fld is None:
                            t = None
                            break
                        t = getattr(fld, "type", None)
                        if t is None:
                            break
                    if t is not None:
                        ct = getattr(t, "canonicalType", t)
                        while rem > 0 and (getattr(ct, "isPackedArray", False) or getattr(ct, "isUnpackedArray", False)):
                            elem = getattr(ct, "arrayElementType", None) or getattr(ct, "elementType", None)
                            if elem is None:
                                break
                            t = elem
                            ct = getattr(t, "canonicalType", t)
                            rem -= 1
                        for seg in m_tag.split("."):
                            if not seg:
                                continue
                            ct = getattr(t, "canonicalType", t)
                            fld = ct.find(seg) if hasattr(ct, "find") else None
                            if fld is None:
                                t = None
                                break
                            t = getattr(fld, "type", None)
                            if t is None:
                                break
                        if t is not None:
                            bw = getattr(t, "bitWidth", 0)
                            if isinstance(bw, int) and bw >= 1:
                                return bw
                except Exception:
                    continue
    _gbw = delay_memo._ACTIVE_SERVICES[0].get_bit_width_from_elaborator
    if bare_fallback and _gbw is not None:
        w = _gbw(elaborator_inst_map, m_tag.rsplit(".", 1)[-1])
        if isinstance(w, int) and w > 1:
            return w
    return 0


# Expression kinds whose RESULT is intrinsically 1-bit, regardless of
# operand width. Without this short-circuit, an operand like `(x == y)`
# inside an `&& / ||` tree reported its OPERAND width (8 for an 8-bit
# comparison), which silently disabled the all-1-bit bitwise fast
# path and billed the entire tree at the logical 1.5 FO4/layer rate.
_NW_ONE_BIT_RESULT_KINDS = frozenset((
    "EqualityExpression", "InequalityExpression",
    "CaseEqualityExpression", "CaseInequalityExpression",
    "WildcardEqualityExpression", "WildcardInequalityExpression",
    "LessThanExpression", "GreaterThanExpression",
    "LessThanEqualExpression", "GreaterThanEqualExpression",
    "LogicalAndExpression", "LogicalOrExpression",
    "LogicalImplicationExpression", "LogicalEquivalenceExpression",
    "UnaryLogicalNotExpression",
    "UnaryBitwiseAndExpression", "UnaryBitwiseOrExpression",
    "UnaryBitwiseXorExpression", "UnaryBitwiseNandExpression",
    "UnaryBitwiseNorExpression", "UnaryBitwiseXnorExpression",
))


_NW_ONE_BIT_BINARY_OPS = frozenset(("==", "!=", "===", "!==",
                                    "<", ">", "<=", ">=", "&&", "||",
                                    "->", "<->"))


_NW_ONE_BIT_UNARY_OPS = frozenset(("!", "|", "&", "^", "~|", "~&", "~^", "^~"))


_NW_SHIFT_KINDS = frozenset((
    "LogicalShiftLeftExpression", "LogicalShiftRightExpression",
    "ArithmeticShiftLeftExpression", "ArithmeticShiftRightExpression",
))


_NW_SHIFT_OPS = frozenset(("<<", ">>", "<<<", ">>>"))


_NW_SKIP_META_KEYS = frozenset((
    "kind", "operator", "operatorToken", "type", "attributes",
    "trivia", "openBrace", "closeBrace", "openParen", "closeParen",
    "openBracket", "closeBracket", "comma", "question", "colon",
    "semicolon", "dot",
))


_NW_SIG_LEAF_KINDS = frozenset((
    "IdentifierName", "IdentifierSelectName", "MemberAccessExpression",
    "ElementSelectExpression", "ElementSelect", "ScopedName",
))


_NW_SIG_SKIP_KEYS = frozenset((
    "kind", "operator", "operatorToken", "attributes", "type",
    "selector", "name", "key", "port", "port_name",
))


def _node_width(node, global_signal_map, elaborator_inst_map):
    """Best-effort width of an expression node by probing operand signal names.

    Cached by id(node): the result is a pure function of the AST subtree shape
    and the (per-run-constant) elaborator state, so memoising by id is safe
    for the lifetime of a delay-calc pass."""
    _is_ssa_slot = isinstance(node, synth_ir.AST_NODE_TYPES) and node.get("kind") == "ArtificialSsaSlot"
    _wsig = fo4_state._SSA_WIDTH_SIG[-1] if fo4_state._SSA_WIDTH_SIG else 0
    nid = id(node)
    if _wsig != 0 and not _is_ssa_slot:
        _cm = fo4_state._NODE_MUX_CACHE.get(nid)
        if _cm is not None and _cm[0] is node and not _cm[1]:
            _wsig = 0
    _wkey = nid if _wsig == 0 else (nid, _wsig)
    if not _is_ssa_slot:
        cached = fo4_state._NODE_WIDTH_CACHE.get(_wkey)
        if cached is not None: return cached
    # W22 A1 (log-only instrument): a real (first-visit) width probe.
    fo4_state._W22["width_probes"] += 1
    if isinstance(node, synth_ir.AST_NODE_TYPES) and node.get("kind", "") in _NW_ONE_BIT_RESULT_KINDS:
        fo4_state._LAST_NODE_WIDTH_DEFAULTED[0] = False
        if _wsig == 0 or len(fo4_state._NODE_WIDTH_CACHE) < 65536:
            fo4_state._NODE_WIDTH_CACHE[_wkey] = 1
        return 1
    _nw_nk = None
    elab_id = id(elaborator_inst_map)
    if (not _is_ssa_slot and not fo4_state._SSA_WIDTH_STACK
            and fo4_state._WIDTH_DUMP is None and isinstance(node, synth_ir.AST_NODE_TYPES)
            and not any(k.startswith("__") for k in node)):
        _nk = node.get("kind", "")
        if _nk == "IdentifierName":
            _id_d = node.get("identifier")
            _nm = _id_d.get("text", "") if isinstance(_id_d, dict) else ""
            if _nm:
                _nw_nk = ("I", _nm, elab_id, fo4_state._W1_GENERATION[0], fo4_state._R3_SCOPE[0], _wsig)
        elif _nk == "IdentifierSelectName":
            _sels = node.get("selectors")
            if (isinstance(_sels, list) and len(_sels) == 1
                    and isinstance(_sels[0], dict) and _sels[0].get("kind") == "ElementSelect"):
                _sel = _sels[0].get("selector")
                if isinstance(_sel, dict) and _sel.get("kind") == "BitSelect":
                    _expr = _sel.get("expr")
                    if isinstance(_expr, dict) and _expr.get("kind") == "IntegerLiteralExpression":
                        _id_d = node.get("identifier")
                        _lit_d = _expr.get("literal")
                        _bnm = _id_d.get("text", "") if isinstance(_id_d, dict) else ""
                        _itxt = _lit_d.get("text", "") if isinstance(_lit_d, dict) else ""
                        if _bnm and _itxt:
                            _nw_nk = ("B", _bnm, _itxt, elab_id, fo4_state._W1_GENERATION[0], fo4_state._R3_SCOPE[0], _wsig)
        if _nw_nk is not None:
            _nwc = fo4_state._NODE_NAME_WIDTH_CACHE.get(_nw_nk)
            if _nwc is not None:
                _res_w, _was_def = _nwc
                fo4_state._LAST_NODE_WIDTH_DEFAULTED[0] = _was_def
                if _wsig == 0 or len(fo4_state._NODE_WIDTH_CACHE) < 65536:
                    fo4_state._NODE_WIDTH_CACHE[_wkey] = _res_w
                return _res_w

    _ONE_BIT_RESULT_KINDS = _NW_ONE_BIT_RESULT_KINDS
    _ONE_BIT_BINARY_OPS = _NW_ONE_BIT_BINARY_OPS
    _ONE_BIT_UNARY_OPS = _NW_ONE_BIT_UNARY_OPS
    _SHIFT_KINDS = _NW_SHIFT_KINDS
    _SHIFT_OPS = _NW_SHIFT_OPS
    _SKIP_META_KEYS = _NW_SKIP_META_KEYS
    _SIG_LEAF_KINDS = _NW_SIG_LEAF_KINDS
    _SIG_SKIP_KEYS = _NW_SIG_SKIP_KEYS
    mux_memo = fo4_state._NODE_MUX_CACHE
    ws_memo = fo4_state._NODE_WIDE_SIG_CACHE
    p_memo = fo4_state._NODE_PROBE_CACHE

    def _contains_mux_expr(root):
        if not isinstance(root, synth_ir.AST_CONTAINER_TYPES):
            return False
        rid = id(root)
        cached_m = mux_memo.get(rid)
        if cached_m is not None and cached_m[0] is root:
            return cached_m[1]
        frames = [(0, root)]
        in_progress = set()
        val_stack = []
        cycle_flags = []
        while frames:
            st, cur = frames.pop()
            if st == 0:
                cid = id(cur)
                cm = mux_memo.get(cid)
                if cm is not None and cm[0] is cur:
                    val_stack.append(cm[1])
                    continue
                if cid in in_progress:
                    val_stack.append(False)
                    if cycle_flags:
                        cycle_flags[-1] = True
                    continue
                in_progress.add(cid)
                cycle_flags.append(False)
                if isinstance(cur, synth_ir.AST_NODE_TYPES):
                    if cur.get("kind", "") in (
                        "ConditionalExpression", "ArtificialMux",
                        "ArtificialCoverMax", "InlinedStructReturn",
                        "ArtificialSeqGraph", "ArtificialSsaSlot",
                        "ArtificialExprMember",
                    ):
                        in_progress.discard(cid)
                        cycle_flags.pop()
                        mux_memo[cid] = (cur, True)
                        val_stack.append(True)
                        continue
                    children = [
                        vv for kk, vv in cur.items()
                        if kk not in _SKIP_META_KEYS and isinstance(vv, synth_ir.AST_CONTAINER_TYPES)
                    ]
                else:
                    children = [it for it in cur if isinstance(it, synth_ir.AST_CONTAINER_TYPES)]
                frames.append((1, (cid, cur, len(children))))
                for ch in reversed(children):
                    frames.append((0, ch))
            else:
                cid, cur, n_ch = cur
                in_progress.discard(cid)
                hit_cycle = cycle_flags.pop()
                if hit_cycle and cycle_flags:
                    cycle_flags[-1] = True
                if n_ch:
                    vals = val_stack[len(val_stack) - n_ch:]
                    del val_stack[len(val_stack) - n_ch:]
                    found = any(vals)
                else:
                    found = False
                if not hit_cycle or found:
                    mux_memo[cid] = (cur, found)
                val_stack.append(found)
        return bool(val_stack and val_stack[-1])

    def _first_wide_sig(root):
        if not isinstance(root, synth_ir.AST_NODE_TYPES):
            return 0
        gen0 = fo4_state._W1_GENERATION[0]
        rk = (id(root), elab_id, gen0)
        cached_r = ws_memo.get(rk)
        if cached_r is not None and cached_r[0] is root and cached_r[1] is elaborator_inst_map:
            return cached_r[2]
        in_progress = set()
        frames = [(0, root)]
        val_stack = []
        cycle_flags = []
        while frames:
            st, cur = frames.pop()
            if st == 0:
                if not isinstance(cur, synth_ir.AST_NODE_TYPES):
                    val_stack.append(0)
                    continue
                cid = id(cur)
                gen_entry = fo4_state._W1_GENERATION[0]
                ck = (cid, elab_id, gen_entry)
                cm = ws_memo.get(ck)
                if cm is not None and cm[0] is cur and cm[1] is elaborator_inst_map:
                    val_stack.append(cm[2])
                    continue
                if cid in in_progress:
                    val_stack.append(0)
                    if cycle_flags:
                        cycle_flags[-1] = True
                    continue
                if cur.get("kind", "") in _SIG_LEAF_KINDS:
                    nm = get_node_name(cur)
                    w = delay_memo._ACTIVE_SERVICES[0].get_bit_width_from_elaborator(elaborator_inst_map, nm) if nm else 0
                    if w <= 1 and nm:
                        w = _gen_mangled_r3_width(nm, elaborator_inst_map)
                    res = w if w > 1 else 0
                    if fo4_state._W1_GENERATION[0] == gen_entry:
                        ws_memo[(cid, elab_id, gen_entry)] = (cur, elaborator_inst_map, res)
                    val_stack.append(res)
                    continue
                children = []
                for kk, vv in cur.items():
                    if kk in _SIG_SKIP_KEYS:
                        continue
                    if isinstance(vv, synth_ir.AST_NODE_TYPES):
                        children.append(vv)
                    elif isinstance(vv, list):
                        for it in vv:
                            if isinstance(it, synth_ir.AST_NODE_TYPES):
                                children.append(it)
                if not children:
                    if fo4_state._W1_GENERATION[0] == gen_entry:
                        ws_memo[ck] = (cur, elaborator_inst_map, 0)
                    val_stack.append(0)
                    continue
                in_progress.add(cid)
                cycle_flags.append(False)
                frames.append((1, (cid, cur, children, 1, gen_entry)))
                frames.append((0, children[0]))
            else:
                cid, cur, children, nxt, gen_entry = cur
                v = val_stack.pop()
                if v > 1:
                    in_progress.discard(cid)
                    cycle_flags.pop()
                    if fo4_state._W1_GENERATION[0] == gen_entry:
                        ws_memo[(cid, elab_id, gen_entry)] = (cur, elaborator_inst_map, v)
                    val_stack.append(v)
                    continue
                if nxt < len(children):
                    frames.append((1, (cid, cur, children, nxt + 1, gen_entry)))
                    frames.append((0, children[nxt]))
                else:
                    in_progress.discard(cid)
                    hit_cycle = cycle_flags.pop()
                    if hit_cycle and cycle_flags:
                        cycle_flags[-1] = True
                    if not hit_cycle and fo4_state._W1_GENERATION[0] == gen_entry:
                        ws_memo[(cid, elab_id, gen_entry)] = (cur, elaborator_inst_map, 0)
                    val_stack.append(0)
        return val_stack[-1] if val_stack else 0

    p_active = set()
    p_cycles = []

    def probe(n):
        if not isinstance(n, synth_ir.AST_NODE_TYPES):
            return 0
        if n.get("kind") == "ArtificialSsaSlot":
            _sid = (n.get("slot_tag") or {}).get("text", "")
            for _wenv in reversed(fo4_state._SSA_WIDTH_STACK):
                if _sid in _wenv:
                    return max(_decl_node_width(n), _wenv[_sid])
            return _decl_node_width(n)
        pnid = id(n)
        gen_entry = fo4_state._W1_GENERATION[0]
        _p_wsig = fo4_state._SSA_WIDTH_SIG[-1] if fo4_state._SSA_WIDTH_SIG else 0
        if _p_wsig != 0 and not _contains_mux_expr(n):
            _p_wsig = 0
        pk = (pnid, elab_id, gen_entry) if _p_wsig == 0 else (pnid, elab_id, gen_entry, _p_wsig)
        cached_p = p_memo.get(pk)
        if cached_p is not None and cached_p[0] is n and cached_p[1] is elaborator_inst_map:
            return cached_p[2]
        if pnid in p_active:
            if p_cycles:
                p_cycles[-1] = True
            return 0
        p_active.add(pnid)
        p_cycles.append(False)
        try:
            res = _probe_body(n)
        finally:
            p_active.discard(pnid)
            hit_c = p_cycles.pop()
        if hit_c and p_cycles:
            p_cycles[-1] = True
        if (not hit_c and fo4_state._W1_GENERATION[0] == gen_entry
                and (_p_wsig == 0 or len(p_memo) < 65536)):
            p_memo[pk] = (n, elaborator_inst_map, res)
        return res

    def _probe_body(n):
        kind = n.get("kind", "")
        # Unwrap parens / casts before kind-matching so `(x == y)` or
        # `1'(x == y)` still register as 1-bit-result expressions.
        if kind == "ParenthesizedExpression":
            inner = n.get("expression") or n.get("expr") or {}
            return probe(inner) if isinstance(inner, synth_ir.AST_NODE_TYPES) else 0
        if kind == "CastExpression":
            inner = n.get("expression") or n.get("expr") or n.get("right") or {}
            return probe(inner) if isinstance(inner, synth_ir.AST_NODE_TYPES) else 0
        if kind == "SignedCastExpression":
            inner = n.get("inner") or n.get("expression") or n.get("expr") or {}
            return probe(inner) if isinstance(inner, synth_ir.AST_NODE_TYPES) else 0
        if kind == "InvocationExpression":
            _sfn = _extract_sys_name(n.get("left"))
            if _sfn in ("$onehot", "$onehot0"):
                return 1
            if _sfn in ("$clog2", "$bits", "$countones"):
                return 32
        if kind == "ArtificialSeqGraph":
            _wmap = {}
            _parent_wsig = fo4_state._SSA_WIDTH_SIG[-1] if fo4_state._SSA_WIDTH_SIG else 0
            _fnarg_w = []
            fo4_state._SSA_WIDTH_STACK.append(_wmap)
            fo4_state._SSA_WIDTH_SIG.append(_parent_wsig)
            try:
                for _bnd in (n.get("bindings") or ()):
                    if not isinstance(_bnd, synth_ir.AST_NODE_TYPES):
                        continue
                    _sid = (_bnd.get("slot_tag") or {}).get("text", "")
                    if _sid:
                        _bw = max(_decl_node_width(_bnd), probe(_bnd.get("expr")))
                        _wmap[_sid] = _bw
                        if _sid.startswith("__fnarg_"):
                            _fnarg_w.append((_sid, _bw))
                            _ssa_width_sig_update(_parent_wsig, tuple(_fnarg_w))
                return max(_decl_node_width(n), probe(n.get("result")))
            finally:
                fo4_state._SSA_WIDTH_SIG.pop()
                fo4_state._SSA_WIDTH_STACK.pop()
        if kind == "ArtificialSsaSlot":
            _sid = (n.get("slot_tag") or {}).get("text", "")
            for _wenv in reversed(fo4_state._SSA_WIDTH_STACK):
                if _sid in _wenv:
                    return max(_decl_node_width(n), _wenv[_sid])
            return _decl_node_width(n)
        if kind == "ConditionalExpression":
            return max(_decl_node_width(n), probe(n.get("left")), probe(n.get("right")))
        if kind == "ArtificialMux":
            best = _decl_node_width(n)
            for b in n.get("branches") or ():
                bw = probe(b)
                if bw > best:
                    best = bw
            return best
        if kind == "ArtificialCoverMax":
            return max(_decl_node_width(n), max((probe(b) for b in (n.get("arms") or ())), default=0))
        if kind == "InlinedStructReturn":
            dw = _decl_node_width(n)
            if dw > 0:
                return dw
            best = 0
            if isinstance(n.get("base_expr"), synth_ir.AST_NODE_TYPES):
                best = max(best, probe(n.get("base_expr")))
            for fv in (n.get("fields") or {}).values():
                fw = probe(fv)
                if fw > best:
                    best = fw
            return best
        if kind == "ArtificialDynWriteSel":
            return probe(n.get("expr"))
        if kind == "ArtificialExprSelect":
            arr_dims = n.get("__array_dims") or 0
            sels = n.get("selectors") or ()
            if not sels:
                return probe(n.get("expr"))
            if arr_dims > 0 and len(sels) > arr_dims:
                tail = synth_ir.ArtificialExprSelect(
                    provenance=synth_ir.Provenance.WIDTH_TAIL_SELECT,
                    selectors=sels[arr_dims:],
                )
                ps_w = _part_select_width(tail)
                if ps_w > 0:
                    return ps_w
                if _has_part_select(tail):
                    return probe(n.get("expr"))
                return 1
            if arr_dims > 0 or (isinstance(n.get("__mux_width"), int) and n["__mux_width"] > 1):
                return probe(n.get("expr"))
            ps_w = _part_select_width(n)
            if ps_w > 0:
                return ps_w
            if _has_part_select(n):
                return probe(n.get("expr"))
            return 1
        if kind == "ArtificialExprMember":
            ps_w = _part_select_width(n)
            if ps_w > 0:
                return ps_w
            m_tag = (n.get("member_tag") or {}).get("text", "")
            if n.get("selectors"):
                if _has_part_select(n):
                    mw = (
                        (_member_width_from_expr(n.get("expr"), m_tag, elaborator_inst_map, bare_fallback=False) if m_tag else 0)
                        or _decl_field_width(n, m_tag)
                        or (_member_width_from_expr(n.get("expr"), m_tag, elaborator_inst_map, bare_fallback=True) if m_tag else 0)
                    )
                    return mw if mw > 0 else probe(n.get("expr"))
                if m_tag:
                    _sw = _decl_field_select_width(n, m_tag, len(n["selectors"]))
                    if _sw > 0:
                        return _sw
                return 1
            if m_tag:
                mw = (
                    _member_width_from_expr(n.get("expr"), m_tag, elaborator_inst_map, bare_fallback=False)
                    or _decl_field_width(n, m_tag)
                    or _member_width_from_expr(n.get("expr"), m_tag, elaborator_inst_map, bare_fallback=True)
                )
                return mw if mw > 0 else probe(n.get("expr"))
            return probe(n.get("expr"))
        # 1-bit-result short-circuit: comparisons, logical ops, and unary
        # reductions all produce a single-bit result no matter how wide
        # their operands are. Use AST kind first, then fall back to the
        # operator token so kinds slang renames in future versions still
        # match.
        if kind in _ONE_BIT_RESULT_KINDS:
            return 1
        op_tok = n.get("operatorToken", {})
        op_text = (op_tok.get("text", "") if isinstance(op_tok, dict) else "").strip()
        if op_text:
            if n.get("left") is not None and n.get("right") is not None:
                if op_text in _ONE_BIT_BINARY_OPS:
                    return 1
            elif n.get("operand") is not None:
                if op_text in _ONE_BIT_UNARY_OPS:
                    return 1
        # ConcatenationExpression: sum widths of inner expressions
        if kind == "ConcatenationExpression":
            total = 0
            for k, v in n.items():
                if k in ("kind", "operator", "operatorToken", "type", "attributes",
                         "openBrace", "closeBrace", "comma"): continue
                items = v if isinstance(v, list) else [v] if isinstance(v, synth_ir.AST_NODE_TYPES) else []
                for it in items:
                    if isinstance(it, synth_ir.AST_NODE_TYPES):
                        total += probe(it)
            return total
        # Sized integer literal: extract bit-width from "3'b0", "4'd4"
        if kind == "IntegerLiteralExpression":
            lit = n.get("literal", {})
            text = (lit.get("text", "") if isinstance(lit, dict) else "").strip()
            if "'" in text:
                try: return int(text.split("'")[0])
                except Exception: return 0
            return 0
        if kind == "IntegerVectorExpression":
            sz = n.get("size", {})
            sz_text = (sz.get("text", "") if isinstance(sz, dict) else "").strip()
            try: return int(sz_text)
            except Exception: return 0
        # ScopedName(LEFT, RIGHT) and MemberAccessExpression are
        # semantically `LEFT.RIGHT` -- the WIDTH is the RIGHT member's
        # field width, NOT LEFT's struct/array width. Probe the full
        # hierarchical name first; if the elaborator can't drill (e.g.
        # the array's enclosing instance isn't in elaborator_inst_map),
        # try the RIGHT identifier on its own (works when RIGHT is a
        # uniquely-named signal). DON'T fall through to the generic
        # n.items() walker -- that probes LEFT (the struct/array) on
        # its own and gets the parent's full width (102b / 232b
        # depending on the struct), which is the exact mis-report the
        # WIDTH-DIAG flagged on real design.
        if kind in ("ScopedName", "MemberAccessExpression"):
            full_name = ""
            for nm in extract_signals(n):
                full_name = nm
                break
            if full_name:
                w = delay_memo._ACTIVE_SERVICES[0].get_bit_width_from_elaborator(elaborator_inst_map, full_name)
                if w > 1: return w
            right = n.get("right") or n.get("name") or n.get("member")
            if isinstance(right, synth_ir.AST_NODE_TYPES):
                right_name = extract_single_name(right)
                if right_name:
                    w = delay_memo._ACTIVE_SERVICES[0].get_bit_width_from_elaborator(elaborator_inst_map, right_name)
                    if w > 1: return w
            # Drill failed entirely. Return 0 -> _node_width caller
            # treats as 1, a safer pessimistic value than the LEFT's
            # struct-level width. Bit-level under-charge is preferable
            # to charging an N-bit struct compare delay on a 7-bit
            # field.
            return 0

        # IdentifierSelectName / ElementSelectExpression: probe the base via
        # extract_signals (which already handles array-element width unwrap).
        # Do NOT recurse into selector children -- those are index expressions,
        # not the data path, and walking them mis-reports the operand width
        # (e.g. i[ADDR_W-1:0] would inherit ADDR_W's int-32 type).
        if kind in ("IdentifierSelectName", "ElementSelectExpression"):
            # Part-select range: arr[hi:lo] -> width = abs(hi-lo)+1. Must run
            # before the elaborator drill, which would strip the [hi:lo] group
            # as if it were a single-element select.
            ps_w = _part_select_width(n)
            if ps_w > 0: return ps_w
            # Bounds couldn't resolve (e.g. genvar-driven `arr[N:N-g_rdy]`):
            # fall back to the parent base signal's width as a conservative
            # upper bound, so reduction operators are sized to the slice's
            # maximum possible width rather than 1b.
            if _has_part_select(n):
                for nm in extract_signals(n):
                    base = nm.split('[')[0] if '[' in nm else nm
                    w = delay_memo._ACTIVE_SERVICES[0].get_bit_width_from_elaborator(elaborator_inst_map, base)
                    if w <= 1 and base:
                        w = _gen_mangled_r3_width(base, elaborator_inst_map)
                    if w > 1: return w
            for nm in extract_signals(n):
                w = delay_memo._ACTIVE_SERVICES[0].get_bit_width_from_elaborator(elaborator_inst_map, nm)
                if w <= 1 and nm:
                    w = _gen_mangled_r3_width(nm, elaborator_inst_map)
                if w > 1: return w
            return 0
        if kind == "IdentifierName":
            best = _decl_node_width(n)
            for nm in extract_signals(n):
                w = delay_memo._ACTIVE_SERVICES[0].get_bit_width_from_elaborator(elaborator_inst_map, nm)
                if w <= 1 and nm:
                    w = _gen_mangled_r3_width(nm, elaborator_inst_map)
                if w > best: best = w
            return best if best > 1 else 0
        if _contains_mux_expr(n):
            if (kind in _SHIFT_KINDS
                    or (op_text in _SHIFT_OPS and n.get("left") is not None and n.get("right") is not None)):
                return max(_decl_node_width(n), probe(n.get("left")))
            best = _decl_node_width(n)
            for k, v in n.items():
                if k in _SKIP_META_KEYS: continue
                if isinstance(v, synth_ir.AST_NODE_TYPES):
                    bw = probe(v)
                    if bw > best: best = bw
                elif isinstance(v, list):
                    for it in v:
                        if isinstance(it, synth_ir.AST_NODE_TYPES):
                            bw = probe(it)
                            if bw > best: best = bw
            return best
        _dw = _decl_node_width(n)
        _fw = _first_wide_sig(n)
        if _dw > 1 or _fw > 1:
            return max(_dw, _fw)
        for k, v in n.items():
            if k in _SKIP_META_KEYS: continue
            if isinstance(v, synth_ir.AST_NODE_TYPES):
                w = probe(v)
                if w > 1: return w
            elif isinstance(v, list):
                for it in v:
                    if isinstance(it, synth_ir.AST_NODE_TYPES):
                        w = probe(it)
                        if w > 1: return w
        return 0
    w = probe(node)
    result = w if w > 0 else 1
    # W8-R1: this tail is the SECOND default-to-1 in the width chain and was
    # invisible to W-1's accounting (which only saw the elaborator probe).
    # A reduction/operator whose width lands here has NO evidence of being
    # 1 bit -- it is unresolved. Flag it so the classifier can say
    # "unverified" instead of certifying it as declared-1b.
    fo4_state._LAST_NODE_WIDTH_DEFAULTED[0] = (w <= 0)
    if w <= 0:
        fo4_state._DIAG_WIDTH_UNRES["nodewidth_default"] += 1
    if not _is_ssa_slot and (_wsig == 0 or len(fo4_state._NODE_WIDTH_CACHE) < 65536):
        fo4_state._NODE_WIDTH_CACHE[_wkey] = result
    if _nw_nk is not None and len(fo4_state._NODE_NAME_WIDTH_CACHE) < 65536:
        fo4_state._NODE_NAME_WIDTH_CACHE[_nw_nk] = (result, w <= 0)
    return result


fo4_state._OP_LABELS = {
    "+": "Add", "-": "Sub", "*": "Mul", "/": "Div", "%": "Mod",
    "&": "And", "|": "Or", "^": "Xor", "~^": "Xnor", "^~": "Xnor", "~": "Not",
    "&&": "LogAnd", "||": "LogOr", "!": "LogNot",
    "<": "Lt", ">": "Gt", "<=": "Le", ">=": "Ge", "==": "Eq", "!=": "Ne",
    "<<": "Shl", ">>": "Shr", "<<<": "Sla", ">>>": "Sra",
    "?": "Mux2:1",
}


def _is_inst_boundary(inst_path):
    """True iff `inst_path` resolves to an elaborated module instance body."""
    elab = fo4_state._R3_ELABMAP[0]
    if elab is not None and inst_path in elab:
        return True
    if inst_path in fo4_state._PSIG_WIDTH_BODIES:
        return True
    return (inst_path in fo4_state._INST_PARAMS
            or inst_path in fo4_state._INST_PARAMS_MOD)


def _inst_overlay_pm_for_node(node):
    """W23-C (ledger 45.0 part C): module-default parameter table layered
    UNDER the ELABORATED parameters of `node`'s OWN instance (derived from
    its absolute operand name -- the instance path is everything before
    the last dot). None when node carries no instance-path prefix, the
    hierarchy _inst_params service was never injected, fo4_state._R3_ELABMAP
    was never set (e.g. a unit test driving _part_select_width directly,
    outside a real cli run), or the instance has no elaborated parameters
    at all -- callers keep today's _GLOBAL_PARAM_VALUES-only behavior
    UNCHANGED on None. Never mutates fo4_state._GLOBAL_PARAM_VALUES."""
    _ip_svc = delay_memo._ACTIVE_SERVICES[0].inst_params
    if _ip_svc is None or fo4_state._R3_ELABMAP[0] is None:
        return None
    names = extract_signals(node)
    if not names:
        return None
    base = names[0].split("[", 1)[0]
    if "." not in base:
        return None
    inst_path = base.rsplit(".", 1)[0]
    elab = fo4_state._R3_ELABMAP[0]
    ov = _ip_svc(inst_path, elab)
    while not ov and not _is_inst_boundary(inst_path) and "." in inst_path:
        inst_path = inst_path.rsplit(".", 1)[0]
        ov = _ip_svc(inst_path, elab)
    mod_pm = None
    body = (elab.get(inst_path) if elab is not None else None) or fo4_state._PSIG_WIDTH_BODIES.get(inst_path)
    if body is not None:
        _defn = getattr(body, "definition", None)
        _mod_nm = str(getattr(_defn, "name", "") or "") if _defn is not None else ""
        if _mod_nm:
            mod_pm = fo4_state._R3_PARAMS.get(_mod_nm)
    if not ov and not mod_pm:
        return None
    pm = dict(_uncollided_global_params() or {})
    if mod_pm:
        pm.update(mod_pm)
    if ov:
        pm.update(ov)
    return pm


def _inst_overlay_pms_for_node(node, ref_ids=None):
    """Return (inst_path, [(ov_i, pm_i), ...]) across all live slot bodies for `node`."""
    _svcs = delay_memo._ACTIVE_SERVICES[0]
    if (_svcs.inst_params is None and _svcs.inst_all_params is None) or fo4_state._R3_ELABMAP[0] is None:
        return (None, ())
    names = extract_signals(node)
    if not names:
        return (None, ())
    base = names[0].split("[", 1)[0]
    if "." not in base:
        return (None, ())
    inst_path = base.rsplit(".", 1)[0]
    elab = fo4_state._R3_ELABMAP[0]
    ovs = ()
    if _svcs.inst_all_params is not None:
        ovs = _svcs.inst_all_params(inst_path, elab) or ()
        while not ovs and not _is_inst_boundary(inst_path) and "." in inst_path:
            inst_path = inst_path.rsplit(".", 1)[0]
            ovs = _svcs.inst_all_params(inst_path, elab) or ()
    else:
        ov0 = _svcs.inst_params(inst_path, elab)
        while not ov0 and not _is_inst_boundary(inst_path) and "." in inst_path:
            inst_path = inst_path.rsplit(".", 1)[0]
            ov0 = _svcs.inst_params(inst_path, elab)
        ovs = (ov0,) if ov0 else ()
    if ref_ids is not None and len(ovs) > 1:
        _rk = tuple(sorted(set(ref_ids)))
        if _rk:
            _seen_ov = set()
            _dedup_ovs = []
            for _ovi in ovs:
                _ok = tuple(_ovi.get(k) for k in _rk)
                if _ok not in _seen_ov:
                    _seen_ov.add(_ok)
                    _dedup_ovs.append(_ovi)
            ovs = tuple(_dedup_ovs)
        else:
            ovs = ovs[:1]
    mod_pm = None
    body = (elab.get(inst_path) if elab is not None else None) or fo4_state._PSIG_WIDTH_BODIES.get(inst_path)
    if body is not None:
        _defn = getattr(body, "definition", None)
        _mod_nm = str(getattr(_defn, "name", "") or "") if _defn is not None else ""
        if _mod_nm:
            mod_pm = fo4_state._R3_PARAMS.get(_mod_nm)
    if not ovs and not mod_pm:
        return (None, ())
    base_pm = dict(_uncollided_global_params() or {})
    if mod_pm:
        base_pm.update(mod_pm)
    if not ovs:
        return (inst_path, ((None, base_pm),))
    out = []
    for _ovi in ovs:
        _pmi = dict(base_pm)
        _pmi.update(_ovi)
        out.append((_ovi, _pmi))
    return (inst_path, tuple(out))


def _dump_inst_overlay_slice(node, width):
    """W23-C: [WIDTH-DUMP] record for a slice _part_select_width resolved
    via the instance-scoped parameter overlay -- opt-in (LDE_WIDTH_DUMP),
    same 'slice-from-instance-params' provenance class hierarchy.py's
    get_bit_width_from_elaborator exit stamps, so a joiner sees ONE class
    name regardless of which of the two plug points actually fired."""
    if fo4_state._WIDTH_DUMP is None:
        return
    names = extract_signals(node)
    nm = names[0] if names else ""
    base = nm.split("[", 1)[0] if nm else ""
    scope = base.rsplit(".", 1)[0] if "." in base else ""
    fo4_state._WDUMP_RECORDS.append({
        "class": "slice-from-instance-params",
        "op": "",
        "operand": nm,
        "operand_base": base,
        "select": nm[len(base):] if "[" in nm else "",
        "scope": scope,
        "leaf": base.rsplit(".", 1)[-1] if base else "",
        "lhs": fo4_state._WDUMP_ENDPOINT[0],
        "endpoint": fo4_state._WDUMP_ENDPOINT[0],
        "billed_width": int(width),
        "billed_cost": 0.0,
        "via": "inst-param-overlay",
    })


def _inst_path_and_overlay_for_node(node):
    """W24-C (hygiene C.i): census-only sibling of _inst_overlay_pm_for_node
    -- same instance-path derivation, but returns (inst_path, RAW overlay
    dict) instead of the merged param table, so the census-marking calls
    below can tell which names came from the overlay itself (never the
    module-default table _inst_overlay_pm_for_node also layers in).
    Duplicated rather than threaded through that helper's return value so
    the existing width-resolution path stays byte-for-byte unchanged.
    (None, None) on any of the same no-overlay conditions it checks."""
    _ip_svc = delay_memo._ACTIVE_SERVICES[0].inst_params
    if _ip_svc is None or fo4_state._R3_ELABMAP[0] is None:
        return None, None
    names = extract_signals(node)
    if not names:
        return None, None
    base = names[0].split("[", 1)[0]
    if "." not in base:
        return None, None
    inst_path = base.rsplit(".", 1)[0]
    ov = _ip_svc(inst_path, fo4_state._R3_ELABMAP[0])
    while not ov and not _is_inst_boundary(inst_path) and "." in inst_path:
        inst_path = inst_path.rsplit(".", 1)[0]
        ov = _ip_svc(inst_path, fo4_state._R3_ELABMAP[0])
    return (inst_path, ov) if ov else (None, None)


def _ids_in_node(node):
    """W24-C (hygiene C.i): every bare identifier TEXT referenced inside a
    const-fold expression node, module-prefix stripped exactly like
    _eval_const_int's own IdentifierName branch -- used only to attribute a
    successful instance-overlay lookup to the specific names it resolved
    (never consulted for billing)."""
    out = []
    def _walk(n):
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            if n.get("kind") == "IdentifierName":
                ident = n.get("identifier", {})
                nm = ident.get("text", "") if isinstance(ident, dict) else ""
                if nm:
                    out.append(nm.rsplit(".", 1)[-1] if "." in nm else nm)
                return
            for v in n.values(): _walk(v)
        elif isinstance(n, list):
            for it in n: _walk(it)
    _walk(node)
    return out


def _expr_ident_leaves(node):
    """Collect a superset of bare identifier leaf names referenced inside a const-fold AST node."""
    out = []
    def _walk(n):
        if isinstance(n, synth_ir.AST_NODE_TYPES):
            k = n.get("kind", "")
            if k in ("IdentifierName", "IdentifierSelectName"):
                ident = n.get("identifier", {})
                nm = ident.get("text", "") if isinstance(ident, dict) else ""
                if nm:
                    out.append(nm.rsplit(".", 1)[-1] if "." in nm else nm)
                if k == "IdentifierName":
                    return
            name_tok = n.get("name")
            if isinstance(name_tok, dict):
                nm = name_tok.get("text", "")
                if nm:
                    out.append(nm.rsplit(".", 1)[-1] if "." in nm else nm)
            for kk, v in n.items():
                if kk != "trivia" and isinstance(v, synth_ir.AST_CONTAINER_TYPES):
                    _walk(v)
        elif isinstance(n, list):
            for it in n:
                if isinstance(it, synth_ir.AST_CONTAINER_TYPES):
                    _walk(it)
    _walk(node)
    return out


def _census_mod_for_node(node):
    """W25-C (ledger 47.2 part C): census-only sibling of
    _inst_path_and_overlay_for_node -- returns the DEFINING module name
    for `node`'s instance path via fo4_state._INST_PARAMS_MOD, regardless
    of whether the instance has a non-empty overlay (a reference is
    attributed to the module even when there is nothing to look up
    against, unlike _inst_path_and_overlay_for_node which is a billing
    helper and returns (None, None) on an empty overlay). None on any
    failure -- never a guess."""
    names = extract_signals(node)
    if not names:
        return None
    base = names[0].split("[", 1)[0]
    if "." not in base:
        return None
    inst_path = base.rsplit(".", 1)[0]
    mod = fo4_state._INST_PARAMS_MOD.get(inst_path)
    while mod is None and not _is_inst_boundary(inst_path) and "." in inst_path:
        inst_path = inst_path.rsplit(".", 1)[0]
        mod = fo4_state._INST_PARAMS_MOD.get(inst_path)
    return mod


def _part_select_width(node):
    """If `node`'s outermost selector is a part-select (`arr[hi:lo]`,
    `arr[base+:w]`, `arr[base-:w]`) AND the range bounds are statically
    resolvable, return the part-select's bit-width. Returns 0 when the
    node isn't a part-select or the bounds can't be evaluated.

    Required because get_bit_width_from_elaborator strips every `[...]`
    group as a single-element select, which on `arr[hi:lo]` collapses to
    the element width (1b for a packed vector) and then reduction OR /
    width-driven delay calc under-charges the resulting stage."""
    if not isinstance(node, synth_ir.AST_NODE_TYPES): return 0
    sels = []
    k = node.get("kind", "")
    if k in ("IdentifierSelectName", "ArtificialExprSelect", "ArtificialExprMember"):
        sels = node.get("selectors", []) or []
    elif k in ("ElementSelectExpression", "ElementSelect"):
        s = node.get("select") or node.get("selector")
        if isinstance(s, synth_ir.AST_NODE_TYPES): sels = [s]
    if not sels: return 0
    last = sels[-1]
    if not isinstance(last, synth_ir.AST_NODE_TYPES): return 0
    inner = last.get("selector", last) if last.get("kind") == "ElementSelect" else last
    if not isinstance(inner, synth_ir.AST_NODE_TYPES): return 0
    ik = inner.get("kind", "")
    if ik in ("SimpleRangeSelect", "RangeSelect"):
        _safe_pm = _safe_param_map()
        l = _eval_const_int(inner.get("left"), _safe_pm)
        r = _eval_const_int(inner.get("right"), _safe_pm)
        if l is not None and r is not None:
            # Tier 1: literals and uncollided non-overridable literal localparams
            # resolve without touching extract_signals() (KEEP-56).
            return abs(l - r) + 1
        # Tier 2: retry across all live slot overlays for the operand's instance.
        _ref_ids = _expr_ident_leaves(inner.get("left")) + _expr_ident_leaves(inner.get("right"))
        _ip, _ov_pms = _inst_overlay_pms_for_node(node, ref_ids=_ref_ids)
        _w25_ok = False
        _w = None
        _best_ov = None
        if _ov_pms:
            for _ovi, _pmi in _ov_pms:
                _l = _eval_const_int(inner.get("left"), _pmi)
                _r = _eval_const_int(inner.get("right"), _pmi)
                if _l is not None and _r is not None:
                    _cw = abs(_l - _r) + 1
                    if not _w25_ok or _cw > _w:
                        _w25_ok = True
                        _w = _cw
                        _best_ov = _ovi
            if _w25_ok:
                # W24-C (hygiene C.i): census-mark by name, only the
                # identifiers THIS successful eval actually consumed FROM
                # the winning overlay.
                fo4_state._census_mark_overlay(
                    _best_ov, _ip,
                    _ids_in_node(inner.get("left")) + _ids_in_node(inner.get("right")))
                _dump_inst_overlay_slice(node, _w)
        # Tier 3: for 0-param modules using an uncollided bare package param.
        if not _w25_ok:
            _ugp = _uncollided_global_params()
            if _ugp is not _safe_pm:
                l = _eval_const_int(inner.get("left"), _ugp)
                r = _eval_const_int(inner.get("right"), _ugp)
                if l is not None and r is not None:
                    _w25_ok = True
                    _w = abs(l - r) + 1
        # W25-C: one recording per site VISIT, reflecting the SITE's
        # overall outcome (default table OR overlay retry) -- a fold
        # that succeeds via the overlay retry is a referenced-and-folded
        # site, never a defect.
        _w25_mod = _census_mod_for_node(node)
        if _w25_mod:
            fo4_state._census_record_ref_node(
                fo4_state._PARAM_REF_WIDTH, "part-select", _w25_mod,
                inner.get("left"), not _w25_ok)
            fo4_state._census_record_ref_node(
                fo4_state._PARAM_REF_WIDTH, "part-select", _w25_mod,
                inner.get("right"), not _w25_ok)
        elif not _w25_ok:
            fo4_state._census_bump_unattributable(
                "part-select", _ids_in_node(inner.get("left"))
                + _ids_in_node(inner.get("right")))
        if _w25_ok:
            return _w
    elif ik in ("AscendingRangeSelect", "DescendingRangeSelect"):
        # base +: width  /  base -: width  -> width is the `right` operand.
        _safe_pm = _safe_param_map()
        w = _eval_const_int(inner.get("right"), _safe_pm)
        if w is not None and w > 0:
            return w
        _ip, _ov_pms = _inst_overlay_pms_for_node(
            node, ref_ids=_expr_ident_leaves(inner.get("right")))
        _w25_ok = False
        _best_ov = None
        if _ov_pms:
            for _ovi, _pmi in _ov_pms:
                _cw = _eval_const_int(inner.get("right"), _pmi)
                if _cw is not None and _cw > 0:
                    if not _w25_ok or _cw > w:
                        _w25_ok = True
                        w = _cw
                        _best_ov = _ovi
            if _w25_ok:
                fo4_state._census_mark_overlay(_best_ov, _ip, _ids_in_node(inner.get("right")))
                _dump_inst_overlay_slice(node, w)
        if not _w25_ok:
            _ugp = _uncollided_global_params()
            if _ugp is not _safe_pm:
                w = _eval_const_int(inner.get("right"), _ugp)
                if w is not None and w > 0:
                    _w25_ok = True
        _w25_mod = _census_mod_for_node(node)
        if _w25_mod:
            fo4_state._census_record_ref_node(
                fo4_state._PARAM_REF_WIDTH, "part-select", _w25_mod,
                inner.get("right"), not _w25_ok)
        elif not _w25_ok:
            fo4_state._census_bump_unattributable(
                "part-select", _ids_in_node(inner.get("right")))
        if _w25_ok:
            return w
    return 0


# id(node) -> width; cleared per run.


# Bounded diagnostics for the two real-design correctness gaps the
# user asked to investigate WITHOUT speculative fixes:
#   fo4_state._MUX_DIAG   -> first 5 ArtificialMux dispatch decisions whose route
#                  ends up "priority" but came from a for-loop body
#                  (Pattern 2 candidates).
#   fo4_state._WIDTH_DIAG -> first 5 binary-op-operand width probes that returned
#                  > 64b (struct-level escape candidates).
# Both are flushed once per main() at the end of the calc phase. Caps
# are hard-coded so a real design with 500+ candidates can't blow the
# log size.




def _has_part_select(node):
    """Return True if `node`'s outermost selector is a range/part-select.
    Used to decide whether to fall back to the parent signal's width when
    the bounds aren't statically evaluable (e.g. genvar-driven slice)."""
    if not isinstance(node, synth_ir.AST_NODE_TYPES): return False
    sels = []
    k = node.get("kind", "")
    if k in ("IdentifierSelectName", "ArtificialExprSelect", "ArtificialExprMember"):
        sels = node.get("selectors", []) or []
    elif k in ("ElementSelectExpression", "ElementSelect"):
        s = node.get("select") or node.get("selector")
        if isinstance(s, synth_ir.AST_NODE_TYPES): sels = [s]
    if not sels: return False
    last = sels[-1]
    if not isinstance(last, synth_ir.AST_NODE_TYPES): return False
    inner = last.get("selector", last) if last.get("kind") == "ElementSelect" else last
    if not isinstance(inner, synth_ir.AST_NODE_TYPES): return False
    return inner.get("kind", "") in (
        "SimpleRangeSelect", "RangeSelect",
        "AscendingRangeSelect", "DescendingRangeSelect",
    )


def _node_is_const_subtree(node, elaborator_inst_map, _depth=0):
    """Syntactic compile-time-const check. Returns True iff this AST subtree
    evaluates to a compile-time constant: literals, parameters, genvars,
    enum values, and binary/unary ops over the same. Used as a defensive
    fast path for universal const-binop folding -- avoids the cost of full
    delay recursion when we can statically prove constness.

    Bounded recursion (12) keeps pathological trees safe."""
    if _depth > 12 or not isinstance(node, synth_ir.AST_NODE_TYPES): return False

    kind = node.get("kind", "")
    if kind == "ArtificialSsaSlot":
        return False

    # id()-keyed memoisation. Pure syntactic check -- no current_path / signal_map
    # dependency, so the answer for a given subtree is invariant across callers.
    nid = id(node)
    cached = fo4_state._NODE_CONST_CACHE.get(nid)
    if cached is not None: return cached

    if kind == "ArtificialSeqGraph":
        fo4_state._NODE_CONST_CACHE[nid] = False
        return False

    if kind in ("IntegerLiteralExpression", "IntegerVectorExpression",
                "UnbasedUnsizedLiteralExpression", "RealLiteralExpression",
                "TimeLiteralExpression", "StringLiteralExpression"):
        rv = not bool(node.get("__uninit_decl"))
        fo4_state._NODE_CONST_CACHE[nid] = rv
        return rv

    if kind == "ArtificialCoverMax":
        rv = (
            all(
                _node_is_const_subtree(a, elaborator_inst_map, _depth + 1)
                for a in (node.get("arms") or ())
            )
            and all(
                _node_is_const_subtree(lc, elaborator_inst_map, _depth + 1)
                for lc in (node.get("loop_conds") or ())
            )
        )
        fo4_state._NODE_CONST_CACHE[nid] = rv
        return rv
    if kind in ("ArtificialExprSelect", "ArtificialExprMember"):
        rv = _node_is_const_subtree(node.get("expr"), elaborator_inst_map, _depth + 1)
        if rv:
            for s in (node.get("selectors") or ()):
                for se in _collect_dyn_sels_from_sel(s):
                    if not _node_is_const_subtree(se, elaborator_inst_map, _depth + 1):
                        rv = False
                        break
                if not rv:
                    break
        fo4_state._NODE_CONST_CACHE[nid] = rv
        return rv
    if kind == "ParenthesizedExpression" or kind == "CastExpression":
        inner = node.get("expression") or node.get("expr") or node.get("right") or {}
        rv = _node_is_const_subtree(inner, elaborator_inst_map, _depth + 1)
        fo4_state._NODE_CONST_CACHE[nid] = rv
        return rv
    if kind == "SignedCastExpression":
        inner = node.get("inner") or node.get("expression") or node.get("expr") or {}
        rv = _node_is_const_subtree(inner, elaborator_inst_map, _depth + 1)
        fo4_state._NODE_CONST_CACHE[nid] = rv
        return rv
    if kind == "InvocationExpression":
        _sfn = _extract_sys_name(node.get("left"))
        if _sfn in ("$clog2", "$bits", "$countones", "$onehot", "$onehot0"):
            if _eval_const_int_scoped(node) is not None:
                fo4_state._NODE_CONST_CACHE[nid] = True
                return True

    if kind in ("IdentifierName", "ScopedName", "MemberAccessExpression"):
        nm = extract_single_name(node) or ""
        if not nm:
            fo4_state._NODE_CONST_CACHE[nid] = False
            return False
        if not fo4_state._CONST_NAME_RE.match(nm):
            fo4_state._NODE_CONST_CACHE[nid] = False
            return False
        rv = delay_memo._ACTIVE_SERVICES[0].is_parameter_name(nm, elaborator_inst_map)
        fo4_state._NODE_CONST_CACHE[nid] = rv
        return rv

    left = node.get("left"); right = node.get("right"); operand = node.get("operand")
    if isinstance(left, synth_ir.AST_NODE_TYPES) and isinstance(right, synth_ir.AST_NODE_TYPES):
        op_tok = node.get("operatorToken", {})
        op_text = get_text_safe(op_tok) if op_tok else (node.get("operator", "") or "")
        if op_text in fo4_state._BINOP_TEXTS:
            rv = (_node_is_const_subtree(left, elaborator_inst_map, _depth + 1)
                  and _node_is_const_subtree(right, elaborator_inst_map, _depth + 1))
            fo4_state._NODE_CONST_CACHE[nid] = rv
            return rv
        fo4_state._NODE_CONST_CACHE[nid] = False
        return False

    if isinstance(operand, synth_ir.AST_NODE_TYPES):
        op_tok = node.get("operatorToken", {})
        op_text = get_text_safe(op_tok) if op_tok else (node.get("operator", "") or "")
        unary_ops = ("+", "-", "~", "!", "|", "&", "^", "~|", "~&", "~^")
        if op_text in unary_ops:
            rv = _node_is_const_subtree(operand, elaborator_inst_map, _depth + 1)
            fo4_state._NODE_CONST_CACHE[nid] = rv
            return rv
        fo4_state._NODE_CONST_CACHE[nid] = False
        return False

    fo4_state._NODE_CONST_CACHE[nid] = False
    return False


def _operand_snippet(node, _qualified=False, _keying=False, _cdepth=0):
    """Short, readable string for an operand. Strips the module prefix while
    keeping enough leaf context that bare leaves like `g_num` aren't mistaken
    for genvars when they're actually struct fields, generate-block scope
    members, or simply have a confusing name. When `_qualified` is True, keeps
    one extra leading segment so callers can disambiguate sibling operands
    whose stripped forms collide (e.g. `req_a.op_type` vs `req_b.op_type`).
    COMPOUND operands (ternary/binary) render structurally so two different
    expressions that share a first leaf don't both collapse to that leaf; pass
    `_keying=True` to suppress this (for the few callers that use the result as
    a decision key, so their behaviour is provably unchanged by the display)."""
    if not isinstance(node, synth_ir.AST_NODE_TYPES): return "..."
    _sk = (id(node), _qualified, _keying, _cdepth)
    _sc = fo4_state._NODE_SNIPPET_CACHE.get(_sk)
    if _sc is not None and _sc[0] is node:
        return _sc[1]
    _res = _operand_snippet_body(node, _qualified=_qualified, _keying=_keying, _cdepth=_cdepth)
    fo4_state._NODE_SNIPPET_CACHE[_sk] = (node, _res)
    return _res


def _operand_snippet_body(node, _qualified=False, _keying=False, _cdepth=0):
    k = node.get("kind", "")
    if k == "ParenthesizedExpression":
        return _operand_snippet(node.get("expression") or {}, _qualified=_qualified, _keying=_keying, _cdepth=_cdepth)
    if k == "CastExpression":
        return _operand_snippet(node.get("expression") or node.get("expr") or node.get("right") or {}, _qualified=_qualified, _keying=_keying, _cdepth=_cdepth)
    if k == "SignedCastExpression":
        return _operand_snippet(node.get("inner") or node.get("expression") or node.get("expr") or {}, _qualified=_qualified, _keying=_keying, _cdepth=_cdepth)
    if k in ("ConcatenationExpression", "MultipleConcatenation", "MultipleConcatenationExpression"):
        # Render `{a, b, c}` with each operand leaf-stripped via the
        # standard snippet, so the path display reads `{a, b, c}` instead
        # of the bare `{` token text that the generic walker used to emit.
        operand_lists = []
        if "expressions" in node:
            operand_lists.append(node.get("expressions") or [])
        inner = node.get("concatenation")
        if isinstance(inner, synth_ir.AST_NODE_TYPES) and "expressions" in inner:
            operand_lists.append(inner.get("expressions") or [])
        snips = []
        for lst in operand_lists:
            for it in lst:
                if isinstance(it, synth_ir.AST_NODE_TYPES) and it.get("kind") not in ("Comma", "Token"):
                    snips.append(_operand_snippet(it, _qualified=_qualified, _keying=_keying, _cdepth=_cdepth))
                    if len(snips) > 4:
                        break
            if len(snips) > 4:
                break
        if not snips: return "{}"
        # Cap at 4 entries so a 32-bit concat doesn't blow the column.
        if len(snips) > 4:
            snips = snips[:4] + ["..."]
        return "{" + ",".join(snips) + "}"
    # Compound (ternary / binary): render structurally so distinct expressions
    # that share a first leaf don't both collapse to that bare leaf. Suppressed
    # under _keying so decision-key callers (_branch_key) are unaffected.
    if not _keying:
        comp = _compound_snippet(node, k, _qualified, _cdepth)
        if comp is not None:
            return comp
    name = extract_single_name(node)
    if name:
        # Dots inside `[...]` belong to prefixed index expressions (the genvar
        # in `arr[t.g]`), not to the base hierarchical path -- depth-track so
        # we only consider true top-level separators.
        depth = 0
        top_dots = []
        for i, ch in enumerate(name):
            if ch == '[': depth += 1
            elif ch == ']':
                if depth > 0: depth -= 1
            elif ch == '.' and depth == 0:
                top_dots.append(i)
        if not top_dots:
            return name
        # Don't strip at a dot whose immediate predecessor is `]` -- that dot
        # separates an indexed expression from a field name
        # (`g_blk[i].reg_val[WCnt-1:0]`). Stripping it drops the array index
        # and yields a leaf that hides which instance produced the value.
        idx = len(top_dots) - 1
        while idx >= 0 and name[top_dots[idx] - 1] == ']':
            idx -= 1
        if idx < 0:
            return name
        # Keep two trailing segments by default (leaf + parent). Without the
        # parent, common leaves like `g_num`, `op_type`, `valid` look like
        # genvars or context-free locals when they're actually scoped fields
        # (`num.g_num`, `req_a.op_type`). Single-segment names (idx == 0)
        # fall back to leaf-only since there's no parent to keep.
        # `_qualified` bumps this to three for explicit disambiguation.
        keep = 2 if not _qualified else 3
        target = idx - (keep - 1)
        if target < 0:
            return name if idx > 0 else name[top_dots[idx] + 1:]
        return name[top_dots[target] + 1:]
    if k == "IntegerLiteralExpression":
        lit = node.get("literal", {})
        return (lit.get("text", "") if isinstance(lit, dict) else "").strip() or "..."
    if k == "IntegerVectorExpression":
        sz = node.get("size", {}); base = node.get("base", {}); val = node.get("value", {})
        sz_t = sz.get("text", "") if isinstance(sz, dict) else ""
        base_t = base.get("text", "") if isinstance(base, dict) else ""
        val_t = val.get("text", "") if isinstance(val, dict) else ""
        s = f"{sz_t}{base_t}{val_t}".strip()
        return s or "..."
    if k == "UnbasedUnsizedLiteralExpression":
        lit = node.get("literal", {})
        return (lit.get("text", "") if isinstance(lit, dict) else "").strip() or "..."
    return "..."


def _compound_snippet(node, k, _qualified, _cdepth):
    """Structural one-liner for a COMPOUND operand (ternary / binary op) so that
    distinct expressions sharing a first leaf -- e.g. `qual_a` and `qual_b`,
    whose first leaf is both `pkt.op_type` -- render differently instead
    of collapsing to the bare leaf `op_type`. DISPLAY ONLY: never consulted by
    any delay/structural decision (callers that key off snippets pass _keying).
    Returns None for non-compound nodes so the caller falls back to the original
    leaf/literal rendering unchanged."""
    if k == "ConditionalExpression":
        if _cdepth >= fo4_state._SNIPPET_MAX_CDEPTH:
            return "(... ? ... : ...)"
        pred = node.get("predicate")
        if isinstance(pred, synth_ir.AST_NODE_TYPES) and pred.get("kind") == "ConditionalPredicate":
            conds = pred.get("conditions", []) or []
            pred = conds[0].get("expr", pred) if (conds and isinstance(conds[0], synth_ir.AST_NODE_TYPES)) else pred
        ps = _operand_snippet(pred, _qualified=_qualified, _cdepth=_cdepth + 1)
        ls = _operand_snippet(node.get("left"), _qualified=_qualified, _cdepth=_cdepth + 1)
        rs = _operand_snippet(node.get("right"), _qualified=_qualified, _cdepth=_cdepth + 1)
        return _snippet_cap(f"({ps} ? {ls} : {rs})")
    if k not in fo4_state._LEAF_NAME_KINDS:
        ot = node.get("operatorToken")
        op = get_text_safe(ot) if isinstance(ot, dict) else ""
        l, r = node.get("left"), node.get("right")
        if op in fo4_state._BINOP_TEXTS and isinstance(l, synth_ir.AST_NODE_TYPES) and isinstance(r, synth_ir.AST_NODE_TYPES):
            if _cdepth >= fo4_state._SNIPPET_MAX_CDEPTH:
                return f"(... {op} ...)"
            ls = _operand_snippet(l, _qualified=_qualified, _cdepth=_cdepth + 1)
            rs = _operand_snippet(r, _qualified=_qualified, _cdepth=_cdepth + 1)
            return _snippet_cap(f"({ls} {op} {rs})")
    return None


def _snippet_cap(s):
    """Length-cap a compound render so a 4-way OR doesn't blow the trace column."""
    if len(s) <= fo4_state._SNIPPET_MAX_LEN:
        return s
    return s[:fo4_state._SNIPPET_MAX_LEN - 4] + "...)"


# ---------------------------------------------------------------------------
# C1a (ledger 49.7): the stage `signal` RENDERERS. Each is a pure function of
# the frozen AST node dict(s) it is handed -- no ctx, no elaborator state --
# so it produces the same text whenever it runs. calculate_tree_delay parks
# `LazySignal(renderer, *args)` in the stage instead of calling these, and
# utils._materialize_stages runs them at the temp_delays write for the
# winning chain only. The eager consumers (the _branch_key collapse KEY,
# _big_mux_census, the _DIAG_XORTREE / _DIAG_NOSEL_MUX / _WIDTH_DIAG / [W-4]
# samplers and the [CFOLD] DEBUG log) call these directly or force .render(),
# so their text is unchanged. `_operand_snippet` is looked up as a module
# global at call time, so the --hotspot wrapper cli.py installs over it still
# applies.
# ---------------------------------------------------------------------------

def _sig_operand(node):
    """Bare operand snippet (Const/Param literals, concat Wire stages)."""
    return _operand_snippet(node)


def _sig_ternary(node):
    """`(pred ? left : right)` for a ConditionalExpression mux stage."""
    pred_node = node.get("predicate")
    if isinstance(pred_node, synth_ir.AST_NODE_TYPES):
        pred_inner = pred_node
        # ConditionalPredicate wraps a list of ConditionalPattern; pick the first expr.
        if pred_node.get("kind") == "ConditionalPredicate":
            conds = pred_node.get("conditions", []) or []
            if conds and isinstance(conds[0], synth_ir.AST_NODE_TYPES):
                pred_inner = conds[0].get("expr", pred_node)
        pred_snip = _operand_snippet(pred_inner)
    else:
        pred_snip = "..."
    l_snip = _operand_snippet(node.get("left"))
    r_snip = _operand_snippet(node.get("right"))
    return f"({pred_snip} ? {l_snip} : {r_snip})"


def _mux_signal(sels, brs, label):
    """Describe what a mux selects on, so the report's signal column isn't
    blank for intermediate Mux stages. Prefer the select expression(s); fall
    back to a branch summary."""
    if sels:
        snips = [_operand_snippet(s) for s in sels[:3] if isinstance(s, synth_ir.AST_NODE_TYPES)]
        snips = [s for s in snips if s and s != "..."]
        if snips:
            suffix = " ..." if len(sels) > 3 else ""
            return f"[{label}: {', '.join(snips)}{suffix}]"
    if brs:
        snips = [_operand_snippet(b) for b in brs[:2] if isinstance(b, synth_ir.AST_NODE_TYPES)]
        snips = [s for s in snips if s and s != "..."]
        if snips:
            suffix = " ..." if len(brs) > 2 else ""
            return f"[{label}: {', '.join(snips)}{suffix}]"
    return f"[{label}]"


def _sig_tree(operands, op):
    """`(a op b op c)` for a flattened same-operator tree / compound adder."""
    sig_op = " " + op + " "
    snips = [_operand_snippet(o) for o in operands]
    # If stripping module prefixes collapsed two distinct operands to
    # the same leaf (`ut_a.x || ut_b.x` -> both "x"), re-render with
    # one extra qualifier segment so the report stays readable.
    if len(set(snips)) < len(snips):
        snips = [_operand_snippet(o, _qualified=True) for o in operands]
    return "(" + sig_op.join(snips) + ")"


def _sig_binary(left, right, op):
    """`(l op r)` for a plain two-operand binary stage."""
    l_snip = _operand_snippet(left)
    r_snip = _operand_snippet(right)
    if l_snip == r_snip and l_snip not in ("...",):
        l_snip = _operand_snippet(left, _qualified=True)
        r_snip = _operand_snippet(right, _qualified=True)
    return f"({l_snip} {op} {r_snip})"


def _sig_unary(op, operand_expr):
    """`(~x)` / `(|x)` for a unary or reduction stage."""
    return f"({op}{_operand_snippet(operand_expr)})"


def _op_label(op):
    """Human-readable operator label for report stages: maps the raw operator
    token via fo4_state._OP_LABELS ('<<' -> 'Shl', '<<<' -> 'Sla', ...); an
    unmapped token renders as itself ('?' when empty)."""
    return fo4_state._OP_LABELS.get(op, op or "?")


# Leaf kinds that carry a name extract_single_name resolves directly. Compound
# rendering must NOT touch these -- their display stays byte-identical.
fo4_state._LEAF_NAME_KINDS = frozenset((
    "IdentifierName", "IdentifierSelectName", "MemberAccessExpression",
    "ElementSelectExpression", "ElementSelect", "ScopedName",
))


fo4_state._SNIPPET_MAX_CDEPTH = 2     # binary/ternary nesting beyond this -> "(...)"


fo4_state._SNIPPET_MAX_LEN = 64       # hard cap on a compound render; longer -> truncated


def _with_signal(stages, signal):
    """Return a new stages list with the last stage's signal field set."""
    if not stages: return stages
    out = list(stages)
    last = {**out[-1], "signal": signal}
    prev_sig = out[-1].get("signal")
    if isinstance(prev_sig, str) and prev_sig and prev_sig != signal:
        ws = last.get("_wsigs")
        if ws is None:
            last["_wsigs"] = [prev_sig]
        elif prev_sig not in ws:
            last["_wsigs"] = list(ws) + [prev_sig]
    out[-1] = last
    return out


def _tag_walk_sig(stages, sig):
    """Non-mutating append of walked signal name to the last stage's _wsigs list."""
    if not stages or not sig:
        return stages
    last = stages[-1]
    ws = last.get("_wsigs")
    if ws is not None and sig in ws:
        return stages
    out = list(stages)
    out[-1] = {**last, "_wsigs": [sig] if ws is None else (list(ws) + [sig])}
    return out


def _extract_stage_sigs(stages, skip_cp=None):
    """Collect traversed signal names from stage signals and _wsigs, skipping non-walk stops."""
    out = set()
    for st in stages:
        op = st.get("operator")
        if op not in ("LoopBreak", "DEPTH_LIMIT", "Const/Param", "Empty"):
            s = st.get("signal")
            if isinstance(s, str) and s and (skip_cp is None or not set.__contains__(skip_cp, s)):
                out.add(s)
        ws = st.get("_wsigs")
        if ws:
            for w in ws:
                if skip_cp is None or not set.__contains__(skip_cp, w):
                    out.add(w)
    return frozenset(out)


def _extract_scc_ext_wires(stages, track_ext):
    """Collect tracked external SCC feedback-hub wires traversed by a ready member's winning path."""
    if not track_ext:
        return frozenset()
    out = set()
    for st in stages:
        op = st.get("operator")
        if op not in ("LoopBreak", "DEPTH_LIMIT", "Const/Param", "Empty"):
            s = st.get("signal")
            if isinstance(s, str) and s in track_ext:
                out.add(s)
        ws = st.get("_wsigs")
        if ws:
            for w in ws:
                if w in track_ext:
                    out.add(w)
    return frozenset(out)


def _push_agg_self(ctx, key, self_val, allow_reeval=False):
    """Push a scoped agg-self entry and rotate agg_self_state_tok on current_path."""
    ctx.agg_self_seq += 1
    sv_flag = ("<agg-self>", key)
    sv_tok = ("<agg-self-v>", key, ctx.agg_self_seq)
    prev_sv = ctx.agg_self_vals.get(key)
    prev_st = ctx.agg_self_state_tok
    new_st = ("<agg-self-st>", ctx.agg_self_seq)
    ctx.agg_self_vals[key] = (sv_tok,) + self_val + (bool(allow_reeval),)
    ctx.agg_self_state_tok = new_st
    cp = ctx.current_path
    cp.add(sv_flag)
    if prev_sv is not None:
        cp.discard(prev_sv[0])
    cp.add(sv_tok)
    cp.add(("<agg-self-any>",))
    if prev_st is not None:
        cp.discard(prev_st)
    cp.add(new_st)
    return (key, sv_flag, sv_tok, prev_sv, prev_st, new_st)


def _pop_agg_self(ctx, frame):
    """Restore the prior agg-self entry and agg_self_state_tok in strict LIFO order."""
    key, sv_flag, sv_tok, prev_sv, prev_st, new_st = frame
    cp = ctx.current_path
    cp.discard(sv_tok)
    cp.discard(new_st)
    if prev_sv is None:
        cp.discard(sv_flag)
        ctx.agg_self_vals.pop(key, None)
    else:
        ctx.agg_self_vals[key] = prev_sv
        cp.add(prev_sv[0])
    ctx.agg_self_state_tok = prev_st
    if prev_st is not None:
        cp.add(prev_st)
    if not ctx.agg_self_vals:
        cp.discard(("<agg-self-any>",))


def _suspend_seq_self(ctx):
    """Temporarily hide any active direct sequential self-read token across nested signal walks."""
    prev = ctx.seq_self_active
    if prev is None:
        return None
    ctx.current_path.discard(prev[1])
    ctx.seq_self_active = None
    return prev


def _resume_seq_self(ctx, prev):
    """Restore a previously suspended direct sequential self-read token in strict LIFO order."""
    if prev is None:
        return
    ctx.seq_self_active = prev
    ctx.current_path.add(prev[1])


def _restore_w4_lhs_tok(ctx, frame):
    """Restore the previous gated <w4-lhs-2d> token in strict LIFO order."""
    prev, tok = frame
    if tok is not None:
        ctx.current_path.discard(tok)
    ctx.w4_lhs_tok = prev
    if prev is not None:
        ctx.current_path.add(prev)


fo4_state._DELAY_MAX_DEPTH = 500


fo4_state._CONST_OPS = ("Const/Param", "Empty")


# Cooperative timeout state. Set by main(); read inside calculate_tree_delay
# via a counter-throttled check (every fo4_state._ABORT_CHECK_PERIOD recursive entries).
# Using lists so module-level mutation is cheap and doesn't need `global`.

def _hotspot_wrap(label, fn):
    """Return a wrapped version of fn that logs [HOTSPOT] for any call whose
    wall-clock cost exceeds fo4_state._HOTSPOT_THRESHOLD[0]. Threshold=0 -> pass through."""
    _log = logging.getLogger(__name__)
    def _wrapped(*args, **kwargs):
        thr = fo4_state._HOTSPOT_THRESHOLD[0]
        if thr <= 0.0:
            return fn(*args, **kwargs)
        t0 = time.perf_counter()
        try:
            return fn(*args, **kwargs)
        finally:
            elapsed = time.perf_counter() - t0
            if elapsed >= thr:
                ctx = ""
                if args:
                    a0 = args[0]
                    if isinstance(a0, synth_ir.AST_NODE_TYPES):
                        ctx = f" kind={a0.get('kind', '?')!r}"
                    elif isinstance(a0, str):
                        ctx = f" arg0={a0[:80]!r}"
                if not ctx and len(args) >= 2 and isinstance(args[1], str):
                    ctx = f" path={args[1][:80]!r}"
                _log.warning(f"[HOTSPOT] {label}: {elapsed:.3f}s{ctx}")
    return _wrapped


fo4_state._BINOP_TEXTS = (
    "+", "-", "*", "/", "%",
    "<<", ">>", "<<<", ">>>",
    "&", "|", "^", "~^", "^~",
    "&&", "||",
    "==", "!=", "===", "!==", "==?", "!=?",
    "<", "<=", ">", ">=",
    "**",
)


# Cache for _node_is_const_subtree. Keyed by id(node) -- AST dicts are persistent
# in-memory references for the lifetime of the calc pass, so id() is stable.
# Without this cache the universal const-binop short-circuit at the top of
# calculate_tree_delay caused O(N^2) AST traversal: every recursive entry
# re-walked the same subtree to recompute the same answer.


def _node_binop_text(n):
    """Binary operator spelling of a node, normalising slang's typed binop
    kinds (BinaryOrExpression/BinaryAndExpression) and the generic
    BinaryExpression(operatorToken). '' if not a binary op. Mirrors the local
    _binop_op_text used in the AOI dispatch."""
    if not isinstance(n, synth_ir.AST_NODE_TYPES): return ""
    k = n.get("kind", "")
    if k == "BinaryOrExpression":  return "|"
    if k == "BinaryAndExpression": return "&"
    if k == "BinaryXorExpression": return "^"
    if k == "BinaryExpression":
        tok = n.get("operatorToken", {})
        return tok.get("text", "") if isinstance(tok, dict) else ""
    return ""


_AEQ_IN_PROG = object()


def _eq_const_operand(node):
    """If `node` is `sig == CONST` (or `CONST == sig`), return (sig_node, const_int);
    else None. Used to recognise the 1-bit complementary-`==` tautology
    `(sig==0) || (sig==1)` -> const 1. CONST resolves via _eval_const_int
    (covers literals, params, genvars, and enum members)."""
    # Unwrap parens/casts: `is_svd = (sig == const)` and enum casts wrap the
    # comparison, so the OR operand is a ParenthesizedExpression, not the `==`.
    for _ in range(6):
        if isinstance(node, synth_ir.AST_NODE_TYPES) and node.get("kind") in ("ParenthesizedExpression", "CastExpression", "SignedCastExpression"):
            node = node.get("inner") or node.get("expression") or node.get("expr") or node.get("right") or {}
        else:
            break
    if not isinstance(node, synth_ir.AST_NODE_TYPES):
        return None
    k = node.get("kind", "")
    op_tok = node.get("operatorToken", {})
    op_txt = get_text_safe(op_tok) if isinstance(op_tok, dict) else ""
    is_eq = op_txt == "==" or ("EqualityExpression" == k)
    if not is_eq:
        return None
    l, r = node.get("left"), node.get("right")
    if not isinstance(l, synth_ir.AST_NODE_TYPES) or not isinstance(r, synth_ir.AST_NODE_TYPES):
        return None
    lc = _eval_const_int_scoped(l)
    rc = _eval_const_int_scoped(r)
    if rc is not None and lc is None:
        return (l, rc)            # sig == const
    if lc is not None and rc is None:
        return (r, lc)            # const == sig
    return None
