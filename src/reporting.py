"""Layer 4: Report formatting and provenance header writers."""

import os
import sys

import delay_calc
import fo4_state


def _report_sources_summary():
    """W3-C1 Sources block, W6b'-C3 correctness fix: the header must describe
    the ACTUALLY-RUNNING sources, never a lock file that may be stale. So we
    ALWAYS hash the running src/*.py (that is the ground truth of what
    produced this report), and use docs/HASHES.txt only to LABEL the result:
      - file present AND every computed sha matches it -> "" (locked manifest
        confirmed);
      - file absent -> " (computed)";
      - file present but DISAGREES with the running code -> " (computed;
        docs/HASHES.txt STALE)" -- the escrow header stays truthful and the
        drift is surfaced instead of silently printing the old shas.
    Returns (marker, [(sha, name), ...]) -- one file per header line.

    Root cause this fixes (W6b'): the previous logic returned the lock file's
    rows verbatim whenever it was readable, so a deploy that synced src but
    never regenerated docs/HASHES.txt printed six-wave-old shas with no
    marker (stale deploys previously reported outdated hashes)."""
    import hashlib
    _here = os.path.dirname(os.path.abspath(__file__))
    _computed = []
    for _f in sorted(os.listdir(_here)):
        if _f.endswith(".py"):
            try:
                with open(os.path.join(_here, _f), "rb") as _fh:
                    _computed.append((hashlib.sha256(_fh.read()).hexdigest(), _f))
            except Exception:
                _computed.append(("<unreadable>", _f))
    _locked = None
    for _cand in (os.path.join(_here, "..", "docs", "HASHES.txt"),
                  os.path.join(_here, "docs", "HASHES.txt")):
        try:
            with open(_cand) as _fh:
                _map = {}
                for _ln in _fh:
                    _ln = _ln.strip()
                    if not _ln:
                        continue
                    _sha, _, _pth = _ln.partition(" ")
                    _pth = _pth.strip()
                    if _sha and _pth:
                        _map[os.path.basename(_pth)] = _sha
            if _map:
                _locked = _map
                break
        except Exception:
            continue
    if _locked is None:
        return " (computed)", _computed
    _matches = all(_locked.get(_nm) == _sh for _sh, _nm in _computed)
    if _matches:
        return "", _computed
    return " (computed; docs/HASHES.txt STALE)", _computed


def _w31_cover_rows():
    """W31 R1 = (i) (ledger 50.43): [(endpoint, 'P-4' | 'port-slice' |
    'P-4+port-slice'), ...] -- every endpoint whose value carries a W31 fall
    tag, sorted."""
    _d = fo4_state._DIAG_W31
    return [(_e, "+".join(_a for _a, _s in (("P-4", _d["cover_p4"]),
                                            ("P-4-via-(c)", _d["cover_p4c"]),
                                            ("port-slice", _d["cover_ps"]))
                          if _e in _s))
            for _e in sorted(_d["cover_p4"] | _d["cover_p4c"] | _d["cover_ps"])]


def _w31_gen_bound_consumed():
    """W31-UNDER item (b) (ledger 50.40): the generate-for bounds that still
    do not resolve, on CONSUMED walks only -- a per-psig walk, or a per-def
    walk of a def no psig map replaces (not psig-active, or a [PSIG-RESOLVE]
    fallback def); a shadow per-def walk of a psig-active def bills nothing
    -> [(module, genvar, bound text, walks, file:line), ...]."""
    _fb = {_d for _d, _r in fo4_state._PSIG_RESOLVE_STATS.items()
           if _r.get("fb_nobody") or _r.get("fb_nopsig") or _r.get("fb_nomap")}
    out = []
    for (_m, _g, _bt), _r in sorted(fo4_state._DIAG_GEN_BOUND.items()):
        if ("per-psig" in _r["modes"] or _m not in fo4_state._PSIG_ACTIVE_DEFS
                or _m in _fb):
            for _loc in _r["locs"] or ["<location unknown>"]:
                out.append((_m, _g, _bt, "/".join(sorted(_r["modes"])), _loc))
    return out


def _write_report_file(report_text, args, top_name, logger, skipped_roots=None,
                       capped_note=None, not_attempted=None):
    """W3-C1 (ruled): timestamped report file -- the EXACT stdout report
    (banner / Units / every path+stage table / Summary; zero logger, WARN or
    DIAG lines) behind a provenance header (# -prefixed: banner, ISO
    timestamp, full argv, CWD, 8-source sha summary read from
    docs/HASHES.txt, [bind] tri-state conclusion). Same-second collisions
    get a -NN suffix. Write failure is NON-fatal: logger ERROR, run
    continues, exit status untouched."""
    try:
        import datetime
        _now = datetime.datetime.now()
        _dir = os.path.abspath(args.report_dir or os.getcwd())
        _base = f"lde_{top_name or 'top'}_{_now.strftime('%Y%m%d-%H%M%S')}"
        _path = os.path.join(_dir, _base + ".rpt")
        _seq = 0
        while os.path.exists(_path):
            _seq += 1
            _path = os.path.join(_dir, f"{_base}-{_seq:02d}.rpt")
        _src_marker, _src_rows = _report_sources_summary()
        _ab = fo4_state._AUTOBIND
        if fo4_state._HIER.get("active"):
            _h = fo4_state._HIER
            _bind = (f"hier-selected '{_h.get('hierarchicalPath') or _h.get('path')}' "
                     f"(definition '{_h.get('definition','')}'); key params: "
                     f"{_h.get('params') or '(none)'}")
        elif _ab.get("active"):
            _parent = _ab["chain"][-1][0]
            _t = _ab.get("sentinels_total", 0)
            _u = _ab.get("sentinels_unbound") or []
            if _u:
                _bind = (f"auto-rooted under '{_parent}'; {len(_u)} of {_t} "
                         f"sentinel type param(s) at production default: {_u}")
            else:
                _bind = (f"auto-rooted under '{_parent}'; all {_t} sentinel "
                         f"type param(s) bound")
        else:
            _bind = "bare top (autobind not triggered)"
        # Header lines are '# '-prefixed so the header/body split is
        # collision-free (the banner text also appears in the body); tests
        # strip '# ' lines to recover the byte-identical stdout report.
        _header = (
            f"# LDE (Logic Delay Estimator) -- Report for: {top_name}\n"
            f"# Generated: {_now.isoformat(timespec='seconds')}\n"
            f"# Command: {' '.join(sys.argv)}\n"
            f"# CWD: {os.getcwd()}\n"
            f"# Sources:{_src_marker}\n"
            + "".join(f"#   {_sh}  {_nm}\n" for _sh, _nm in _src_rows)
            + f"# Bind: {_bind}\n")
        # W22 A3(ii): HEADER-only PARTIAL marker (never in the body,
        # so byte-identical report comparisons on a run with N==0 skipped
        # terminals are untouched -- report_tests.py strips '# '-prefixed
        # lines before comparing body to stdout).
        if skipped_roots:
            _header += (f"# PARTIAL: {len(skipped_roots)} terminal(s) "
                        f"skipped on budget: {', '.join(sorted(skipped_roots))}\n")
        # W23-LOOPFORM section B: second, independent HEADER-only PARTIAL
        # line (same never-in-the-body treatment as the budget one above)
        # when a capped-loop stage reached the reported set.
        if capped_note:
            _header += f"# PARTIAL: {capped_note}\n"
        # W25-D (item 2, EARLY NAMED STOP): a THIRD, independent HEADER-only
        # PARTIAL line -- without it a stopped run's .rpt looks like a
        # complete N-endpoint design with no note that M endpoints were
        # never even tried (skipped_roots above only names endpoints that
        # were STARTED and aborted; this names the ones after them that
        # never got a turn). Bounded to the first 20 names, like every
        # other header census line.
        # Ledger 50.36 conditions 1 and 3: HEADER-only flag lines (never in
        # the body) for the W30 guard census, the 32-element caps and a
        # dropped generate-for body.
        _w30d = fo4_state._DIAG_W30
        if _w30d["healed_eps"]:
            _header += (f"# FLAG: [W30-HEALED] endpoints="
                        f"{len(_w30d['healed_eps'])} -- walked after W30 "
                        f"rewrote chains, their walk touched the "
                        f"{fo4_state._DELAY_MAX_DEPTH} depth guard; F4 is not "
                        f"asserted where either side truncates (ledger "
                        f"50.36); a superset; compare LDE_W30_OFF=1\n")
        _dmd = fo4_state._DIAG_DEPTHMEMO
        if _dmd["eps"]:
            _header += (f"# FLAG: [DEPTHMEMO] endpoints={len(_dmd['eps'])} "
                        f"-- single-root and multi-root runs may differ on "
                        f"these endpoints (their walk touched the "
                        f"{fo4_state._DELAY_MAX_DEPTH} depth guard; "
                        f"D-DEPTHMEMO, ledger 50.36 / 50.45; W32 chartered); "
                        f"a superset\n")
        elif delay_calc._W31_DM_ON:
            _header += ("# DEPTHMEMO: endpoints=0 -- no endpoint depends on "
                        "run composition on this evidence (D-DEPTHMEMO, "
                        "W32)\n")
        _dsmd = fo4_state._DIAG_DYNSELMEMO["eps"]
        if _dsmd:
            _header += (f"# FLAG: [DYNSEL-MEMO] endpoints={len(_dsmd)} -- "
                        f"single-root and multi-root runs may differ on these "
                        f"endpoints: a runtime-indexed read reused a result "
                        f"another read stored under the same base in the "
                        f"per-base dynamic-select memo (the memo is "
                        f"pre-existing, W30 and earlier; a read W31 item (a) "
                        f"newly walks can expose it; W32, ledger 50.57); a "
                        f"superset\n")
        _w31pk = delay_calc._W31_PARKED
        if any(_w31pk.values()):
            _header += (f"# FLAG: [W31-PARKED] U1={len(_w31pk['U1'])} "
                        f"U2={len(_w31pk['U2'])} U3={len(_w31pk['U3'])} "
                        f"site(s) -- pre-existing under-counts, PARKED "
                        f"(ledger 50.47)\n")
        _w31wd = delay_calc._W31_R2_WD
        if _w31wd:
            _header += (f"# FLAG: [W31-SEED] r2_withdrawn={len(_w31wd)} -- R2 "
                        f"(the narrowed root sibling seed) is withdrawn to W32 "
                        f"(ledger 50.57): these arrays keep the old seed, a "
                        f"possible UNDER-count as before W31; the "
                        f"[W31-SEED-WD] list is W32's field target list\n")
        _w31ds = fo4_state._DIAG_W31["dskip_sites"]
        if _w31ds:
            _header += (f"# FLAG: [W31-COVER-SKIP] d_not_applied={len(_w31ds)} "
                        f"-- today's non-covering read is kept for these "
                        f"reads: the P-4 over-count stays, as before W31 "
                        f"(static depth guard, ledger 50.49)\n")
        if fo4_state._DIAG_PORTCAP32:
            _header += (f"# FLAG: [PORT-CAP32] sites="
                        f"{len(fo4_state._DIAG_PORTCAP32)} -- elements past "
                        f"the cap (32; agg64: 64) are not walked (under-count; "
                        f"ledger 50.36 P-1)\n")
        if fo4_state._DIAG_GEN_NOBLOCK:
            _header += (f"# FLAG: [GEN-NOBLOCK] sites="
                        f"{len(fo4_state._DIAG_GEN_NOBLOCK)} -- generate-for "
                        f"body without begin/end is NOT extracted (bills 0; "
                        f"ledger 50.36 P-2)\n")
        _w31cv = _w31_cover_rows()
        if _w31cv:
            _w31cl = [_r[1].split("+") for _r in _w31cv]
            _header += (f"# FLAG: [W31-COVER] endpoints={len(_w31cv)} (P-4="
                        f"{sum(1 for _l in _w31cl if 'P-4' in _l)} "
                        f"P-4-via-(c)="
                        f"{sum(1 for _l in _w31cl if 'P-4-via-(c)' in _l)} "
                        f"port-slice="
                        f"{sum(1 for _l in _w31cl if 'port-slice' in _l)})"
                        f" -- W31 billed these below today's route (ledger "
                        f"50.43 R1 = (i)); compare LDE_W31_OFF=1\n")
        _w31gb = _w31_gen_bound_consumed()
        if _w31gb:
            _header += (f"# FLAG: [GEN-BOUND-UNRESOLVED] sites={len(_w31gb)} "
                        f"-- generate-for walked ONCE symbolically: its bound "
                        f"did not resolve (under-count; ledger 50.40 (b))\n")
        if not_attempted:
            _na_list = list(not_attempted)
            _na_shown = ", ".join(_na_list[:20])
            _na_more = f" ... (+{len(_na_list) - 20} more)" if len(_na_list) > 20 else ""
            _header += (f"# PARTIAL: {len(_na_list)} terminal(s) NEVER "
                        f"ATTEMPTED (early stop): {_na_shown}{_na_more}\n")
        with open(_path, "w") as _out:
            _out.write(_header)
            _out.write(report_text)
        logger.info(f"[report] saved to {_path}")
    except Exception as _e:
        logger.error(f"[report] could not write report file: {_e} "
                     f"(stdout report is authoritative)")



__all__ = [
    "_report_sources_summary",
    "_w31_cover_rows",
    "_w31_gen_bound_consumed",
    "_write_report_file",
]
