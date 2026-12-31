"""Layer 0: Fail-closed dual-layer prefix-tree endpoint aligner and STA correlation engine.

Imports only sta_parser and stdlib; zero mutable module globals.
"""

from difflib import get_close_matches
import math
import re

import sta_parser

_BRACKET_RE = re.compile(r"\[[^\]]*\]")
_TRAILING_PIN_RE = re.compile(r"(?:_dpin|/(?:D|SI|E|EN|SE|TE|CK|CLK|R|RN|S|SN)|\.D)$", re.IGNORECASE)
_GEN_LABEL_RE = re.compile(r"^(?:gen(?:blk|_|\d)|g_)", re.IGNORECASE)
_REG_SUFFIX_RE = re.compile(r"_reg(?:\d+)?(?:_(?:dup|clone|rep)\d+)?(?=(?:\[[^\]]*\])*$)", re.IGNORECASE)
_CLONE_SUFFIX_RE = re.compile(r"_(?:dup|clone|rep)\d+(?=(?:\[[^\]]*\])*$)", re.IGNORECASE)


def normalize_endpoint_segments(name, strip_pin_suffix=True):
    """Return (exact_segs, wildcard_segs) tuples for an RTL or STA endpoint name."""
    s = (name or "").strip().lstrip("\\")
    if strip_pin_suffix:
        s = _TRAILING_PIN_RE.sub("", s)
    s = s.replace("\\", "").replace("/", ".")
    raw_parts = [p for p in s.split(".") if p]
    exact = []
    wild = []
    for part in raw_parts:
        p = _CLONE_SUFFIX_RE.sub("", part)
        p = _REG_SUFFIX_RE.sub("", p)
        p = _CLONE_SUFFIX_RE.sub("", p)
        if not p:
            p = part
        exact.append(p)
        wild.append(_BRACKET_RE.sub("[*]", p))
    return tuple(exact), tuple(wild)


def bus_stem(name):
    """Collapse trailing multi-dimensional array indices to a canonical bus stem."""
    s = (name or "").strip()
    s = _TRAILING_PIN_RE.sub("", s)
    while s.endswith("]"):
        idx = s.rfind("[")
        if idx < 0:
            break
        s = s[:idx]
    return s


def _lde_endpoint_of(rec):
    if isinstance(rec, dict):
        return str(rec.get("endpoint", ""))
    return str(getattr(rec, "endpoint", ""))


def _lde_total_of(rec):
    if isinstance(rec, dict):
        return float(rec.get("total_fo4", 0.0))
    return float(getattr(rec, "total_fo4", 0.0))


def _lde_comb_of(rec):
    if isinstance(rec, dict):
        return float(rec.get("comb_fo4", 0.0))
    return float(getattr(rec, "comb_fo4", 0.0))


def dedup_by_bus_stem(records, mode="lde"):
    """Keep the worst representative per bus stem (max delay for LDE, min slack for STA)."""
    chosen = {}
    for rec in records:
        if mode == "sta":
            ep = rec.endpoint
            stem = bus_stem(ep)
            rank_key = (
                rec.slack_ns if rec.slack_ns is not None else math.inf,
                -(rec.data_arrival_ns if rec.data_arrival_ns is not None else 0.0),
                ep,
            )
        else:
            ep = _lde_endpoint_of(rec)
            stem = bus_stem(ep)
            rank_key = (-_lde_total_of(rec), -_lde_comb_of(rec), ep)
        cur = chosen.get(stem)
        if cur is None or rank_key < cur[0]:
            chosen[stem] = (rank_key, rec)
    return [pair[1] for _stem, pair in sorted(chosen.items())]


def _collapse_gen_labels(segs):
    return tuple(p for p in segs if not _GEN_LABEL_RE.match(p))


def _matched_raw_suffix(raw_segs, depth):
    seen = 0
    idx = len(raw_segs)
    while idx > 0:
        idx -= 1
        if not _GEN_LABEL_RE.match(raw_segs[idx]):
            seen += 1
            if seen == depth:
                break
    while idx > 0 and _GEN_LABEL_RE.match(raw_segs[idx - 1]):
        idx -= 1
    return raw_segs[idx:]


def _is_subseq(sub, seq):
    it = iter(seq)
    return all(item in it for item in sub)


def _prefix_matches(ep, root_prefix):
    if not root_prefix:
        return True
    p = root_prefix.strip().lstrip("\\").replace("\\", "").replace("/", ".").rstrip(".")
    return ep == p or ep.startswith(p + ".") or ep.startswith(p + "[")


class _TrieNode:
    __slots__ = ("children", "endpoints")

    def __init__(self):
        self.children = {}
        self.endpoints = set()


class EndpointPrefixTree:
    """Dual-layer (exact + wildcard) suffix/prefix trie with fail-closed tie refusal."""

    __slots__ = ("_exact_rev", "_wild_rev", "_gen_exact_rev", "_gen_wild_rev", "_all_eps")

    def __init__(self, lde_endpoints):
        self._exact_rev = _TrieNode()
        self._wild_rev = _TrieNode()
        self._gen_exact_rev = _TrieNode()
        self._gen_wild_rev = _TrieNode()
        self._all_eps = tuple(sorted(set(str(e) for e in lde_endpoints)))
        for ep in self._all_eps:
            ex, wi = normalize_endpoint_segments(ep, strip_pin_suffix=True)
            self._insert_rev(self._exact_rev, ex, ep)
            self._insert_rev(self._wild_rev, wi, ep)
            gex = _collapse_gen_labels(ex)
            gwi = _collapse_gen_labels(wi)
            # Insert all endpoints (including ungenerated ones) so omitted-gen collisions fail closed.
            self._insert_rev(self._gen_exact_rev, gex, ep)
            self._insert_rev(self._gen_wild_rev, gwi, ep)

    @staticmethod
    def _insert_rev(root, segs, ep):
        cur = root
        for seg in reversed(segs):
            nxt = cur.children.get(seg)
            if nxt is None:
                nxt = _TrieNode()
                cur.children[seg] = nxt
            cur = nxt
            cur.endpoints.add(ep)

    @staticmethod
    def _longest_rev_matches(root, segs):
        cur = root
        best_len = 0
        best_eps = set()
        for idx, seg in enumerate(reversed(segs), start=1):
            nxt = cur.children.get(seg)
            if nxt is None:
                break
            cur = nxt
            best_len = idx
            best_eps = cur.endpoints
        return best_len, sorted(best_eps)

    _EXACT_MODES = frozenset({"exact", "gen_exact", "leaf_stem", "gen_leaf_stem"})

    @staticmethod
    def _concrete_indices(seg):
        return tuple(tok for tok in _BRACKET_RE.findall(seg) if tok != "[*]")

    def _check_unique(
        self, segs, root, kind_label, root_prefix,
        raw_segs=None, exact_sta_segs=None, bus_dedup=False,
    ):
        depth, cands = self._longest_rev_matches(root, segs)
        if depth == 0 or not cands:
            return None
        is_gen = kind_label.startswith("gen_")
        is_exact = kind_label in self._EXACT_MODES
        if is_gen and raw_segs is not None:
            matched_raw = _matched_raw_suffix(raw_segs, depth)
            compat = []
            for c in cands:
                cex, cwi = normalize_endpoint_segments(c, strip_pin_suffix=True)
                target = cex if is_exact else cwi
                if _is_subseq(matched_raw, target):
                    compat.append(c)
            if not compat:
                return None
            cands = compat
        if not is_exact and exact_sta_segs is not None:
            sta_align_segs = _collapse_gen_labels(exact_sta_segs) if is_gen else exact_sta_segs
            sta_suf = sta_align_segs[-depth:] if len(sta_align_segs) >= depth else sta_align_segs
            idx_ok = []
            for c in cands:
                cex, _cwi = normalize_endpoint_segments(c, strip_pin_suffix=True)
                rtl_align_segs = _collapse_gen_labels(cex) if is_gen else cex
                rtl_suf = rtl_align_segs[-depth:] if len(rtl_align_segs) >= depth else rtl_align_segs
                if len(sta_suf) == len(rtl_suf):
                    mismatch = False
                    last_i = len(sta_suf) - 1
                    for seg_i, (ss, rs) in enumerate(zip(sta_suf, rtl_suf)):
                        if bus_dedup and seg_i == last_i:
                            continue
                        si = self._concrete_indices(ss)
                        ri = self._concrete_indices(rs)
                        if si and ri and si != ri:
                            mismatch = True
                            break
                    if mismatch:
                        continue
                idx_ok.append(c)
            if not idx_ok:
                return None
            cands = idx_ok
        if root_prefix:
            scoped = [c for c in cands if _prefix_matches(c, root_prefix)]
            if not scoped:
                return ("out_of_target_root", cands, depth)
            cands = scoped
        # Require full match of the RTL key (exact segment count or full STA suffix).
        if depth < len(segs):
            # Allow parent-prefix stripping only when the candidate segments match all depth tokens cleanly.
            full_matched = []
            for c in cands:
                cex, cwi = normalize_endpoint_segments(c, strip_pin_suffix=True)
                target = cex if is_exact else cwi
                if is_gen:
                    target = _collapse_gen_labels(target)
                if len(target) <= depth:
                    full_matched.append(c)
            if full_matched:
                cands = full_matched
            else:
                return ("prefix_mismatch", cands, depth)
        else:
            rp_segs = ()
            if root_prefix:
                rp_ex, _rp_wi = normalize_endpoint_segments(root_prefix, strip_pin_suffix=False)
                rp_segs = _collapse_gen_labels(rp_ex) if is_gen else rp_ex
            hier_ok = []
            for c in cands:
                cex, cwi = normalize_endpoint_segments(c, strip_pin_suffix=True)
                target = cex if is_exact else cwi
                if is_gen:
                    target = _collapse_gen_labels(target)
                lead = target[:max(0, len(target) - depth)]
                if not lead:
                    hier_ok.append(c)
                elif root_prefix and len(lead) <= len(rp_segs) and rp_segs[:len(lead)] == lead:
                    hier_ok.append(c)
                elif not root_prefix and len(lead) == 1:
                    hier_ok.append(c)
            if hier_ok:
                cands = hier_ok
            elif len(cands) > 1:
                return ("ambiguous_many_to_one", cands, depth)
            else:
                return ("prefix_mismatch", cands, depth)
        if len(cands) == 1:
            return ("matched", cands[0], kind_label)
        return ("ambiguous_many_to_one", cands, depth)

    def align_endpoint(self, sta_ep, root_prefix="", synth_map=None, bus_dedup=False):
        """Align a single STA endpoint to an LDE RTL endpoint (fail-closed on ties)."""
        raw = (sta_ep or "").strip()
        if not raw:
            return {
                "sta_endpoint": raw,
                "status": "unmatched",
                "reason": "no_rtl_name",
                "lde_endpoint": None,
                "match_mode": "",
                "candidates": [],
            }
        smap = synth_map or {}
        deleted = set(smap.get("deleted_flops") or ())
        merged = smap.get("merged_flops") or {}
        icg_groups = smap.get("icg_groups") or {}

        lookup_ep = raw
        if raw in deleted:
            return {
                "sta_endpoint": raw,
                "status": "unmatched",
                "reason": "deleted_in_synth",
                "lde_endpoint": None,
                "match_mode": "",
                "candidates": [],
            }
        if raw in merged and isinstance(merged[raw], str):
            lookup_ep = merged[raw]
        elif raw in icg_groups and isinstance(icg_groups[raw], list) and icg_groups[raw]:
            # Map ICG only if unique target exists; multiple flops remain ambiguous unless caller aggregates.
            cands = sorted(str(x) for x in icg_groups[raw])
            if len(cands) == 1:
                lookup_ep = cands[0]
            else:
                return {
                    "sta_endpoint": raw,
                    "status": "unmatched",
                    "reason": "ambiguous_many_to_one",
                    "lde_endpoint": None,
                    "match_mode": "icg_group",
                    "candidates": cands,
                }

        if not self._all_eps:
            return {
                "sta_endpoint": raw,
                "status": "unmatched",
                "reason": "absent",
                "lde_endpoint": None,
                "match_mode": "",
                "candidates": [],
            }

        ex, wi = normalize_endpoint_segments(lookup_ep, strip_pin_suffix=True)
        if not ex:
            return {
                "sta_endpoint": raw,
                "status": "unmatched",
                "reason": "no_rtl_name",
                "lde_endpoint": None,
                "match_mode": "",
                "candidates": [],
            }

        gex = _collapse_gen_labels(ex)
        gwi = _collapse_gen_labels(wi)
        attempts = [
            ("exact", ex, self._exact_rev, ex),
            ("gen_exact", gex, self._gen_exact_rev, ex),
            ("wildcard", wi, self._wild_rev, wi),
            ("gen_wildcard", gwi, self._gen_wild_rev, wi),
        ]
        # Match bit-blasted STA flops (e.g. q_out_reg[7]) to whole-vector LDE endpoints (q_out_dpin)
        # strictly after exact/wildcard attempts, keeping fail-closed tie and prefix checks.
        if ex and "[" in ex[-1]:
            stem_ex = _BRACKET_RE.sub("", ex[-1])
            if stem_ex and stem_ex != ex[-1]:
                leaf_ex = ex[:-1] + (stem_ex,)
                attempts.append(("leaf_stem", leaf_ex, self._exact_rev, leaf_ex))
                attempts.append(("gen_leaf_stem", _collapse_gen_labels(leaf_ex), self._gen_exact_rev, leaf_ex))
        if wi and "[" in wi[-1]:
            stem_wi = _BRACKET_RE.sub("", wi[-1])
            if stem_wi and stem_wi != wi[-1]:
                leaf_wi = wi[:-1] + (stem_wi,)
                attempts.append(("leaf_stem_wild", leaf_wi, self._wild_rev, leaf_wi))
                attempts.append(("gen_leaf_stem_wild", _collapse_gen_labels(leaf_wi), self._gen_wild_rev, leaf_wi))
        prefix_hit = None
        oor_hit = None
        for mode, segs, trie, raw_segs in attempts:
            if not segs:
                continue
            res = self._check_unique(
                segs, trie, mode, root_prefix,
                raw_segs=raw_segs, exact_sta_segs=ex, bus_dedup=bus_dedup,
            )
            if res is None:
                continue
            tag, payload, info = res
            if tag == "matched":
                return {
                    "sta_endpoint": raw,
                    "status": "matched",
                    "reason": "",
                    "lde_endpoint": payload,
                    "match_mode": info,
                    "candidates": [],
                }
            if tag == "ambiguous_many_to_one":
                return {
                    "sta_endpoint": raw,
                    "status": "unmatched",
                    "reason": "ambiguous_many_to_one",
                    "lde_endpoint": None,
                    "match_mode": mode,
                    "candidates": payload[:20],
                }
            if tag == "out_of_target_root" and oor_hit is None:
                oor_hit = payload
            elif tag == "prefix_mismatch" and prefix_hit is None:
                prefix_hit = payload

        if oor_hit is not None:
            return {
                "sta_endpoint": raw,
                "status": "unmatched",
                "reason": "out_of_target_root",
                "lde_endpoint": None,
                "match_mode": "",
                "candidates": oor_hit[:10],
            }
        if prefix_hit is not None:
            inferred = prefix_hit[0].rsplit(".", 1)[0] if "." in prefix_hit[0] else ""
            return {
                "sta_endpoint": raw,
                "status": "unmatched",
                "reason": "prefix_mismatch",
                "lde_endpoint": None,
                "match_mode": "",
                "inferred_prefix": inferred,
                "candidates": prefix_hit[:10],
            }
        near = get_close_matches(ex[-1], [bus_stem(e).rsplit(".", 1)[-1] for e in self._all_eps], n=5, cutoff=0.6)
        near_eps = []
        if near:
            near_set = set(near)
            near_eps = [e for e in self._all_eps if bus_stem(e).rsplit(".", 1)[-1] in near_set][:10]
        return {
            "sta_endpoint": raw,
            "status": "unmatched",
            "reason": "absent",
            "lde_endpoint": None,
            "match_mode": "",
            "candidates": near_eps,
        }


def _average_ranks(vals):
    n = len(vals)
    order = sorted(range(n), key=lambda i: vals[i])
    ranks = [0.0] * n
    i = 0
    while i < n:
        j = i + 1
        while j < n and vals[order[j]] == vals[order[i]]:
            j += 1
        avg = (i + j + 1) / 2.0
        for k in range(i, j):
            ranks[order[k]] = avg
        i = j
    return ranks


def _pearson(xs, ys):
    n = len(xs)
    if n < 2 or len(ys) != n:
        return None, None
    if not all(math.isfinite(v) for v in xs) or not all(math.isfinite(v) for v in ys):
        return None, None
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    if sxx == 0.0 or syy == 0.0:
        return None, None
    r = sxy / math.sqrt(sxx * syy)
    slope = sxy / sxx
    if not (math.isfinite(r) and math.isfinite(slope)):
        return None, None
    return round(r, 6), round(slope, 6)


def _spearman(xs, ys):
    if len(xs) < 2 or len(xs) != len(ys):
        return None
    if not all(math.isfinite(v) for v in xs) or not all(math.isfinite(v) for v in ys):
        return None
    r, _slope = _pearson(_average_ranks(xs), _average_ranks(ys))
    return r


def _stats_summary(pairs):
    if not pairs:
        return {
            "count": 0,
            "spearman": None,
            "pearson_r": None,
            "slope": None,
            "mae": None,
            "max_underestimate": None,
        }
    lde_vals = [p["lde_comb"] for p in pairs]
    sta_vals = [p["sta_comb_ns"] for p in pairs]
    diffs = [l - s for l, s in zip(lde_vals, sta_vals)]
    mae = sum(abs(d) for d in diffs) / len(diffs)
    max_under = min(diffs)
    pr, slope = _pearson(lde_vals, sta_vals)
    return {
        "count": len(pairs),
        "spearman": _spearman(lde_vals, sta_vals),
        "pearson_r": pr,
        "slope": slope,
        "mae": round(mae, 6),
        "max_underestimate": round(max_under, 6),
    }


def _residual_bands(pairs):
    bands = {"shallow_lt_10": [], "mid_10_to_25": [], "deep_ge_25": []}
    for p in pairs:
        lv = p["lde_comb"]
        if lv < 10.0:
            bands["shallow_lt_10"].append(p)
        elif lv < 25.0:
            bands["mid_10_to_25"].append(p)
        else:
            bands["deep_ge_25"].append(p)
    return {name: _stats_summary(items) for name, items in bands.items()}


def align_sta_to_lde(
    sta_paths,
    lde_paths,
    root_prefix="",
    synth_map=None,
    after_lde_paths=None,
    netlist_levels=None,
    bus_dedup=False,
    max_per_group=0,
):
    """Align STA paths to LDE paths (optionally dual-RTL after_lde_paths and netlist levels)."""
    work_sta = list(sta_paths)
    work_lde = list(lde_paths)
    if bus_dedup:
        work_sta = dedup_by_bus_stem(work_sta, mode="sta")
        work_lde = dedup_by_bus_stem(work_lde, mode="lde")

    lde_by_ep = {_lde_endpoint_of(r): r for r in work_lde}
    after_by_ep = {_lde_endpoint_of(r): r for r in (after_lde_paths or ())}
    nl_eps = (netlist_levels or {}).get("endpoints") or {}

    trie = EndpointPrefixTree(lde_by_ep.keys())
    matched = []
    unmatched = []
    reason_counts = {}
    group_counts = {}

    for sp in work_sta:
        res = trie.align_endpoint(
            sp.endpoint, root_prefix=root_prefix, synth_map=synth_map, bus_dedup=bus_dedup,
        )
        if res["status"] == "matched":
            ep = res["lde_endpoint"]
            lr = lde_by_ep[ep]
            row = {
                "sta_startpoint": sp.startpoint,
                "sta_endpoint": sp.endpoint,
                "lde_endpoint": ep,
                "match_mode": res["match_mode"],
                "canonical_group": sp.canonical_group,
                "view": sp.view,
                "sta_comb_ns": sp.comb_delay_ns,
                "sta_arrival_ns": sp.data_arrival_ns,
                "sta_slack_ns": sp.slack_ns,
                "sta_raw_levels": sp.raw_levels,
                "sta_func_levels": sp.func_levels,
                "lde_total": _lde_total_of(lr),
                "lde_comb": _lde_comb_of(lr),
            }
            if ep in after_by_ep:
                ar = after_by_ep[ep]
                row["after_lde_total"] = _lde_total_of(ar)
                row["after_lde_comb"] = _lde_comb_of(ar)
                row["delta_lde_comb"] = round(_lde_comb_of(ar) - _lde_comb_of(lr), 6)
            if nl_eps:
                nl_match = nl_eps.get(ep) or nl_eps.get(sp.endpoint)
                if nl_match is not None:
                    row["netlist_raw_levels"] = nl_match["raw_levels"]
                    row["netlist_func_levels"] = nl_match["func_levels"]
                    row["sdff_functional_se"] = nl_match["sdff_functional_se"]
            matched.append(row)
        else:
            reason = res["reason"]
            reason_counts[reason] = reason_counts.get(reason, 0) + 1
            unmatched.append(res)

    # Apply max_per_group strictly AFTER root-scope alignment succeeds.
    if max_per_group and max_per_group > 0:
        capped = []
        matched_sorted = sorted(
            matched,
            key=lambda r: (
                r["canonical_group"],
                r["sta_slack_ns"] if r["sta_slack_ns"] is not None else math.inf,
                r["lde_endpoint"],
            ),
        )
        for row in matched_sorted:
            grp = row["canonical_group"]
            cnt = group_counts.get(grp, 0)
            if cnt < max_per_group:
                group_counts[grp] = cnt + 1
                capped.append(row)
        matched_out = capped
    else:
        matched_out = matched

    total_sta = len(work_sta)
    match_rate = round(len(matched) / total_sta, 6) if total_sta else 0.0
    out = {
        "total_sta_paths": total_sta,
        "matched_count": len(matched),
        "unmatched_count": len(unmatched),
        "match_rate": match_rate,
        "unmatched_reasons": dict(sorted(reason_counts.items())),
        "stats": _stats_summary(matched),
        "residual_bands": _residual_bands(matched),
        "matched": matched_out,
        "unmatched": unmatched,
    }
    if after_lde_paths is not None:
        after_pairs = [
            {"lde_comb": r["after_lde_comb"], "sta_comb_ns": r["sta_comb_ns"]}
            for r in matched
            if "after_lde_comb" in r
        ]
        out["after_stats"] = _stats_summary(after_pairs)
    return out


__all__ = [
    "normalize_endpoint_segments",
    "bus_stem",
    "dedup_by_bus_stem",
    "EndpointPrefixTree",
    "align_sta_to_lde",
]
