"""Layer 3: Cache provenance contract, file snapshots, and include validation."""

from dataclasses import dataclass
import hashlib
import os
import stat
import sys

import fo4_state
import knobs

CACHE_SCHEMA_VERSION = 2
RACY_CLEAN_WINDOW_NS = 2_000_000_000


@dataclass(frozen=True, slots=True)
class ProvenanceKey:
    schema_version: int
    source_tree_sha256: str
    python_version: str
    pyslang_version: str
    ordered_inputs: tuple
    compilation_mode: str
    semantic_knobs_sha256: str
    query_fingerprint: str = ""
    config_sha256: str = ""


def compute_source_tree_sha256(src_dir=None):
    """Compute a deterministic SHA-256 digest over all sorted *.py files in src/."""
    target = src_dir or os.path.dirname(os.path.abspath(__file__))
    h = hashlib.sha256()
    for name in sorted(f for f in os.listdir(target) if f.endswith(".py")):
        path = os.path.join(target, name)
        with open(path, "rb") as fh:
            digest = hashlib.sha256(fh.read()).hexdigest()
        h.update(f"{digest}  {name}\n".encode("utf-8"))
    return h.hexdigest()


def build_provenance_key(
    ordered_inputs,
    compilation_mode,
    pyslang_version,
    src_dir=None,
    env=None,
    query_fingerprint="",
    config_sha256="",
):
    """Build a fail-closed cache provenance key.

    Includes only SEMANTIC knobs (via knobs.semantic_fingerprint); RUNTIME knobs
    such as timeouts, trace paths, memo flags, gc.freeze, and scan-cache toggles
    are deliberately excluded so they never cause spurious cache misses.
    """
    _ = fo4_state._DELAY_MAX_DEPTH
    py_ver = f"{sys.version_info.major}.{sys.version_info.minor}.{sys.version_info.micro}"
    return ProvenanceKey(
        schema_version=CACHE_SCHEMA_VERSION,
        source_tree_sha256=compute_source_tree_sha256(src_dir=src_dir),
        python_version=py_ver,
        pyslang_version=str(pyslang_version),
        ordered_inputs=tuple(ordered_inputs),
        compilation_mode=str(compilation_mode),
        semantic_knobs_sha256=knobs.semantic_fingerprint(env=env),
        query_fingerprint=str(query_fingerprint),
        config_sha256=str(config_sha256),
    )


def provenance_to_dict(pk):
    """Serialize a ProvenanceKey to a plain JSON-safe dictionary."""
    return {
        "schema_version": pk.schema_version,
        "source_tree_sha256": pk.source_tree_sha256,
        "python_version": pk.python_version,
        "pyslang_version": pk.pyslang_version,
        "ordered_inputs": list(pk.ordered_inputs),
        "compilation_mode": pk.compilation_mode,
        "semantic_knobs_sha256": pk.semantic_knobs_sha256,
        "query_fingerprint": pk.query_fingerprint,
        "config_sha256": pk.config_sha256,
    }


def provenance_matches(cached_dict, current_pk, check_ordered_inputs=True):
    """Exact field-by-field check between serialized provenance and current key."""
    if not isinstance(cached_dict, dict):
        return False
    expected = provenance_to_dict(current_pk)
    keys = (
        "schema_version",
        "source_tree_sha256",
        "python_version",
        "pyslang_version",
        "compilation_mode",
        "semantic_knobs_sha256",
        "query_fingerprint",
        "config_sha256",
    )
    for k in keys:
        if cached_dict.get(k) != expected[k]:
            return False
    if check_ordered_inputs and cached_dict.get("ordered_inputs") != expected["ordered_inputs"]:
        return False
    return True


def sha256_file(path):
    """Compute SHA-256 hex digest of a file in 64 KiB chunks."""
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def snapshot_file(path):
    """Return [abs_path, mtime_ns, size, ino, ctime_ns, sha256] for a regular file."""
    abs_path = os.path.abspath(path)
    st = os.stat(abs_path)
    if not stat.S_ISREG(st.st_mode):
        raise OSError(f"Not a regular file: {abs_path}")
    digest = sha256_file(abs_path)
    return [abs_path, int(st.st_mtime_ns), int(st.st_size), int(st.st_ino), int(st.st_ctime_ns), digest]


def verify_file_snapshot(snap, cache_written_ns):
    """Verify a cached file snapshot with 4-tuple stat fast-path + racy SHA-256 fallback."""
    if not isinstance(snap, (list, tuple)) or len(snap) != 6:
        return False
    abs_path, m_ns, sz, ino, c_ns, cached_sha = snap
    if not isinstance(abs_path, str) or not isinstance(cached_sha, str):
        return False
    if not all(isinstance(v, int) and not isinstance(v, bool) for v in (m_ns, sz, ino, c_ns)):
        return False
    if not isinstance(cache_written_ns, int) or isinstance(cache_written_ns, bool):
        return False
    try:
        st = os.stat(abs_path)
    except OSError:
        return False
    if not stat.S_ISREG(st.st_mode):
        return False
    cutoff = cache_written_ns - RACY_CLEAN_WINDOW_NS
    is_racy = (st.st_mtime_ns >= cutoff) or (st.st_ctime_ns >= cutoff)
    if (
        not is_racy
        and int(st.st_mtime_ns) == m_ns
        and int(st.st_size) == sz
        and int(st.st_ino) == ino
        and int(st.st_ctime_ns) == c_ns
    ):
        return True
    try:
        return sha256_file(abs_path) == cached_sha
    except OSError:
        return False


def verify_include_resolutions(include_resolutions, incdirs):
    """Verify every recorded `include still resolves to the exact same realpath."""
    if not isinstance(include_resolutions, (list, tuple)):
        return False
    dir_list = list(incdirs or ())
    for entry in include_resolutions:
        if not isinstance(entry, (list, tuple)) or len(entry) != 4:
            return False
        inc_path_str, including_file_abs, resolved_abs, is_system = entry
        if (
            not isinstance(inc_path_str, str)
            or not isinstance(including_file_abs, str)
            or not isinstance(resolved_abs, str)
            or not isinstance(is_system, bool)
        ):
            return False
        target_real = os.path.realpath(resolved_abs)
        if os.path.isabs(inc_path_str):
            if not os.path.isfile(inc_path_str):
                return False
            if os.path.realpath(inc_path_str) != target_real:
                return False
            continue
        search_dirs = []
        if not is_system and isinstance(including_file_abs, str) and including_file_abs:
            search_dirs.append(os.path.dirname(including_file_abs))
        search_dirs.extend(dir_list)
        found = None
        for d in search_dirs:
            cand = os.path.join(d, inc_path_str)
            if os.path.isfile(cand):
                found = os.path.realpath(cand)
                break
        if found is None or found != target_real:
            return False
    return True


__all__ = [
    "CACHE_SCHEMA_VERSION",
    "RACY_CLEAN_WINDOW_NS",
    "ProvenanceKey",
    "compute_source_tree_sha256",
    "build_provenance_key",
    "provenance_to_dict",
    "provenance_matches",
    "sha256_file",
    "snapshot_file",
    "verify_file_snapshot",
    "verify_include_resolutions",
]
