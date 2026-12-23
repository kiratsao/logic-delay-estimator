"""Layer 3: Cache provenance contract (Phase 1 foundation for warm/incremental cache)."""

from dataclasses import dataclass
import hashlib
import os
import sys

import fo4_state
import knobs

CACHE_SCHEMA_VERSION = 1


@dataclass(frozen=True, slots=True)
class ProvenanceKey:
    schema_version: int
    source_tree_sha256: str
    python_version: str
    pyslang_version: str
    ordered_inputs: tuple
    compilation_mode: str
    semantic_knobs_sha256: str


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
):
    """Build a fail-closed cache provenance key.

    Includes only SEMANTIC knobs (via knobs.semantic_fingerprint); RUNTIME knobs
    such as timeouts, trace paths, memo flags, and scan-cache toggles are
    deliberately excluded so they never cause spurious cache misses.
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
    )


__all__ = [
    "CACHE_SCHEMA_VERSION",
    "ProvenanceKey",
    "compute_source_tree_sha256",
    "build_provenance_key",
]
