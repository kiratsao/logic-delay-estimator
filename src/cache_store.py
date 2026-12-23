"""Layer 3: Seekable framed binary cache container, CSR graph, and lazy memo reader.

Zero pickle: all structured payloads use zlib-compressed UTF-8 JSON with strict
finite-float validation (NaN/Inf rejected) or validated little-endian binary CSR.
"""

from array import array
from collections import deque
import json
import math
import os
import struct
import sys
import tempfile
import zlib

import cache_contract

HEADER_MAGIC = b"LDEC\x00\x01\x00\x02"
HEADER_STRUCT = struct.Struct("<8sII")
TRAILER_MAGIC = b"LDECFTR2"
TRAILER_STRUCT = struct.Struct("<QII8s")
CSR_MAGIC = b"CSR1"
CSR_HEADER_STRUCT = struct.Struct("<4sII")
LEN_U32 = struct.Struct("<I")
_MAX_DIR_RAW_BYTES = 64 * 1024 * 1024


class CacheCorruptError(RuntimeError):
    """Raised when a cache container, frame, CSR graph, or memo blob fails validation."""


def _is_strict_int(val):
    return isinstance(val, int) and not isinstance(val, bool)


def _assert_finite_json(obj):
    """Iteratively reject any NaN/Inf float anywhere inside a decoded JSON tree."""
    stack = [obj]
    while stack:
        cur = stack.pop()
        if isinstance(cur, float):
            if not math.isfinite(cur):
                raise CacheCorruptError(f"Non-finite float in cache JSON: {cur!r}")
        elif isinstance(cur, dict):
            for v in cur.values():
                if isinstance(v, (float, dict, list)):
                    stack.append(v)
        elif isinstance(cur, list):
            for v in cur:
                if isinstance(v, (float, dict, list)):
                    stack.append(v)


def _encode_json_bytes(obj, sort_keys=False):
    """Serialize obj to canonical finite UTF-8 JSON bytes (no sort_keys for results)."""
    try:
        txt = json.dumps(
            obj,
            ensure_ascii=True,
            allow_nan=False,
            sort_keys=sort_keys,
            separators=(",", ":"),
        )
    except (TypeError, ValueError) as exc:
        raise CacheCorruptError(f"Cache payload cannot encode as finite JSON: {exc}") from exc
    return txt.encode("utf-8")


def _decode_json_bytes(raw):
    try:
        obj = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, ValueError) as exc:
        raise CacheCorruptError(f"Corrupt JSON frame in cache: {exc}") from exc
    _assert_finite_json(obj)
    return obj


def _crc32(data):
    return zlib.crc32(data) & 0xFFFFFFFF


class CSRGraph:
    """Compact deterministic Compressed Sparse Row directed graph of string nodes."""

    __slots__ = ("nodes", "node_to_id", "indptr", "indices")

    def __init__(self, nodes, indptr, indices):
        self.nodes = tuple(nodes)
        self.node_to_id = {name: i for i, name in enumerate(self.nodes)}
        self.indptr = indptr
        self.indices = indices

    @classmethod
    def from_edges(cls, edges):
        """Build a deduplicated, sorted CSR graph from an iterable of (src, dst) edges."""
        adj = {}
        node_set = set()
        for src, dst in edges:
            node_set.add(src)
            node_set.add(dst)
            nbrs = adj.get(src)
            if nbrs is None:
                adj[src] = {dst}
            else:
                nbrs.add(dst)
        nodes = sorted(node_set)
        n_map = {name: i for i, name in enumerate(nodes)}
        indptr = array("I", [0])
        indices = array("I")
        for name in nodes:
            nbrs = adj.get(name)
            if nbrs:
                for dst in sorted(nbrs):
                    indices.append(n_map[dst])
            indptr.append(len(indices))
        return cls(nodes, indptr, indices)

    def neighbors(self, node):
        """Return list of direct out-neighbors of node."""
        uid = self.node_to_id.get(node)
        if uid is None:
            return []
        lo = self.indptr[uid]
        hi = self.indptr[uid + 1]
        nodes = self.nodes
        indices = self.indices
        return [nodes[indices[p]] for p in range(lo, hi)]

    def reverse_closure(self, seeds):
        """Iterative cycle-safe BFS returning seeds plus all transitively reachable nodes."""
        visited = set()
        q = deque()
        for s in seeds:
            if s not in visited:
                visited.add(s)
                q.append(s)
        n_map = self.node_to_id
        nodes = self.nodes
        indptr = self.indptr
        indices = self.indices
        while q:
            cur = q.popleft()
            uid = n_map.get(cur)
            if uid is None:
                continue
            lo = indptr[uid]
            hi = indptr[uid + 1]
            for p in range(lo, hi):
                nxt = nodes[indices[p]]
                if nxt not in visited:
                    visited.add(nxt)
                    q.append(nxt)
        return visited

    def to_bytes(self):
        """Encode CSRGraph as little-endian binary bytes."""
        n_nodes = len(self.nodes)
        n_edges = len(self.indices)
        parts = [CSR_HEADER_STRUCT.pack(CSR_MAGIC, n_nodes, n_edges)]
        for name in self.nodes:
            enc = name.encode("utf-8")
            parts.append(LEN_U32.pack(len(enc)))
            parts.append(enc)
        ip = array("I", self.indptr)
        ix = array("I", self.indices)
        if array("I").itemsize != 4:
            raise CacheCorruptError("Unsupported uint32 array itemsize")
        if sys.byteorder != "little":
            ip.byteswap()
            ix.byteswap()
        parts.append(ip.tobytes())
        parts.append(ix.tobytes())
        return b"".join(parts)

    @classmethod
    def from_bytes(cls, raw):
        """Decode and strictly validate a CSRGraph binary payload."""
        if not isinstance(raw, (bytes, bytearray, memoryview)):
            raise CacheCorruptError("CSR payload is not bytes")
        buf = bytes(raw)
        total_len = len(buf)
        if total_len < CSR_HEADER_STRUCT.size:
            raise CacheCorruptError("CSR payload truncated before header")
        magic, n_nodes, n_edges = CSR_HEADER_STRUCT.unpack_from(buf, 0)
        if magic != CSR_MAGIC:
            raise CacheCorruptError(f"Bad CSR magic: {magic!r}")
        pos = CSR_HEADER_STRUCT.size
        nodes = []
        for _ in range(n_nodes):
            if pos + 4 > total_len:
                raise CacheCorruptError("CSR node length truncated")
            (slen,) = LEN_U32.unpack_from(buf, pos)
            pos += 4
            if pos + slen > total_len:
                raise CacheCorruptError("CSR node string truncated")
            try:
                nodes.append(buf[pos:pos + slen].decode("utf-8"))
            except UnicodeDecodeError as exc:
                raise CacheCorruptError(f"CSR node invalid UTF-8: {exc}") from exc
            pos += slen
        expected_tail = (n_nodes + 1 + n_edges) * 4
        if total_len - pos != expected_tail:
            raise CacheCorruptError(
                f"CSR array byte length mismatch: got {total_len - pos}, expected {expected_tail}"
            )
        indptr_bytes_len = (n_nodes + 1) * 4
        ip = array("I")
        ip.frombytes(buf[pos:pos + indptr_bytes_len])
        pos += indptr_bytes_len
        ix = array("I")
        ix.frombytes(buf[pos:])
        if sys.byteorder != "little":
            ip.byteswap()
            ix.byteswap()
        if ip[0] != 0 or ip[n_nodes] != n_edges:
            raise CacheCorruptError("CSR indptr boundary invariant violated")
        prev = 0
        for i in range(1, n_nodes + 1):
            cur = ip[i]
            if cur < prev:
                raise CacheCorruptError("CSR indptr is not monotonic")
            prev = cur
        for target in ix:
            if target >= n_nodes:
                raise CacheCorruptError(f"CSR edge index out of range: {target} >= {n_nodes}")
        return cls(nodes, ip, ix)


def _write_blob(fh, raw_bytes):
    comp = zlib.compress(raw_bytes, level=6)
    off = fh.tell()
    fh.write(comp)
    return off, len(comp), len(raw_bytes), _crc32(comp)


def write_cache_file(path, provenance, results, global_ctx, csr_graph, memo_entries=None):
    """Atomically write a framed seekable cache file (temp -> fsync -> os.replace)."""
    abs_path = os.path.abspath(path)
    parent = os.path.dirname(abs_path) or "."
    os.makedirs(parent, exist_ok=True)
    prov_bytes = _encode_json_bytes(provenance, sort_keys=True)
    res_bytes = _encode_json_bytes(results, sort_keys=False)
    gctx_bytes = _encode_json_bytes(global_ctx, sort_keys=True)
    csr_bytes = csr_graph.to_bytes()

    tmp_path = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="wb",
            dir=parent,
            prefix=".lde_cache_",
            suffix=".tmp",
            delete=False,
        ) as fh:
            tmp_path = fh.name
            fh.write(HEADER_STRUCT.pack(HEADER_MAGIC, 0, 0))
            frames = {}
            for name, raw in (
                ("provenance", prov_bytes),
                ("results", res_bytes),
                ("global_ctx", gctx_bytes),
                ("csr_graph", csr_bytes),
            ):
                off, clen, rlen, crc = _write_blob(fh, raw)
                frames[name] = {
                    "offset": off,
                    "comp_len": clen,
                    "raw_len": rlen,
                    "crc32": crc,
                }
            memo_start = fh.tell()
            memo_index = {}
            if memo_entries:
                for key in sorted(memo_entries.keys()):
                    blob = _encode_json_bytes(memo_entries[key], sort_keys=False)
                    off, clen, rlen, crc = _write_blob(fh, blob)
                    memo_index[key] = [off, clen, rlen, crc]
            memo_end = fh.tell()
            mi_bytes = _encode_json_bytes(memo_index, sort_keys=True)
            off, clen, rlen, crc = _write_blob(fh, mi_bytes)
            frames["memo_index"] = {
                "offset": off,
                "comp_len": clen,
                "raw_len": rlen,
                "crc32": crc,
            }
            dir_obj = {
                "schema_version": cache_contract.CACHE_SCHEMA_VERSION,
                "frames": frames,
                "memo_region": [memo_start, memo_end],
            }
            dir_raw = _encode_json_bytes(dir_obj, sort_keys=True)
            dir_comp = zlib.compress(dir_raw, level=6)
            dir_offset = fh.tell()
            fh.write(dir_comp)
            fh.write(
                TRAILER_STRUCT.pack(
                    dir_offset,
                    len(dir_comp),
                    _crc32(dir_comp),
                    TRAILER_MAGIC,
                )
            )
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp_path, abs_path)
        tmp_path = None
    finally:
        if tmp_path is not None and os.path.exists(tmp_path):
            try:
                os.unlink(tmp_path)
            except OSError:
                pass


class CacheReader:
    """Random-access seekable cache reader with strict CRC32 and bounds validation."""

    __slots__ = ("path", "_fh", "_file_size", "directory", "_memo_index")

    def __init__(self, path):
        self.path = path
        self._fh = None
        self._file_size = 0
        self.directory = None
        self._memo_index = None
        try:
            fh = open(path, "rb")
            self._fh = fh
            fh.seek(0, os.SEEK_END)
            fsize = fh.tell()
            self._file_size = fsize
            min_size = HEADER_STRUCT.size + TRAILER_STRUCT.size
            if fsize < min_size:
                raise CacheCorruptError(f"Cache file too small: {fsize} bytes")
            fh.seek(0)
            hdr = fh.read(HEADER_STRUCT.size)
            magic, flags, _reserved = HEADER_STRUCT.unpack(hdr)
            if magic != HEADER_MAGIC or flags != 0:
                raise CacheCorruptError(f"Bad cache header magic/flags: {magic!r}/{flags}")
            fh.seek(fsize - TRAILER_STRUCT.size)
            trl = fh.read(TRAILER_STRUCT.size)
            dir_off, dir_len, dir_crc, tmagic = TRAILER_STRUCT.unpack(trl)
            if tmagic != TRAILER_MAGIC:
                raise CacheCorruptError(f"Bad cache trailer magic: {tmagic!r}")
            trl_start = fsize - TRAILER_STRUCT.size
            if dir_off < HEADER_STRUCT.size or dir_off > trl_start or dir_off + dir_len != trl_start:
                raise CacheCorruptError("Cache footer directory bounds invalid")
            fh.seek(dir_off)
            dir_comp = fh.read(dir_len)
            if len(dir_comp) != dir_len:
                raise CacheCorruptError("Cache footer directory truncated")
            if _crc32(dir_comp) != dir_crc:
                raise CacheCorruptError("Cache footer directory CRC32 mismatch")
            dobj = zlib.decompressobj()
            dir_raw = dobj.decompress(dir_comp, _MAX_DIR_RAW_BYTES + 1)
            if not dobj.eof or len(dir_raw) > _MAX_DIR_RAW_BYTES:
                raise CacheCorruptError("Cache footer directory exceeds decompression limit")
            directory = _decode_json_bytes(dir_raw)
            if not isinstance(directory, dict):
                raise CacheCorruptError("Cache directory root is not an object")
            sv = directory.get("schema_version")
            if not _is_strict_int(sv) or sv != cache_contract.CACHE_SCHEMA_VERSION:
                raise CacheCorruptError(
                    f"Cache schema version mismatch: {sv!r}"
                )
            frames = directory.get("frames")
            if not isinstance(frames, dict):
                raise CacheCorruptError("Cache directory frames missing")
            for fname, meta in frames.items():
                if not isinstance(fname, str) or not isinstance(meta, dict):
                    raise CacheCorruptError("Invalid frame entry in cache directory")
                off = meta.get("offset")
                clen = meta.get("comp_len")
                rlen = meta.get("raw_len")
                crc = meta.get("crc32")
                if not all(_is_strict_int(x) for x in (off, clen, rlen, crc)):
                    raise CacheCorruptError(f"Non-integer frame metadata for {fname!r}")
                if off < HEADER_STRUCT.size or clen < 0 or rlen < 0 or off + clen > dir_off:
                    raise CacheCorruptError(f"Frame {fname!r} out of bounds")
                if crc < 0 or crc > 0xFFFFFFFF:
                    raise CacheCorruptError(f"Frame {fname!r} CRC32 out of range")
            mreg = directory.get("memo_region")
            if not isinstance(mreg, list) or len(mreg) != 2 or not all(_is_strict_int(x) for x in mreg):
                raise CacheCorruptError("Invalid memo_region metadata")
            if mreg[0] < HEADER_STRUCT.size or mreg[1] < mreg[0] or mreg[1] > dir_off:
                raise CacheCorruptError("memo_region bounds invalid")
            self.directory = directory
        except CacheCorruptError:
            self.close()
            raise
        except (OSError, struct.error, zlib.error, ValueError) as exc:
            self.close()
            raise CacheCorruptError(f"Failed to open cache {path!r}: {exc}") from exc

    def _read_and_verify(self, off, clen, rlen, crc, label):
        if self._fh is None:
            raise CacheCorruptError("Cache reader is closed")
        try:
            self._fh.seek(off)
            comp = self._fh.read(clen)
            if len(comp) != clen:
                raise CacheCorruptError(f"Truncated {label} blob")
            if _crc32(comp) != crc:
                raise CacheCorruptError(f"CRC32 mismatch in {label}")
            dobj = zlib.decompressobj()
            raw = dobj.decompress(comp, rlen + 1)
            if not dobj.eof or len(raw) != rlen:
                raise CacheCorruptError(f"Raw length mismatch in {label}")
            return raw
        except CacheCorruptError:
            raise
        except (OSError, zlib.error) as exc:
            raise CacheCorruptError(f"Read failure in {label}: {exc}") from exc

    def read_frame_bytes(self, name):
        meta = self.directory["frames"].get(name)
        if meta is None:
            raise CacheCorruptError(f"Missing cache frame: {name!r}")
        return self._read_and_verify(
            meta["offset"],
            meta["comp_len"],
            meta["raw_len"],
            meta["crc32"],
            f"frame:{name}",
        )

    def read_json_frame(self, name):
        return _decode_json_bytes(self.read_frame_bytes(name))

    def read_csr_graph(self):
        return CSRGraph.from_bytes(self.read_frame_bytes("csr_graph"))

    def load_memo_index(self):
        if self._memo_index is not None:
            return self._memo_index
        idx = self.read_json_frame("memo_index")
        if not isinstance(idx, dict):
            raise CacheCorruptError("memo_index is not a dict")
        m_lo, m_hi = self.directory["memo_region"]
        for key, meta in idx.items():
            if not isinstance(key, str) or not isinstance(meta, list) or len(meta) != 4:
                raise CacheCorruptError(f"Invalid memo_index entry for {key!r}")
            off, clen, rlen, crc = meta
            if not all(_is_strict_int(x) for x in (off, clen, rlen, crc)):
                raise CacheCorruptError(f"Non-integer memo_index metadata for {key!r}")
            if off < m_lo or clen < 0 or rlen < 0 or off + clen > m_hi:
                raise CacheCorruptError(f"Memo blob out of memo_region for {key!r}")
            if crc < 0 or crc > 0xFFFFFFFF:
                raise CacheCorruptError(f"Memo blob CRC32 out of range for {key!r}")
        self._memo_index = idx
        return idx

    def has_memo_key(self, key):
        return key in self.load_memo_index()

    def read_memo_key(self, key):
        idx = self.load_memo_index()
        meta = idx.get(key)
        if meta is None:
            return None
        off, clen, rlen, crc = meta
        raw = self._read_and_verify(off, clen, rlen, crc, f"memo:{key}")
        return _decode_json_bytes(raw)

    def close(self):
        if self._fh is not None:
            try:
                self._fh.close()
            finally:
                self._fh = None

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc, tb):
        self.close()
        return False


__all__ = [
    "HEADER_MAGIC",
    "TRAILER_MAGIC",
    "CSR_MAGIC",
    "CacheCorruptError",
    "CSRGraph",
    "write_cache_file",
    "CacheReader",
]
