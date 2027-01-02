"""Layer 3: Linux CoW fork parallel runner with Union-Find clustering and LPT scheduling.

Pure Python stdlib + synth_ir + sta_align only. Zero mutable module globals; zero pickle.
Uses advisory mmap scoreboard, O_EXCL atomic chunk claims, PR_SET_PDEATHSIG with
immediate getppid() re-check, and sibling-kill/reap on any child failure or timeout.
"""

import ctypes
import json
import mmap
import os
import re
import shutil
import signal
import socket
import struct
import sys
import tempfile
import time
import traceback

import sta_align
import synth_ir

_PR_SET_PDEATHSIG = 1
_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.\[\]]*$")


class ForkUnsafeError(RuntimeError):
    """Raised when Linux single-threaded CoW fork preconditions are not met."""


class ParallelWorkerError(RuntimeError):
    """Raised when a forked worker exits abnormally or produces missing output."""


class ParallelTimeoutError(ParallelWorkerError):
    """Raised when parallel execution exceeds the configured wall-clock timeout."""


def _sanitized_host():
    raw = socket.gethostname() or "host"
    return re.sub(r"[^A-Za-z0-9_-]", "_", raw)[:32] or "host"


def is_fork_safe():
    """Return (bool, reason) verifying Linux + os.fork + single-threaded process."""
    if not sys.platform.startswith("linux"):
        return False, f"platform {sys.platform!r} is not Linux"
    if not hasattr(os, "fork"):
        return False, "os.fork is unavailable"
    try:
        with open("/proc/self/status", "r", encoding="ascii", errors="replace") as fh:
            for line in fh:
                if line.startswith("Threads:"):
                    parts = line.split()
                    if len(parts) >= 2 and parts[1].isdigit():
                        threads = int(parts[1])
                        if threads == 1:
                            return True, "ok"
                        return (
                            False,
                            f"process has {threads} threads (fork requires single-threaded process)",
                        )
    except OSError as exc:
        return False, f"cannot inspect /proc/self/status: {exc}"
    return False, "could not determine thread count from /proc/self/status"


def _pid_is_dead(pid):
    if pid <= 0:
        return True
    try:
        os.kill(pid, 0)
        return False
    except ProcessLookupError:
        return True
    except PermissionError:
        return False


def cleanup_stale_run_dirs(base_tmp=None):
    """Remove stale lde_fork_<host>_<pid>_* directories owned by dead PIDs."""
    tmp_root = base_tmp or tempfile.gettempdir()
    host = _sanitized_host()
    pat = re.compile(r"^lde_fork_" + re.escape(host) + r"_(\d+)_.*$")
    removed = 0
    try:
        entries = sorted(os.listdir(tmp_root))
    except OSError:
        return 0
    for name in entries:
        m = pat.match(name)
        if not m:
            continue
        pid = int(m.group(1))
        if not _pid_is_dead(pid):
            continue
        full = os.path.join(tmp_root, name)
        if os.path.isdir(full) and not os.path.islink(full):
            shutil.rmtree(full, ignore_errors=True)
            removed += 1
    return removed


def _extract_shallow_refs(node, limit=16):
    """Safely extract up to limit shallow signal identifiers from an AST-like node."""
    if node is None:
        return ()
    refs = []
    seen = set()
    stack = [node]
    steps = 0
    while stack and len(refs) < limit and steps < 64:
        steps += 1
        cur = stack.pop()
        if cur is None:
            continue
        if isinstance(cur, str):
            s = cur.strip()
            if s and len(s) <= 128 and _IDENT_RE.match(s) and s not in seen:
                seen.add(s)
                refs.append(s)
            continue
        if isinstance(cur, (list, tuple)):
            for item in reversed(cur[:16]):
                stack.append(item)
            continue
        if isinstance(cur, synth_ir.AST_NODE_TYPES):
            for key in (
                "signal",
                "name",
                "lhs",
                "rhs",
                "operands",
                "children",
                "branches",
                "selects",
                "branch_origins",
                "left",
                "right",
            ):
                if key in cur:
                    stack.append(cur[key])
            continue
        for attr in ("name", "signal"):
            val = getattr(cur, attr, None)
            if isinstance(val, str):
                s = val.strip()
                if s and len(s) <= 128 and _IDENT_RE.match(s) and s not in seen:
                    seen.add(s)
                    refs.append(s)
                    if len(refs) >= limit:
                        break
        for attr in ("children", "operands"):
            val = getattr(cur, attr, None)
            if isinstance(val, (list, tuple)):
                for item in reversed(val[:16]):
                    stack.append(item)
        for attr in ("rhs", "lhs"):
            val = getattr(cur, attr, None)
            if val is not None:
                stack.append(val)
    return tuple(refs)


def cluster_and_schedule(roots, signal_map=None, n_workers=2, max_chunk_size=16, weight_hints=None):
    """Cluster roots via Union-Find affinity and assign chunks via deterministic LPT."""
    root_list = list(roots)
    n = len(root_list)
    if n == 0:
        return {"chunks": [], "queues": [], "weights": []}
    eff_max = max(1, int(max_chunk_size))
    n_w = max(1, int(n_workers))

    parent = list(range(n))
    size = [1] * n

    def _find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def _union(a, b, cap=None):
        ra = _find(a)
        rb = _find(b)
        if ra == rb:
            return False
        if cap is not None and (size[ra] + size[rb]) > cap:
            return False
        if ra > rb:
            ra, rb = rb, ra
        parent[rb] = ra
        size[ra] += size[rb]
        return True

    # 1. Always group identical bus stems together (split later if > eff_max).
    by_stem = {}
    for i, r in enumerate(root_list):
        stem = sta_align.bus_stem(r)
        if stem in by_stem:
            _union(by_stem[stem], i, cap=None)
        else:
            by_stem[stem] = i

    # 2. Group same immediate parent instance when component stays <= max_chunk_size.
    by_parent = {}
    for i, r in enumerate(root_list):
        if "." in r:
            pinst = r.rsplit(".", 1)[0]
            if pinst in by_parent:
                _union(by_parent[pinst], i, cap=eff_max)
            else:
                by_parent[pinst] = i

    # 3. Group roots sharing shallow direct signal refs when component stays <= max_chunk_size.
    ref_counts = [0] * n
    if signal_map is not None:
        by_ref = {}
        for i, r in enumerate(root_list):
            refs = _extract_shallow_refs(signal_map.get(r), limit=16)
            ref_counts[i] = len(refs)
            for ref in refs:
                if ref in by_ref:
                    _union(by_ref[ref], i, cap=eff_max)
                else:
                    by_ref[ref] = i

    comps = {}
    for i in range(n):
        comps.setdefault(_find(i), []).append(i)

    idx_chunks = []
    for members in comps.values():
        members.sort()
        for off in range(0, len(members), eff_max):
            idx_chunks.append(members[off:off + eff_max])
    idx_chunks.sort(key=lambda ch: ch[0])

    target_chunks = min(n, n_w)
    while len(idx_chunks) < target_chunks:
        best_pos = -1
        best_len = 1
        for pos, ch in enumerate(idx_chunks):
            if len(ch) > best_len:
                best_len = len(ch)
                best_pos = pos
        if best_pos < 0:
            break
        ch = idx_chunks.pop(best_pos)
        mid = len(ch) // 2
        idx_chunks.append(ch[:mid])
        idx_chunks.append(ch[mid:])
    idx_chunks.sort(key=lambda ch: ch[0])

    chunks = [[root_list[i] for i in ch] for ch in idx_chunks]
    whints = weight_hints or {}
    weights = []
    for ch in idx_chunks:
        total_w = 0.0
        for i in ch:
            rname = root_list[i]
            if rname in whints:
                total_w += max(0.01, float(whints[rname]))
            else:
                total_w += 1.0 + 0.1 * float(ref_counts[i])
        weights.append(round(total_w, 6))

    eff_workers = min(n_w, len(chunks))
    queues = [[] for _ in range(eff_workers)]
    loads = [0.0] * eff_workers
    order = sorted(range(len(chunks)), key=lambda cid: (-weights[cid], cid))
    for cid in order:
        wid = min(range(eff_workers), key=lambda w: (loads[w], w))
        queues[wid].append(cid)
        loads[wid] += weights[cid]

    return {"chunks": chunks, "queues": queues, "weights": weights}


def _install_pdeathsig(saved_ppid):
    libc = ctypes.CDLL(None, use_errno=True)
    libc.prctl.argtypes = [ctypes.c_int, ctypes.c_ulong, ctypes.c_ulong, ctypes.c_ulong, ctypes.c_ulong]
    libc.prctl.restype = ctypes.c_int
    rc = libc.prctl(_PR_SET_PDEATHSIG, int(signal.SIGTERM), 0, 0, 0)
    if rc != 0:
        err = ctypes.get_errno()
        raise OSError(err, os.strerror(err) if err else "prctl(PR_SET_PDEATHSIG) failed")
    # Seal the fork-parent-death race window immediately after PR_SET_PDEATHSIG.
    if os.getppid() != saved_ppid:
        os._exit(1)


def _try_claim_chunk(run_dir, chunk_id):
    lock_path = os.path.join(run_dir, f"claim_{chunk_id}.lock")
    try:
        fd = os.open(lock_path, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
    except FileExistsError:
        return False
    try:
        os.write(fd, f"{os.getpid()}\n".encode("ascii"))
    finally:
        os.close(fd)
    return True


def _write_json_atomic(path, payload):
    tmp = path + ".tmp"
    # Preserve dict insertion order (no sort_keys) so report bytes stay identical.
    txt = json.dumps(payload, allow_nan=False)
    with open(tmp, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(txt)
    os.replace(tmp, path)


def _terminate_and_reap(pid_to_wid, exit_codes):
    alive = [pid for pid in sorted(pid_to_wid.keys()) if pid not in exit_codes]
    for pid in alive:
        try:
            os.kill(pid, signal.SIGTERM)
        except ProcessLookupError:
            pass
    deadline = time.monotonic() + 1.0
    while alive and time.monotonic() < deadline:
        next_alive = []
        for pid in alive:
            try:
                wpid, status = os.waitpid(pid, os.WNOHANG)
            except ChildProcessError:
                exit_codes.setdefault(pid, -1)
                continue
            if wpid == 0:
                next_alive.append(pid)
            else:
                exit_codes[pid] = status
        alive = next_alive
        if alive:
            time.sleep(0.01)
    for pid in alive:
        try:
            os.kill(pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    for pid in alive:
        try:
            _wpid, status = os.waitpid(pid, 0)
            exit_codes[pid] = status
        except ChildProcessError:
            exit_codes.setdefault(pid, -1)


def _read_worker_errors(run_dir):
    msgs = []
    try:
        names = sorted(os.listdir(run_dir))
    except OSError:
        return msgs
    for name in names:
        if name.startswith("err_") and name.endswith(".txt"):
            try:
                with open(os.path.join(run_dir, name), "r", encoding="utf-8", errors="replace") as fh:
                    body = fh.read().strip()
                if body:
                    msgs.append(f"{name}: {body.splitlines()[-1]}")
            except OSError:
                pass
    return msgs


def _format_status(status):
    if status == -1:
        return "reaped-externally"
    if os.WIFEXITED(status):
        return f"exit={os.WEXITSTATUS(status)}"
    if os.WIFSIGNALED(status):
        return f"signal={os.WTERMSIG(status)}"
    return f"status={status}"


def run_fork_workers(
    roots,
    n_workers,
    walk_chunk_fn,
    signal_map=None,
    max_chunk_size=16,
    timeout_s=0.0,
    on_steal_reset_fn=None,
    weight_hints=None,
):
    """Execute walk_chunk_fn over affinity-clustered roots via Linux CoW fork workers."""
    fork_ok, fork_why = is_fork_safe()
    if not fork_ok:
        raise ForkUnsafeError(fork_why)
    n_w = int(n_workers)
    if n_w < 2:
        raise ValueError(f"n_workers must be >= 2, got {n_workers!r}")
    root_list = list(roots)
    if len(root_list) < 2:
        raise ValueError(f"need at least 2 roots for fork workers, got {len(root_list)}")

    cleanup_stale_run_dirs()
    sched = cluster_and_schedule(
        root_list,
        signal_map=signal_map,
        n_workers=n_w,
        max_chunk_size=max_chunk_size,
        weight_hints=weight_hints,
    )
    chunks = sched["chunks"]
    queues = sched["queues"]
    eff_workers = len(queues)

    host = _sanitized_host()
    run_dir = None
    sb = None
    saved_ppid = os.getpid()
    pid_to_wid = {}
    exit_codes = {}
    sys.stdout.flush()
    sys.stderr.flush()

    try:
        tmp_dir = os.path.join(tempfile.gettempdir(), f"lde_fork_{host}_{saved_ppid}_{time.time_ns()}")
        os.mkdir(tmp_dir, 0o700)
        run_dir = tmp_dir
        sb = mmap.mmap(-1, 4 * eff_workers)
        for wid in range(eff_workers):
            struct.pack_into("<I", sb, 4 * wid, len(queues[wid]))

        for wid in range(eff_workers):
            pid = os.fork()
            if pid == 0:
                try:
                    signal.signal(signal.SIGTERM, signal.SIG_DFL)
                    _install_pdeathsig(saved_ppid)
                    # Primary queue (affinity-preserving order).
                    for cid in queues[wid]:
                        if _try_claim_chunk(run_dir, cid):
                            res = walk_chunk_fn(chunks[cid])
                            _write_json_atomic(os.path.join(run_dir, f"chunk_{cid}.json"), res)
                        cur_rem = struct.unpack_from("<I", sb, 4 * wid)[0]
                        if cur_rem > 0:
                            struct.pack_into("<I", sb, 4 * wid, cur_rem - 1)
                    # Advisory-guided tail work stealing across peer queues.
                    while True:
                        claimed_any = False
                        peer_order = sorted(
                            (p for p in range(eff_workers) if p != wid),
                            key=lambda p: (-struct.unpack_from("<I", sb, 4 * p)[0], p),
                        )
                        for peer in peer_order:
                            for cid in reversed(queues[peer]):
                                if _try_claim_chunk(run_dir, cid):
                                    claimed_any = True
                                    if on_steal_reset_fn is not None:
                                        on_steal_reset_fn()
                                    res = walk_chunk_fn(chunks[cid])
                                    _write_json_atomic(os.path.join(run_dir, f"chunk_{cid}.json"), res)
                                    cur_rem = struct.unpack_from("<I", sb, 4 * peer)[0]
                                    if cur_rem > 0:
                                        struct.pack_into("<I", sb, 4 * peer, cur_rem - 1)
                        if not claimed_any:
                            break
                    sys.stdout.flush()
                    sys.stderr.flush()
                    sb.close()
                    os._exit(0)
                except BaseException:
                    try:
                        err_txt = traceback.format_exc()
                        err_p = os.path.join(run_dir, f"err_{wid}.txt")
                        with open(err_p, "w", encoding="utf-8", newline="\n") as efh:
                            efh.write(err_txt)
                    except OSError:
                        pass
                    try:
                        sys.stderr.flush()
                    except OSError:
                        pass
                    try:
                        sb.close()
                    except (OSError, ValueError):
                        pass
                    os._exit(2)
            pid_to_wid[pid] = wid

        deadline = (time.monotonic() + float(timeout_s)) if timeout_s and timeout_s > 0.0 else None
        first_bad = None
        while len(exit_codes) < len(pid_to_wid):
            if deadline is not None and time.monotonic() >= deadline:
                _terminate_and_reap(pid_to_wid, exit_codes)
                raise ParallelTimeoutError(
                    f"parallel fork workers timed out after {float(timeout_s):.2f}s"
                )
            progressed = False
            for pid in sorted(pid_to_wid.keys()):
                if pid in exit_codes:
                    continue
                try:
                    wpid, status = os.waitpid(pid, os.WNOHANG)
                except ChildProcessError:
                    exit_codes[pid] = -1
                    progressed = True
                    first_bad = (pid_to_wid[pid], -1)
                    break
                if wpid == 0:
                    continue
                exit_codes[pid] = status
                progressed = True
                if not (os.WIFEXITED(status) and os.WEXITSTATUS(status) == 0):
                    first_bad = (pid_to_wid[pid], status)
                    break
            if first_bad is not None:
                _terminate_and_reap(pid_to_wid, exit_codes)
                errs = _read_worker_errors(run_dir)
                detail = "; ".join(errs) if errs else _format_status(first_bad[1])
                raise ParallelWorkerError(
                    f"worker {first_bad[0]} failed ({_format_status(first_bad[1])}): {detail}"
                )
            if not progressed:
                time.sleep(0.01)

        out = []
        for cid in range(len(chunks)):
            cp = os.path.join(run_dir, f"chunk_{cid}.json")
            if not os.path.isfile(cp):
                raise ParallelWorkerError(f"missing output for chunk {cid}")
            with open(cp, "r", encoding="utf-8") as fh:
                payload = json.load(fh)
            out.append((chunks[cid], payload))
        return out
    except BaseException:
        if len(exit_codes) < len(pid_to_wid):
            _terminate_and_reap(pid_to_wid, exit_codes)
        raise
    finally:
        if sb is not None:
            try:
                sb.close()
            except (OSError, ValueError):
                pass
        if run_dir is not None:
            shutil.rmtree(run_dir, ignore_errors=True)


__all__ = [
    "ForkUnsafeError",
    "ParallelWorkerError",
    "ParallelTimeoutError",
    "is_fork_safe",
    "cleanup_stale_run_dirs",
    "cluster_and_schedule",
    "run_fork_workers",
]
