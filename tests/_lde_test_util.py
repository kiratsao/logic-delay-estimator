#!/usr/bin/env python3
"""Shared test runner, subprocess/zygote execution, and Verilator cache helpers."""

import argparse
import atexit
import gc
import hashlib
import json
import math
import os
import select
import shutil
import signal
import socket
import struct
import subprocess
import sys
import tempfile
import time
import traceback
import unittest
import warnings

try:
    import resource
except ImportError:  # pragma: no cover - non-POSIX platforms
    resource = None

TESTS_DIR = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(TESTS_DIR)
SRC = os.path.join(ROOT, "src")
LDE_PY = os.path.join(SRC, "lde.py")
CLI_PY = os.path.join(SRC, "cli.py")

PROFILE_ENV = "LDE_TEST_PROFILE"
NO_ZYGOTE_ENV = "LDE_TEST_NO_ZYGOTE"
ZYGOTE_SOCK_ENV = "LDE_TEST_ZYGOTE_SOCK"
ZYGOTE_ENV_SIG_ENV = "LDE_TEST_ZYGOTE_ENV_SIG"
VERILATOR_CACHE_ENV = "LDE_VERILATOR_CACHE_DIR"
VERILATOR_NO_CACHE_ENV = "LDE_VERILATOR_NO_CACHE"
GATE_JOBS_ENV = "LDE_TEST_GATE_JOBS"
RESOURCE_WARNING_FILTER = "error::ResourceWarning"
VERILATOR_VERSION_TIMEOUT_S = 15.0
VERILATOR_BUILD_TIMEOUT_S = 180.0
VERILATOR_SIM_TIMEOUT_S = 60.0
ZYGOTE_START_TIMEOUT_S = 30.0

_IGNORED_SIG_KEYS = frozenset({
    PROFILE_ENV,
    NO_ZYGOTE_ENV,
    ZYGOTE_SOCK_ENV,
    ZYGOTE_ENV_SIG_ENV,
    VERILATOR_CACHE_ENV,
    VERILATOR_NO_CACHE_ENV,
    GATE_JOBS_ENV,
})
_EXTRA_SIG_KEYS = (
    "PYTHONHASHSEED",
    "PYTHONPATH",
    "PYTHONWARNINGS",
    "PYTHONUTF8",
    "PYTHONIOENCODING",
    "LC_ALL",
    "LANG",
    "TZ",
    "TMPDIR",
    "HOME",
    "XDG_CACHE_HOME",
)

_PYCACHE_TD = None
_VERILATOR_VERSION_CACHE = {}
_RESULT_MARKER = "__LDE_GATE_RESULT__"
_FRAME_HDR = struct.Struct("!I")
_MAX_FRAME_BYTES = 128 * 1024 * 1024


def default_jobs():
    return max(1, min(4, os.cpu_count() or 1))


def is_fast_profile():
    return os.environ.get(PROFILE_ENV, "full") == "fast"


def ensure_pycache_prefix():
    existing = os.environ.get("PYTHONPYCACHEPREFIX")
    if existing:
        return existing
    global _PYCACHE_TD
    if _PYCACHE_TD is None:
        _PYCACHE_TD = tempfile.TemporaryDirectory(prefix="lde_pycache_")
        atexit.register(_PYCACHE_TD.cleanup)
    os.environ["PYTHONPYCACHEPREFIX"] = _PYCACHE_TD.name
    return _PYCACHE_TD.name


def _merge_resource_warning_env(env):
    cur = env.get("PYTHONWARNINGS", "")
    if not cur:
        env["PYTHONWARNINGS"] = RESOURCE_WARNING_FILTER
        return
    kept = []
    for raw in cur.split(","):
        part = raw.strip()
        if not part:
            continue
        fields = part.split(":")
        if part == RESOURCE_WARNING_FILTER:
            continue
        if len(fields) >= 3 and fields[2].strip() == "ResourceWarning":
            continue
        kept.append(part)
    kept.append(RESOURCE_WARNING_FILTER)
    env["PYTHONWARNINGS"] = ",".join(kept)


def base_python_env(extra_env=None, pycache_prefix=None):
    env = os.environ.copy()
    env.pop("PYTHONDONTWRITEBYTECODE", None)
    env["PYTHONPYCACHEPREFIX"] = pycache_prefix or ensure_pycache_prefix()
    if extra_env:
        env.update(extra_env)
    _merge_resource_warning_env(env)
    return env


def _base_fresh_bytecode_env(extra_env=None):
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env.pop("PYTHONPYCACHEPREFIX", None)
    env.pop(ZYGOTE_SOCK_ENV, None)
    env.pop(ZYGOTE_ENV_SIG_ENV, None)
    env[NO_ZYGOTE_ENV] = "1"
    if extra_env:
        env.update(extra_env)
    _merge_resource_warning_env(env)
    return env


def python_cmd(*args):
    return [sys.executable, "-W", RESOURCE_WARNING_FILTER, *args]


def python_cmd_fresh(*args):
    return [sys.executable, "-B", "-W", RESOURCE_WARNING_FILTER, *args]


def write_file(path, text):
    parent = os.path.dirname(path)
    if parent:
        os.makedirs(parent, exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    return path


def env_signature(env=None):
    src = os.environ if env is None else env
    items = []
    for k in sorted(src.keys()):
        if k in _IGNORED_SIG_KEYS:
            continue
        if k.startswith("LDE_") or k in _EXTRA_SIG_KEYS:
            items.append((k, src[k]))
    blob = json.dumps(items, separators=(",", ":"), ensure_ascii=True).encode("ascii")
    return hashlib.sha256(blob).hexdigest()


def _send_frame(sock, obj):
    payload = json.dumps(obj, ensure_ascii=False).encode("utf-8")
    sock.sendall(_FRAME_HDR.pack(len(payload)) + payload)


def _recv_exact(sock, n):
    chunks = []
    got = 0
    while got < n:
        buf = sock.recv(n - got)
        if not buf:
            raise EOFError("unexpected EOF on zygote socket")
        chunks.append(buf)
        got += len(buf)
    return b"".join(chunks)


def _recv_frame(sock):
    hdr = _recv_exact(sock, _FRAME_HDR.size)
    (length,) = _FRAME_HDR.unpack(hdr)
    if length > _MAX_FRAME_BYTES:
        raise ValueError(f"zygote frame too large: {length}")
    return json.loads(_recv_exact(sock, length).decode("utf-8"))


def _can_use_zygote(extra_env=None, cwd=None):
    if sys.platform != "linux":
        return False
    if os.environ.get(NO_ZYGOTE_ENV) == "1":
        return False
    if extra_env:
        return False
    if cwd is not None and os.path.abspath(cwd) != ROOT:
        return False
    sock_path = os.environ.get(ZYGOTE_SOCK_ENV)
    expected_sig = os.environ.get(ZYGOTE_ENV_SIG_ENV)
    if not sock_path or not expected_sig:
        return False
    return env_signature(os.environ) == expected_sig


def _children_cpu_s():
    if resource is None:
        return 0.0
    ru = resource.getrusage(resource.RUSAGE_CHILDREN)
    return ru.ru_utime + ru.ru_stime


def _run_via_zygote(args, *, target="lde", timeout_s=None):
    sock_path = os.environ[ZYGOTE_SOCK_ENV]
    script_path = CLI_PY if target == "cli" else LDE_PY
    cmd = python_cmd(script_path, *args)
    req = {
        "cmd": "run",
        "target": target,
        "args": list(args),
        "cwd": ROOT,
        "env_sig": os.environ[ZYGOTE_ENV_SIG_ENV],
        "timeout_s": timeout_s,
    }
    effective_timeout = float(timeout_s) if timeout_s is not None else 600.0
    try:
        with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as sock:
            sock.settimeout(effective_timeout)
            sock.connect(sock_path)
            _send_frame(sock, req)
            resp = _recv_frame(sock)
        if (
            not isinstance(resp, dict)
            or not isinstance(resp.get("rc"), int)
            or isinstance(resp.get("rc"), bool)
        ):
            raise ValueError(f"missing integer rc in zygote response: {resp!r}")
    except socket.timeout as exc:
        raise subprocess.TimeoutExpired(
            cmd, timeout_s if timeout_s is not None else effective_timeout
        ) from exc
    except (EOFError, OSError, ValueError) as exc:
        return subprocess.CompletedProcess(
            args=cmd,
            returncode=-1,
            stdout="",
            stderr=f"[zygote] child or server failed without result: {exc}\n",
        )
    return subprocess.CompletedProcess(
        args=cmd,
        returncode=int(resp["rc"]),
        stdout=resp.get("stdout", ""),
        stderr=resp.get("stderr", ""),
    )


def run_lde(args, *, extra_env=None, cwd=None, timeout_s=None, target="lde", allow_zygote=True):
    """Run src/lde.py (or src/cli.py) via opt-in fork-zygote when allowed, else fresh subprocess."""
    arg_list = [str(a) for a in args]
    if allow_zygote and _can_use_zygote(extra_env=extra_env, cwd=cwd):
        return _run_via_zygote(arg_list, target=target, timeout_s=timeout_s)
    script_path = CLI_PY if target == "cli" else LDE_PY
    cmd = python_cmd(script_path, *arg_list)
    env = base_python_env(extra_env=extra_env)
    return subprocess.run(
        cmd,
        cwd=cwd or ROOT,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout_s,
    )


def run_lde_timed(args, *, extra_env=None, cwd=None, timeout_s=None, target="lde", script_path=None):
    """Run in a fresh python -B subprocess (never zygote), returning (CompletedProcess, cpu_seconds)."""
    arg_list = [str(a) for a in args]
    resolved = script_path or (CLI_PY if target == "cli" else LDE_PY)
    cmd = python_cmd_fresh(resolved, *arg_list)
    env = _base_fresh_bytecode_env(extra_env=extra_env)
    t0 = time.monotonic() if resource is None else None
    c0 = _children_cpu_s() if resource is not None else None
    proc = subprocess.run(
        cmd,
        cwd=cwd or ROOT,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout_s,
    )
    if resource is None:
        cpu_s = max(0.0, time.monotonic() - t0)
    else:
        cpu_s = max(0.0, _children_cpu_s() - c0)
    return proc, cpu_s


def run_lde_json(
    sv_files,
    top,
    *,
    extra_args=(),
    extra_env=None,
    terminal_only=False,
    max_paths=None,
    timeout_s=None,
    temp_prefix="lde_test_",
    require_rc_zero=False,
    return_raw=False,
    measure="none",
):
    """Run LDE outputting JSON into a temp dir.

    measure: "none" | "monotonic" | "perf_counter" | "cpu"
    Returns dict with keys: proc, data, raw, elapsed.
    """
    with tempfile.TemporaryDirectory(prefix=temp_prefix) as td:
        out_j = os.path.join(td, "out.json")
        cmd = ["--top", top, "--no-report"]
        if terminal_only:
            cmd.append("--terminal-only")
        if max_paths is not None:
            cmd.extend(["--max-paths", str(max_paths)])
        cmd.extend(["--format", "json", "-o", out_j])
        cmd.extend(extra_args)
        cmd.extend(sv_files)
        if measure == "monotonic":
            t0 = time.monotonic()
            proc = run_lde(cmd, extra_env=extra_env, timeout_s=timeout_s, allow_zygote=False)
            elapsed = time.monotonic() - t0
        elif measure == "perf_counter":
            t0 = time.perf_counter()
            proc = run_lde(cmd, extra_env=extra_env, timeout_s=timeout_s, allow_zygote=False)
            elapsed = time.perf_counter() - t0
        elif measure == "cpu":
            proc, elapsed = run_lde_timed(cmd, extra_env=extra_env, timeout_s=timeout_s)
        else:
            proc = run_lde(cmd, extra_env=extra_env, timeout_s=timeout_s)
            elapsed = 0.0
        raw = None
        data = None
        if (not require_rc_zero or proc.returncode == 0) and os.path.isfile(out_j):
            if return_raw:
                with open(out_j, "rb") as fh:
                    raw = fh.read()
                data = json.loads(raw.decode("utf-8"))
            else:
                with open(out_j, "r", encoding="utf-8") as fh:
                    data = json.load(fh)
        return {"proc": proc, "data": data, "raw": raw, "elapsed": elapsed}


def run_lde_cache(sv_file, top="top", timeout_s=60, temp_prefix="lde_testc_"):
    """Run LDE twice against a fresh --cache directory and return ((p1, d1), (p2, d2))."""
    with tempfile.TemporaryDirectory(prefix=temp_prefix) as td:
        out1 = os.path.join(td, "out1.json")
        out2 = os.path.join(td, "out2.json")
        cdir = os.path.join(td, "cache")
        base = [
            "--top", top, "--no-report", "--max-paths", "100000",
            "--format", "json", "--cache", cdir,
        ]
        p1 = run_lde(base + ["-o", out1, sv_file], timeout_s=timeout_s)
        p2 = run_lde(base + ["-o", out2, sv_file], timeout_s=timeout_s)
        d1 = None
        if os.path.isfile(out1):
            with open(out1, "r", encoding="utf-8") as fh:
                d1 = json.load(fh)
        d2 = None
        if os.path.isfile(out2):
            with open(out2, "r", encoding="utf-8") as fh:
                d2 = json.load(fh)
        return (p1, d1), (p2, d2)


def verilator_jobs():
    raw = os.environ.get(GATE_JOBS_ENV)
    if raw:
        try:
            gate_jobs = int(raw)
        except ValueError:
            gate_jobs = 1
        if gate_jobs > 1:
            return max(1, min(default_jobs(), max(1, os.cpu_count() or 1) // gate_jobs))
    return default_jobs()


def verilator_cache_dir():
    override = os.environ.get(VERILATOR_CACHE_ENV)
    if override:
        return override
    xdg = os.environ.get("XDG_CACHE_HOME")
    base = xdg if xdg else os.path.join(os.path.expanduser("~"), ".cache")
    return os.path.join(base, "lde_verilator_cache")


def verilator_version_string(verilator_bin="verilator"):
    resolved = shutil.which(verilator_bin) or verilator_bin
    cached = _VERILATOR_VERSION_CACHE.get(resolved)
    if cached is not None:
        return cached
    proc = subprocess.run(
        [resolved, "--version"],
        capture_output=True,
        text=True,
        timeout=VERILATOR_VERSION_TIMEOUT_S,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"verilator --version failed: {proc.stderr.strip()}")
    ver = proc.stdout.strip()
    _VERILATOR_VERSION_CACHE[resolved] = ver
    return ver


def _read_bytes_or_text(sv_source_or_path, is_path):
    if is_path:
        with open(sv_source_or_path, "rb") as fh:
            return fh.read()
    return sv_source_or_path.encode("utf-8")


def _verilator_cache_key(ver_str, module_name, sv_bytes, tb_bytes, build_flags):
    h = hashlib.sha256()
    for part in (
        ver_str.encode("utf-8"),
        module_name.encode("utf-8"),
        json.dumps(list(build_flags), separators=(",", ":")).encode("utf-8"),
        sv_bytes,
        tb_bytes,
    ):
        h.update(struct.pack("!Q", len(part)))
        h.update(part)
    return h.hexdigest()


def run_verilator_cached(
    sv_source_or_path,
    module_name,
    tb_code,
    build_flags,
    *,
    is_path=False,
    verilator_bin="verilator",
    build_timeout_s=VERILATOR_BUILD_TIMEOUT_S,
    sim_timeout_s=VERILATOR_SIM_TIMEOUT_S,
):
    """Build (or reuse cached binary) and run a Verilator simulation.

    Returns (build_proc_or_none, sim_proc). On build failure sim_proc is None.
    """
    resolved = shutil.which(verilator_bin)
    if not resolved:
        raise FileNotFoundError(f"verilator executable not found: {verilator_bin}")
    sv_bytes = _read_bytes_or_text(sv_source_or_path, is_path)
    tb_bytes = tb_code.encode("utf-8")
    flags = list(build_flags)
    jobs = verilator_jobs()
    use_cache = os.environ.get(VERILATOR_NO_CACHE_ENV) != "1"

    def _build_and_run_in(td):
        sv_path = os.path.join(td, f"{module_name}.sv")
        tb_path = os.path.join(td, f"tb_{module_name}.cpp")
        obj_dir = os.path.join(td, f"obj_{module_name}")
        with open(sv_path, "wb") as fh:
            fh.write(sv_bytes)
        with open(tb_path, "wb") as fh:
            fh.write(tb_bytes)
        cmd = [
            resolved, "--cc", "--exe", "--build", "-j", str(jobs),
            *flags,
            "--Mdir", obj_dir,
            sv_path, tb_path,
        ]
        build = subprocess.run(cmd, capture_output=True, text=True, timeout=build_timeout_s)
        if build.returncode != 0:
            return build, None
        exe = os.path.join(obj_dir, f"V{module_name}")
        return build, exe

    if not use_cache:
        with tempfile.TemporaryDirectory(prefix=f"lde_veril_{module_name}_") as td:
            build, exe = _build_and_run_in(td)
            if exe is None:
                return build, None
            sim = subprocess.run([exe], capture_output=True, text=True, timeout=sim_timeout_s)
            return build, sim

    ver_str = verilator_version_string(resolved)
    key = _verilator_cache_key(ver_str, module_name, sv_bytes, tb_bytes, flags)
    cache_dir = verilator_cache_dir()
    final_exe = os.path.join(cache_dir, f"{key}_V{module_name}")

    if os.path.isfile(final_exe) and os.access(final_exe, os.X_OK):
        sim = subprocess.run([final_exe], capture_output=True, text=True, timeout=sim_timeout_s)
        return None, sim

    try:
        os.makedirs(cache_dir, exist_ok=True)
        tmp_build = tempfile.mkdtemp(prefix=f".tmp_{key[:12]}_", dir=cache_dir)
    except OSError:
        with tempfile.TemporaryDirectory(prefix=f"lde_veril_{module_name}_") as td:
            build, exe = _build_and_run_in(td)
            if exe is None:
                return build, None
            sim = subprocess.run([exe], capture_output=True, text=True, timeout=sim_timeout_s)
            return build, sim

    try:
        build, exe = _build_and_run_in(tmp_build)
        if exe is None:
            return build, None
        os.chmod(exe, 0o755)
        os.replace(exe, final_exe)
        if not os.access(final_exe, os.X_OK):
            raise PermissionError(f"Cached Verilator binary is not executable: {final_exe}")
        sim = subprocess.run([final_exe], capture_output=True, text=True, timeout=sim_timeout_s)
        return build, sim
    finally:
        shutil.rmtree(tmp_build, ignore_errors=True)


def _close_quietly(obj):
    if obj is None:
        return
    try:
        if isinstance(obj, int):
            os.close(obj)
        else:
            obj.close()
    except OSError:
        pass


def _drain_pipe(fd):
    while True:
        try:
            buf = os.read(fd, 4096)
        except BlockingIOError:
            return
        except InterruptedError:
            continue
        except OSError:
            return
        if not buf:
            return


def _read_all_fd(fd):
    chunks = []
    while True:
        try:
            buf = os.read(fd, 4096)
        except InterruptedError:
            continue
        except OSError:
            break
        if not buf:
            break
        chunks.append(buf)
    return b"".join(chunks)


def _write_all_fd(fd, data):
    view = memoryview(data)
    sent = 0
    while sent < len(view):
        try:
            n = os.write(fd, view[sent:])
        except InterruptedError:
            continue
        except OSError:
            return
        if n <= 0:
            return
        sent += n


def _read_temp_text(fh):
    fh.seek(0)
    return fh.read().decode("utf-8", errors="replace").replace("\r\n", "\n")


def _reap_pending(pending):
    while True:
        try:
            pid, status = os.waitpid(-1, os.WNOHANG)
        except ChildProcessError:
            return
        if pid == 0:
            return
        entry = pending.pop(pid, None)
        if entry is None:
            continue
        conn, out_f, err_f, r_fd = entry
        try:
            meta_bytes = _read_all_fd(r_fd)
        finally:
            _close_quietly(r_fd)
        try:
            stdout_s = _read_temp_text(out_f)
            stderr_s = _read_temp_text(err_f)
        finally:
            _close_quietly(out_f)
            _close_quietly(err_f)

        if os.WIFSIGNALED(status):
            rc = -os.WTERMSIG(status)
            cpu_s = 0.0
        elif os.WIFEXITED(status):
            exit_code = os.WEXITSTATUS(status)
            rc = exit_code if exit_code != 0 else -1
            cpu_s = 0.0
            if exit_code == 0 and meta_bytes:
                try:
                    meta = json.loads(meta_bytes.decode("utf-8"))
                except (UnicodeDecodeError, ValueError):
                    meta = None
                if (
                    isinstance(meta, dict)
                    and isinstance(meta.get("rc"), int)
                    and not isinstance(meta.get("rc"), bool)
                ):
                    rc = int(meta["rc"])
                    cpu_s = float(meta.get("cpu_s", 0.0))
        else:
            rc = -1
            cpu_s = 0.0

        try:
            _send_frame(conn, {"rc": rc, "stdout": stdout_s, "stderr": stderr_s, "cpu_s": cpu_s})
        except (BrokenPipeError, OSError):
            pass
        finally:
            _close_quietly(conn)


def _zygote_child_exec(
    conn,
    server_sock,
    sig_r,
    sig_w,
    pending,
    out_f,
    err_f,
    r_fd,
    w_fd,
    req,
    lde_mod,
    cli_mod,
    lde_path,
    cli_path,
):
    wrote_meta = False
    try:
        signal.set_wakeup_fd(-1)
        signal.signal(signal.SIGCHLD, signal.SIG_DFL)
        signal.signal(signal.SIGTERM, signal.SIG_DFL)
        _close_quietly(server_sock)
        _close_quietly(conn)
        _close_quietly(r_fd)
        _close_quietly(sig_r)
        _close_quietly(sig_w)
        for p_conn, p_out_f, p_err_f, p_r_fd in pending.values():
            _close_quietly(p_conn)
            _close_quietly(p_out_f)
            _close_quietly(p_err_f)
            _close_quietly(p_r_fd)
        pending.clear()

        devnull_fd = os.open(os.devnull, os.O_RDONLY)
        os.dup2(devnull_fd, 0)
        os.close(devnull_fd)

        sys.stdout.flush()
        sys.stderr.flush()
        os.dup2(out_f.fileno(), 1)
        os.dup2(err_f.fileno(), 2)
        _close_quietly(out_f)
        _close_quietly(err_f)

        timeout_s = req.get("timeout_s")
        if timeout_s is not None:
            signal.signal(signal.SIGALRM, signal.SIG_DFL)
            signal.alarm(max(1, math.ceil(float(timeout_s))))

        target = req.get("target", "lde")
        args = [str(a) for a in req.get("args", ())]
        script_path = cli_path if target == "cli" else lde_path

        orig_stdout = sys.stdout
        orig_stderr = sys.stderr
        sys.argv = [script_path, *args]
        warnings.simplefilter("error", ResourceWarning)

        r0_s = resource.getrusage(resource.RUSAGE_SELF) if resource is not None else None
        r0_c = resource.getrusage(resource.RUSAGE_CHILDREN) if resource is not None else None
        rc = 0
        try:
            if target == "cli":
                cli_mod.main()
            else:
                lde_mod.main()
        except SystemExit as exc:
            if exc.code is None:
                rc = 0
            elif isinstance(exc.code, int):
                rc = exc.code
            else:
                sys.stderr.write(f"{exc.code}\n")
                rc = 1
        except BaseException:
            traceback.print_exc(file=sys.stderr)
            rc = 1

        for stream in (sys.stdout, sys.stderr, orig_stdout, orig_stderr):
            try:
                stream.flush()
            except Exception:
                pass
        gc.collect()
        for stream in (sys.stdout, sys.stderr, orig_stdout, orig_stderr):
            try:
                stream.flush()
            except Exception:
                pass

        if resource is not None:
            r1_s = resource.getrusage(resource.RUSAGE_SELF)
            r1_c = resource.getrusage(resource.RUSAGE_CHILDREN)
            cpu_s = max(
                0.0,
                (r1_s.ru_utime - r0_s.ru_utime)
                + (r1_s.ru_stime - r0_s.ru_stime)
                + (r1_c.ru_utime - r0_c.ru_utime)
                + (r1_c.ru_stime - r0_c.ru_stime),
            )
        else:
            cpu_s = 0.0

        if timeout_s is not None:
            signal.alarm(0)

        payload = json.dumps({"rc": int(rc), "cpu_s": cpu_s}).encode("utf-8")
        _write_all_fd(w_fd, payload)
        wrote_meta = True
    finally:
        _close_quietly(w_fd)
        os._exit(0 if wrote_meta else 1)


def _serve_zygote(sock_path, expected_sig, src_dir=None):
    warnings.simplefilter("error", ResourceWarning)
    os.chdir(ROOT)
    eff_src = os.path.abspath(src_dir) if src_dir is not None else SRC
    if eff_src in sys.path:
        sys.path.remove(eff_src)
    sys.path.insert(0, eff_src)
    lde_path = os.path.join(eff_src, "lde.py")
    cli_path = os.path.join(eff_src, "cli.py")
    if src_dir is None:
        import pyslang  # noqa: F401
    import cli as cli_mod
    import lde as lde_mod
    import ux_cli  # noqa: F401

    if os.path.exists(sock_path):
        os.unlink(sock_path)
    srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    srv.bind(sock_path)
    os.chmod(sock_path, 0o600)
    srv.listen(32)
    srv.setblocking(False)

    sig_r, sig_w = os.pipe()
    os.set_blocking(sig_r, False)
    os.set_blocking(sig_w, False)
    os.set_inheritable(sig_r, False)
    os.set_inheritable(sig_w, False)
    prev_wakeup_fd = signal.set_wakeup_fd(sig_w, warn_on_full_buffer=False)

    stopping = [False]

    def _on_term(_signum, _frame):
        stopping[0] = True

    def _on_chld(_signum, _frame):
        pass

    signal.signal(signal.SIGTERM, _on_term)
    signal.signal(signal.SIGCHLD, _on_chld)

    pending = {}
    try:
        sys.stdout.write("READY\n")
        sys.stdout.flush()

        while not stopping[0]:
            _reap_pending(pending)
            try:
                readable, _w, _x = select.select([srv, sig_r], [], [], 0.2)
            except InterruptedError:
                continue
            if sig_r in readable:
                _drain_pipe(sig_r)
                _reap_pending(pending)
                if stopping[0]:
                    break
            if srv not in readable:
                continue
            try:
                conn, _addr = srv.accept()
            except (BlockingIOError, InterruptedError):
                continue
            except OSError:
                break
            try:
                conn.setblocking(True)
                conn.settimeout(5.0)
                req = _recv_frame(conn)
            except Exception:
                _close_quietly(conn)
                continue
            if req.get("cmd") == "shutdown":
                try:
                    _send_frame(conn, {"ok": True})
                except OSError:
                    pass
                _close_quietly(conn)
                break
            if req.get("env_sig") != expected_sig or req.get("cwd") != ROOT:
                try:
                    _send_frame(conn, {
                        "rc": -1,
                        "stdout": "",
                        "stderr": "[zygote] request env_sig or cwd mismatch\n",
                        "cpu_s": 0.0,
                    })
                except OSError:
                    pass
                _close_quietly(conn)
                continue

            conn.settimeout(None)
            out_f = None
            err_f = None
            r_fd = None
            w_fd = None
            try:
                out_f = tempfile.TemporaryFile(mode="w+b")
                err_f = tempfile.TemporaryFile(mode="w+b")
                r_fd, w_fd = os.pipe()
                os.set_inheritable(w_fd, True)
                pid = os.fork()
            except OSError as exc:
                _close_quietly(out_f)
                _close_quietly(err_f)
                _close_quietly(r_fd)
                _close_quietly(w_fd)
                try:
                    _send_frame(conn, {
                        "rc": -1,
                        "stdout": "",
                        "stderr": f"[zygote] fork failed: {exc}\n",
                        "cpu_s": 0.0,
                    })
                except OSError:
                    pass
                _close_quietly(conn)
                continue
            if pid == 0:
                _zygote_child_exec(
                    conn, srv, sig_r, sig_w, pending, out_f, err_f, r_fd, w_fd,
                    req, lde_mod, cli_mod, lde_path, cli_path,
                )
            _close_quietly(w_fd)
            pending[pid] = (conn, out_f, err_f, r_fd)
    finally:
        for pid in list(pending.keys()):
            try:
                os.kill(pid, signal.SIGTERM)
            except OSError:
                pass
        deadline = time.monotonic() + 2.0
        while pending and time.monotonic() < deadline:
            _reap_pending(pending)
            if pending:
                time.sleep(0.02)
        for pid in list(pending.keys()):
            try:
                os.kill(pid, signal.SIGKILL)
            except OSError:
                pass
        deadline = time.monotonic() + 1.0
        while pending and time.monotonic() < deadline:
            _reap_pending(pending)
            if pending:
                time.sleep(0.02)
        for conn, out_f, err_f, r_fd in list(pending.values()):
            _close_quietly(r_fd)
            _close_quietly(out_f)
            _close_quietly(err_f)
            _close_quietly(conn)
        pending.clear()
        signal.set_wakeup_fd(prev_wakeup_fd)
        _close_quietly(sig_r)
        _close_quietly(sig_w)
        _close_quietly(srv)
        try:
            if os.path.exists(sock_path):
                os.unlink(sock_path)
        except OSError:
            pass
    return 0


class ZygoteServer:
    """Context-managed Linux single-threaded AF_UNIX fork-zygote server."""

    def __init__(self, pycache_prefix, base_env=None, src_dir=None, start_timeout_s=ZYGOTE_START_TIMEOUT_S):
        self.pycache_prefix = pycache_prefix
        self.base_env = base_env
        self.src_dir = src_dir
        self.start_timeout_s = start_timeout_s
        self._tmpdir = None
        self.sock_path = None
        self.env_sig = None
        self._proc = None

    def start(self):
        if sys.platform != "linux":
            return False
        if self.base_env is not None:
            if self.base_env.get(NO_ZYGOTE_ENV) == "1":
                return False
        elif os.environ.get(NO_ZYGOTE_ENV) == "1":
            return False
        env = base_python_env(pycache_prefix=self.pycache_prefix)
        if self.base_env is not None:
            env.update(self.base_env)
            if NO_ZYGOTE_ENV not in self.base_env:
                env.pop(NO_ZYGOTE_ENV, None)
        env.pop(ZYGOTE_SOCK_ENV, None)
        env.pop(ZYGOTE_ENV_SIG_ENV, None)
        self.env_sig = env_signature(env)
        self._tmpdir = tempfile.TemporaryDirectory(prefix="ldez_")
        self.sock_path = os.path.join(self._tmpdir.name, "z.sock")
        cmd = python_cmd(
            os.path.abspath(__file__),
            "--zygote-server",
            self.sock_path,
            self.env_sig,
        )
        if self.src_dir is not None:
            cmd.extend(["--src-dir", self.src_dir])
        self._proc = subprocess.Popen(
            cmd,
            cwd=ROOT,
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            start_new_session=True,
        )
        fd = self._proc.stdout.fileno()
        buf = bytearray()
        deadline = time.monotonic() + float(self.start_timeout_s)
        timed_out = False
        while True:
            rem = deadline - time.monotonic()
            if rem <= 0:
                timed_out = True
                break
            rlist, _, _ = select.select([fd], [], [], rem)
            if not rlist:
                timed_out = True
                break
            chunk = os.read(fd, 1)
            if not chunk or chunk == b"\n":
                break
            buf.extend(chunk)
        line = buf.decode("utf-8", errors="replace").strip() if not timed_out else ""
        if line != "READY":
            if timed_out:
                sys.stderr.write(f"[zygote] startup timed out after {self.start_timeout_s:.2f}s\n")
                try:
                    os.killpg(self._proc.pid, signal.SIGKILL)
                except OSError:
                    if self._proc.poll() is None:
                        self._proc.kill()
                try:
                    self._proc.wait(timeout=2.0)
                except subprocess.TimeoutExpired:
                    pass
            elif self._proc.stderr is not None:
                if self._proc.poll() is None:
                    try:
                        self._proc.wait(timeout=2.0)
                    except subprocess.TimeoutExpired:
                        try:
                            os.killpg(self._proc.pid, signal.SIGKILL)
                        except OSError:
                            self._proc.kill()
                        try:
                            self._proc.wait(timeout=2.0)
                        except subprocess.TimeoutExpired:
                            pass
                if self._proc.poll() is not None:
                    err = ""
                    err_fd = self._proc.stderr.fileno()
                    chunks = []
                    err_deadline = time.monotonic() + 1.0
                    while time.monotonic() < err_deadline:
                        rem = max(0.0, err_deadline - time.monotonic())
                        rr, _, _ = select.select([err_fd], [], [], rem)
                        if not rr:
                            break
                        data = os.read(err_fd, 4096)
                        if not data:
                            break
                        chunks.append(data)
                    if chunks:
                        err = b"".join(chunks).decode("utf-8", errors="replace")
                    if err:
                        sys.stderr.write(f"[zygote] failed to start:\n{err}\n")
            self.close()
            return False
        return True

    def close(self):
        proc = self._proc
        self._proc = None
        if proc is not None:
            if proc.poll() is None and self.sock_path and os.path.exists(self.sock_path):
                try:
                    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as sock:
                        sock.settimeout(2.0)
                        sock.connect(self.sock_path)
                        _send_frame(sock, {"cmd": "shutdown"})
                        _recv_frame(sock)
                except (OSError, EOFError, ValueError):
                    pass
            try:
                proc.wait(timeout=5.0)
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(proc.pid, signal.SIGTERM)
                except OSError:
                    proc.terminate()
                try:
                    proc.wait(timeout=2.0)
                except subprocess.TimeoutExpired:
                    try:
                        os.killpg(proc.pid, signal.SIGKILL)
                    except OSError:
                        proc.kill()
                    proc.wait(timeout=2.0)
            if proc.stdout is not None:
                proc.stdout.close()
            if proc.stderr is not None:
                proc.stderr.close()
        if self._tmpdir is not None:
            self._tmpdir.cleanup()
            self._tmpdir = None

    def __enter__(self):
        self.start()
        return self

    def __exit__(self, _exc_type, _exc, _tb):
        self.close()
        return False


def _run_module_main(mod_name):
    if TESTS_DIR not in sys.path:
        sys.path.insert(0, TESTS_DIR)
    warnings.simplefilter("error", ResourceWarning)
    t0 = time.monotonic()
    loader = unittest.TestLoader()
    suite = loader.loadTestsFromName(mod_name)
    runner = unittest.TextTestRunner(stream=sys.stderr, verbosity=2)
    result = runner.run(suite)
    dt = time.monotonic() - t0
    summary = {
        "module": mod_name,
        "ran": result.testsRun,
        "failures": len(result.failures),
        "errors": len(result.errors),
        "skipped": len(result.skipped),
        "elapsed": round(dt, 3),
        "ok": result.wasSuccessful(),
    }
    sys.stdout.write(f"\n{_RESULT_MARKER} {json.dumps(summary)}\n")
    sys.stdout.flush()
    return 0 if result.wasSuccessful() else 1


def parse_module_result(stdout):
    for line in reversed(stdout.splitlines()):
        if line.startswith(_RESULT_MARKER + " "):
            return json.loads(line[len(_RESULT_MARKER) + 1:])
    return None


def _main():
    ap = argparse.ArgumentParser(description="Internal helper CLI for LDE tests.")
    ap.add_argument("--zygote-server", nargs=2, metavar=("SOCK_PATH", "ENV_SIG"))
    ap.add_argument("--src-dir", default=None, metavar="SRC_DIR")
    ap.add_argument("--run-module", metavar="MODULE")
    args = ap.parse_args()
    if args.zygote_server:
        return _serve_zygote(args.zygote_server[0], args.zygote_server[1], src_dir=args.src_dir)
    if args.run_module:
        return _run_module_main(args.run_module)
    ap.error("expected --zygote-server or --run-module")
    return 2


if __name__ == "__main__":
    raise SystemExit(_main())
