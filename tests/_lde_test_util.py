#!/usr/bin/env python3
"""Shared test runner, subprocess/zygote execution, and Verilator cache helpers."""

import argparse
import atexit
import gc
import hashlib
import json
import math
import os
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
RESOURCE_WARNING_FILTER = "error::ResourceWarning"

_IGNORED_SIG_KEYS = frozenset({
    PROFILE_ENV,
    NO_ZYGOTE_ENV,
    ZYGOTE_SOCK_ENV,
    ZYGOTE_ENV_SIG_ENV,
    VERILATOR_CACHE_ENV,
    VERILATOR_NO_CACHE_ENV,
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
    parts = [p.strip() for p in cur.split(",") if p.strip()]
    if RESOURCE_WARNING_FILTER not in parts:
        parts.append(RESOURCE_WARNING_FILTER)
        env["PYTHONWARNINGS"] = ",".join(parts)


def base_python_env(extra_env=None, pycache_prefix=None):
    env = os.environ.copy()
    env.pop("PYTHONDONTWRITEBYTECODE", None)
    env["PYTHONPYCACHEPREFIX"] = pycache_prefix or ensure_pycache_prefix()
    _merge_resource_warning_env(env)
    if extra_env:
        env.update(extra_env)
    return env


def python_cmd(*args):
    return [sys.executable, "-W", RESOURCE_WARNING_FILTER, *args]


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
    if not os.path.exists(sock_path):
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
    t0 = time.monotonic()
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as sock:
        if timeout_s is not None:
            sock.settimeout(float(timeout_s))
        else:
            sock.settimeout(600.0)
        try:
            sock.connect(sock_path)
            _send_frame(sock, req)
            resp = _recv_frame(sock)
        except socket.timeout as exc:
            if timeout_s is not None:
                raise subprocess.TimeoutExpired(cmd, timeout_s) from exc
            return None
        except EOFError:
            if timeout_s is not None and (time.monotonic() - t0) >= float(timeout_s) * 0.9:
                raise subprocess.TimeoutExpired(cmd, timeout_s)
            return None
        except OSError:
            return None
    if resp.get("fallback"):
        return None
    proc = subprocess.CompletedProcess(
        args=cmd,
        returncode=int(resp["rc"]),
        stdout=resp.get("stdout", ""),
        stderr=resp.get("stderr", ""),
    )
    return proc, float(resp.get("cpu_s", 0.0))


def run_lde(args, *, extra_env=None, cwd=None, timeout_s=None, target="lde"):
    """Run src/lde.py (or src/cli.py) via fork-zygote when safe, else fresh subprocess."""
    proc, _cpu_s = run_lde_timed(
        args,
        extra_env=extra_env,
        cwd=cwd,
        timeout_s=timeout_s,
        target=target,
    )
    return proc


def run_lde_timed(args, *, extra_env=None, cwd=None, timeout_s=None, target="lde"):
    """Like run_lde, returning (CompletedProcess, cpu_seconds)."""
    arg_list = [str(a) for a in args]
    if _can_use_zygote(extra_env=extra_env, cwd=cwd):
        res = _run_via_zygote(arg_list, target=target, timeout_s=timeout_s)
        if res is not None:
            return res
    script_path = CLI_PY if target == "cli" else LDE_PY
    cmd = python_cmd(script_path, *arg_list)
    env = base_python_env(extra_env=extra_env)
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
            proc = run_lde(cmd, extra_env=extra_env, timeout_s=timeout_s)
            elapsed = time.monotonic() - t0
        elif measure == "perf_counter":
            t0 = time.perf_counter()
            proc = run_lde(cmd, extra_env=extra_env, timeout_s=timeout_s)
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
    proc = subprocess.run([resolved, "--version"], capture_output=True, text=True)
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
        build = subprocess.run(cmd, capture_output=True, text=True)
        if build.returncode != 0:
            return build, None
        exe = os.path.join(obj_dir, f"V{module_name}")
        return build, exe

    if not use_cache:
        with tempfile.TemporaryDirectory(prefix=f"lde_veril_{module_name}_") as td:
            build, exe = _build_and_run_in(td)
            if exe is None:
                return build, None
            sim = subprocess.run([exe], capture_output=True, text=True)
            return build, sim

    ver_str = verilator_version_string(resolved)
    key = _verilator_cache_key(ver_str, module_name, sv_bytes, tb_bytes, flags)
    cache_dir = verilator_cache_dir()
    final_exe = os.path.join(cache_dir, f"{key}_V{module_name}")

    if os.path.isfile(final_exe) and os.access(final_exe, os.X_OK):
        sim = subprocess.run([final_exe], capture_output=True, text=True)
        return None, sim

    try:
        os.makedirs(cache_dir, exist_ok=True)
        tmp_build = tempfile.mkdtemp(prefix=f".tmp_{key[:12]}_", dir=cache_dir)
    except OSError:
        with tempfile.TemporaryDirectory(prefix=f"lde_veril_{module_name}_") as td:
            build, exe = _build_and_run_in(td)
            if exe is None:
                return build, None
            sim = subprocess.run([exe], capture_output=True, text=True)
            return build, sim

    try:
        build, exe = _build_and_run_in(tmp_build)
        if exe is None:
            return build, None
        os.chmod(exe, 0o755)
        if not os.path.isfile(final_exe):
            os.replace(exe, final_exe)
        sim = subprocess.run([final_exe], capture_output=True, text=True)
        return build, sim
    finally:
        shutil.rmtree(tmp_build, ignore_errors=True)


def _reap_children(active_pids):
    while True:
        try:
            pid, _status = os.waitpid(-1, os.WNOHANG)
        except ChildProcessError:
            active_pids.clear()
            return
        if pid == 0:
            return
        active_pids.discard(pid)


def _zygote_child_exec(conn, server_sock, req, lde_mod, cli_mod):
    server_sock.close()
    try:
        timeout_s = req.get("timeout_s")
        if timeout_s is not None:
            signal.signal(signal.SIGALRM, signal.SIG_DFL)
            signal.alarm(max(1, math.ceil(float(timeout_s))))

        target = req.get("target", "lde")
        args = [str(a) for a in req.get("args", ())]
        script_path = CLI_PY if target == "cli" else LDE_PY

        devnull_fd = os.open(os.devnull, os.O_RDONLY)
        os.dup2(devnull_fd, 0)
        os.close(devnull_fd)

        out_f = tempfile.TemporaryFile(mode="w+b")
        err_f = tempfile.TemporaryFile(mode="w+b")
        sys.stdout.flush()
        sys.stderr.flush()
        os.dup2(out_f.fileno(), 1)
        os.dup2(err_f.fileno(), 2)

        orig_stdout = sys.stdout
        orig_stderr = sys.stderr
        sys.argv = [script_path, *args]
        warnings.simplefilter("error", ResourceWarning)

        r0_s = resource.getrusage(resource.RUSAGE_SELF)
        r0_c = resource.getrusage(resource.RUSAGE_CHILDREN)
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

        try:
            sys.stdout.flush()
        except Exception:
            pass
        try:
            sys.stderr.flush()
        except Exception:
            pass
        if orig_stdout is not sys.stdout:
            try:
                orig_stdout.flush()
            except Exception:
                pass
        if orig_stderr is not sys.stderr:
            try:
                orig_stderr.flush()
            except Exception:
                pass

        gc.collect()
        try:
            sys.stdout.flush()
            sys.stderr.flush()
        except Exception:
            pass

        r1_s = resource.getrusage(resource.RUSAGE_SELF)
        r1_c = resource.getrusage(resource.RUSAGE_CHILDREN)
        cpu_s = max(
            0.0,
            (r1_s.ru_utime - r0_s.ru_utime)
            + (r1_s.ru_stime - r0_s.ru_stime)
            + (r1_c.ru_utime - r0_c.ru_utime)
            + (r1_c.ru_stime - r0_c.ru_stime),
        )

        out_f.seek(0)
        err_f.seek(0)
        stdout_s = out_f.read().decode("utf-8", errors="replace").replace("\r\n", "\n")
        stderr_s = err_f.read().decode("utf-8", errors="replace").replace("\r\n", "\n")
        out_f.close()
        err_f.close()

        if timeout_s is not None:
            signal.alarm(0)
        _send_frame(conn, {"rc": rc, "stdout": stdout_s, "stderr": stderr_s, "cpu_s": cpu_s})
    except Exception:
        try:
            _send_frame(conn, {"fallback": True})
        except Exception:
            pass
    finally:
        try:
            conn.close()
        except Exception:
            pass
        os._exit(0)


def _serve_zygote(sock_path, expected_sig):
    warnings.simplefilter("error", ResourceWarning)
    os.chdir(ROOT)
    if SRC not in sys.path:
        sys.path.insert(0, SRC)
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
    srv.settimeout(0.5)

    stopping = [False]

    def _on_term(_signum, _frame):
        stopping[0] = True

    signal.signal(signal.SIGTERM, _on_term)

    sys.stdout.write("READY\n")
    sys.stdout.flush()

    active_pids = set()
    try:
        while not stopping[0]:
            _reap_children(active_pids)
            try:
                conn, _addr = srv.accept()
            except (socket.timeout, InterruptedError):
                continue
            except OSError:
                break
            try:
                conn.settimeout(5.0)
                req = _recv_frame(conn)
            except Exception:
                conn.close()
                continue
            if req.get("cmd") == "shutdown":
                try:
                    _send_frame(conn, {"ok": True})
                except Exception:
                    pass
                conn.close()
                break
            if req.get("env_sig") != expected_sig or req.get("cwd") != ROOT:
                try:
                    _send_frame(conn, {"fallback": True})
                except Exception:
                    pass
                conn.close()
                continue
            conn.settimeout(None)
            pid = os.fork()
            if pid == 0:
                _zygote_child_exec(conn, srv, req, lde_mod, cli_mod)
            conn.close()
            active_pids.add(pid)
    finally:
        srv.close()
        for pid in list(active_pids):
            try:
                os.kill(pid, signal.SIGTERM)
            except OSError:
                pass
        deadline = time.monotonic() + 2.0
        while active_pids and time.monotonic() < deadline:
            _reap_children(active_pids)
            if active_pids:
                time.sleep(0.02)
        for pid in list(active_pids):
            try:
                os.kill(pid, signal.SIGKILL)
            except OSError:
                pass
        _reap_children(active_pids)
        try:
            if os.path.exists(sock_path):
                os.unlink(sock_path)
        except OSError:
            pass
    return 0


class ZygoteServer:
    """Context-managed Linux single-threaded AF_UNIX fork-zygote server."""

    def __init__(self, pycache_prefix, base_env=None):
        self.pycache_prefix = pycache_prefix
        self.base_env = base_env
        self._tmpdir = None
        self.sock_path = None
        self.env_sig = None
        self._proc = None

    def start(self):
        if sys.platform != "linux" or os.environ.get(NO_ZYGOTE_ENV) == "1":
            return False
        env = base_python_env(pycache_prefix=self.pycache_prefix)
        if self.base_env:
            env.update(self.base_env)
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
        line = self._proc.stdout.readline().strip()
        if line != "READY":
            err = self._proc.stderr.read() if self._proc.stderr is not None else ""
            if err:
                sys.stderr.write(f"[zygote] failed to start, falling back to subprocess:\n{err}\n")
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
    ap.add_argument("--run-module", metavar="MODULE")
    args = ap.parse_args()
    if args.zygote_server:
        return _serve_zygote(args.zygote_server[0], args.zygote_server[1])
    if args.run_module:
        return _run_module_main(args.run_module)
    ap.error("expected --zygote-server or --run-module")
    return 2


if __name__ == "__main__":
    raise SystemExit(_main())
