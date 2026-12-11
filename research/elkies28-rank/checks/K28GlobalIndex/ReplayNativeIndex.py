#!/usr/bin/env python3
"""Reconstruct the exact inputs of the one-extra-row index certificate.

Run with native `python -B` (Python 3.12 baseline) on Windows; no uv is required.
All inputs must be
local; only the new output directory is written. No cached determinant
receipts or class numbers are accepted by this driver.
"""
from argparse import ArgumentParser
from datetime import datetime, timezone
import hashlib
from pathlib import Path
from shutil import which
import os
import subprocess
import sys

def windows_peak(proc):
    """Peak resident set of a completed native child, in KiB (diagnostic)."""
    if os.name != "nt":
        return None
    import ctypes as C
    from ctypes import wintypes as W
    class Counters(C.Structure):
        _fields_ = [("cb", W.DWORD), ("page_fault_count", W.DWORD)] + [
            (key, C.c_size_t) for key in (
                "peak_rss", "rss", "quota_peak_paged", "quota_paged",
                "quota_peak_nonpaged", "quota_nonpaged", "pagefile_usage",
                "peak_pagefile_usage",
            )
        ]
    counters = Counters()
    counters.cb = C.sizeof(counters)
    get_info = C.WinDLL("psapi").GetProcessMemoryInfo
    get_info.argtypes = (W.HANDLE, C.POINTER(Counters), W.DWORD)
    get_info.restype = W.BOOL
    if not get_info(W.HANDLE(int(proc._handle)), C.byref(counters), counters.cb):
        raise OSError("GetProcessMemoryInfo failed")
    return counters.peak_rss // 1024

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CRT = HERE.parent / "K28CRT"
BOUND = HERE.parent / "K28TightBound"
# Git locks the tools. Arithmetic validators below lock the actual inputs.
DIM = 15746
DROPS = (0, 5, 11, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33)
PY = (sys.executable, "-B")


def utc():
    return datetime.now(timezone.utc).isoformat(timespec="milliseconds")


def digest(path):
    result = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            result.update(block)
    return result.hexdigest()


def report_digests(paths):
    result = {path: digest(path) for path in paths}
    for path, sha in result.items():
        print(f'SHA256={sha} FILE={path}', flush=True)
    return result


def core_dimensions(path):
    from source_matrix import sparse
    stream = sparse(Path(path))
    rows, cols = next(stream)
    nnz = sum(len(row) for row in stream)
    if (rows, cols, nnz) != (DIM, DIM, 11987260):
        raise ValueError('wrong reduced core dimensions or nonzero count')
    print(f"CORE_CHECKED={DIM}x{DIM} NNZ={nnz}")

def run(*args, stdout=None):
    command = [str(arg) for arg in args]
    print(f"START_UTC={utc()} RUN={subprocess.list2cmdline(command)}", flush=True)
    with subprocess.Popen(command, cwd=ROOT, stdin=subprocess.DEVNULL, stdout=stdout) as proc:
        rc = proc.wait()
        peak = windows_peak(proc)
    print(f"END_UTC={utc()} RC={rc} DIRECT_CHILD_RSS_KIB={peak}", flush=True)
    if rc:
        raise subprocess.CalledProcessError(rc, command)


def local(path):
    resolved = path.resolve()
    if str(resolved).startswith("\\\\"):
        raise ValueError(f"resolved path is not local: {path}")
    return resolved


INPUT_NAMES = ('v2minor.ids', 'v2minor.pivots', 'inact64.ops', 'dixon-extra4-full.cert')


def prepare(inputs, out):
    cxx = which("clang++")
    lake = which("lake")
    if cxx is None or lake is None:
        raise FileNotFoundError("native clang++ and pinned lake are required")
    print(f"PYTHON={sys.executable} VERSION={sys.version}", flush=True)
    run(cxx, "--version")
    run(lake, "env", "lean", "--version")

    actual = out / "actual.sparse"
    decoded = out / "decoded.sparse"
    # Accept the installed Lean dependencies; never fan out a cold Lake build
    # from inside arithmetic replay. The independent decoder checks the bytes
    # semantically, entry by entry, against the current source literals.
    run(lake, "env", "lean", "-j1", "--run", HERE / "ExportSigned.lean", actual)
    run(*PY, HERE / "source_matrix.py", "export", ROOT, decoded)
    run(*PY, HERE / "source_matrix.py", "compare", actual, decoded)


    frame = out / "drop.frame"
    with frame.open("xb") as target:
        # Windows stdout normally emits CRLF; the frame hash is of LF data.
        run(*PY, "-c",
            "import runpy,sys; sys.stdout.reconfigure(newline='\\n'); "
            "sys.path.insert(0,sys.argv[1]); script=sys.argv.pop(1)+'/gf2_frame.py'; "
            "sys.argv[0]=script; runpy.run_path(script,run_name='__main__')",
            HERE, ROOT, "--krylov-drop", stdout=target)

    run(*PY, HERE / "verify_mod_two.py", actual, frame, "--drop", *DROPS)

    rows, ops, cert = (inputs / name for name in
                      ("v2minor.ids", "inact64.ops", "dixon-extra4-full.cert"))
    run(*PY, CRT / "GlobalWitness.py", "--verify", "--matrix", actual,
        "--rows", rows, "--ops", ops, "--cert", cert)
    minor = out / "minor.sparse"
    run(*PY, HERE / "SelectRows.py", actual, minor, rows, "--replay")

    reducer = out / "sparse-unit.exe"
    run(cxx, "-O3", "-std=c++17", HERE / "SparseUnitReduce.cpp", "-o", reducer)
    raw, core = out / "core.raw", out / "core.sparse"
    run(reducer, minor, "--replay", inputs / "v2minor.pivots", "--core", raw)
    with raw.open("rb") as source, core.open("xb") as target:
        for line in source:
            target.write(line.replace(b"\r\n", b"\n"))
    core_dimensions(core)
    return core, cert


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path, help="authenticated minor, pivots and row-4 witness")
    parser.add_argument("output", type=Path, help="new private output directory")
    parser.add_argument("--skip-bound", action="store_true", help="only authenticate exact inputs")
    args = parser.parse_args()
    if os.name != "nt":
        parser.error("use a native Windows interpreter")
    inputs, out = local(args.inputs), local(args.output)
    if not out.is_relative_to(ROOT / '.scratch'):
        parser.error("use a fresh output under the repository's ignored `.scratch/`")
    input_hashes = report_digests(local(inputs / name) for name in INPUT_NAMES)
    out.mkdir(parents=True)
    print(f"WORKDIR={out}", flush=True)
    os.environ['LEAN_NUM_THREADS'] = '1'
    run(*PY, HERE / 'source_matrix.py', 'self-test')
    run(*PY, HERE / 'verify_mod_two.py', '--self-test')
    core, cert = prepare(inputs, out)
    checked_hashes = report_digests(out / name for name in
                                   ('actual.sparse', 'drop.frame', 'minor.sparse', 'core.sparse'))
    complete = not args.skip_bound
    if complete:
        julia = which('julia')
        if julia is None:
            raise FileNotFoundError('native Julia with ILP64 OpenBLAS is required')
        os.environ['JULIA_NUM_THREADS'] = '1'
        os.environ.setdefault('K28_BLAS_THREADS', '4')
        run(julia, '--startup-file=no', '--math-mode=ieee',
            BOUND / 'ExactProducts.jl', core, cert)
    if any(digest(path) != sha for path, sha in (input_hashes | checked_hashes).items()):
        raise ValueError('certificate inputs changed during replay')
    if complete:
        # B is nonsingular, the primitive row has exact order d modulo B,
        # and [V:R] divides the resulting augmented index < 2^21. The checked
        # independent parity vectors force 2^20 | [V:R]. Equality makes the
        # binary reduction an isomorphism; no mod-four or CRT input is needed.
        print('EXTERNAL_MATRIX_CERTIFICATE rank_Q=92638 finite=true index=1048576')
        print('EXTERNAL_PRESENTATION invariant_factors=2^20 elementary=true odd_primary=trivial')
    else:
        print('INDEX_NOT_CHECKED: determinant bound skipped')
    print('LEAN_NUMERICAL_INTEGRATION=NOT_CHECKED_BY_THIS_STEP')
    print('GLOBAL_CLASS_NUMBER=NOT_CHECKED_BY_THIS_STEP', flush=True)


if __name__ == "__main__":
    main()
