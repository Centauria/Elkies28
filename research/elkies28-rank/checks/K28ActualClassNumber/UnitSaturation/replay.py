"""One full replay: current matrix -> raw units -> selected coprime unit indices.

Requires only CPython 3.12's standard library, the installed pinned Lean/Lake,
and a user-supplied native PARI/GP executable. No uv, Bash, PowerShell wrapper,
BNF candidate, ordinary generation assumption, or timeout is used.
"""
from __future__ import annotations

import argparse
import filecmp
import math
from datetime import datetime, timezone
import os
from pathlib import Path
import shutil
import subprocess
import sys
import traceback


PYTHON = Path(getattr(sys, "_base_executable", sys.executable)).resolve(strict=True)


def utc():
    return datetime.now(timezone.utc).isoformat()


def windows_peak_mib(process):
    """A process peak, not a physical-machine peak. Not portable to POSIX."""
    if os.name != "nt":
        return None
    import ctypes
    from ctypes import wintypes

    # Use the layout documented by PROCESS_MEMORY_COUNTERS.
    class Memory(ctypes.Structure):
        _fields_ = [("cb", wintypes.DWORD),
                    ("PageFaultCount", wintypes.DWORD),
                    ("PeakWorkingSetSize", ctypes.c_size_t),
                    ("WorkingSetSize", ctypes.c_size_t),
                    ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
                    ("QuotaPagedPoolUsage", ctypes.c_size_t),
                    ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
                    ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
                    ("PagefileUsage", ctypes.c_size_t),
                    ("PeakPagefileUsage", ctypes.c_size_t)]
    memory = Memory()
    memory.cb = ctypes.sizeof(Memory)
    if not ctypes.windll.psapi.GetProcessMemoryInfo(process._handle, ctypes.byref(memory), memory.cb):
        return None
    return memory.PeakWorkingSetSize / (1024 * 1024)


def invoke(command, receipt, *, cwd=None, env=None):
    if cwd is not None:
        cwd = cwd.resolve(strict=True)
    print(f"START_UTC={utc()} COMMAND={subprocess.list2cmdline([str(x) for x in command])}", flush=True)
    environment = dict(os.environ if env is None else env)
    # Certificate assertions must not disappear under the caller's PYTHONOPTIMIZE.
    environment.pop("PYTHONOPTIMIZE", None)
    with (receipt.parent / (receipt.name + ".stderr.txt")).open("xb") as errors, receipt.open("xb") as output:
        with subprocess.Popen([str(x) for x in command], cwd=cwd or ROOT,
                              stdin=subprocess.DEVNULL, stdout=output, stderr=errors,
                              env=environment) as process:
            print(f"CHILD_PID={process.pid}", flush=True)
            code = process.wait()
            peak = windows_peak_mib(process)
    print(f"END_UTC={utc()} RETURN_CODE={code} DIRECT_CHILD_PEAK_RSS_MIB={peak}", flush=True)
    err = (receipt.parent / (receipt.name + ".stderr.txt")).read_bytes()
    if err:
        print(err.decode("utf-8", errors="replace"), file=sys.stderr, flush=True)
        raise RuntimeError(f"nonempty child stderr: {receipt}.stderr.txt")
    if code:
        raise subprocess.CalledProcessError(code, command)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, required=True,
                        help="RelationInput.txt, RelationInteger.csr, v2minor.ids, inact64.ops, dixon-extra4-full.cert")
    parser.add_argument("--row3-certificate", type=Path, required=True,
                        help="the corresponding K28ROWORDER2 row-3 certificate")
    parser.add_argument("--gp", type=Path, required=True,
                        help="exact native PARI/GP 2.18.1 reviewed here; not a Python package")
    parser.add_argument("--output", type=Path,
                        help="new private output directory (default: a fresh one under .scratch)")
    parser.add_argument("--verified-weights-dir", type=Path,
                        help="read-only continuation from a separately authenticated rebuild_weights.py output; the default rebuilds them")
    parser.add_argument("--higher-q", type=int,
                        help="optional split prime for additional higher-prime nonpower checks, after the unchanged base-q proof")
    parser.add_argument("--higher-primes", default="5,7,11,13",
                        help="new primes at higher-q, all >=5; 2 and 3 are proved by the base-q proof")
    args = parser.parse_args()
    higher_primes = tuple(int(p) for p in args.higher_primes.split(",")) if args.higher_q is not None else ()
    if higher_primes:
        if (higher_primes != tuple(sorted(set(higher_primes))) or
                any(p < 5 for p in higher_primes)):
            parser.error("higher-primes must be sorted distinct primes >=5; base-q handles 2 and 3")
    data = args.data.resolve(strict=True)
    extra3 = args.row3_certificate.resolve(strict=True)
    gp = args.gp.resolve(strict=True)
    for name in ("RelationInput.txt", "RelationInteger.csr", "v2minor.ids", "inact64.ops", "dixon-extra4-full.cert"):
        if not (data / name).is_file():
            parser.error(str(data / name))
    out = args.output.resolve() if args.output else (ROOT / ".scratch" / ("unit-saturation-" + datetime.now(timezone.utc).strftime("%Y%m%d-%H%M%S-%f"))).resolve()
    out.mkdir(parents=True, exist_ok=False)
    invoke([PYTHON, "-B", "-c",
            "import sys; assert sys.flags.optimize == 0; "
            "print('VERIFIER_PYTHON_ASSERTIONS_ENABLED', sys.version)"],
           out / "00-verifier-environment.txt")
    print(f"REPLAY_ROOT={out.resolve()} PYTHON={sys.executable} CHILD_PYTHON={PYTHON} VERSION={sys.version}", flush=True)
    print(f"START_UTC={utc()} literal_raw_units_no_extra_denominator=True", flush=True)
    try:
        matrix = out / "actual.sparse"
        decoded = out / "decoded.sparse"
        export_source = ROOT / "research/elkies28-rank/checks/K28GlobalIndex"
        invoke([shutil.which("lake") or "lake", "env", "lean", "-j1", "--run",
                export_source / "ExportSigned.lean", matrix], out / "01-export.txt")
        invoke([PYTHON, "-B", export_source / "source_matrix.py", "export", ROOT, decoded], out / "02-decode.txt")
        invoke([PYTHON, "-B", export_source / "source_matrix.py", "compare", matrix, decoded], out / "03-matrix-compare.txt")
        raw = args.verified_weights_dir.resolve(strict=True) if args.verified_weights_dir else out / "raw"
        if args.verified_weights_dir:
            # Explicit cache boundary. This branch does NOT authenticate the
            # previous integer-column receipt or rerun it against the current
            # matrix: the caller must supply that separately verified corpus.
            # We byte-compare the raw numerator table below and freshly compare
            # every GP coefficient to this exact selected stream.
            if not filecmp.cmp(data / "RelationInput.txt", raw / "RelationInput.txt", shallow=False):
                raise RuntimeError("verified-weights raw numerator table differs from data input")
            print(f"VERIFIED_WEIGHTS_DIR_REUSE=True SOURCE={raw} PREVIOUS_INTEGER_CHECK_REQUIRED=True "
                  "CACHE_MATRIX_CERTIFICATION_NOT_REPLAYED=True", flush=True)
        else:
            print("VERIFIED_WEIGHTS_DIR_REUSE=False", flush=True)
            invoke([PYTHON, "-B", HERE / "rebuild_weights.py", data, matrix, out / "raw",
                    "--row3-certificate", extra3], out / "04-weights.txt")
            shutil.copyfile(data / "RelationInput.txt", out / "raw/RelationInput.txt")
        invoke([gp, "-q", "-f", "-s", "536870912", "--default", "parisizemax=1200000000",
                HERE / "certify_raw_units.gp"], out / "05-raw-units.txt", cwd=raw)
        raw_receipt = (out / "05-raw-units.txt").read_text(encoding="utf-8").splitlines()
        if any("***" in line for line in raw_receipt):
            raise RuntimeError("do not accept a PARI/GP error beside printed markers")
        if not any(line.startswith("WEIGHTED_RATIONAL_PRIME_NORM_BALANCES_ZERO ")
                   for line in raw_receipt):
            raise RuntimeError("missing explicit higher-residue-degree norm balance")
        for line in ("RAW_UNIT_INPUT_COUNTS 78261 78262 78263",
                     "ALL_PRIME_BRANCHES_COUNTED 119589 119589",
                     "RAW_ALL_BRANCH_UNIT_CERTIFICATION_COMPLETE 119589 119589",
                     "VERIFIED_PRINCIPAL_IDEALS_ARE_O_K_NO_OMITTED_F_TWO_COMPONENT"):
            if line not in raw_receipt:
                raise RuntimeError("incomplete exact unit receipt: " + line)
        invoke([PYTHON, "-B", HERE / "residue_saturation.py", "1000001137",
                "--raw-input", data / "RelationInput.txt",
                "--weights", raw / "pilot-support.txt",
                "--gp-weights", raw / "valuation-auth"], out / "06-residue.txt")
        invoke([PYTHON, "-B", HERE / "check_q_receipt.py", out / "06-residue.txt"], out / "07-independent-check.txt")
        radical = 6
        if args.higher_q is not None:
            invoke([PYTHON, "-B", HERE / "residue_saturation.py", str(args.higher_q),
                    "--raw-input", data / "RelationInput.txt",
                    "--weights", raw / "pilot-support.txt", "--gp-weights", raw / "valuation-auth",
                    "--saturation-primes", ",".join(str(p) for p in higher_primes)], out / "08-higher-residue.txt")
            # This checker first reverifies the completed base proof. It does
            # not infer rank or finiteness of I from the higher-only output.
            invoke([PYTHON, "-B", HERE / "check_higher_q_receipt.py",
                    out / "08-higher-residue.txt", out / "06-residue.txt"],
                   out / "09-higher-independent-check.txt")
            radical *= math.prod(higher_primes)
        if not out.is_relative_to(ROOT / ".scratch"):
            print("INPUT_COPY_DESTINATION_IS_NEW_BUT_OUTSIDE_REPOSITORY_SCRATCH", flush=True)
        print(f"RAW_UNITS_AND_SELECTED_COPRIME_UNIT_INDEX_REPLAY_OK gcd(I,{radical})=1", flush=True)
        print(f"RESULT unit lattice rank=2; its finite index I satisfies gcd(I,{radical})=1", flush=True)
        print("NOT_YET other-primary saturation exact unit index regulator classNumber ordinary generation", flush=True)
        print(f"END_UTC={utc()} COMPLETE=True", flush=True)
    except BaseException:
        print(f"END_UTC={utc()} COMPLETE=False", file=sys.stderr, flush=True)
        traceback.print_exc()
        raise


ROOT = Path(__file__).resolve().parents[5]
HERE = Path(__file__).resolve().parent


if __name__ == "__main__":
    main()
