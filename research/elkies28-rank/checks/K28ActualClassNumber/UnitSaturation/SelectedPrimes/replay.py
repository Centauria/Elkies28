"""Certify unit-index exclusions at 17 and 23, retaining the prior smaller primes.

This uses the existing full raw-unit replay and independently checked higher-q
receipt implementation.  q=1003806481 proved nonpowers for 17 and 23; an
additional trial at 19 was deliberately NOT successful and is not used.
No BNF, unit index assumption, class-number assumption, or BASH is needed.
"""
from __future__ import annotations
import argparse
from datetime import datetime, timezone
import importlib.util
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[6]
HERE = Path(__file__).resolve().parent
BASE = HERE.parent
PYTHON = Path(getattr(sys, "_base_executable", sys.executable)).resolve(strict=True)


def main():
    if sys.version_info[:2] != (3, 12) or sys.flags.optimize:
        raise RuntimeError("required: unoptimized CPython 3.12")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, required=True,
                        help="directory containing the five original unit files")
    parser.add_argument("--row3-certificate", type=Path, required=True)
    parser.add_argument("--gp", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--verified-weights-dir", type=Path,
                        help="explicit named, separately checked cache; otherwise rebuild from the actual matrix")
    args = parser.parse_args()
    assert sys.version_info[:2] == (3, 12)
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    spec = importlib.util.spec_from_file_location("k28_unit_base_replay", BASE / "replay.py")
    assert spec is not None and spec.loader is not None
    base = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(base)
    start = datetime.now(timezone.utc).isoformat()
    print("SELECTED_INDEX_PRIMES_START_UTC", start, flush=True)
    print("PYTHON", sys.version, "EXECUTABLE", PYTHON, flush=True)
    print("SCOPE exclude 17 and 23; retain 2,3,5,7,11,13; 19 is NOT claimed", flush=True)
    command = [str(PYTHON), "-B", str(BASE / "replay.py"),
               "--data", str(args.data.resolve(strict=True)),
               "--row3-certificate", str(args.row3_certificate.resolve(strict=True)),
               "--gp", str(args.gp.resolve(strict=True)),
               "--output", str(out / "raw-and-first-higher"),
               "--higher-q", "1003242241", "--higher-primes", "5,7,11,13"]
    if args.verified_weights_dir is not None:
        source = args.verified_weights_dir.resolve(strict=True)
        print("EXPLICIT_WEIGHT_CACHE", source, "matrix regeneration skipped", flush=True)
        command += ["--verified-weights-dir", str(source)]
    else:
        print("UNCACHED_WEIGHT_REBUILD actual_signed_FullData_A", flush=True)
    base.invoke(command, out / "00-base-30030.txt")
    command = [str(PYTHON), "-B", str(BASE / "residue_saturation.py"), "1003806481",
               "--raw-input", str(args.data / "RelationInput.txt"),
               "--weights", str(out / "raw-and-first-higher/raw/pilot-support.txt"),
               "--gp-weights", str(out / "raw-and-first-higher/raw/valuation-auth"),
               "--saturation-primes", "17,23"]
    base.invoke(command, out / "01-residue-17-23.txt")
    base.invoke([str(PYTHON), "-B", str(BASE / "check_higher_q_receipt.py"),
                 str(out / "01-residue-17-23.txt"),
                 str(out / "raw-and-first-higher/06-residue.txt")],
                out / "02-check-17-23.txt")
    base.invoke([str(PYTHON), "-B", str(HERE / "merge_receipts.py"),
                 str(out / "raw-and-first-higher/09-higher-independent-check.txt"),
                 str(out / "02-check-17-23.txt")], out / "03-combine.txt")
    print("SELECTED_INDEX_PRIMES_COPRIMALITY gcd(I,11741730)=1", flush=True)
    print("RADICAL_FACTORIZATION 2*3*5*7*11*13*17*23", flush=True)
    print("NOT_YET 19_or_other_primary_saturation exact_unit_index regulator actual_classNumber", flush=True)
    print("SELECTED_INDEX_PRIMES_END_UTC", datetime.now(timezone.utc).isoformat(), "COMPLETE=True", flush=True)


if __name__ == "__main__":
    main()
