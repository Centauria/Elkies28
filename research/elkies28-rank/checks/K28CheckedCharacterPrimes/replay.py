#!/usr/bin/env python3
"""Replay the 36 checked character datums with CPython 3.12 and lake env lean."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
from pathlib import Path
import platform
import re
import subprocess
import sys
import time

EXPECTED_DATUMS = 36
EXPECTED_PRIMES = 12
DATA_NAMES = tuple(f"checkedCharacter{n:03d}" for n in range(EXPECTED_DATUMS))
OTHER_NAMES = ("asPrimeLocalCharacter", "integralUnitEval_asPrimeLocalCharacter",
               "asPrimeLocalCharacter_prime")
PUBLIC_NAMES = DATA_NAMES + OTHER_NAMES
ALLOWED_AXIOMS = ("propext", "Classical.choice", "Quot.sound")


def run(command: list[str], root: Path):
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "K28ActualClassNumber/UnitSaturation"))
    from replay import windows_peak_mib
    print(f"START_UTC={datetime.now(timezone.utc).isoformat()} COMMAND {' '.join(command)}", flush=True)
    started = time.perf_counter()
    with subprocess.Popen(
        command, cwd=root, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="strict",
        shell=False,
    ) as process:
        stdout, _ = process.communicate()
        peak = windows_peak_mib(process)
        code = process.returncode
    elapsed = time.perf_counter() - started
    print(stdout, end="" if stdout.endswith("\n") else "\n")
    print(f"END_UTC={datetime.now(timezone.utc).isoformat()} RETURN_CODE={code} DIRECT_CHILD_PEAK_RSS_MIB={peak}")
    if code != 0:
        raise RuntimeError(f"command failed with exit code {code}: {command}")
    return stdout, elapsed, peak


def static_audit(source: Path):
    text = source.read_text(encoding="utf-8")
    for forbidden in ("sorry", "admit", "native_decide", "opaque", "unsafe"):
        assert not re.search(rf"\b{forbidden}\b", text), forbidden
    assert not re.search(r"(?m)^\s*(?:axiom|#assert_axioms_only)\b", text)
    assert len(re.findall(r"(?m)^def checkedCharacter\d{3} : Datum :=$", text)) == EXPECTED_DATUMS
    assert len(re.findall(r"(?m)^private theorem checkedPrime\d+ : Nat.Prime \d+ := by norm_num$", text)) == EXPECTED_PRIMES
    assert len(re.findall(r"(?m)^private theorem checkedExponent\d+ :$", text)) == EXPECTED_PRIMES
    for directive in ("#print sig", "#print axioms", "assert_axioms_only"):
        for name in PUBLIC_NAMES:
            assert len(re.findall(rf"(?m)^{re.escape(directive)} {name}$", text)) == 1, (directive, name)
    print(f"STATIC_AUDIT_OK datums={EXPECTED_DATUMS} primes={EXPECTED_PRIMES} "
          f"public_declarations={len(PUBLIC_NAMES)} assert_without_hash=True")


def lean_audit(output: str):
    namespace = "Elkies28.K28CheckedCharacterPrimes"
    expected = {f"{namespace}.{name}" for name in PUBLIC_NAMES}
    signatures = re.findall(
        r"(?m)^(?:@\[[^\n]+\] )?(?:def|theorem) "
        r"(Elkies28\.K28CheckedCharacterPrimes\.[^ :]+)", output)
    assert len(signatures) == len(PUBLIC_NAMES), len(signatures)
    assert set(signatures) == expected
    depends = re.findall(r"(?m)^'([^']+)' depends on axioms: \[(.*?)\]", output, flags=re.DOTALL)
    assert len(depends) == len(PUBLIC_NAMES), len(depends)
    assert {name for name, _ in depends} == expected
    for name, axiom_text in depends:
        actual = tuple(part.strip() for part in axiom_text.split(","))
        assert actual == ALLOWED_AXIOMS, (name, actual)
    oks = re.findall(r"(?m)^axioms ok: ([^ \r\n]+) uses", output)
    assert len(oks) == len(PUBLIC_NAMES), len(oks)
    assert set(oks) == expected
    for name in DATA_NAMES:
        assert f"def {namespace}.{name} : Datum\n" in output
    print(f"LEAN_AUDIT_OK signatures={len(PUBLIC_NAMES)} raw_axiom_reports={len(depends)} "
          f"assert_axioms_only={len(oks)} allowed=[propext, Classical.choice, Quot.sound]")


def main():
    sys.stdout.reconfigure(encoding="utf-8", errors="strict")
    sys.stderr.reconfigure(encoding="utf-8", errors="strict")
    assert sys.flags.optimize == 0
    assert platform.python_implementation() == "CPython"
    assert sys.version_info[:2] == (3, 12), sys.version
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path)
    parser.add_argument("--output", type=Path, help="private directory for the fresh Lean object")
    args = parser.parse_args()
    root = (args.root if args.root is not None else Path(__file__).resolve().parents[4]).resolve(strict=True)
    output = (args.output if args.output is not None else root / ".scratch/k28-checked-character-replay").resolve()
    output.mkdir(parents=True, exist_ok=True)
    checks = root / "research/elkies28-rank/checks/K28CheckedCharacterPrimes"
    source = root / "proof/K28CheckedCharacterPrimes.lean"
    static_audit(source)
    total_started = time.perf_counter()
    _, generation_seconds, generation_peak = run([
        sys.executable, str(checks / "generate_datums.py"),
        "--root", str(root), "--output", str(source), "--check",
    ], root)
    lean_output, lean_seconds, lean_peak = run([
        "lake", "env", "lean", "-j1", "-o", str(output / "K28CheckedCharacterPrimes.olean"), str(source),
    ], root)
    lean_audit(lean_output)
    total_seconds = time.perf_counter() - total_started
    print("CACHE_BOUNDARY direct lake env lean elaborates this source against existing imported "
          "olean caches; it neither rebuilds dependencies nor checks lakefile module-glob membership")
    print(f"REPLAY_OK primes={EXPECTED_PRIMES} datums={EXPECTED_DATUMS} "
          f"public_declarations={len(PUBLIC_NAMES)} generation_seconds={generation_seconds:.6f} "
          f"lean_seconds={lean_seconds:.6f} total_seconds={total_seconds:.6f} "
          f"generation_peak_rss_mib={generation_peak} lean_peak_rss_mib={lean_peak}")


if __name__ == "__main__":
    main()
