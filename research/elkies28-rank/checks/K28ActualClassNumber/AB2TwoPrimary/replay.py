#!/usr/bin/env python3
"""Bounded native replay of the conditional AB2 two-primary component."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[5]
HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DECLS = {
    "K28FiniteTwoPrimarySurjection": ["twoPrimaryMap", "twoPrimaryMap_surjective"],
    "K28AB2TwoPrimary": [
        "fullRelations_le_ker_of_raw_relations", "presentedToOrdinary",
        "presentedToOrdinary_surjective", "ordinaryTwoPrimaryMap",
        "ordinaryTwoPrimaryMap_surjective", "presented_twoPrimary_exp_two",
        "ordinary_twoPrimary_exp_two", "ordinary_twoPrimary_card",
        "ordinary_twoPrimary_equiv",
    ],
}
OLD = Path(".scratch/k28-odd-primary-index/literal-fresh-20261211-021215-611/build")
AUX = Path(".scratch/k28-odd-primary-index/four-assembly-20261211-014326-441/split")


def main() -> int:
    if os.name != "nt":
        raise SystemExit("this bounded replay currently requires native Windows")
    if sys.version_info[:2] != (3, 12) or sys.flags.optimize:
        raise SystemExit("unoptimized native Python 3.12 is required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    build = out / "build"
    build.mkdir()
    old = (ROOT / OLD).resolve(strict=True)
    aux = (ROOT / AUX).resolve(strict=True)
    for relative in ("K28ActualModFourMath.olean", "K28ActualOddPrimary.olean"):
        if not (old / relative).is_file():
            raise SystemExit(f"missing explicitly accepted cache input: {old / relative}")
    lean = shutil.which("lean")
    lake = shutil.which("lake")
    if not lean or not lake:
        raise SystemExit("pinned lean and lake must be on PATH")
    query = ([lake, "env", "pwsh", "-NoProfile", "-Command",
              "Write-Output $env:LEAN_PATH"] if os.name == "nt" else
             [lake, "env", "printenv", "LEAN_PATH"])
    base = subprocess.check_output(query, cwd=ROOT, text=True).strip()
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", LEAN_NUM_THREADS="1",
               LEAN_MEMORY_LIMIT="14000")
    env.pop("PYTHONOPTIMIZE", None)
    env["LEAN_PATH"] = os.pathsep.join([str(build), str(old), str(aux), base])

    def run(name: str, module: str, memory: int) -> bool:
        started = datetime.now(timezone.utc)
        lean_log = out / f"{name}.lean.log"
        command = [
            sys.executable, "-B", str(HERE / "RunLimited.py"),
            "--limit-mib", str(memory), "--cpu-rate", "20", "--log", str(lean_log),
            "--", lean, "-j1", "-s65536", "-M14000", "--root", str(ROOT / "proof"),
            "-o", str(build / f"{module}.olean"), str(ROOT / "proof" / f"{module}.lean"),
        ]
        with (out / f"{name}.stdout.txt").open("x", encoding="utf-8") as stdout, \
                (out / f"{name}.stderr.txt").open("x", encoding="utf-8") as stderr:
            result = subprocess.run(command, cwd=ROOT, env=env, stdout=stdout, stderr=stderr)
        ended = datetime.now(timezone.utc)
        (out / f"{name}.receipt.txt").write_text(
            f"COMMAND={command}\nUTC_START={started.isoformat()}\nUTC_END={ended.isoformat()}\n"
            f"RETURN_CODE={result.returncode}\nPYTHON={sys.version}\n"
            "CACHE=fresh generic/AB1/AB2 source in private build; fixed local imports plus "
            "the explicitly named historical mod-four/literal caches\n"
            "RESOURCE_LIMIT=24/4 GiB Job Object, 20 percent whole-machine CPU hard cap, "
            "below-normal priority, LEAN_NUM_THREADS=1, lean -j1\n", encoding="utf-8")
        print(f"{name}: RETURN_CODE={result.returncode} UTC_START={started.isoformat()} "
              f"UTC_END={ended.isoformat()}", flush=True)
        text = lean_log.read_text(encoding="utf-8") if lean_log.exists() else ""
        if result.returncode or "sorryAx" in text or "error:" in text:
            print(f"Failure logs retained privately in {out}")
            return False
        return True

    if not run("generic", "K28FiniteTwoPrimarySurjection", 4096):
        return 1
    if not run("ab1", "K28AB1Final", 24576):
        return 1
    if not run("ab2", "K28AB2TwoPrimary", 24576):
        return 1

    audit = out / "Audit.lean"
    lines = ["import K28AB2TwoPrimary", "import K28Audit.AxiomCheck"]
    for module, names in DECLS.items():
        lines.append(f"open Elkies28.{module}")
        for name in names:
            lines.extend([f"#print sig {name}", f"#print axioms {name}",
                          f"assert_axioms_only {name}"])
    audit.write_text("\n".join(lines) + "\n", encoding="utf-8")
    started = datetime.now(timezone.utc)
    command = [sys.executable, "-B", str(HERE / "RunLimited.py"), "--limit-mib", "24576",
               "--cpu-rate", "20", "--log", str(out / "audit.lean.log"), "--", lean,
               "-j1", "-s65536", "-M14000", str(audit)]
    with (out / "audit.stdout.txt").open("x", encoding="utf-8") as stdout, \
            (out / "audit.stderr.txt").open("x", encoding="utf-8") as stderr:
        result = subprocess.run(command, cwd=ROOT, env=env, stdout=stdout, stderr=stderr)
    ended = datetime.now(timezone.utc)
    (out / "audit.receipt.txt").write_text(
        f"COMMAND={command}\nUTC_START={started.isoformat()}\nUTC_END={ended.isoformat()}\n"
        f"RETURN_CODE={result.returncode}\n", encoding="utf-8")
    print(f"audit: RETURN_CODE={result.returncode} UTC_START={started.isoformat()} "
          f"UTC_END={ended.isoformat()}", flush=True)
    if result.returncode:
        return 1
    text = (out / "audit.lean.log").read_text(encoding="utf-8")
    expected = {f"Elkies28.{module}.{name}" for module, names in DECLS.items() for name in names}
    found = set(re.findall(
        r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", text))
    names = {name for name, _ in found}
    if names != expected:
        print(f"RAW_AXIOM_SET_MISMATCH missing={sorted(expected-names)} extra={sorted(names-expected)}")
        return 1
    for name, body in found:
        used = {item.strip() for item in (body or "").split(",") if item.strip()}
        if not used <= ALLOWED:
            print(f"REJECTED_AXIOMS {name}: {sorted(used-ALLOWED)}")
            return 1
    print(f"RAW_AXIOMS_OK: {len(expected)} public declarations; allowed axioms only")
    print("BOUNDARY: actual ordinary two-primary structure requires exactly the original hrows/hpi")
    print("NOT_YET: hrows/hpi producers, exact class number, numerical global index/odd-primary presentation")
    print(f"Private logs and receipts: {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
