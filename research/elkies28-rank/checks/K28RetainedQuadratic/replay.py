#!/usr/bin/env python3
"""Single native-Python replay for the actual retained quadratic data."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
NAMESPACE = "Elkies28.K28RetainedQuadratic."
PUBLIC = [
    "retainedRaw", "retainedSlot", "retainedDatum", "retainedEta",
    "retainedMatrix", "retainedInverse", "retained_keep", "retained_rawPrime",
    "retained_ordinaryPrime", "retained_ordinaryClass", "retained_eta_coordinate",
    "retained_residue_nonzero", "retained_character_values", "retained_four",
    "retained_character_inverse", "retained_short_nonsquares",
]


def raw_axioms(text: str) -> dict[str, frozenset[str]]:
    """Parse actual #print axioms messages, including wrapped output."""
    found: dict[str, frozenset[str]] = {}
    pattern = re.compile(
        r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|"
        r"does not depend on any axioms)", re.DOTALL)
    for match in pattern.finditer(text):
        names = () if match.group(2) is None else match.group(2).replace("\n", " ").split(",")
        found[match.group(1)] = frozenset(x.strip() for x in names if x.strip())
    return found


def audit_direct_source(out: Path) -> None:
    text = (out / "direct-lean.stdout.txt").read_text(encoding="utf-8")
    found = raw_axioms(text)
    expected = {NAMESPACE + name for name in PUBLIC}
    if set(found) != expected:
        raise RuntimeError(f"axiom declaration mismatch: missing={expected-set(found)}, extra={set(found)-expected}")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    lines = []
    for name in PUBLIC:
        full = NAMESPACE + name
        if full not in text:
            raise RuntimeError(f"missing #print sig output for {full}")
        axioms = found[full]
        if not axioms <= allowed:
            raise RuntimeError(f"forbidden axioms for {full}: {sorted(axioms)}")
        lines.append(f"AXIOMS {full} = [{', '.join(sorted(axioms))}]")
    (out / "axiom-audit.txt").write_text("\n".join(lines) + "\nAXIOM_AUDIT_OK\n", encoding="utf-8")
    print("AXIOM_AUDIT_OK declarations=16 allowed={propext, Classical.choice, Quot.sound}")


def static_scan() -> None:
    source = (ROOT / "proof/K28RetainedQuadratic.lean").read_text(encoding="utf-8")
    forbidden = re.compile(
        r"(?m)^\s*(?:axiom|opaque|unsafe)\b|"
        r"\b(?:sorry|admit|native_decide|implemented_by)\b")
    match = forbidden.search(source)
    if match:
        raise RuntimeError(f"forbidden declaration/tactic token: {match.group(0)!r}")
    for name in PUBLIC:
        if not re.search(rf"(?m)^(?:def|theorem) {re.escape(name)}(?:\s|:)", source):
            raise RuntimeError(f"missing anchored public declaration: {name}")
    if "hrows" in source or "hpi" in source:
        raise RuntimeError("retained data must not assume ordinary exactness premises")
    print("STATIC_DECLARATION_SCAN_OK declarations=16")


def main() -> int:
    if sys.version_info[:2] != (3, 12) or sys.flags.optimize:
        raise SystemExit("unoptimized native Python 3.12 is required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="new private receipt directory")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    commands = [
        ("screen", [sys.executable, "-B", str(HERE / "screen_candidates.py"), "--check"]),
        ("verify", [sys.executable, "-B", str(HERE / "verify_candidates.py")]),
        ("generate", [sys.executable, "-B", str(HERE / "generate_lean.py"), "--check"]),
        ("lake-build", ["lake", "build", "K28RetainedQuadratic"]),
        ("direct-lean", ["lake", "env", "lean", "-j1", "proof/K28RetainedQuadratic.lean"]),
    ]
    for name, command in commands:
        started = datetime.now(timezone.utc)
        env = dict(os.environ)
        env.pop("PYTHONOPTIMIZE", None)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        with (out / f"{name}.stdout.txt").open("x", encoding="utf-8") as stdout, \
                (out / f"{name}.stderr.txt").open("x", encoding="utf-8") as stderr:
            result = subprocess.run(command, cwd=ROOT, env=env, stdout=stdout, stderr=stderr)
        ended = datetime.now(timezone.utc)
        (out / f"{name}.receipt.txt").write_text(
            f"COMMAND={command}\nUTC_START={started.isoformat()}\nUTC_END={ended.isoformat()}\n"
            f"RETURN_CODE={result.returncode}\nPYTHON={sys.version}\n"
            "CACHE=lake-build stdout distinguishes fresh Built/Replayed lines; "
            "direct-lean always elaborates the source against the built dependencies\n"
            "PEAK_RSS=not measured by this small bounded replay\n",
            encoding="utf-8")
        print(f"{name}: RETURN_CODE={result.returncode} "
              f"UTC_START={started.isoformat()} UTC_END={ended.isoformat()}")
        if result.returncode:
            for stream in ("stdout", "stderr"):
                data = (out / f"{name}.{stream}.txt").read_text(encoding="utf-8", errors="replace")
                if data:
                    print(f"--- {name}.{stream} tail ---\n{data[-6000:]}")
            return result.returncode
    audit_direct_source(out)
    static_scan()
    (out / "REPLAY_OK.txt").write_text(
        "RETAINED_QUADRATIC_REPLAY_OK\n"
        "This proves the stated 22 retained character rows, not class rank or allRows.\n",
        encoding="utf-8")
    print(f"RETAINED_QUADRATIC_REPLAY_OK receipts={out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
