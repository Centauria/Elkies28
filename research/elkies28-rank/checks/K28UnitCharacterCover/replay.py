"""Elaborate and audit the joint residue-character cover using CPython 3.12.

This checks the conditional Lean component, not actual K28 class-number data.
All generated receipts and objects stay in the caller-selected new directory.
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
MODULE = "K28UnitCharacterCover"
CONSUMERS = ("K28ClassTwoTorsionCharacters", "K28LocalResidueCharacter", MODULE)
sys.dont_write_bytecode = True

if sys.version_info[:2] != (3, 12):
    raise RuntimeError("Standard CPython 3.12 is required")


def utc() -> str:
    return dt.datetime.now(dt.timezone.utc).isoformat()


def public_declarations(path: Path) -> list[str]:
    stack: list[str] = []
    names: list[str] = []
    declaration = re.compile(
        r"^\s*(?:@\[[^\]]+\]\s*)?"
        r"(?:private\s+|protected\s+|noncomputable\s+|local\s+)*"
        r"(?:lemma|theorem|def|abbrev|structure|instance)\s+([^\s({\[:]+)")
    lines = path.read_text(encoding="utf-8").splitlines()
    forbidden = re.compile(
        r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*"
        r"(?:sorry|admit|native_decide|opaque|unsafe|axiom|implemented_by)\b")
    assert not any(forbidden.search(line) for line in lines), path
    for line in lines:
        namespace = re.match(r"^\s*namespace\s+([^\s]+)\s*$", line)
        if namespace:
            stack.extend(namespace.group(1).split("."))
            continue
        closing = re.match(r"^\s*end(?:\s+([^\s]+))?\s*(?:--.*)?$", line)
        if closing:
            closing_name = closing.group(1)
            if closing_name and ".".join(stack) == closing_name:
                stack.clear()
            elif stack:
                stack.pop()
            continue
        if re.match(r"^\s*(?:@\[[^\]]+\]\s*)?private\b", line):
            continue
        match = declaration.match(line)
        if match and match.group(1) not in {"end", "where"}:
            names.append(".".join(stack + [match.group(1)]))
    assert names and len(names) == len(set(names)), (path, names)
    return names


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    out = args.output.resolve()
    if out.exists():
        raise RuntimeError("a fresh output directory is required")
    build = out / "build"
    build.mkdir(parents=True)
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", LEAN_NUM_THREADS="1")
    env.pop("PYTHONOPTIMIZE", None)
    lake_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT,
        text=True, encoding="utf-8").strip()
    env["LEAN_PATH"] = str(build) + os.pathsep + lake_path
    names = public_declarations(ROOT / "proof" / (MODULE + ".lean"))
    target = build / (MODULE + ".olean")
    records = []
    started = utc()
    command = ["lake", "env", "lean", "-j1", "-M14000", "-s65536",
               "-o", str(target), str(ROOT / "proof" / (MODULE + ".lean"))]
    proc = subprocess.run(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE)
    (out / "source.stdout.txt").write_bytes(proc.stdout)
    (out / "source.stderr.txt").write_bytes(proc.stderr)
    record = {"module": MODULE, "command": command, "returncode": proc.returncode,
              "started_utc": started, "finished_utc": utc(), "declarations": names}
    records.append(record)
    (out / "source-records.json").write_text(json.dumps(records, indent=2), encoding="utf-8")
    if proc.returncode or not target.is_file() or target.stat().st_size == 0:
        raise RuntimeError("fresh elaboration failed; see source receipts")
    audit = out / "Audit.lean"
    block = "\n\n".join(f"#print sig {n}\n#print axioms {n}" for n in names)
    audit.write_text("import " + MODULE + "\nimport K28Audit.AxiomCheck\n\n" + block +
                     "\n\nassert_axioms_only\n  " + "\n  ".join(names) + "\n",
                     encoding="utf-8")
    started = utc()
    command = ["lake", "env", "lean", "-j1", "-M14000", "-s65536", str(audit)]
    proc = subprocess.run(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE)
    (out / "Audit.stdout.txt").write_bytes(proc.stdout)
    (out / "Audit.stderr.txt").write_bytes(proc.stderr)
    records.append({"command": command, "returncode": proc.returncode,
                    "started_utc": started, "finished_utc": utc(), "stage": "axiom-audit"})
    if proc.returncode:
        raise RuntimeError("signature or axiom audit failed; see Audit receipts")
    text = proc.stdout.decode("utf-8")
    assert "assert_axioms_only failure" not in text, text
    assert "sorry" not in text.lower(), text
    started = utc()
    command = ["lake", "build", *CONSUMERS]
    proc = subprocess.run(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE)
    (out / "Lake.stdout.txt").write_bytes(proc.stdout)
    (out / "Lake.stderr.txt").write_bytes(proc.stderr)
    records.append({"command": command, "returncode": proc.returncode,
                    "started_utc": started, "finished_utc": utc(), "stage": "focused-build",
                    "cache_boundary": "fixed imported dependencies may come from Lake cache"})
    (out / "process-records.json").write_text(json.dumps(records, indent=2), encoding="utf-8")
    if proc.returncode:
        raise RuntimeError("focused consumer build failed; see Lake receipts")
    print("JOINT_UNIT_CHARACTER_COVER_REPLAY_OK", len(names), "named declarations")
    print("Axioms audited with assert_axioms_only: propext, Classical.choice, Quot.sound")
    print("Focused consumer build:", ", ".join(CONSUMERS))
    print("NOT_YET concrete K28 joint image cover and character/separation inputs")
    print("NOT_YET actual classNumber, numerical global index, and the hrows/hpi kernel connector")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
