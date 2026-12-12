"""Direct standard CPython 3.12 source elaboration and audit of the residue/unit interfaces.

This is a focused Lean component, not a numeric class-number or unit-index
computation.  Every new output directory is caller-selected and private.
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
MODULES = ("K28DatumRawResidue", "K28UnitSquareCover",
           "K28RealUnitSquareCover", "K28ConcreteUnitSquareCover")
sys.dont_write_bytecode = True

if sys.version_info[:2] != (3, 12):
    raise RuntimeError("Standard CPython 3.12 is required")


def utc() -> str:
    return dt.datetime.now(dt.timezone.utc).isoformat()


def declarations(path: Path) -> list[str]:
    """Include declarations in nested namespace prefixes, not just file text."""
    stack: list[str] = []
    names: list[str] = []
    declaration = re.compile(
        r"^\s*(?:@\[[^\]]+\]\s*)?"
        r"(?:private\s+|protected\s+|noncomputable\s+)*"
        r"(?:lemma|theorem|def|abbrev)\s+([^\s({\[:]+)")
    for line in path.read_text(encoding="utf-8").splitlines():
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
            continue  # Lean hashes private names; they are not public declarations.
        match = declaration.match(line)
        if match and match.group(1) not in {"end", "where"}:
            names.append(".".join(stack + [match.group(1)]))
    forbidden = re.compile(
        r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*"
        r"(?:sorry|admit|native_decide|opaque|unsafe|axiom|implemented_by)\b")
    assert not any(forbidden.search(line) for line in path.read_text(encoding="utf-8").splitlines()), path
    assert names, path
    assert len(names) == len(set(names)), (path, names)
    return names


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--lake-root", type=Path,
                        help="existing validated imported Lean library; never used instead of compiling the four new modules")
    args = parser.parse_args()
    out = args.output.resolve()
    if out.exists():
        raise RuntimeError("a fresh output directory is required")
    build = out / "build"
    build.mkdir(parents=True)
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", LEAN_NUM_THREADS="1")
    env.pop("PYTHONOPTIMIZE", None)
    lake_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT,
                                       text=True, encoding="utf-8").strip()
    if args.lake_root:
        candidate = args.lake_root.resolve(strict=True)
        lake_path = os.pathsep.join((str(candidate), lake_path))
    env["LEAN_PATH"] = str(build) + os.pathsep + lake_path
    public: dict[str, list[str]] = {}
    records: list[dict[str, object]] = []
    for module in MODULES:
        source = ROOT / "proof" / (module + ".lean")
        names = declarations(source)
        public[module] = names
        target = build / (module + ".olean")
        command = ["lake", "env", "lean", "-j1", "-M14000", "-s65536", "-o", str(target), str(source)]
        started = utc()
        proc = subprocess.run(command, cwd=ROOT, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        (out / (module + ".stdout.txt")).write_bytes(proc.stdout)
        (out / (module + ".stderr.txt")).write_bytes(proc.stderr)
        records.append({"module": module, "command": command, "returncode": proc.returncode,
                        "started_utc": started, "finished_utc": utc(),
                        "declarations": names})
        if proc.returncode != 0 or not target.is_file() or target.stat().st_size == 0:
            (out / "process-records.json").write_text(json.dumps(records, indent=2), encoding="utf-8")
            raise RuntimeError(f"fresh elaboration failed for {module}")
    (out / "source-declarations.json").write_text(json.dumps(public, indent=2), encoding="utf-8")
    imported = "\n".join("import " + module for module in MODULES)
    all_names = [name for module in MODULES for name in public[module]]
    block = "\n\n".join(f"#print sig {name}\n#print axioms {name}" for name in all_names)
    audit = out / "Audit.lean"
    audit.write_text(imported + "\nimport K28Audit.AxiomCheck\n\n" + block +
                     "\n\nassert_axioms_only\n  " + "\n  ".join(all_names) + "\n", encoding="utf-8")
    started = utc()
    command = ["lake", "env", "lean", "-j1", "-M14000", "-s65536", str(audit)]
    proc = subprocess.run(command, cwd=ROOT, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    (out / "Audit.stdout.txt").write_bytes(proc.stdout)
    (out / "Audit.stderr.txt").write_bytes(proc.stderr)
    records.append({"command": command, "started_utc": started, "finished_utc": utc(),
                    "returncode": proc.returncode, "output": "Audit.stdout.txt"})
    (out / "process-records.json").write_text(json.dumps(records, indent=2), encoding="utf-8")
    if proc.returncode != 0:
        raise RuntimeError("source-derived signature or axiom audit failed")
    text = proc.stdout.decode("utf-8")
    assert "sorry" not in text.lower(), text
    assert "assert_axioms_only failure" not in text, text
    started = utc()
    command = ["lake", "build", *MODULES]
    proc = subprocess.run(command, cwd=ROOT, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    (out / "Lake.stdout.txt").write_bytes(proc.stdout)
    (out / "Lake.stderr.txt").write_bytes(proc.stderr)
    records.append({"command": command, "started_utc": started, "finished_utc": utc(),
                    "returncode": proc.returncode, "output": "Lake.stdout.txt",
                    "note": "ordinary Lake build after source elaboration; dependency jobs may be cached"})
    (out / "process-records.json").write_text(json.dumps(records, indent=2), encoding="utf-8")
    if proc.returncode != 0:
        raise RuntimeError("focused Lake consumer build failed")
    result = {"returncode": 0, "output": str(out),
              "counts": {module: len(names) for module, names in public.items()},
              "fresh_module_objects": [str(build / (module + ".olean")) for module in MODULES],
              "axioms_allowed": ["propext", "Classical.choice", "Quot.sound"],
              "not_yet": ["literal u3/u4 ring-unit objects and freeUnitSquareClassSpan",
                          "actual unit index/regulator", "actual ordinary classNumber",
                          "numerical global-index integration in Lean", "hrows/hpi and final kernel equality"],
              "lake_dependency_cache_boundary": True}
    (out / "RESULT.json").write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
