"""Replay this component with ordinary Python 3.12, no packages or shell wrapper.

A fresh, non-existing output directory is mandatory.  Lean and Lake are the
actual native dependencies; imported dependencies use the pinned project cache.
The audit compiles the real public source (not an assumed `.olean`).  It then
runs the focused Lake target to check that the registered module is importable.
"""
from __future__ import annotations

import argparse
import datetime
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "research/elkies28-rank/checks/K28ActualClassNumber/UnitSaturation"))
from replay import invoke


def utc() -> str:
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    if sys.version_info[:2] != (3, 12) or sys.flags.optimize:
        raise RuntimeError("use unoptimized Python 3.12; certificate assertions must remain enabled")
    if args.output.exists():
        raise RuntimeError("choose a new output directory; existing outputs are never overwritten")
    output = args.output.resolve()
    output.mkdir(parents=True)
    source = (ROOT / "proof/K28ClassTwoTorsionBridge.lean").read_text(encoding="utf-8")
    if re.search(r"(?m)^[ \t]*(?:axiom|opaque|unsafe)\b", source):
        raise RuntimeError("forbidden declaration in the actual source")
    if re.search(r"\bnative_decide\b|\bimplemented_by\b", source):
        raise RuntimeError("forbidden proof implementation in the actual source")
    names = re.findall(
        r"(?m)^[ \t]*(?:(?:private|protected|noncomputable)\s+)*"
        r"(?:theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)", source)
    if not names:
        raise RuntimeError("no public declarations were found")
    prefix = "Elkies28.K28ClassTwoTorsionBridge."
    commands = [line for name in names for line in
                (f"#print sig {prefix + name}", f"#print axioms {prefix + name}")]
    commands.append("assert_axioms_only")
    commands.extend("  " + prefix + name for name in names)
    audit_file = output / "Audit.lean"
    audit_file.write_text(source + "\n\n" + "\n".join(commands) + "\n", encoding="utf-8")
    os.environ["PYTHONIOENCODING"] = "utf-8"
    os.environ["LEAN_NUM_THREADS"] = "4"
    os.environ.pop("PYTHONOPTIMIZE", None)
    print("START_UTC", utc(), "PUBLIC_DECLARATIONS", len(names), flush=True)
    print("CACHE_BOUNDARY fixed imported dependencies; real module source is re-elaborated", flush=True)
    invoke(["lake", "env", "lean", "-j1", str(audit_file)], output / "01-source-audit.stdout.txt")
    result = (output / "01-source-audit.stdout.txt").read_text(encoding="utf-8")
    for name in names:
        expected = "'" + prefix + name + "' depends on axioms:"
        if expected not in result:
            raise RuntimeError("missing decoded #print axioms output for " + name)
    count = sum(line.startswith("axioms ok: ") for line in result.splitlines())
    if count != len(names):
        raise RuntimeError(f"decoded axiom whitelist count {count} != {len(names)}")
    invoke(["lake", "build", "K28ClassTwoTorsionBridge"], output / "02-focused-module-build.stdout.txt")
    print("AXIOMS_AND_FOCUSED_MODULE_REPLAY_OK", len(names), "END_UTC", utc(), flush=True)
    print("NOT_YET ideal_square_and_class_data independent_family_data exact_classNumber", flush=True)
    print("CONDITIONAL_ONLY injective_binary_family_implies_twoRank_at_least_20_and_2^20_divides_actual_classNumber")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
