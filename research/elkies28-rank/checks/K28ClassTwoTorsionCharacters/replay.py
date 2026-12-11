"""Direct Python 3.12 replay of the conditional modular-character connector.

This proves generic algebra. It does not supply the actual K28 unit cover,
field embeddings, square ideals, or ordinary class number. Imported dependencies
use the pinned project cache; it is not a cold whole-project build.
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
        raise RuntimeError("use unoptimized Python 3.12; all assertions must remain enabled")
    if args.output.exists():
        raise RuntimeError("choose a fresh output directory; no previous success is reused")
    output = args.output.resolve()
    output.mkdir(parents=True)
    source = (ROOT / "proof/K28ClassTwoTorsionCharacters.lean").read_text(encoding="utf-8")
    if re.search(r"(?m)^[ \t]*(?:axiom|opaque|unsafe|sorry|admit)\b", source):
        raise RuntimeError("forbidden declaration in the actual source")
    if re.search(r"\bnative_decide\b|\bimplemented_by\b", source):
        raise RuntimeError("forbidden proof implementation in the actual source")
    names = re.findall(
        r"(?m)^[ \t]*(?:(?:private|protected|noncomputable)\s+)*"
        r"(?:theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)", source)
    if not names:
        raise RuntimeError("no declarations found")
    prefix = "Elkies28.K28ClassTwoTorsionCharacters."
    commands = [line for name in names for line in
                (f"#print sig {prefix + name}", f"#print axioms {prefix + name}")]
    commands.append("assert_axioms_only")
    commands.extend("  " + prefix + name for name in names)
    audit = output / "Audit.lean"
    audit.write_text(source + "\n\n" + "\n".join(commands) + "\n", encoding="utf-8")
    os.environ.pop("PYTHONOPTIMIZE", None)
    os.environ["PYTHONIOENCODING"] = "utf-8"
    os.environ["LEAN_NUM_THREADS"] = "1"
    print("START_UTC", utc(), "DECLARATIONS", len(names), flush=True)
    invoke(["lake", "env", "lean", "-j1", str(audit)], output / "01-source-audit.stdout.txt")
    result = (output / "01-source-audit.stdout.txt").read_text(encoding="utf-8")
    for name in names:
        if f"'{prefix + name}' depends on axioms:" not in result:
            raise RuntimeError("missing raw axiom print for " + name)
    if sum(line.startswith("axioms ok: ") for line in result.splitlines()) != len(names):
        raise RuntimeError("axiom whitelist count mismatch")
    invoke(["lake", "build", "K28ClassTwoTorsionBridge", "K28ClassTwoTorsionCharacters"],
           output / "02-module-build.stdout.txt")
    print("CONDITIONAL_CHARACTER_CONNECTOR_REPLAY_OK", len(names), "END_UTC", utc())
    print("NOT_YET actual_unit_cover actual_field_embeddings actual_square_ideals actual_classNumber")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
