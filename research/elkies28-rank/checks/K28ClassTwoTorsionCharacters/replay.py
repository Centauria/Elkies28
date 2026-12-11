"""Direct Python 3.12 replay of residue characters and actual quotient maps.

The connector needs actual square ideals, an integral-unit cover, and residue
separation. The second module constructs root-labelled maps from the ring of
integers, not impossible embeddings of a characteristic-zero field. Neither
module supplies a class number or ordinary generation. Imports use the pinned
project cache; this is not a cold whole-project build.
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
    specifications = [
        ("proof/K28ClassTwoTorsionCharacters.lean", "Elkies28.K28ClassTwoTorsionCharacters."),
        ("proof/K28ModularFieldEmbedding.lean", "Elkies28.K28RootDatum."),
        ("proof/K28LocalResidueCharacter.lean", "Elkies28.K28LocalResidueCharacter."),
    ]
    os.environ.pop("PYTHONOPTIMIZE", None)
    os.environ["PYTHONIOENCODING"] = "utf-8"
    os.environ["LEAN_NUM_THREADS"] = "1"
    print("START_UTC", utc(), flush=True)
    counts = []
    for index, (relative, prefix) in enumerate(specifications, 1):
        source = (ROOT / relative).read_text(encoding="utf-8")
        if re.search(r"(?m)^[ \t]*(?:axiom|opaque|unsafe|sorry|admit)\b", source):
            raise RuntimeError("forbidden declaration in " + relative)
        if re.search(r"\bnative_decide\b|\bimplemented_by\b", source):
            raise RuntimeError("forbidden proof implementation in " + relative)
        names = []
        scope : list[str] = []
        namespace_pattern = re.compile(r"^namespace\s+(\S+)\s*$")
        end_pattern = re.compile(r"^end\s+(\S+)\s*$")
        declaration_pattern = re.compile(
            r"^(?:@\[[^\]]*\]\s+)*(?:private\s+|protected\s+|noncomputable\s+)*"
            r"(?:theorem|lemma|def|structure|abbrev|instance)\s+"
            r"([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)"
            r"(?![A-Za-z0-9_'.])")
        for line in source.splitlines():
            line = line.strip()
            if match := namespace_pattern.match(line):
                scope.extend(match[1].split("."))
            elif match := end_pattern.match(line):
                parts = match[1].split(".")
                if len(parts) > len(scope) or scope[-len(parts):] != parts:
                    raise RuntimeError("unmatched namespace in " + relative)
                del scope[-len(parts):]
            elif match := declaration_pattern.match(line):
                if not scope:
                    raise RuntimeError("declaration outside project namespace in " + relative)
                names.append(".".join([*scope, match[1]]))
        if not names:
            raise RuntimeError("no declarations found in " + relative)
        commands = [line for name in names for line in
                    (f"#print sig {name}", f"#print axioms {name}")]
        commands.append("assert_axioms_only")
        commands.extend("  " + name for name in names)
        audit = output / f"Audit-{index}.lean"
        audit.write_text("import K28Audit.AxiomCheck\n" + source + "\n\n" + "\n".join(commands) + "\n", encoding="utf-8")
        receipt = output / f"{index:02d}-source-audit.stdout.txt"
        invoke(["lake", "env", "lean", "-j1", str(audit)], receipt)
        result = receipt.read_text(encoding="utf-8")
        for name in names:
            if f"'{name}' depends on axioms:" not in result:
                raise RuntimeError("missing raw axiom print for " + name)
        if sum(line.startswith("axioms ok: ") for line in result.splitlines()) != len(names):
            raise RuntimeError("axiom whitelist count mismatch for " + relative)
        counts.append(len(names))
    invoke(["lake", "build", "K28ClassTwoTorsionBridge",
            "K28ClassTwoTorsionCharacters", "K28ModularFieldEmbedding",
            "K28LocalResidueCharacter"],
           output / "03-module-build.stdout.txt")
    print("RESIDUE_CHARACTER_AND_QUOTIENT_MAP_REPLAY_OK", counts, "END_UTC", utc())
    print("NOT_YET actual_square_ideals actual_integral_unit_cover actual_separation actual_classNumber")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
