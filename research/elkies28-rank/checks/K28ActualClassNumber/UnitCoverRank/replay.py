#!/usr/bin/env python3.12
"""Replay the scoped generic unit-square-cover rank proof with pinned Lake."""
from datetime import datetime, timezone
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[5]
OUT = ROOT / ".scratch" / "k28-unit-cover-rank" / sys.argv[1] if len(sys.argv) > 1 else ROOT / ".scratch" / "k28-unit-cover-rank" / "replay"
if OUT.exists():
    raise SystemExit("new private output directory required")
OUT.mkdir(parents=True)
start = datetime.now(timezone.utc).isoformat()
lake = shutil.which("lake") or "lake"
command = [lake, "build", "K28UnitSquareRank"]
print("UTC_START", start, flush=True)
print("COMMAND", command, flush=True)
result = subprocess.run(command, cwd=ROOT)
print("UTC_END", datetime.now(timezone.utc).isoformat())
print("EXIT", result.returncode)
if result.returncode:
    raise SystemExit(result.returncode)
source = (ROOT / "proof/K28UnitSquareRank.lean").read_text(encoding="utf-8")
for declaration in source.splitlines():
    if declaration.startswith("theorem ") or declaration.startswith("def "):
        name = declaration.split()[1]
        assert not any(word in declaration for word in ("sorry", "admit", "native_decide", "opaque", "unsafe", "implemented_by", "axiom ")), name
print("DECLARATION_ANCHORED_FORBIDDEN_SCAN=OK")
print("SCOPED_GENERIC_ONLY; no concrete K28 square cover, unit saturation, regulator, class number, or unsigned global-index claim")
