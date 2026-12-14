"""Record source-only dependencies of the already accepted 20-row pilot.

This is bookkeeping for selective import, not a proof or class-group computation.
Use the DSH bundled Python from the repository root.
"""
from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
OUT = Path(__file__).resolve().parent / "pilot-dependencies.json"
TARGETS = ["NonScalar.GeneratedPilotAssembly", "NonScalar.OrdinaryPiOn"]
SOURCE_COMMIT = "e3fc753abaf6f5f56fb8b2fb8b05f11b57666feb"
IMPORT = re.compile(r"^import\s+(NonScalar(?:\.[A-Za-z0-9_']+)+)", re.MULTILINE)


def dependencies() -> list[dict[str, object]]:
    pending = list(TARGETS)
    seen: set[str] = set()
    records: list[dict[str, object]] = []
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        path = ROOT / "proof" / Path(*module.split(".")).with_suffix(".lean")
        text = path.read_text(encoding="utf-8")
        imports = IMPORT.findall(text)
        records.append({
            "module": module,
            "path": str(path.relative_to(ROOT)).replace("\\", "/"),
            "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "nonScalarImports": imports,
        })
        pending.extend(imports)
    return sorted(records, key=lambda record: str(record["module"]))


def main(check: bool) -> int:
    records = dependencies()
    report = {
        "scope": "bookkeeping-only, source modules needed by the verified 20-row pilot",
        "sourceCommit": SOURCE_COMMIT,
        "targets": TARGETS,
        "moduleCount": len(records),
        "sourceBytes": sum((ROOT / str(r["path"])).stat().st_size for r in records),
        "modules": records,
    }
    serialized = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
    if check:
        actual = OUT.read_text(encoding="utf-8")
        assert actual == serialized, "Source dependency record differs from current modules"
        print(f"PILOT_DEPENDENCY_REPLAY_OK={len(records)}")
        return 0
    OUT.write_text(serialized, encoding="utf-8", newline="\n")
    print(f"NON_SCALAR_PILOT_MODULES={len(records)}")
    print(f"NON_SCALAR_PILOT_SOURCE_BYTES={report['sourceBytes']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main("--check" in sys.argv[1:]))
