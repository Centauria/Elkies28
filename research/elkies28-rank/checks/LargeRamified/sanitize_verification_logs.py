"""Redact machine-specific paths from tracked verification records.

Only previously tracked .log/.jsonl/.verified.json files are touched.  Lean
sources, theorem statements, compiler diagnostics, signatures and axiom lists
are not rewritten.  Before changing a file, its original bytes are copied to
the ignored local-replay/raw-log-archive directory.

Run with --apply to modify files; the default is a dry run.
"""
from __future__ import annotations

import argparse
import re
import shutil
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
ARCHIVE = ROOT / "research/elkies28-rank/checks/LargeRamified/local-replay/raw-log-archive"
REPLACEMENTS = [
    (re.compile(r"[A-Za-z]:[\\/]+Spaces[\\/]+Lean[\\/]+F2_rank_LB[\\/]+materials[\\/]+Elkies28LinearCertMaterials"), "<DEPENDENCY_ROOT>"),
    (re.compile(r"[A-Za-z]:[\\/]+Spaces[\\/]+Lean[\\/]+Elkies28"), "<WORKSPACE>"),
    (re.compile(r"[A-Za-z]:[\\/]+Users[\\/]+[^\\/\s\"']+"), "<USER_HOME>"),
]


def tracked_records() -> list[Path]:
    names = subprocess.check_output(["git", "ls-files"], cwd=ROOT, text=True).splitlines()
    result = []
    for name in names:
        path = ROOT / name
        if not path.is_file():
            continue
        if path.suffix not in {".log", ".jsonl", ".json"}:
            continue
        if path.suffix == ".json" and not name.endswith(".verified.json"):
            continue
        result.append(path)
    return result


def redact(text: str) -> str:
    for pattern, replacement in REPLACEMENTS:
        text = pattern.sub(replacement, text)
    return text


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--apply", action="store_true")
    args = parser.parse_args()
    changed = []
    for path in tracked_records():
        old = path.read_text(encoding="utf-8")
        new = redact(old)
        if new == old:
            continue
        changed.append(path)
        if args.apply:
            destination = ARCHIVE / path.relative_to(ROOT)
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(path, destination)
            path.write_text(new, encoding="utf-8", newline="\n")
    print(f"{'Would redact' if not args.apply else 'Redacted'} {len(changed)} tracked records")
    if args.apply:
        print(f"Original bytes archived under {ARCHIVE.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
