"""Build the exact ERH import closure, hash retained sources, and optionally prune.

Run without --prune first.  Deletion is restricted to the checked-out reference
tree and to the three categories explicitly allowed by the Route E audit brief.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess


PORT_ROOT = Path(__file__).resolve().parent
CLONE = (PORT_ROOT / "openai-math").resolve()
EXPECTED_CLONE = PORT_ROOT / "openai-math"
COMMIT = "0a7d702ba75db81ba09de7600adeefcd637588c1"
ROOTS = (
    "OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CriticalLine",
    "OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem",
    "OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists",
    "OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem",
    "OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain",
)
IMPORT_RE = re.compile(
    r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([^\s]+)"
)
KEY_FILES = {
    "LICENSE",
    "lean/docs/384.md",
    "lean/lake-manifest.json",
    "lean/lakefile.lean",
    "lean/lean-toolchain",
}


def module_path(module: str) -> Path:
    return CLONE / "lean" / Path(*module.split(".")).with_suffix(".lean")


def imports(module: str) -> list[str]:
    path = module_path(module)
    if not path.is_file():
        raise FileNotFoundError(path)
    return [
        match.group(1)
        for line in path.read_text(encoding="utf-8-sig").splitlines()
        if (match := IMPORT_RE.match(line))
    ]


def closure() -> list[str]:
    seen: set[str] = set()
    todo = list(ROOTS)
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        todo.extend(
            target
            for target in imports(module)
            if target.startswith("OAI.") and target not in seen
        )
    result = sorted(seen)
    if len(result) != 1016:
        raise RuntimeError(f"Expected 1016 modules, found {len(result)}")
    return result


def long_path(path: Path | str) -> str:
    value = str(path)
    if os.name == "nt" and not value.startswith("\\\\?\\"):
        return "\\\\?\\" + value
    return value


def tree_stats(root: Path) -> tuple[int, int]:
    files = 0
    total_bytes = 0
    for base, _, names in os.walk(long_path(root)):
        for name in names:
            path = os.path.join(base, name)
            try:
                total_bytes += os.path.getsize(path)
                files += 1
            except FileNotFoundError:
                pass
    return files, total_bytes


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def remove_readonly(function, path: str, _) -> None:
    """Retry deletion of Git's read-only pack files, inside CLONE only."""
    raw_path = path[4:] if path.startswith("\\\\?\\") else path
    resolved = Path(raw_path).resolve()
    if CLONE != resolved and CLONE not in resolved.parents:
        raise RuntimeError(f"Unsafe deletion target: {resolved}")
    os.chmod(path, stat.S_IWRITE)
    function(path)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--prune", action="store_true")
    args = parser.parse_args()

    if CLONE != EXPECTED_CLONE or CLONE.parent != PORT_ROOT:
        raise RuntimeError(f"Unexpected clone path: {CLONE}")
    if not CLONE.is_dir():
        raise FileNotFoundError(CLONE)
    if (CLONE / ".git").exists():
        head = subprocess.check_output(
            ["git", "-C", str(CLONE), "rev-parse", "HEAD"], text=True
        ).strip()
        if head != COMMIT:
            raise RuntimeError(f"Unexpected reference HEAD: {head}")
    else:
        # A completed prior pass removes .git.  Only allow that state when the
        # manifests from the commit-verified pass are already present.
        prior = json.loads((PORT_ROOT / "reference-report.json").read_text())
        if prior.get("commit") != COMMIT:
            raise RuntimeError("Missing .git and no commit-verified prior report")
        for name in ("closure-sha256.csv", "retained-sha256.csv"):
            if not (PORT_ROOT / name).is_file():
                raise RuntimeError(f"Missing pre-prune manifest: {name}")

    modules = closure()
    core_files = {
        module_path(module).relative_to(CLONE).as_posix() for module in modules
    }
    erh_root = CLONE / "lean/OAI/NumberTheory/ExtendedRiemannHypothesis"
    retained = core_files | KEY_FILES | {
        path.relative_to(CLONE).as_posix()
        for path in erh_root.rglob("*.lean")
        if path.is_file()
    }
    missing = sorted(rel for rel in retained if not (CLONE / rel).is_file())
    if missing:
        raise FileNotFoundError(f"Missing retained files: {missing[:10]}")

    (PORT_ROOT / "closure-modules.txt").write_text(
        "\n".join(modules) + "\n", encoding="utf-8"
    )
    (PORT_ROOT / "closure-files.txt").write_text(
        "\n".join(sorted(core_files)) + "\n", encoding="utf-8"
    )
    (PORT_ROOT / "retained-files.txt").write_text(
        "\n".join(sorted(retained)) + "\n", encoding="utf-8"
    )

    total_lines = 0
    with (PORT_ROOT / "closure-sha256.csv").open(
        "w", encoding="utf-8", newline=""
    ) as handle:
        writer = csv.writer(handle)
        writer.writerow(["path", "lines", "bytes", "sha256"])
        for rel in sorted(core_files):
            path = CLONE / rel
            raw = path.read_bytes()
            lines = len(raw.decode("utf-8-sig").splitlines())
            total_lines += lines
            writer.writerow([rel, lines, len(raw), hashlib.sha256(raw).hexdigest()])
    if total_lines != 190421:
        raise RuntimeError(f"Expected 190421 core lines, found {total_lines}")

    with (PORT_ROOT / "retained-sha256.csv").open(
        "w", encoding="utf-8", newline=""
    ) as handle:
        writer = csv.writer(handle)
        writer.writerow(["path", "bytes", "sha256"])
        for rel in sorted(retained):
            path = CLONE / rel
            writer.writerow([rel, path.stat().st_size, sha256(path)])

    report: dict[str, object] = {
        "commit": COMMIT,
        "coreModules": len(modules),
        "coreLines": total_lines,
        "retainedFiles": len(retained),
        "pruned": args.prune,
    }
    if args.prune:
        before_files, before_bytes = tree_stats(CLONE)
        report["beforeFiles"] = before_files
        report["beforeBytes"] = before_bytes

        for name in ("preprints", ".git"):
            target = (CLONE / name).resolve()
            if target.parent != CLONE:
                raise RuntimeError(f"Unsafe deletion target: {target}")
            if target.exists():
                shutil.rmtree(long_path(target), onexc=remove_readonly)

        oai_root = (CLONE / "lean/OAI").resolve()
        if oai_root.parent != (CLONE / "lean").resolve():
            raise RuntimeError(f"Unsafe OAI path: {oai_root}")
        extended_clone = long_path(CLONE)
        for base, _, names in os.walk(long_path(oai_root)):
            for name in names:
                full = os.path.join(base, name)
                rel = os.path.relpath(full, extended_clone).replace(os.sep, "/")
                if rel not in retained:
                    try:
                        os.unlink(long_path(full))
                    except PermissionError:
                        remove_readonly(os.unlink, long_path(full), None)
        for base, dirs, _ in os.walk(long_path(oai_root), topdown=False):
            for name in dirs:
                try:
                    os.rmdir(os.path.join(base, name))
                except OSError:
                    pass

        after_files, after_bytes = tree_stats(CLONE)
        report["afterFiles"] = after_files
        report["afterBytes"] = after_bytes
        report["bytesFreedThisPass"] = before_bytes - after_bytes
        report["diskMeasurementNote"] = (
            "bytesFreedThisPass is not cumulative; earlier interrupted passes "
            "may already have removed preprints or .git"
        )

    (PORT_ROOT / "reference-report.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
