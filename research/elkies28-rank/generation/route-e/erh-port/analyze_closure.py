"""Summarize imports and emit a dependency-first order for the exact proof slice."""

from __future__ import annotations

from collections import Counter
from functools import lru_cache
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "openai-math/lean"
MODULES = (ROOT / "closure-modules.txt").read_text().splitlines()
IMPORT_RE = re.compile(
    r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([^\s]+)"
)
ROOT_MODULES = (
    "OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CriticalLine",
    "OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists",
    "OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem",
    "OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem",
    "OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain",
)


def path(module: str) -> Path:
    return LEAN / Path(*module.split(".")).with_suffix(".lean")


@lru_cache(None)
def imports(module: str) -> tuple[str, ...]:
    return tuple(
        match.group(1)
        for line in path(module).read_text(encoding="utf-8-sig").splitlines()
        if (match := IMPORT_RE.match(line))
    )


@lru_cache(None)
def oai_imports(module: str) -> tuple[str, ...]:
    return tuple(target for target in imports(module) if target.startswith("OAI."))


@lru_cache(None)
def height(module: str) -> int:
    dependencies = oai_imports(module)
    return 0 if not dependencies else 1 + max(height(target) for target in dependencies)


@lru_cache(None)
def module_closure(module: str) -> frozenset[str]:
    return frozenset((module,)).union(*(map(module_closure, oai_imports(module))))


def lines(module: str) -> int:
    return len(path(module).read_text(encoding="utf-8-sig").splitlines())


def main() -> None:
    assert len(MODULES) == 1016
    assert set(MODULES) == {
        target for module in MODULES for target in oai_imports(module)
    } | set(ROOT_MODULES)
    external = sorted({
        target for module in MODULES for target in imports(module)
        if not target.startswith("OAI.")
    })
    packages = Counter(target.split(".")[0] for target in external)
    unexpected = sorted(set(packages) - {"Mathlib", "Lean", "Init", "Std"})
    (ROOT / "external-imports.txt").write_text(
        "\n".join(external) + "\n", encoding="utf-8"
    )
    ordered = sorted(MODULES, key=lambda module: (height(module), module))
    (ROOT / "closure-topological.txt").write_text(
        "\n".join(f"{height(module):4d} {module}" for module in ordered) + "\n",
        encoding="utf-8",
    )
    leaves = [module for module in MODULES if not oai_imports(module)]
    (ROOT / "closure-leaves.txt").write_text(
        "\n".join(leaves) + "\n", encoding="utf-8"
    )
    report = {
        "modules": len(MODULES),
        "leafModules": len(leaves),
        "directExternalImports": len(external),
        "externalPackages": dict(packages),
        "unexpectedExternalPackages": unexpected,
        "modulesImportingAllMathlib": sum("Mathlib" in imports(module) for module in MODULES),
        "rootHeights": {
            module: height(module)
            for module in ROOT_MODULES
        },
        "maximumHeight": max(map(height, MODULES)),
    }
    (ROOT / "dependency-analysis.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )
    stages = []
    cumulative: set[str] = set()
    for root in ROOT_MODULES:
        root_modules = set(module_closure(root))
        added = root_modules - cumulative
        cumulative |= root_modules
        stages.append({
            "root": root,
            "standaloneModules": len(root_modules),
            "standaloneLines": sum(map(lines, root_modules)),
            "incrementalModules": len(added),
            "incrementalLines": sum(map(lines, added)),
            "cumulativeModules": len(cumulative),
            "cumulativeLines": sum(map(lines, cumulative)),
        })
    (ROOT / "stage-analysis.json").write_text(
        json.dumps(stages, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
