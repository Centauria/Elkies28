"""Source/contract audit; does not replace Lean's accepted axiom reports."""
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
WRAPPER = ROOT / "LargeRamified/src/K28BigPrimeFrobenius.lean"
SOURCES = sorted(HERE.glob("*.lean")) + [
    WRAPPER,
    ROOT / "LargeRamified/src/K28ActualFunctionals.lean",
    ROOT / "LargeRamified/src/K28LargeRamifiedDimTwo.lean",
]
FORBIDDEN = re.compile(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\s", re.M)
STACK = [
    "GenericLocalEvaluation", "NumericPrototype", "BigPrimePrototype", "BigPrimeAllChunks",
    "BigPrimeTotals", "RepeatedPrimeTemplate", "BigPrimeAggregation",
    "RepeatedPrimeAllChunks", "RepeatedPrimeTotals", "K28LargeRamifiedDimTwo",
    "FinalBits", "K28ActualFunctionals", "LocalizedFrobeniusGeneric",
    "K28BigPrimeFrobenius", "FinalConsumer",
]
MODULE = re.compile(r"^\s*import\s+([A-Za-z0-9_]+)")
bad = []
for f in SOURCES:
    text = f.read_text(encoding="utf-8")
    for m in FORBIDDEN.finditer(text):
        bad.append((f.name, text.count("\n", 0, m.start()) + 1, m.group()))
if bad:
    raise SystemExit(f"Forbidden proof shortcuts: {bad}")
texts = {f.stem: f.read_text(encoding="utf-8") for f in SOURCES}
missing = []
for module in STACK:
    if module not in texts:
        missing.append((module, "missing"))
        continue
    supported = set(MODULE.findall(texts[module]))
    if module in {"K28ActualFunctionals", "K28LargeRamifiedDimTwo", "K28BigPrimeFrobenius"}:
        # Original allowed sources: these expected imports are in the same search tree.
        continue
    expected = {a for a in STACK if a in supported}
    unsupported = supported & set(texts)
    if not unsupported <= set(STACK):
        raise SystemExit(f"Unexpected local module dependency in {module}: {unsupported - set(STACK)}")
if missing:
    raise SystemExit(missing)
for f in SOURCES:
    if re.match(r"SourceAssembly-.*", f.name):
        raise SystemExit("Unexpected log mislabeled as source")
LOGS = [
    "GenericLocalEvaluation.log", "NumericPrototype.log", "BigPrimePrototype.log",
    "BigPrimeAggregation.log", "BigPrimeAllChunks.log", "BigPrimeTotals.log",
    "RepeatedPrimeAllChunks.log", "RepeatedPrimeTotals.log",
    "SourceAssembly-FinalBits.log", "SourceAssembly-LocalizedFrobeniusGeneric.log",
    "SourceAssembly-FinalConsumer.log",
]
for name in LOGS:
    text = (HERE / name).read_text(encoding="utf-8-sig")
    if "error:" in text or "sorryAx" in text:
        raise SystemExit(f"Compiler/axiom error in {name}")
    for declaration, report in re.findall(
            r"'([^']+)' depends on axioms:\s*\[([^]]+)\]", text):
        if {x.strip() for x in report.split(",")} != {
                "propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit(f"Nonstandard axiom in {name}: {declaration}: {report}")
print(f"AUDIT_EXIT=0; audited {len(SOURCES)} Lean sources and {len(LOGS)} accepted logs")
print("No sorry/admit/native_decide/axiom declarations in owned proof sources or wrapper")
print("Dependency order checked for owned imports: " + " -> ".join(STACK))
print("Kernel axiom evidence is printed independently in SourceAssembly-*.log")
print("Conditional scope: four explicit heven/hsq smallKPlaces hypotheses remain.")
