#!/usr/bin/env python3
"""Recompile the standalone formal drafts and check their public contracts.

Run from the project root:
    python3 research/elkies28-rank/checks/verify_draft_collection.py

This is a local Lean/Mathlib audit, not the official Left-to-Solve checker and
not a proof of rank_elkies28. Scratch copies append #print axioms to every
explicit theorem/lemma. The integration check combines the unchanged sources
to test cross-file definitional equality and real theorem application.
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
FORMAL = ROOT / "research/elkies28-rank/formal"
SCRATCH = ROOT / ".scratch/formal-draft-audit"
REPORT = ROOT / "research/elkies28-rank/checks/FormalDraftCollection.log"
DATA = ROOT / ".ultramath/smx2y90cx/m4/data"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SOURCES = [
    "Elkies28TwoTorsion.lean",
    "Elkies28F2HalfSaturation_M3.lean",
    "ClassCountIndexReduction.lean",
    "elkies28-index-and-obligation-register-m4.lean",
    "m8-descent-parity-pairing.lean",
    "mod-two-descent-rank-bound-m2.lean",
    "regulator-index-det-scaling-m6.lean",
]


def relative(path: Path) -> str:
    return path.relative_to(ROOT).as_posix()


def strip_comments(source: str) -> str:
    """Remove nested Lean block comments and line comments for a token scan."""
    output: list[str] = []
    depth = 0
    for line in source.splitlines():
        kept: list[str] = []
        i = 0
        while i < len(line):
            if depth:
                end = line.find("-/", i)
                if end < 0:
                    break
                depth -= 1
                i = end + 2
            else:
                block = line.find("/-", i)
                comment = line.find("--", i)
                if comment >= 0 and (block < 0 or comment < block):
                    break
                if block < 0:
                    kept.append(line[i:])
                    break
                kept.append(line[i:block])
                depth += 1
                i = block + 2
        output.append("".join(kept))
    return "\n".join(output)


def theorem_names(source: str) -> list[str]:
    """Resolve explicit theorem/lemma names from namespace/section structure."""
    scopes: list[tuple[str, str]] = []
    names: list[str] = []
    for line in strip_comments(source).splitlines():
        text = line.strip()
        namespace = re.fullmatch(r"namespace\s+([^\s]+)", text)
        if namespace:
            scopes.append(("namespace", namespace.group(1)))
            continue
        section = re.fullmatch(r"section(?:\s+([^\s]+))?", text)
        if section:
            scopes.append(("section", section.group(1) or ""))
            continue
        end = re.fullmatch(r"end(?:\s+([^\s]+))?", text)
        if end:
            if not scopes:
                raise AssertionError(f"unmatched end: {text}")
            kind, name = scopes.pop()
            expected = end.group(1)
            if expected is not None and expected != name:
                raise AssertionError(f"mismatched {text}; currently in {kind} {name}")
            continue
        declaration = re.match(r"(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([^\s:{(]+)", text)
        if declaration:
            prefix = [name for kind, name in scopes if kind == "namespace"]
            names.append(".".join(prefix + [declaration.group(1)]))
    if scopes:
        raise AssertionError(f"unclosed scopes: {scopes}")
    if len(names) != len(set(names)):
        raise AssertionError("duplicate explicit theorem/lemma name in source")
    return names


def launched(path: Path) -> tuple[subprocess.CompletedProcess[str], float]:
    started = time.perf_counter()
    proc = subprocess.run(
        ["lean", relative(path)], cwd=ROOT, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=240,
    )
    return proc, time.perf_counter() - started


def integration_tail() -> str:
    return r'''
namespace Elkies28DraftIntegration

open EllipticCurveRank.WeierstrassCurve

/-- Curve transcription is definitionally equal to the pinned audited curve. -/
theorem m1_curve_eq : Elkies28.elk28 = elkies28 := rfl

/-- The index used the same curve data, not a different Weierstrass model. -/
theorem m4_curve_eq : Elkies28M4.curve = elkies28 := rfl

/-- m1's nsmul two-torsion interface has m3's additive exactly-two-torsion form. -/
theorem m1_to_m3_noTwoTorsion : Elkies28HalfSat.NoTwoTorsion Elkies28.elk28.Point := by
  intro a ha
  exact Elkies28.elk28_no_two_torsion a ((two_nsmul a).symm.trans ha)

/-- The torsion obligation in the abstract half-saturation API is genuinely discharged. -/
theorem conditional_saturation_on_target (q : Fin 17 → elkies28.Point)
    (h : Elkies28Certificate.HasLocalModTwoData q) :
    Elkies28HalfSat.lat q ⊓ Elkies28HalfSat.doubleTop elkies28.Point =
      Elkies28HalfSat.doubleSub (Elkies28HalfSat.lat q) ∧
    LinearIndependent ℤ q :=
  Elkies28Certificate.lat_saturated_free q h m1_to_m3_noTwoTorsion

/-- m4's no-two-torsion interface also transfers to the pinned curve by its `rfl` equality. -/
theorem m4_noTwoTorsion_on_target : Elkies28M4.NoTwoTorsion elkies28.Point := by
  rw [← m4_curve_eq]
  exact Elkies28M4.curve_noTwoTorsion

/-- m4's arithmetic hypothesis is discharged by the actual parity theorem, not another axiom. -/
theorem m4_parity_data_reduction (D : Elkies28M4.ParityData) : D.r = 28 :=
  Elkies28M4.rank_eq_of_parityData D Elkies28Parity.rank_eq_twenty_eight_of_parity

/-- Wire the class-count threshold into the separately written pairing input bundle. -/
theorem class_count_to_parity (P : Elkies28Criterion.ParityInputs)
    (C : Type*) [AddCommGroup C] [Fintype C]
    (hclass : Nat.card C < 2 ^ 22) (hg : P.g = Elkies28.ClassCount.twoRank C) : P.r = 28 := by
  apply P.rank_eq_twenty_eight_of_g_le_twenty_one
  rw [hg]
  exact Elkies28.ClassCount.twoRank_le_twentyone_of_card_lt hclass

end Elkies28DraftIntegration

#print axioms Elkies28DraftIntegration.m1_curve_eq
#print axioms Elkies28DraftIntegration.m4_curve_eq
#print axioms Elkies28DraftIntegration.m1_to_m3_noTwoTorsion
#print axioms Elkies28DraftIntegration.conditional_saturation_on_target
#print axioms Elkies28DraftIntegration.m4_noTwoTorsion_on_target
#print axioms Elkies28DraftIntegration.m4_parity_data_reduction
#print axioms Elkies28DraftIntegration.class_count_to_parity
'''


def check_matrix() -> list[str]:
    source = (FORMAL / "Elkies28F2HalfSaturation_M3.lean").read_text()
    cert = json.loads((DATA / "f2_certificate.json").read_text())

    def lean_matrix(name: str) -> list[list[int]]:
        start = source.index("def " + name)
        start = source.index("!![", start) + 3
        end = source.index("]", start)
        return [[int(x) for x in row.split(",")] for row in source[start:end].split(";")]

    matrix, inverse = lean_matrix("M"), lean_matrix("S")
    assert len(matrix) == 17 and all(len(row) == 18 for row in matrix)
    assert len(inverse) == 18 and all(len(row) == 17 for row in inverse)
    assert matrix == cert["matrix_17_by_18"]
    rebuilt = [
        [prime["coordinates_mod_2"][i][k] for prime in cert["prime_data"] for k in (0, 1)]
        for i in range(17)
    ]
    assert matrix == rebuilt
    text = [
        [int(c) for c in line.strip()]
        for line in (DATA / "f2_matrix.txt").read_text().splitlines()
        if re.fullmatch(r"[01]{18}", line.strip())
    ]
    assert matrix == text
    gp_values = [int(v) for v in re.findall(r"Mod\((\d),2\)", (DATA / "f2_matrix.gp").read_text())]
    assert matrix == [gp_values[i * 18:(i + 1) * 18] for i in range(17)]
    product = [
        [sum(matrix[i][k] * inverse[k][j] for k in range(18)) % 2 for j in range(17)]
        for i in range(17)
    ]
    assert product == [[int(i == j) for j in range(17)] for i in range(17)]

    work = [row[:] for row in matrix]
    rank, pivots = 0, []
    for col in range(18):
        pivot = next((i for i in range(rank, 17) if work[i][col]), None)
        if pivot is None:
            continue
        work[rank], work[pivot] = work[pivot], work[rank]
        for i in range(17):
            if i != rank and work[i][col]:
                work[i] = [x ^ y for x, y in zip(work[i], work[rank])]
        pivots.append(col)
        rank += 1
    assert rank == cert["rank"] == 17
    return [
        "PASS matrix: exact agreement with JSON, TXT and GP (17 x 18 entries)",
        "PASS matrix: rebuilt from two per-prime coordinate columns for each section",
        f"PASS matrix: independent F2 elimination rank={rank}; pivots={pivots}",
        "PASS matrix: independently recomputed M*S = I_17",
    ]


def main() -> None:
    SCRATCH.mkdir(parents=True, exist_ok=True)
    summaries = ["Verified with Lean 4.33.1 and the project LEAN_PATH.",
                 "Scope: standalone conditional draft collection, NOT the exact rank target.", ""]
    detailed: list[str] = []
    total = 0

    for filename in SOURCES:
        original = FORMAL / filename
        source = original.read_text()
        digest = hashlib.sha256(source.encode()).hexdigest()
        code = strip_comments(source)
        forbidden = re.findall(r"\b(?:sorry|admit|axiom|native_decide|opaque)\b|mordell_weil", code)
        assert not forbidden, f"{filename}: forbidden code tokens {forbidden}"
        names = theorem_names(source)
        audit = source + "\n\n" + "\n".join("#print axioms " + name for name in names) + "\n"
        candidate = SCRATCH / filename
        candidate.write_text(audit)
        proc, elapsed = launched(candidate)
        detailed.extend(["=" * 72, f"{filename} (with appended #print axioms)", proc.stdout])
        assert proc.returncode == 0, f"Lean failed for {filename}; see output"
        for name in names:
            match = re.search(
                rf"'{re.escape(name)}'\s+(?:depends on axioms:\s*\[([^]]+)\]|does not depend on any axioms)",
                proc.stdout,
            )
            assert match, f"{filename}: no #print axioms output for {name}"
            axioms = [] if match.group(1) is None else [x.strip() for x in match.group(1).split(",")]
            assert set(axioms) <= ALLOWED, f"{filename}: {name} uses {axioms}"
        assert "sorryAx" not in proc.stdout and "error:" not in proc.stdout
        total += len(names)
        summaries.append(
            f"PASS {filename}: {len(names)} named theorems/lemmas; "
            f"exit 0 in {elapsed:.2f}s; sha256={digest[:16]}; standard foundational axioms only"
        )

    # Concatenation tests shared definitions and actual cross-library use without
    # changing any standalone drop-in. Each file's identical Mathlib import is
    # removed after the first one; no proof content is altered.
    combined = ["import Mathlib"]
    for filename in SOURCES + ["../checks/StatementAudit.lean"]:
        original = FORMAL / filename
        text = "\n".join(line for line in original.read_text().splitlines() if line.strip() != "import Mathlib")
        assert not re.search(r"^\s*import\s+", text, re.M)
        combined.extend([f"/- Exact source: {original.name} -/", text])
    combined.append(integration_tail())
    integration = SCRATCH / "Integration.lean"
    integration.write_text("\n".join(combined))
    proc, elapsed = launched(integration)
    detailed.extend(["=" * 72, "Cross-file integration with exact pinned StatementAudit", proc.stdout])
    assert proc.returncode == 0, f"Integration failed; see output\n{proc.stdout}"
    for name in (
        "m1_curve_eq", "m4_curve_eq", "m1_to_m3_noTwoTorsion",
        "conditional_saturation_on_target", "m4_noTwoTorsion_on_target",
        "m4_parity_data_reduction", "class_count_to_parity",
    ):
        assert f"Elkies28DraftIntegration.{name}" in proc.stdout
    assert "sorryAx" not in proc.stdout and "error:" not in proc.stdout
    summaries.extend([
        "",
        f"PASS integration: exact curve equalities, torsion-to-saturation, M4 parity, class-to-parity; exit 0 in {elapsed:.2f}s",
        *check_matrix(),
        "",
        f"TOTAL: {total} explicit named theorems/lemmas across {len(SOURCES)} standalone modules.",
        "The failed m5 HeightPairing.lean is deliberately not in this collection.",
        "No OMA.solution/refutation of the exact target was produced or checked here.",
    ])
    report = "\n".join(summaries + ["", "FULL OUTPUT", ""] + detailed)
    temporary = REPORT.with_suffix(".log.tmp")
    temporary.write_text(report)
    temporary.replace(REPORT)
    print("\n".join(summaries))
    print(f"Full log: {relative(REPORT)}")


if __name__ == "__main__":
    main()
