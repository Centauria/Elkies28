#!/usr/bin/env python3
"""Generate the 20-row scaled-prime assembly from the pinned Lean certificates.

Only actually present scaled entries produce obligations.  Every entry is
connected to an existing compiled certificate, including p=2,3.
"""
from __future__ import annotations

import argparse
import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
NS = ROOT / "proof" / "NonScalar"
OUT = NS / "GeneratedPilotAssembly.lean"
SOURCES = [
    NS / "GeneratedPilotScaled" / "Data.lean",
    NS / "GeneratedPilotScaled" / "Arithmetic.lean",
    NS / "GeneratedPilotScaled" / "Ordinary.lean",
    NS / "GeneratedFiveAll.lean",
    NS / "GeneratedQuadraticScaled.lean",
    NS / "GeneratedPilotRamifiedLocal.lean",
    NS / "GeneratedPilotThetaLocal.lean",
    NS / "GeneratedSpecial23.lean",
    NS / "ClassRowCertificate.lean",
]


def text(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def scaled_entries(data: str, row: int) -> list[tuple[int, int]]:
    name = f"row{row:05d}_scaled"
    match = re.search(rf"def {name}[^\n]*:= \[(.*?)\n  \]", data, re.S)
    if not match:
        raise ValueError(f"missing {name}")
    entries = [(int(j), int(e)) for j, e in re.findall(
        r"⟨(\d+), by decide⟩,\s*(\d+)", match.group(1))]
    if not entries or entries != sorted(entries):
        raise ValueError(f"bad sorted entries for {name}: {entries}")
    return entries


def emit_entry_proof(row: int, j: int, e: int) -> list[str]:
    r = f"row{row:05d}"
    a = f"GeneratedPilotScaled.{r}_a"
    b = f"GeneratedPilotScaled.{r}_b"
    if j in (0, 1, 2, 3, 4):
        rr = f"{row:02d}"
        theorem = ("scaledThetaAddOne" if j == 0 else
                   "scaledDyadic" if j == 1 else f"scaledThree{rr}_{j:03d}")
        theorem += rr if j in (0, 1) else ""
        return [
            f"    rw [PilotScaledAssembly.extendedPrime_eq_ordinaryPrime _ (by decide),",
            f"      GeneratedLookup.SpecialRows.ordinaryPrime_{j:05d}]",
            f"    simpa only [{a}, {b}, GeneratedSpecial23.a{rr},",
            f"      GeneratedSpecial23.b{rr}] using",
            f"      GeneratedSpecial23.{theorem}",
        ]
    if j in (5, 6, 7):
        kind = {5: "vFour", 6: "vTwo", 7: "vThree"}[j]
        return [f"    exact GeneratedFiveAll.{r}_five_{kind}_dvd"]
    if j in (92638, 92639, 92640):
        which = {92638: "seven_quadratic_sq", 92639: "eleven_quadratic",
                 92640: "thirteen_quadratic_sq"}[j]
        return [
            f"    rw [ClassRowFinal.extendedPrime_aux_{j}]",
            f"    simpa only [{a}, {b}, GeneratedQuadraticScaled.{r}_a,",
            f"      GeneratedQuadraticScaled.{r}_b] using",
            f"      GeneratedQuadraticScaled.{r}_{which}_dvd",
        ]
    if j in (11, 14):
        prime = "seventeen" if j == 11 else "nineteen"
        return [
            f"    rw [PilotScaledAssembly.extendedPrime_eq_ordinaryPrime _ (by decide),",
            f"      GeneratedLookup.SpecialRows.ordinaryPrime_{j:05d}]",
            "    apply Ideal.dvd_span_singleton.mpr",
            f"    simpa only [{a}, {b}, GeneratedPilotThetaLocal.{r}_a,",
            f"      GeneratedPilotThetaLocal.{r}_b] using",
            f"      GeneratedPilotRamifiedLocal.{r}_{prime}_ram_exact.1",
        ]
    if 15 <= j < 92638:
        chunk = f"Rows{row:03d}{row + 1:03d}"
        return [
            f"    rw [PilotScaledAssembly.extendedPrime_eq_ordinaryPrime _ (by decide),",
            f"      GeneratedLookup.Pilot000020.{r}_ordinaryPrime_{j:05d}]",
            f"    simpa only [{a}, {b},",
            f"      GeneratedPilotValuations.{chunk}.{r}_a,",
            f"      GeneratedPilotValuations.{chunk}.{r}_b] using",
            f"      GeneratedPilotValuations.{chunk}.{r}_{j:05d}_pow_dvd",
        ]
    raise ValueError(f"unexpected nonzero scaled entry {r}: index {j}, exponent {e}")


def emit_norm_entry(row: int, j: int, ordinary: str) -> list[str]:
    """An explicit equation avoids simp's large-Fin numeral matching problem."""
    r = f"row{row:05d}"
    if j < 15:
        p = (2, 2, 3, 3, 3, 5, 5, 5, 7, 11, 13, 17, 17, 19, 19)[j]
    elif j in (92638, 92639, 92640):
        p = {92638: 49, 92639: 121, 92640: 169}[j]
    else:
        match = re.search(
            rf"theorem {r}_retained_{j:05d}_absNorm\s*:.*?=\s*(\d+) := by",
            ordinary, re.S)
        if not match:
            raise ValueError(f"missing norm theorem for {r}, retained {j}")
        p = int(match.group(1))
    lines = [
        f"  have hnorm_{j:05d} :",
        f"      (ClassRowFinal.extendedPrime (⟨{j}, by decide⟩ : Fin 92641)).asIdeal.absNorm = {p} := by",
    ]
    if j < 15:
        lines += [
            "    rw [PilotScaledAssembly.extendedPrime_eq_ordinaryPrime _ (by decide),",
            f"      GeneratedLookup.SpecialRows.ordinaryPrime_{j:05d}]",
            f"    exact PilotPrimeSemantics.retained_{j:05d}_absNorm",
        ]
    elif j in (92638, 92639, 92640):
        which = {92638: "seven", 92639: "eleven", 92640: "thirteen"}[j]
        lines += [
            f"    rw [ClassRowFinal.extendedPrime_aux_{j}]",
            f"    exact PilotPrimeSemantics.auxiliary_{which}_absNorm",
        ]
    else:
        lines += [
            "    rw [PilotScaledAssembly.extendedPrime_eq_ordinaryPrime _ (by decide)]",
            f"    exact {r}_retained_{j:05d}_absNorm",
        ]
    return lines


def generate() -> str:
    special23 = text(NS / "GeneratedSpecial23.lean")
    data = text(SOURCES[0])
    arithmetic = text(SOURCES[1])
    ordinary = text(SOURCES[2])
    five = text(SOURCES[3])
    quadratic = text(SOURCES[4])
    ramified = text(SOURCES[5])
    theta = text(SOURCES[6])
    rows = {row: scaled_entries(data, row) for row in range(20)}
    # Check every referenced public declaration before writing any proof text.
    for row, entries in rows.items():
        r = f"row{row:05d}"
        for token in (f"def {r}_ordinaryPositions", f"def {r}_ordinaryCertificates",
                      f"theorem {r}_ordinary_map", f"theorem {r}_ordinaryKeys_pairwise",
                      f"theorem {r}_ordinary_distinct"):
            if token not in ordinary:
                raise ValueError(f"missing ordinary interface: {token}")
        for token in (f"def {r}_normFactors", f"theorem {r}_normFactors_prod",
                      f"theorem {r}_norm_scaledRaw"):
            if token not in arithmetic:
                raise ValueError(f"missing arithmetic interface: {token}")
        for j, _ in entries:
            if j in (0, 1, 2, 3, 4):
                rr = f"{row:02d}"
                theorem = ("scaledThetaAddOne" if j == 0 else
                           "scaledDyadic" if j == 1 else f"scaledThree{rr}_{j:03d}")
                theorem += rr if j in (0, 1) else ""
                for token in (f"def a{rr}", f"def b{rr}", f"theorem {theorem}"):
                    if token not in special23:
                        raise ValueError(f"missing p2/p3 certificate {r} {j}: {token}")
            if 15 <= j < 92638:
                for token in (f"theorem {r}_retained_{j:05d}_absNorm",
                              f"theorem {r}_retained_{j:05d}"):
                    if token not in ordinary:
                        raise ValueError(f"missing ordinary interface: {token}")
                chunk = NS / "GeneratedPilotValuations" / f"Rows{row:03d}{row + 1:03d}.lean"
                chunk_text = text(chunk)
                token = f"theorem {r}_{j:05d}_pow_dvd"
                if token not in chunk_text:
                    raise ValueError(f"missing valuation interface: {chunk}: {token}")
            if j in (5, 6, 7):
                kind = {5: "vFour", 6: "vTwo", 7: "vThree"}[j]
                if f"theorem {r}_five_{kind}_dvd" not in five:
                    raise ValueError(f"missing p5 certificate {r} {j}")
            if j in (92638, 92639, 92640):
                which = {92638: "seven_quadratic_sq", 92639: "eleven_quadratic",
                         92640: "thirteen_quadratic_sq"}[j]
                if f"theorem {r}_{which}_dvd" not in quadratic:
                    raise ValueError(f"missing quadratic certificate {r} {j}")
        for prime in ("seventeen", "nineteen"):
            if f"theorem {r}_{prime}_ram_exact" not in ramified:
                raise ValueError(f"missing ramified certificate {r} {prime}")
        for token in (f"def {r}_a", f"def {r}_b"):
            if token not in theta:
                raise ValueError(f"missing theta-local coefficients {token}")

    lines = [
        "-- Generated by scripts/non-scalar/generate_pilot_assembly.py; do not edit.",
        "-- All local powers are discharged from their actual certificates.",
        "import NonScalar.PilotScaledAssembly",
        "import NonScalar.ClassRowCertificate",
        "import NonScalar.GeneratedSpecial23",
        "import NonScalar.GeneratedPilotValuations",
        "import NonScalar.GeneratedFiveAll",
        "import NonScalar.GeneratedQuadraticScaled",
        "import NonScalar.GeneratedPilotRamifiedLocal",
        "",
    ]
    for source in SOURCES:
        digest = hashlib.sha256(source.read_bytes()).hexdigest()
        lines.append(f"-- source-sha256 {source.relative_to(ROOT)} {digest}")
    lines += [
        "",
        "namespace Elkies28.NonScalar.GeneratedPilotAssembly",
        "",
        "open NumberField IsDedekindDomain Elkies28.K28RowSixteen",
        "open Elkies28.NonScalar.GeneratedPilotScaled",
        "",
        "noncomputable section",
        "",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 10000000",
        "",
    ]
    for row, entries in rows.items():
        r = f"row{row:05d}"
        ordinary_indices = [j for j, _ in entries if 15 <= j < 92638]
        lines += [
            f"/-- Actual row {row}: pairwise extended primes on its scaled support. -/",
            f"theorem {r}_scaled_pairwise :",
            f"    {r}_scaled.Pairwise fun a b =>",
            "      ClassRowFinal.extendedPrime a.1 ≠ ClassRowFinal.extendedPrime b.1 := by",
            f"  apply PilotScaledAssembly.pairwise_extendedPrime_of_sorted",
            f"    {r}_scaled {r}_ordinaryPositions {r}_ordinaryCertificates",
            f"  · exact {r}_scaled_sorted",
            "  · decide +kernel",
            "  · decide +kernel",
            f"  · exact {r}_ordinary_map",
            f"  · exact {r}_ordinaryKeys_pairwise",
            "  · decide +kernel",
            "",
            f"/-- Actual row {row}: exact absolute norm of the extended prime product. -/",
            f"theorem {r}_scaled_absNorm :",
            f"    (K28NonScalar.integralPrimePowerProduct ClassRowFinal.extendedPrime {r}_scaled).absNorm =",
            f"      (Algebra.norm ℤ (scaledRaw {r}_a {r}_b)).natAbs := by",
        ]
        for j, _ in entries:
            lines.extend(emit_norm_entry(row, j, ordinary))
        lines += [
            "  rw [PilotScaledAssembly.absNorm_integralPrimePowerProduct,",
            f"    {r}_norm_scaledRaw, ← {r}_normFactors_prod]",
            f"  simp only [{r}_scaled, {r}_normFactors, List.map_cons, List.map_nil,",
            "    List.prod_cons, List.prod_nil]",
            "  rw [" + ", ".join(f"hnorm_{j:05d}" for j, _ in entries) + "]",
            "",
            f"/-- Actual row {row}: every local power is discharged from a genuine certificate. -/",
            f"theorem {r}_scaled_dvd :",
            f"    ∀ p ∈ {r}_scaled,",
            "      (ClassRowFinal.extendedPrime p.1).asIdeal ^ p.2 ∣",
            f"        Ideal.span {{scaledRaw {r}_a {r}_b}} := by",
            "  intro p hp",
            f"  simp only [{r}_scaled, List.mem_cons, List.not_mem_nil, or_false] at hp",
            "  rcases hp with " + "|".join(["rfl"] * len(entries)),
        ]
        for j, e in entries:
            lines.append("  · " + emit_entry_proof(row, j, e)[0].strip())
            lines.extend(emit_entry_proof(row, j, e)[1:])
        lines += [
            "",
            f"/-- Actual row {row}: unconditional scaled principal-ideal factorization. -/",
            f"theorem {r}_scaledFactorization :",
            f"    K28NonScalar.integralPrimePowerProduct ClassRowFinal.extendedPrime {r}_scaled =",
            f"      Ideal.span {{scaledRaw {r}_a {r}_b}} := by",
            "  apply ScaledFactorization.integralPrimePowerProduct_eq_span_singleton",
            f"    ClassRowFinal.extendedPrime {r}_scaled (scaledRaw {r}_a {r}_b)",
            f"  · exact {r}_scaled_pairwise",
            f"  · exact {r}_scaled_dvd",
            f"  · exact {r}_scaled_absNorm",
            "",
            f"/-- Actual FullData row {row}: unconditional ordinary class relation. -/",
            f"theorem {r}_ordinaryPi :",
            f"    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨{row}, by decide⟩) = 0 := by",
            "  apply ClassRowFinal.ordinaryPi_A_row_eq_zero_of_scaled_and_c1",
            f"    (i := ⟨{row}, by decide⟩)",
            f"    (row := ClassRowCertificate.{r}_signed)",
            f"    (raw := {r}_raw) (den := {r}_den) (scaled := {r}_scaled)",
            f"    (a := {r}_a) (b := {r}_b)",
            f"  · exact ClassRowCertificate.{r}_A_row",
            "  · decide +kernel",
            f"  · exact {r}_merge",
            f"  · exact {r}_scaledFactorization",
            f"  · simpa only [{r}_den] using PilotScaledAssembly.pilotDenominator_factorization",
            "",
        ]
    for row in range(20):
        lines.append(f"#print axioms Elkies28.NonScalar.GeneratedPilotAssembly.row{row:05d}_scaledFactorization")
        lines.append(f"#print axioms Elkies28.NonScalar.GeneratedPilotAssembly.row{row:05d}_ordinaryPi")
    lines += ["", "end", "", "end Elkies28.NonScalar.GeneratedPilotAssembly", ""]
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--output", type=Path, default=OUT)
    args = parser.parse_args()
    generated = generate()
    if args.check:
        actual = args.output.read_text(encoding="utf-8")
        if actual != generated:
            raise SystemExit(f"stale generated file: {args.output}")
        print(f"OK: {args.output} replays exactly ({len(generated.splitlines())} lines)")
    else:
        args.output.write_text(generated, encoding="utf-8")
        print(f"wrote {args.output} ({len(generated.splitlines())} lines)")


if __name__ == "__main__":
    main()
