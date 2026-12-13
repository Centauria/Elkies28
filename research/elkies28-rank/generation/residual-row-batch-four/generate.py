#!/usr/bin/env python3
"""Deterministically rebuild and render exactly residual slots 31,34,35,36.

Only four ResidualRow slots, their packed CSR rows and producer lines, and raw
columns occurring in those rows are materialized.  The external discovery
records are replayed and checked, never imported as Lean matrix facts.
`--check` regenerates and byte-compares all three artifacts without writing.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import math
from pathlib import Path
import re
import sys
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve()
ROOT = HERE.parents[4]
OUT = HERE.parent
GENERATION = HERE.parents[1]
# Reuse only the audited pure Lean-rendering helpers.  Its main routine is not run.
# A unique module name avoids the helper's own generic `import generate` collision.
sys.path.insert(0, str(GENERATION / "residual-row-batch-one"))
_spec = importlib.util.spec_from_file_location(
    "_residual_batch_one_template", GENERATION / "residual-row-batch-one" / "generate.py")
assert _spec is not None and _spec.loader is not None
template = importlib.util.module_from_spec(_spec)
sys.modules[_spec.name] = template
_spec.loader.exec_module(template)

frozen = template.frozen
prior = template.prior
SOURCE = ROOT / "proof" / "K28ResidualRowBatchFour.lean"
DISCOVERY = OUT / "accepted.json"
TARGETS = ((31, 70298, 83449), (34, 56179, 83452),
           (35, 38939, 83453), (36, 124919, 83454))
SMALL_NINE = {2, 3, 5, 7, 11, 13, 17, 19, 48463}


def relative(path: Path) -> str:
    return path.relative_to(ROOT).as_posix()


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def render(records) -> str:
    header = """import K28UniformCSRPrincipalRelations
import KrylovData.Tables.ResidualRow
import K28CertifiedRowKernel
import K28Audit.AxiomCheck

/-!
# Four literal residual-row localized matrix relations (slots 31,34,35,36)

Only source rows 70298, 56179, 38939 and 124919 are treated, at certified
positions 83449, 83452, 83453 and 83454 respectively.  The proofs use actual
rawData/ofDatum entries and finite RootCert families.  Coefficients are grouped
by `finiteExponents`; each concrete selected-prime family is proved injective
from its own pairwise-distinct rational primes.  There is no retained-coordinate
family, global raw-prime injectivity, family quantification, generation or rank
statement here.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28ResidualRowBatchFour

noncomputable section
open scoped Classical

open Elkies28.FactorRingTransport Elkies28.LargeRamifiedFactorCover
open Elkies28.PackedCSR Elkies28.K28OrdinaryPresentation
open Elkies28.K28CompactRoot Elkies28.K28CompactRoot.RawRoot
open Elkies28.K28RawPrincipalRelations Elkies28.K28LocalizedRawRelations
open Elkies28.K28UniversalPrincipalRelations Elkies28.K28ValuationAtoms
open Elkies28.K28RawKummer Elkies28.K28NonScalarOutsideCertificate
open Elkies28.K28LocalizedMod2Characters Elkies28.K28LocalizedPrincipalRelations
open Elkies28.K28LocalizedSparseRow Elkies28.K28LocalizedFiniteSparseSupport
open Elkies28.K28NormParity Elkies28.K28TwoLocal Elkies28.ClassRankMatrix
open Elkies28.K28RootDatum Elkies28.K28LinearFactorNorm Elkies28.K28CertifiedRowKernel
open Elkies28.K28SmallLocalization Elkies28.K28UniformCSRPrincipalRelations
open Elkies28.K28PrimeThree

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- Finite decoded support in original raw coordinates. -/
private theorem smallRawCoordinate_of_original_support {n m : ℕ}
    (es : List Entry) (selected : Fin n → Fin 92945)
    (bad : Fin m → Fin 92945) (badPrime : Fin m → ℕ)
    (hbad : ∀ j, (badPrime j).Prime ∧
      below (rawPrime (bad j)) = badPrime j ∧ SmallNine (badPrime j))
    (hbound : ∀ e ∈ es, e.1 < 92945)
    (hsupport : ∀ e ∈ es, (∃ j, e.1 = (selected j).val) ∨
      (∃ j, e.1 = (bad j).val))
    (c : Fin 92945) (hc : lookup es c.val ≠ 0)
    (hout : c ∉ Set.range selected) : SmallRawCoordinate c := by
  obtain ⟨e, he, hcol⟩ := mem_of_lookup_ne_zero hc
  have hbe := hbound e he
  have hce : c = (⟨e.1, hbe⟩ : Fin 92945) := Fin.ext hcol.symm
  subst c
  rcases hsupport e he with hselected | hsmall
  · exact (hout (by
      obtain ⟨j, hj⟩ := hselected
      exact ⟨j, Fin.ext hj.symm⟩)).elim
  · obtain ⟨j, hj⟩ := hsmall
    have hcj : (⟨e.1, hbe⟩ : Fin 92945) = bad j := Fin.ext hj
    exact ⟨badPrime j, (hbad j).1, by simpa only [hcj] using (hbad j).2.1,
      (hbad j).2.2⟩

"""
    tail = """end
end Elkies28.K28ResidualRowBatchFour
"""
    text = header + "".join(template.render_row(record) for record in records) + tail
    assert re.search(r"\b(sorry|admit|native_decide|unsafe)\b", text) is None
    assert "ordinary_injective" not in text and "Retained" not in text
    assert text.count("Amod_mulVec_characterEvaluation_of_rootCert_mapDomain") == 4
    assert text.count("assert_axioms_only") == 12
    assert text.count("Algebra.norm ℤ") == 12
    return text


def collect():
    frozen.verify_norm_definition()
    document = json.loads(DISCOVERY.read_text(encoding="utf-8"))
    assert document["status"] == "external-data-for-later-independent-Lean-proof-only"
    assert document["retainedTriples"] == [list(x) for x in TARGETS]
    found = {record.get("residualIndex"): record for record in document["records"]}
    assert set(found) == {x[0] for x in TARGETS}
    slots = [x[0] for x in TARGETS]
    residual_path = ROOT / "proof" / "KrylovData" / "Tables" / "ResidualRow.lean"
    prior.use(residual_path)
    residual = frozen.packed_slots(residual_path, "residualRowPage",
                                   frozen.RESIDUAL_COUNT, 64, 18, slots)
    assert [residual[slot] for slot, _, _ in TARGETS] == [x[1] for x in TARGETS]
    source_rows = {x[1] for x in TARGETS}
    producers = prior.selected_relation_inputs(source_rows)
    codes = frozen.packed_slots(ROOT / "proof" / "FullData" / "Payload.lean", "rowCodePage",
                                frozen.ROWS, 16, 586, sorted(source_rows))
    decoded = {i: frozen.decode_raw_row(codes[i], i) for i in sorted(source_rows)}
    all_raw = {x["rawCoordinate"] for entries in decoded.values() for x in entries}
    columns = prior.targeted_columns(all_raw)
    records = []
    checks = []
    for slot, source, k in TARGETS:
        record = found[slot]
        assert record["sourceRowTested"] == source and record["certifiedPosition"] == k
        assert k == frozen.PIVOT_COUNT + slot and k - slot == 83418
        assert record["exactPositionRelation"] == (
            f"KrylovData.residualRow {slot} = {source}; certified position {k}")
        assert record["candidateAcceptedForSmallPilot"] and record["factorizationComplete"]
        assert record["remainingCofactor"] == 1 and not record["obstacles"]
        assert not record["unaccountedNonzeroDecodedEntries"]
        assert record["producerMetadata"] == producers[source]["producerMetadata"]
        assert record["relationInputLine"] == producers[source]["relationInputLine"]
        code = codes[source]
        assert record["rawCSR"]["packedRowCodeNat"] == code
        checks.append(prior.independent_record_check(record, code))
        entries = record["rawCSR"]["entries"]
        assert [(x["rawCoordinate"], x["signedField"], x["signedCoefficient"])
                for x in entries] == [
                    (x["rawCoordinate"], x["signedField"], x["signedCoefficient"])
                    for x in decoded[source]]
        selected = record["selectedDatumCoordinates"]
        small = [x for x in entries if x["supportClass"] == "small_rational"]
        assert len(entries) == len(selected) + len(small)
        assert len({x["rawCoordinate"] for x in selected}) == len(selected)
        assert len({x["rationalPrime"] for x in selected}) == len(selected)
        assert all(x["supportClass"] == "small_rational" and x["rationalPrime"] in SMALL_NINE
                   for x in small)
        assert all(x["signedCoefficient"] == x["expectedRawPrincipalExponentFromNormAtom"] and
                   x["signedField"] == 2 * x["signedCoefficient"] for x in selected)
        assert all(x["rationalPrime"] not in SMALL_NINE for x in selected)
        assert all(x["signedCoefficient"] ==
                   (x["signedField"] // 2) * (-1 if x["signedField"] % 2 else 1)
                   for x in entries)
        assert all(columns[x["rawCoordinate"]]["rationalPrime"] == x["rationalPrime"]
                   for x in entries)
        factors = {x["rationalPrime"]: x["multiplicity"]
                   for x in record["absoluteNormFactorization"]}
        assert math.prod(q ** e for q, e in factors.items()) == record["absoluteNorm"]
        assert record["algebraicNorm"] == record["normSign"] * record["absoluteNorm"]
        for x in entries:
            if x["supportClass"] == "selected":
                d = x["datum"]
                for key in ("rawDataEntry", "datumDefinition"):
                    prior.use(ROOT / d[key])
            else:
                for key in ("rawDataEntry", "rawColumnDefinition"):
                    prior.use(ROOT / x[key])
        records.append(record)
    prior.use(DISCOVERY)
    prior.use(HERE)
    prior.use(template.HERE)
    prior.use(GENERATION / "residual-relation-batch" / "worker-b" / "pilot.py")
    prior.use(GENERATION / "row-cert-data" / "generate.py")
    for name in ("K28UniformCSRPrincipalRelations.lean", "K28ValuationAtoms.lean",
                 "K28NonScalarOutsideCertificate.lean", "K28CertifiedRowKernel.lean"):
        prior.use(ROOT / "proof" / name)
    inputs = {relative(path): {"bytes": path.stat().st_size, "sha256": digest(path)}
              for path in sorted(frozen.USED_SOURCES)}
    return document, records, checks, residual, inputs


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    assert __debug__, "validation assertions must remain enabled"
    started_cpu, started_wall = time.process_time(), time.perf_counter()
    _external, records, checks, residual, inputs = collect()
    text = render(records)
    compact = {
        "schema": "elkies28.localized-residual-row-batch-four.targets.v1",
        "discoveryStatus": "external replay data only; the Lean file is separately compiled",
        "actualProducerOutput": relative(DISCOVERY),
        "targetTriples": [{"residualSlot": s, "sourceRow": i, "certifiedRow": k}
                          for s, i, k in TARGETS],
        "records": [template.slim_record(x) for x in records],
    }
    validation = {
        "schema": "elkies28.localized-residual-row-batch-four.validation.v1",
        "status": "external-data-and-rendering-pass-not-a-lean-build",
        "residualSlotsRebuiltFromResidualRow": {str(s): residual[s] for s, _, _ in TARGETS},
        "actualSelectedRecordSource": relative(DISCOVERY),
        "independentRecordChecks": checks,
        "allFourAccepted": True,
        "allAlgebraicNormSignsReplayed": {str(x["sourceRowTested"]): x["normSign"] for x in records},
        "allSelectedCoefficientSignsAndExactFactorExponentsReplayed": True,
        "allSelectedPrimesLocallyDistinct": True,
        "allSelectedRawCoordinatesLocallyDistinct": True,
        "rawDataAndDatumLiteralReplay": True,
        "retainedCoordinatesUsedByLeanProof": False,
        "finiteExponentsAggregateRequired": True,
        "nonInjectiveSelectedFibrePresent": False,
        "forbiddenComputationUsed": False,
        "inputSourcesAndSha256": inputs,
    }
    artifacts = {SOURCE: text.encode("utf-8"), OUT / "targets.json": template.json_bytes(compact),
                 OUT / "validation.json": template.json_bytes(validation)}
    if args.check:
        for path, expected in artifacts.items():
            assert path.is_file(), f"missing replay artifact: {path}"
            assert path.read_bytes() == expected, f"replay mismatch: {path}"
    else:
        for path, payload in artifacts.items():
            path.write_bytes(payload)
    print(json.dumps({
        "status": "check-pass" if args.check else "generated",
        "source": relative(SOURCE), "sourceSha256": hashlib.sha256(artifacts[SOURCE]).hexdigest(),
        "lineCount": len(text.splitlines()),
        "targets": [{"slot": x["residualIndex"], "source": x["sourceRowTested"],
                     "certified": x["certifiedPosition"], "entries": x["rawCSR"]["entryCount"],
                     "selected": len(x["selectedDatumCoordinates"]),
                     "sign": x["normSign"]} for x in records],
        "processCpuSeconds": time.process_time() - started_cpu,
        "wallSeconds": time.perf_counter() - started_wall,
    }, indent=2))


if __name__ == "__main__":
    main()
