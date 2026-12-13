#!/usr/bin/env python3
"""Exact bounded residual-side data pilot, worker-b only: k = 17,...,32.

One ordinary Python process decodes the actual Krylov residualRow literals,
then at most sixteen non-scalar CSR rows and their RelationInput records.  It
reuses the frozen row-cert-data norm/Datum/CSR routines and independently checks
all returned arithmetic.  Rejections and tool failures remain explicit; nothing
is a Lean theorem or a class-group/mod-two-generation claim.
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
from pathlib import Path
import re
import sys
import time
import traceback

HERE = Path(__file__).resolve()
ROOT = HERE.parents[5]
GENERATION = HERE.parents[2]
sys.path.insert(0, str(GENERATION / "row-cert-data"))
import generate as frozen  # noqa: E402

FULL = ROOT / "proof" / "FullData"
PROOF = ROOT / "proof"
DATA = ROOT / "research" / "elkies28-rank" / "data"
PROBE = GENERATION / "residual-row-probe"
POSITIONS = list(range(17, 33))
POSITION_BASE = 83418
SCALAR_TAIL_START = 133640
ROW_BYTES = 16
ROW_WIDTH = 586


def relative(path: Path) -> str:
    return path.relative_to(ROOT).as_posix()


def use(path: Path) -> None:
    frozen.USED_SOURCES.add(path)


def targeted_columns(raw_coordinates: set[int]) -> dict[int, dict]:
    """Retain only requested Columns.txt records; stop after their maximum."""
    result = {}
    path = DATA / "Columns.txt"
    use(path)
    maximum = max(raw_coordinates)
    with path.open(encoding="utf-8") as handle:
        for expected, line in enumerate(handle):
            if expected > maximum:
                break
            raw_text, prime_text, label = line.split()
            assert int(raw_text) == expected
            if expected in raw_coordinates:
                result[expected] = {"rationalPrime": int(prime_text), "label": label}
    assert set(result) == raw_coordinates
    return result


def selected_relation_inputs(source_rows: set[int]) -> dict[int, dict]:
    """One streaming pass through max(source_rows), retaining only chosen rows."""
    result = {}
    path = DATA / "RelationInput.txt"
    use(path)
    with path.open(encoding="utf-8") as handle:
        for line_number, line in enumerate(handle, 1):
            source = line_number - 1
            if source in source_rows:
                values = ast.literal_eval(line.strip())
                assert isinstance(values, list) and len(values) == 4
                assert all(isinstance(x, int) for x in values)
                result[source] = {"relationInputLine": line_number,
                                  "producerMetadata": values}
            if source >= max(source_rows):
                break
    assert set(result) == source_rows
    return result


def actual_keep_inverse(raw_coordinates: set[int]) -> tuple[dict[int, int], dict]:
    """Targeted invCode then keepCode; preserve the 92638 deletion sentinel."""
    path = FULL / "Projection.lean"
    inverse = frozen.packed_slots(path, "invCodePage", frozen.RAW, 64, 17,
                                  sorted(raw_coordinates))
    assert all(value < frozen.RETAINED or value == frozen.RETAINED
               for value in inverse.values())
    proposed = {value for value in inverse.values() if value < frozen.RETAINED}
    keep = frozen.packed_slots(path, "keepCodePage", frozen.RETAINED, 64, 17,
                               sorted(proposed))
    result = {}
    raw_to_retained = []
    for raw in sorted(raw_coordinates):
        retained = inverse[raw]
        if retained == frozen.RETAINED:
            raw_to_retained.append({"rawCoordinate": raw, "invCode": retained,
                                    "retainedCoordinate": None, "deleted": True})
        else:
            assert keep[retained] == raw, (raw, retained, keep[retained])
            result[raw] = retained
            raw_to_retained.append({"rawCoordinate": raw, "invCode": retained,
                                    "retainedCoordinate": retained,
                                    "keepCodeAtRetained": keep[retained],
                                    "deleted": False})
    proof = {"method": "actual invCode(raw), then keepCode(invCode(raw)) only if < 92638",
             "inverseSlotsRead": len(inverse), "keepSlotsRead": len(keep),
             "deletedCoordinates": [x["rawCoordinate"] for x in raw_to_retained
                                    if x["deleted"]],
             "rawToRetained": raw_to_retained}
    return result, proof


def independent_decode(code: int):
    """Independent literal replay of the exact packed signed CSR convention."""
    count, tail = code % 131072, code // 131072
    result = []
    previous = -1
    for _ in range(count):
        tail, word = divmod(tail, 131072 * 32)
        field, raw = divmod(word, 131072)
        assert previous < raw < 92945 and 2 <= field < 32
        coefficient = (-1 if field % 2 else 1) * (field // 2)
        assert coefficient != 0
        result.append((raw, field, coefficient))
        previous = raw
    assert tail == 0
    return result


def tiny_prime(p: int) -> bool:
    if p < 2:
        return False
    if p % 2 == 0:
        return p == 2
    q = 3
    while q * q <= p:
        if p % q == 0:
            return False
        q += 2
    return True


def check_raw_and_datum_literals(x: dict) -> None:
    """Recheck actual raw leaf and selected/small literal-data provenance."""
    datum = x.get("datum")
    if datum is None:
        raw = x["rawCoordinate"]
        leaf = ROOT / x["rawDataEntry"]
        text = leaf.read_text(encoding="utf-8")
        body = text.split("def rawData : List Column := [", 1)[1].split(
            "]\n\ntheorem rawData_length", 1)[0]
        entries = [line.strip().rstrip(",") for line in body.splitlines() if line.strip()]
        assert entries[raw % 200] == x["rawDataEntryText"]
        source = (ROOT / x["rawColumnDefinition"]).read_text(encoding="utf-8")
        assert re.search(rf"noncomputable def column{raw:03d} : Column :=\s*"
                         rf"{x['columnConstructor']}\s+{raw}\s+{x['rationalPrime']}\b",
                         source)
        return
    raw, p = x["rawCoordinate"], x["rationalPrime"]
    assert datum["rawCoordinate"] == datum["rawColumn"] == raw
    assert datum["rationalPrime"] == p
    assert datum["datumName"] == f"Elkies28.{datum['datumName'].split('.')[-2]}.{datum['datumName'].split('.')[-1]}"
    match = re.fullmatch(r"Elkies28.K28Column.ofDatum Elkies28.(K28[A-Z]\d{3}).datum(\d{3})",
                         datum["rawDataEntryText"])
    assert match
    module, number = match.groups()
    assert datum["datumDefinition"] == f"proof/roots/{module}.lean"
    text = (ROOT / datum["datumDefinition"]).read_text(encoding="utf-8")
    found = re.search(rf"def datum{number} : Datum :=\s*"
                      rf"⟨{raw}, {p}, {datum['rawRoot']}, {datum['translatedRoot']}, "
                      rf"prime_{p}, exponent_{p},", text)
    assert found
    leaf_text = (ROOT / datum["rawDataEntry"]).read_text(encoding="utf-8")
    body = leaf_text.split("def rawData : List Column := [", 1)[1].split(
        "]\n\ntheorem rawData_length", 1)[0]
    entries = [line.strip().rstrip(",") for line in body.splitlines() if line.strip()]
    assert entries[raw % 200] == datum["rawDataEntryText"]
    assert datum["rawLeafListPosition"] == raw % 200


def independent_record_check(record: dict, code: int) -> dict:
    """Replay all signed norm, support, root, translation and valuation data."""
    entries = record["rawCSR"]["entries"]
    assert [(x["rawCoordinate"], x["signedField"], x["signedCoefficient"])
            for x in entries] == independent_decode(code)
    assert len(entries) == record["rawCSR"]["entryCount"]
    a, b = record["a"], record["b"]
    c1, k = frozen.C1, frozen.K
    s = a*c1 - b*k
    norm = s**3 + frozen.CUB_A*s*b**2 + frozen.CUB_C*b**3
    assert s == record["scaledNumeratorS"]
    assert norm == record["algebraicNorm"] != 0
    assert record["normSign"] == (-1 if norm < 0 else 1)
    assert record["absoluteNorm"] == abs(norm)
    remaining = abs(norm)
    multiplicities = {}
    for p in sorted({x["rationalPrime"] for x in entries}):
        exponent = 0
        while remaining % p == 0:
            remaining //= p
            exponent += 1
        if exponent:
            multiplicities[p] = exponent
    factors = {x["rationalPrime"]: x["multiplicity"]
               for x in record["absoluteNormFactorization"]}
    assert factors == multiplicities
    assert remaining == record["remainingCofactor"]
    product = math.prod(p**e for p, e in factors.items())
    assert product == record["factorProduct"]
    assert norm == record["normSign"] * product * remaining
    assert all(tiny_prime(p) for p in factors)
    datum_checks = 0
    for x in entries:
        p = x["rationalPrime"]
        raw = x["rawCoordinate"]
        assert tiny_prime(p)
        assert x["normMultiplicity"] == factors.get(p, 0)
        check_raw_and_datum_literals(x)
        if x["supportClass"] == "small_rational":
            assert p in frozen.SMALL_NINE
            continue
        if x["supportClass"] != "selected":
            assert x["supportClass"] == "unresolved"
            continue
        datum = x["datum"]
        c = x["selectedDatumChecks"]
        r, t = datum["rawRoot"], datum["translatedRoot"]
        assert c["rootCongruenceRemainder"] == (a+b*r) % p
        assert c["rootCongruenceExactNumerator"] == a+b*r
        if c["rootCongruenceRemainder"] == 0:
            assert a+b*r == p*c["rootCongruenceQuotient"]
        assert c["notPDividesB"] == (b % p != 0)
        assert c["bModP"] == b % p
        assert c["pDividesAlgebraicNormNatAbs"] == (norm % p == 0)
        if norm % p == 0:
            assert abs(norm) == p*c["absoluteNormDivisibilityQuotient"]
        assert c["pToMultiplicityPlusOneDoesNotDivideAlgebraicNormNatAbs"] == (
            norm % p**(factors[p]+1) != 0)
        assert c["c1ResidueNonzero"] == (c1 % p != 0)
        assert c["modelChangeRemainder"] == (-c1*r-k-t) % p
        assert c["translatedMonicRootRemainder"] == (
            t**3+frozen.CUB_A*t+frozen.CUB_C) % p
        assert c["externalTrialDivisionPrime"] and tiny_prime(p)
        assert x["expectedRawPrincipalExponentFromNormAtom"] == factors[p]
        assert x["decodedCoefficientMatchesNormAtom"] == (
            x["signedCoefficient"] == factors[p])
        datum_checks += 1
    accepted = record["candidateAcceptedForSmallPilot"]
    if accepted:
        assert not record["obstacles"] and not record["unaccountedNonzeroDecodedEntries"]
        assert remaining == 1 and record["factorizationComplete"]
        assert norm == record["normSign"] * product
        selected = record["selectedDatumCoordinates"]
        assert len({x["rationalPrime"] for x in selected}) == len(selected)
        assert all(x["signedCoefficient"] == factors[x["rationalPrime"]]
                   for x in selected)
        assert all(x["rationalPrime"] in frozen.SMALL_NINE or
                   x["rationalPrime"] in {y["rationalPrime"] for y in selected}
                   for x in record["absoluteNormFactorization"])
    return {"sourceRow": record["sourceRowTested"],
            "residualIndex": record["residualIndex"],
            "accepted": accepted, "rawEntries": len(entries),
            "selectedDatumArithmeticChecks": datum_checks,
            "allNormFactorsPrime": True, "signedNormEqualsSignTimesProductTimesCofactor": True,
            "rawCsrDatumAndSmallLiteralReplay": True}


def main() -> None:
    assert __debug__, "do not disable validation assertions with python -O"
    cpu0, wall0 = time.process_time(), time.perf_counter()
    use(HERE)
    frozen.verify_norm_definition()
    mechanism_files = [PROOF / "K28CertifiedRowKernel.lean",
                       PROOF / "K28NonScalarOutsideCertificate.lean",
                       PROOF / "K28LocalizedFiniteSparseSupport.lean",
                       PROOF / "K28LocalizedResidualRow.lean"]
    mechanism_text = {}
    for path in mechanism_files:
        use(path)
        mechanism_text[path.name] = path.read_text(encoding="utf-8")
    assert "def certifiedRow : Fin (p + d) → Fin rows" in mechanism_text["K28CertifiedRowKernel.lean"]
    assert "theorem outside_cancellation_of_norm_dvd" in mechanism_text["K28NonScalarOutsideCertificate.lean"]
    assert "theorem Amod_mulVec_characterEvaluation_of_finite_bad_support" in mechanism_text["K28LocalizedFiniteSparseSupport.lean"]

    residual_path = PROOF / "KrylovData" / "Tables" / "ResidualRow.lean"
    # Verify the entire 0..32 probe prefix, not just the positions being tested.
    prefix_slots = frozen.packed_slots(residual_path, "residualRowPage",
                                      frozen.RESIDUAL_COUNT, 64, 18, list(range(33)))
    sources = [prefix_slots[k] for k in POSITIONS]
    for path in (PROBE / "probe.stdout.log", PROBE / "Probe.lean"):
        use(path)
    probe_lines = (PROBE / "probe.stdout.log").read_text(encoding="utf-8").splitlines()
    probe_first32 = ast.literal_eval("\n".join(probe_lines[:2]))
    probe_non_scalar = ast.literal_eval(probe_lines[2])
    assert len(probe_first32) == 32
    assert [prefix_slots[k] for k in range(32)] == probe_first32
    # Probe.lean used `.take 4`; its second list is only the first four matches,
    # not the complete list of non-scalar positions among the first 32.
    assert [k for k in range(32) if prefix_slots[k] < SCALAR_TAIL_START][:4] == probe_non_scalar
    non_scalar = [k for k in POSITIONS if prefix_slots[k] < SCALAR_TAIL_START]
    source_rows = {prefix_slots[k] for k in non_scalar}
    assert len(source_rows) <= 16

    inspections = []
    for k in POSITIONS:
        source = prefix_slots[k]
        inspections.append({"residualIndex": k, "certifiedPosition": POSITION_BASE+k,
                            "sourceRow": source, "genuineNonScalarSourceLabel": source < 133640,
                            "status": "arithmetic-attempt" if source < 133640 else "skipped-scalar-tail",
                            "skipReason": None if source < 133640 else
                            "source >= 133640; existing scalar-tail case supplies no new residual relation"})
    if not source_rows:
        attempts, codes, columns, retention, producers = [], {}, {}, {}, {}
    else:
        codes = frozen.packed_slots(FULL / "Payload.lean", "rowCodePage", frozen.ROWS,
                                    ROW_BYTES, ROW_WIDTH, sorted(source_rows))
        decoded = {i: frozen.decode_raw_row(codes[i], i) for i in sorted(source_rows)}
        all_raw = {x["rawCoordinate"] for entries in decoded.values() for x in entries}
        columns = targeted_columns(all_raw)
        raw_retention, retention_proof = actual_keep_inverse(all_raw)
        producers = selected_relation_inputs(source_rows)
        attempts = []
        tool_failures = []
        for k in non_scalar:
            i = prefix_slots[k]
            occurrence = {"family": "residual", "candidateK": POSITION_BASE+k,
                          "residualIndex": k, "sourceRow": i}
            try:
                record = frozen.build_record(i, producers[i], decoded[i],
                                             raw_retention, columns, [occurrence])
                record["residualIndex"] = k
                record["certifiedPosition"] = POSITION_BASE+k
                record["rawCSR"]["packedRowCodeNat"] = codes[i]
                record["retentionLookupProof"] = {
                    "rawToRetained": [x for x in retention_proof["rawToRetained"]
                                      if x["rawCoordinate"] in
                                      {y["rawCoordinate"] for y in decoded[i]}],
                    "deletedSentinel": 92638,
                }
                record["exactPositionRelation"] = (
                    f"KrylovData.residualRow {k} = {i}; certified position {POSITION_BASE+k}")
                attempts.append(record)
            except Exception as exc:
                failure = {"sourceRow": i, "residualIndex": k,
                           "certifiedPosition": POSITION_BASE+k,
                           "status": "tool-or-literal-decoding-failure-not-a-math-impossibility",
                           "errorType": type(exc).__name__, "error": str(exc),
                           "traceback": traceback.format_exc()}
                tool_failures.append(failure)
                attempts.append(failure)
        validation = [independent_record_check(x, codes[x["sourceRowTested"]])
                      for x in attempts if "candidateAcceptedForSmallPilot" in x]
        retention = {"unionProof": retention_proof}

    accepted = [{"residualIndex": x["residualIndex"],
                 "certifiedPosition": x["certifiedPosition"],
                 "sourceRow": x["sourceRowTested"], "rawEntries": x["rawCSR"]["entryCount"],
                 "selected": len(x["selectedDatumCoordinates"]),
                 "small": x["rawCSR"]["entryCount"]-len(x["selectedDatumCoordinates"]),
                 "normSign": x["normSign"], "remainingCofactor": x["remainingCofactor"]}
                for x in attempts if x.get("candidateAcceptedForSmallPilot", False)]
    failures = [{"residualIndex": x["residualIndex"], "sourceRow": x["sourceRowTested"],
                 "remainingCofactor": x["remainingCofactor"], "obstacles": x["obstacles"]}
                for x in attempts if "candidateAcceptedForSmallPilot" in x
                and not x["candidateAcceptedForSmallPilot"]]
    input_hashes = {}
    for path in sorted(frozen.USED_SOURCES):
        payload = path.read_bytes()
        input_hashes[relative(path)] = {"bytes": len(payload),
                                       "sha256": hashlib.sha256(payload).hexdigest()}
    resource = {"pythonProcessCpuSecondsBeforeSerialization": time.process_time()-cpu0,
                "wallSecondsBeforeSerialization": time.perf_counter()-wall0,
                "oneNormalSingleProcessPythonRun": True,
                "fiveMinuteCpuBudgetRespected": time.process_time()-cpu0 < 300}
    document = {
        "schema": "elkies28.localized-residual-relation-batch.worker-b.v1",
        "scope": {
            "exclusiveResidualIndices": POSITIONS, "certifiedPositionFormula": "83418+k",
            "sourceRowsFromActualResidualRow": {str(k): prefix_slots[k] for k in POSITIONS},
            "probeFirst32ExactMatch": True, "probeFirstFourNonScalarPrefixMatch": probe_non_scalar,
            "candidateRowsInspected": len(non_scalar), "maximumCandidateRows": 16,
            "scalarTailStart": 133640, "noResidualSourceAtOrAboveTailAccepted": True,
            "targetedRawKeepDatumAndColumnLookupsOnly": True,
            "noFullBuildMatrixOrAll92945RawScanClassGroupBNFFourierLeanOrGP": True,
            "externalExactArithmeticDataOnlyNotLeanTheorems": True,
            "ordinaryMod2GenerationSeparateExplicitGap": True,
        },
        "interfaceEvidence": {
            "finiteSparseSupportTheorem": "Amod_mulVec_characterEvaluation_of_finite_bad_support",
            "outsideCancellation": "outside_cancellation_of_norm_dvd uses selected datum membership and exact norm divisibility; K28ValuationAtoms supplies selected norm-exponent targets; these discovery records compile neither theorem's hypotheses",
            "priorResidualProofStatus": "prior k0 proof/replay inspected as background only; no Lean launched by this worker",
        },
        "probePrefixFirst32": probe_first32,
        "inspections": inspections,
        "attempts": attempts,
        "acceptedCandidates": accepted,
        "exactAcceptedCount": len(accepted),
        "boundedArithmeticFailures": failures,
        "toolOrLiteralDecodingFailures": tool_failures if source_rows else [],
        "targetedRetentionEvidence": retention,
        "independentValidation": validation,
        "inputSourcesAndSha256": input_hashes,
        "resourceUse": resource,
    }
    out = HERE.parent / "discovery.json"
    out.write_text(json.dumps(document, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")
    validation_doc = {
        "schema": "elkies28.localized-residual-relation-batch.worker-b.validation.v1",
        "status": "pass" if len(validation) == len(non_scalar) else "partial-see-tool-failures",
        "records": validation,
        "acceptedCount": len(accepted),
        "attemptedNonScalarCount": len(non_scalar),
        "semanticStatus": "independent exact replay of external data; not Lean theorem certification",
    }
    (HERE.parent/"validation.json").write_text(
        json.dumps(validation_doc, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")
    lines = ["# Residual relation batch — worker-b (k=17..32)", "",
             "Bounded exact external arithmetic only; no Lean/GP was launched, and no generation theorem follows.", "",
             f"Inspected **{len(non_scalar)}** non-scalar positions; exact accepted count **{len(accepted)}**.",
             f"Tool/literal failures: **{len(document['toolOrLiteralDecodingFailures'])}**.",
             f"CPU before serialization: **{resource['pythonProcessCpuSecondsBeforeSerialization']:.6f} s**.",
             "", "| k | certified position | source | raw | selected | small | deleted | cofactor | accepted |",
             "|---:|---:|---:|---:|---:|---:|---:|---:|:---:|"]
    by_k = {x["residualIndex"]: x for x in attempts}
    for item in inspections:
        k, i = item["residualIndex"], item["sourceRow"]
        if item["status"] == "skipped-scalar-tail":
            lines.append(f"| {k} | {83418+k} | {i} | — | — | — | — | — | skipped scalar |")
            continue
        x = by_k[k]
        if "candidateAcceptedForSmallPilot" not in x:
            lines.append(f"| {k} | {83418+k} | {i} | tool failure | — | — | — | — | False |")
            continue
        selected = len(x["selectedDatumCoordinates"])
        lines.append(f"| {k} | {83418+k} | {i} | {x['rawCSR']['entryCount']} | {selected} | "
                     f"{x['rawCSR']['entryCount']-selected} | {len(x['deletedRawCoordinates'])} | "
                     f"{x['remainingCofactor']} | {x['candidateAcceptedForSmallPilot']} |")
    lines += ["", "## Interpretation and reproduction", "",
              "Acceptance requires the complete literal signed norm and support-prime factorization (unit remaining cofactor), actual CSR decode and inverse/keep checks, actual Datum roots and translated roots, norm valuations equal to nonzero selected signed coefficients, explicit SmallNine entries, and finite selected-prime injectivity. Every failure is listed in `discovery.json`; no impossibility assertion is made.",
              "", "Run from the repository root in one ordinary Python process:", "",
              "```powershell", f"$py = '{sys.executable}'",
              "& $py -B research/elkies28-rank/generation/residual-relation-batch/worker-b/pilot.py", "```", "",
              "The bare `python` command resolves to a non-working WindowsApps stub on this host; use the explicit bundled interpreter shown above.",
              "The script writes `discovery.json`, `validation.json`, and this report. Full exact records, all literal input paths with byte counts/SHA-256 hashes, failures, resources, and the actual probe/table agreement are in `discovery.json`. The pre-existing k0 proof is separate evidence, not a theorem generated here. No ordinary integral row relation, `hgen`, ordinary `PiModTwo` surjectivity, or mod-two generation is asserted.", ""]
    (HERE.parent/"README.md").write_text("\n".join(lines), encoding="utf-8")
    print(json.dumps({"schema": document["schema"], "positions": POSITIONS,
                      "sources": {str(k): prefix_slots[k] for k in POSITIONS},
                      "nonScalarInspected": len(non_scalar), "accepted": accepted,
                      "arithmeticFailures": failures,
                      "toolFailures": document["toolOrLiteralDecodingFailures"],
                      "resourceUse": resource}, indent=2))


if __name__ == "__main__":
    main()
