#!/usr/bin/env python3
"""Worker A: exact external data for selected residual k=1,...,16.

Selection is by actual KrylovData.residualRow order.  A selected position has
source < 133640 and a nonempty decoded signed raw CSR row; k0 is decoded only
as the already-certified 34672 anchor and is not rediscovered here.  At most 64
non-scalar residual rows have their CSR slots materialized, and at most the 16
assigned nonzero positions receive producer/norm/Datum processing.

This is integer/file discovery and self-validation, not a Lean theorem, a
class-group computation, or a proof of ordinary mod-two generation.  It imports
only the existing row-cert-data decoder/arithmetic routines.  Sources are read
only for actual table/CSR/keep/rawData/Datum positions and their literal files.
No general factorization is done: division is only by primes in decoded support.
"""
from __future__ import annotations

import ast
import ctypes
import hashlib
import json
import math
from pathlib import Path
import re
import sys
import time
import traceback

CPU0 = time.process_time()
WALL0 = time.perf_counter()
MAX_CANDIDATE_ROWS = 64
ASSIGNED_K = tuple(range(1, 17))
MAX_CPU_SECONDS = 280.0
MAX_WALL_SECONDS = 300.0

HERE = Path(__file__).resolve()
OUT = HERE.parent
ROOT = HERE.parents[5]
PROOF = ROOT / "proof"
DATA = ROOT / "research" / "elkies28-rank" / "data"
FULL = PROOF / "FullData"
FROZEN_DIR = ROOT / "research" / "elkies28-rank" / "generation" / "row-cert-data"
sys.path.insert(0, str(FROZEN_DIR))
import generate as frozen  # noqa: E402

RESIDUAL = PROOF / "KrylovData" / "Tables" / "ResidualRow.lean"
PROBE = ROOT / "research" / "elkies28-rank" / "generation" / "residual-row-probe" / "probe.stdout.log"
K0_DIR = ROOT / "research" / "elkies28-rank" / "generation" / "residual-row-zero"
PILOT_JSON = OUT / "pilot.json"
NON_SCALAR_CUTOFF = 133640


def relative(path: Path) -> str:
    return path.relative_to(ROOT).as_posix()


def resource_use() -> dict:
    class Counters(ctypes.Structure):
        _fields_ = [(name, ctypes.c_size_t if index == 2 else ctypes.c_ulong)
                    for index, name in enumerate([
                        "cb", "pageFaultCount", "peakWorkingSetSize",
                        "workingSetSize", "quotaPeakPagedPoolUsage",
                        "quotaPagedPoolUsage", "quotaPeakNonPagedPoolUsage",
                        "quotaNonPagedPoolUsage", "pagefileUsage",
                        "peakPagefileUsage",
                    ])]
    peak = None
    if sys.platform == "win32":
        counters = Counters()
        counters.cb = ctypes.sizeof(counters)
        ok = ctypes.windll.psapi.GetProcessMemoryInfo(
            ctypes.windll.kernel32.GetCurrentProcess(),
            ctypes.byref(counters), ctypes.sizeof(counters))
        if ok:
            peak = counters.peakWorkingSetSize
    return {
        "pythonProcessCpuSeconds": time.process_time() - CPU0,
        "wallSeconds": time.perf_counter() - WALL0,
        "peakWorkingSetBytes": peak,
        "pythonProcessesUsedConcurrently": 1,
        "leanOrGpProcessesLaunched": 0,
    }


def source_hashes() -> dict[str, str]:
    return {
        relative(path): hashlib.sha256(path.read_bytes()).hexdigest()
        for path in sorted(frozen.USED_SOURCES)
    }


def target_relation_inputs(sources: set[int]) -> dict[int, dict]:
    """One bounded prefix stream; retain only requested source lines."""
    path = DATA / "RelationInput.txt"
    frozen.USED_SOURCES.add(path)
    wanted = set(sources)
    result = {}
    if not wanted:
        return result
    maximum = max(wanted)
    with path.open(encoding="utf-8") as handle:
        for line_number, line in enumerate(handle, start=1):
            source = line_number - 1
            if source in wanted:
                metadata = ast.literal_eval(line.strip())
                assert isinstance(metadata, list) and len(metadata) == 4
                assert all(isinstance(x, int) for x in metadata)
                assert line.endswith("\n")
                result[source] = {
                    "relationInputLine": line_number,
                    "relationInputLiteral": line.rstrip("\r\n"),
                    "producerMetadata": metadata,
                }
                wanted.remove(source)
            if source >= maximum or not wanted:
                break
    assert not wanted, f"missing requested producer rows: {sorted(wanted)}"
    return result


def targeted_columns(raw_coordinates: set[int]) -> dict[int, dict]:
    """One stream through only the largest actual support coordinate."""
    path = DATA / "Columns.txt"
    frozen.USED_SOURCES.add(path)
    wanted = set(raw_coordinates)
    result = {}
    if not wanted:
        return result
    maximum = max(wanted)
    with path.open(encoding="utf-8") as handle:
        for raw, line in enumerate(handle):
            if raw in wanted:
                raw_text, prime_text, label = line.split()
                assert int(raw_text) == raw
                result[raw] = {
                    "rationalPrime": int(prime_text),
                    "label": label,
                    "columnsLiteral": line.rstrip("\r\n"),
                }
            if raw >= maximum:
                break
    assert wanted == set(result)
    return result


def targeted_keep_inverse(raw_coordinates: set[int]) -> tuple[dict[int, int | None], list[dict]]:
    """Use invCode(raw), then keep(invCode(raw)); 92638 means deleted."""
    raws = sorted(raw_coordinates)
    inverse = frozen.packed_slots(
        FULL / "Projection.lean", "invCodePage", frozen.RAW, 64, 17, raws)
    retained_slots = sorted({inverse[r] for r in raws if inverse[r] < frozen.RETAINED})
    confirm = frozen.packed_slots(
        FULL / "Projection.lean", "keepCodePage", frozen.RETAINED, 64, 17,
        retained_slots)
    result = {}
    evidence = []
    for raw in raws:
        retained = inverse[raw]
        assert 0 <= retained <= frozen.RETAINED
        if retained == frozen.RETAINED:
            actual = None
            checked_keep = None
        else:
            checked_keep = confirm[retained]
            assert checked_keep == raw, (raw, retained, checked_keep)
            actual = retained
        result[raw] = actual
        evidence.append({
            "rawCoordinate": raw,
            "invCode": retained,
            "deletedSentinel": retained == frozen.RETAINED,
            "retainedCoordinate": actual,
            "keepAtInvCode": checked_keep,
            "roundTripExact": actual is None or checked_keep == raw,
        })
    return result, evidence


def trial_prime(p: int) -> bool:
    """Independent exact trial division; no probable-prime predicate."""
    if p < 2:
        return False
    if p % 2 == 0:
        return p == 2
    if p % 3 == 0:
        return p == 3
    q, step = 5, 2
    while q * q <= p:
        if p % q == 0:
            return False
        q, step = q + step, 6 - step
    return True


def failure_record(row: dict, producer: dict, entries: list[dict], obstacle: str) -> dict:
    """A precise early arithmetic failure; never turn it into impossibility."""
    a, b = producer["producerMetadata"][:2]
    return {
        "discoveryStatus": "external exact data only; bounded failed condition, not impossibility",
        **row,
        **producer,
        "sourceRowTested": row["sourceRow"],
        "a": a,
        "b": b,
        "rawCSR": {"entryCount": len(entries), "entries": entries},
        "obstacles": [{"obstacle": obstacle}],
        "candidateAcceptedForSmallPilot": False,
        "acceptedExactData": False,
    }


def enrich_record(record: dict, row: dict, keep_inverse: dict[int, int | None]) -> dict:
    """Add explicit norm/outside/support facts and require genuine raw entries."""
    entries = record["rawCSR"]["entries"]
    assert entries and record["sourceRowTested"] < NON_SCALAR_CUTOFF
    assert record["aIsNonzeroOrBIsNonzero"]
    norm = record["algebraicNorm"]
    sign = record["normSign"]
    product = record["factorProduct"]
    assert norm != 0 and sign in {-1, 1}
    assert norm == sign * record["absoluteNorm"]
    factors = record["absoluteNormFactorization"]
    factor_by_prime = {x["rationalPrime"]: x for x in factors}
    assert len(factor_by_prime) == len(factors)
    assert math.prod(x["primeDivisorExactPower"] for x in factors) == product
    assert product == abs(norm)
    assert all(x["multiplicity"] >= 1 for x in factors)
    assert all(x["primeDivisorExactPower"] == x["rationalPrime"] ** x["multiplicity"]
               for x in factors)
    assert all(trial_prime(x["rationalPrime"]) for x in factors)
    for entry in entries:
        p = entry["rationalPrime"]
        assert trial_prime(p)
        entry["exactTrialDivisionPrimality"] = True
        raw = entry["rawCoordinate"]
        assert keep_inverse[raw] == entry["retainedCoordinate"]
        if entry["supportClass"] == "small_rational":
            assert p in frozen.SMALL_NINE
            assert entry["smallRationalEvidence"]["smallNineMember"]
            assert "datum" in entry or "rawColumnDefinition" in entry
        elif entry["supportClass"] == "selected":
            assert entry["retainedCoordinate"] is not None
            checks = entry["selectedDatumChecks"]
            assert checks["rawColumnBound"] and checks["notPDividesB"]
            assert checks["rootCongruenceRemainder"] == 0
            assert checks["rootCongruenceExactNumerator"] == record["a"] + record["b"] * entry["datum"]["rawRoot"]
            assert checks["rootCongruenceExactNumerator"] == p * checks["rootCongruenceQuotient"]
            assert checks["pDividesAlgebraicNormNatAbs"]
            assert abs(norm) == p * checks["absoluteNormDivisibilityQuotient"]
            multiplicity = factor_by_prime[p]["multiplicity"]
            assert multiplicity == entry["normMultiplicity"]
            assert norm % p**(multiplicity + 1) != 0
            assert checks["pToMultiplicityPlusOneDoesNotDivideAlgebraicNormNatAbs"]
            assert checks["modelChangeRemainder"] == 0
            assert checks["translatedMonicRootRemainder"] == 0
            assert checks["c1ResidueNonzero"]
            assert checks["externalTrialDivisionPrime"]
            assert entry["expectedRawPrincipalExponentFromNormAtom"] == multiplicity
            assert entry["decodedCoefficientMatchesNormAtom"]
    selected = record["selectedDatumCoordinates"]
    small = [x for x in entries if x["supportClass"] == "small_rational"]
    assert len(entries) == len(selected) + len(small)
    assert selected
    assert len({x["rationalPrime"] for x in selected}) == len(selected)
    for factor in factors:
        p = factor["rationalPrime"]
        if factor["class"] == "c1":
            assert p in frozen.C1_FACTORS and frozen.C1 % p == 0
        elif factor["class"] == "small_other":
            assert p in {3, 48463} and p in frozen.SMALL_NINE
        elif factor["class"] == "selected":
            assert p in {x["rationalPrime"] for x in selected}
        else:
            raise AssertionError(f"unclassified factor {p}")
    record["exactSignedNormProduct"] = {
        "algebraicNorm": norm,
        "normSign": sign,
        "absoluteNorm": abs(norm),
        "primePowerProduct": product,
        "signedReconstructionExact": norm == sign * product,
        "idealAbsNormTarget": abs(norm),
        "meaning": "linearNorm of actual scaledRaw a,b; absolute value is the intended ideal-span absNorm literal",
    }
    record["outsideCancellationExactData"] = {
        "remainingCofactor": record["remainingCofactor"],
        "factorProductEqualsAbsoluteNorm": product == abs(norm),
        "everyPrimeFactorExactlyChecked": True,
        "everyFactorClassified": True,
        "coverClasses": ["c1", "small_other", "selected"],
        "selectedPrimesPairwiseDistinct": True,
        "smallNineSupportCoordinates": [x["rawCoordinate"] for x in small],
    }
    record["localizedFiniteSupportExactData"] = {
        "schema": "same literal hypotheses as Amod_mulVec_characterEvaluation_of_finite_bad_support",
        "nonzeroRawCSREntries": len(entries),
        "selectedCount": len(selected),
        "smallNineCount": len(small),
        "deletedNonzeroCount": len(record["deletedRawCoordinates"]),
        "unaccountedEntries": record["unaccountedNonzeroDecodedEntries"],
        "status": "external data only; no new Lean theorem has been compiled",
    }
    record["acceptedExactData"] = bool(record["candidateAcceptedForSmallPilot"])
    assert record["acceptedExactData"] == (not record["obstacles"] and record["remainingCofactor"] == 1
                                           and record["factorizationComplete"])
    return record


def independent_record_check(record: dict, keep_evidence: dict[int, dict], hashes: dict[str, str]) -> dict:
    """Recompute integer identities from emitted fields, without frozen builders."""
    assert record["discoveryStatus"].startswith("external exact data only")
    source = record["sourceRowTested"]
    if not record.get("acceptedExactData", False):
        assert record["obstacles"]
        return {"sourceRow": source, "accepted": False, "obstacles": record["obstacles"]}
    a, b = record["a"], record["b"]
    assert a != 0 or b != 0
    constants = record["normConstants"]
    c1, k = constants["c1"], constants["k"]
    cub_a, cub_c = constants["cubA"], constants["cubC"]
    assert (c1, k, cub_a, cub_c) == (frozen.C1, frozen.K, frozen.CUB_A, frozen.CUB_C)
    s = a*c1 - b*k
    norm = s**3 + cub_a*s*b**2 + cub_c*b**3
    assert s == record["scaledNumeratorS"]
    assert norm == record["algebraicNorm"] != 0
    assert record["normSign"] == (-1 if norm < 0 else 1)
    assert abs(norm) == record["absoluteNorm"] == record["factorProduct"]
    assert record["remainingCofactor"] == 1 and record["factorizationComplete"]
    factors = record["absoluteNormFactorization"]
    factor_map = {}
    for factor in factors:
        p, e = factor["rationalPrime"], factor["multiplicity"]
        assert p not in factor_map and e >= 1 and trial_prime(p)
        assert p**e == factor["primeDivisorExactPower"]
        assert abs(norm) % p**e == 0 and abs(norm) % p**(e + 1) != 0
        assert factor["class"] in {"c1", "small_other", "selected"}
        factor_map[p] = e
    assert math.prod(p**e for p, e in factor_map.items()) == abs(norm)
    entries = record["rawCSR"]["entries"]
    assert entries == sorted(entries, key=lambda x: x["rawCoordinate"])
    assert len({x["rawCoordinate"] for x in entries}) == len(entries)
    selected = []
    small = []
    for entry in entries:
        raw, field, coefficient = entry["rawCoordinate"], entry["signedField"], entry["signedCoefficient"]
        p = entry["rationalPrime"]
        assert 0 <= raw < 92945 and coefficient != 0 and trial_prime(p)
        assert field == 2*abs(coefficient) + (coefficient < 0)
        assert entry["normMultiplicity"] == factor_map.get(p, 0)
        evidence = keep_evidence[raw]
        assert evidence["keepAtInvCode"] == raw or evidence["deletedSentinel"]
        assert evidence["retainedCoordinate"] == entry["retainedCoordinate"]
        leaf_path = entry.get("datum", entry)["rawDataEntry"]
        assert leaf_path in hashes
        if entry["supportClass"] == "small_rational":
            assert p in {2, 3, 5, 7, 11, 13, 17, 19, 48463}
            small.append(entry)
            if "datum" in entry:
                assert entry["datum"]["datumDefinition"] in hashes
            else:
                assert entry["rawColumnDefinition"] in hashes
            continue
        assert entry["supportClass"] == "selected" and entry["retainedCoordinate"] is not None
        selected.append(entry)
        datum = entry["datum"]
        r, t = datum["rawRoot"], datum["translatedRoot"]
        assert datum["rawCoordinate"] == datum["rawColumn"] == raw
        assert datum["rationalPrime"] == p and datum["rawLeafListPosition"] == raw % 200
        assert datum["datumDefinition"] in hashes and datum["rawDataEntry"] in hashes
        assert p not in {2, 3, 5, 7, 11, 13, 17, 19, 48463}
        assert b % p != 0 and c1 % p != 0
        assert (a + b*r) % p == 0
        assert (-c1*r-k-t) % p == 0
        assert (t**3+cub_a*t+cub_c) % p == 0
        assert coefficient == factor_map[p] == entry["expectedRawPrincipalExponentFromNormAtom"]
    assert selected == record["selectedDatumCoordinates"] and selected
    assert len({x["rationalPrime"] for x in selected}) == len(selected)
    assert not record["obstacles"] and not record["unaccountedNonzeroDecodedEntries"]
    assert len(entries) == len(selected) + len(small)
    occurrence = record["naturalCertifiedFamilyOccurrences"]
    assert len(occurrence) == 1 and occurrence[0]["family"] == "residual"
    assert occurrence[0]["candidateK"] == 83418 + occurrence[0]["residualIndex"]
    assert occurrence[0]["residualIndex"] == record["residualTableIndex"]
    assert occurrence[0]["selectedK"] == record["selectedResidualK"]
    return {
        "sourceRow": source,
        "selectedResidualK": record["selectedResidualK"],
        "accepted": True,
        "rawEntries": len(entries),
        "selected": len(selected),
        "smallNine": len(small),
        "deletedNonzero": len(record["deletedRawCoordinates"]),
        "normSign": record["normSign"],
        "factorCount": len(factors),
        "exactIntegerRecheck": "pass",
    }


def verify_prior_k0(residual_rows: list[int]) -> dict:
    """Use the lead replay as a receipt, never as a replacement for new checks."""
    discovery_path = K0_DIR / "discovery.json"
    prior = json.loads(frozen.source_text(discovery_path))
    record = prior["acceptedCandidate"]
    assert record and record["sourceRowTested"] == 34672
    assert residual_rows[0] == 34672
    occurrence = record["naturalCertifiedFamilyOccurrences"]
    assert occurrence == [{"family": "residual", "candidateK": 83418,
                           "residualIndex": 0, "sourceRow": 34672}]
    assert record["candidateAcceptedForSmallPilot"]
    assert len(record["rawCSR"]["entries"]) == 20
    assert len(record["selectedDatumCoordinates"]) == 12
    proof_path = PROOF / "K28LocalizedResidualRow.lean"
    proof_text = frozen.source_text(proof_path)
    assert "theorem localizedResidualRowZero (χ : Character)" in proof_text
    assert "Amod.mulVec (characterEvaluation χ) (34672 : Fin 149155) = 0" in proof_text
    replay_result_path = K0_DIR / "lead-replay-result.txt"
    replay_result = frozen.source_text(replay_result_path)
    replay_path = K0_DIR / "lead-replay.stdout.log"
    replay = frozen.source_text(replay_path)
    assert "RESIDUAL_LEAD_RC=0" in replay_result
    assert "CORRECTED_SOURCE_HASH_MATCH=true" in replay_result
    assert "depends on axioms: [propext, Classical.choice, Quot.sound]" in replay
    return {
        "selectedResidualK": 0,
        "residualTableIndex": 0,
        "sourceRow": 34672,
        "certifiedResidualPosition": 83418,
        "priorDiscoveryAccepted": True,
        "priorLeanReplayReceipt": "RESIDUAL_LEAD_RC=0",
        "priorStandardAxiomsOnly": ["propext", "Classical.choice", "Quot.sound"],
        "priorDiscoverySha256": hashlib.sha256(discovery_path.read_bytes()).hexdigest(),
        "priorProofSha256": hashlib.sha256(proof_path.read_bytes()).hexdigest(),
        "notRecomputedByWorkerA": True,
    }


def run() -> dict:
    assert __debug__, "validation assertions require Python without -O"
    frozen.USED_SOURCES.update({HERE, FROZEN_DIR / "generate.py"})
    frozen.verify_norm_definition()
    for semantic_path, literal in [
        (PROOF / "K28LocalizedFiniteSparseSupport.lean",
         "Amod_mulVec_characterEvaluation_of_finite_bad_support"),
        (PROOF / "K28ValuationAtoms.lean",
         "rawPrincipalExponents_primeOfCert_of_norm"),
        (PROOF / "K28NonScalarOutsideCertificate.lean",
         "scaledRaw_mem_datum_of_norm_dvd"),
        (FULL / "Matrix.lean", "def keep (j : Fin 92638) : Fin 92945"),
        (PROOF / "PackedCSR.lean", "def decode (colBase expBase code : Nat) : List Entry"),
        (PROOF / "FlatLead.lean", "def slot (page bits index : Nat) : Nat"),
        (PROOF / "K28CertifiedRowKernel.lean", "def certifiedRow : Fin (p + d) → Fin rows"),
    ]:
        assert literal in frozen.source_text(semantic_path)

    residual_rows = frozen.packed_slots(
        RESIDUAL, "residualRowPage", frozen.RESIDUAL_COUNT, 64, 18)
    assert len(residual_rows) == 9200
    assert all(0 <= source < frozen.ROWS for source in residual_rows)
    probe_text = frozen.source_text(PROBE)
    probe_lists = [ast.literal_eval(x) for x in re.findall(r"\[[^\]]*\]", probe_text, re.S)]
    assert len(probe_lists) == 2
    probe_first32, probe_first4 = probe_lists
    literal_first32 = residual_rows[:32]
    literal_first4 = [j for j, source in enumerate(residual_rows)
                      if source < NON_SCALAR_CUTOFF][:4]

    # A bounded CSR prefix of the non-scalar subsequence, not a 92945-column or
    # 149155-row scan.  Scalar residual labels are counted but never accepted.
    non_scalar_positions = [(j, source) for j, source in enumerate(residual_rows)
                            if source < NON_SCALAR_CUTOFF][:MAX_CANDIDATE_ROWS]
    source_list = [source for _, source in non_scalar_positions]
    codes = frozen.packed_slots(
        FULL / "Payload.lean", "rowCodePage", frozen.ROWS, 16, 586, source_list)
    inspections = []
    selected = []
    source_only_count = 0
    for j, source in non_scalar_positions:
        entries = frozen.decode_raw_row(codes[source], source)
        source_only_k = source_only_count
        source_only_count += 1
        selected_k = None
        if entries:
            selected_k = len(selected)
            row = {
                "selectedResidualK": selected_k,
                "sourceOnlyNonScalarOrdinal": source_only_k,
                "residualTableIndex": j,
                "certifiedResidualPosition": 83418 + j,
                "sourceRow": source,
            }
            selected.append({"row": row, "entries": entries})
        inspections.append({
            "residualTableIndex": j,
            "certifiedResidualPosition": 83418 + j,
            "sourceRow": source,
            "sourceOnlyNonScalarOrdinal": source_only_k,
            "rawCSREntryCount": len(entries),
            "selectedResidualK": selected_k,
            "rawCoordinateListSha256": hashlib.sha256(json.dumps(
                [[x["rawCoordinate"], x["signedField"]] for x in entries],
                separators=(",", ":")).encode("ascii")).hexdigest()
                if entries else None,
            "arithmeticMaterialized": False,
        })
    targets = [item for item in selected if item["row"]["selectedResidualK"] in ASSIGNED_K]
    inspection_by_k = {x["selectedResidualK"]: x for x in inspections
                       if x["selectedResidualK"] is not None}
    for item in targets:
        inspection_by_k[item["row"]["selectedResidualK"]]["arithmeticMaterialized"] = True
    prior_k0 = verify_prior_k0(residual_rows)
    if selected:
        assert selected[0]["row"]["sourceRow"] == 34672
        assert selected[0]["row"]["selectedResidualK"] == 0
        assert not any(item["row"]["selectedResidualK"] == 0 for item in targets)
    bounded_selection_complete = len(selected) >= 17
    map_warning = None
    if not bounded_selection_complete:
        map_warning = ("the first 64 non-scalar residual CSR rows contain fewer than "
                       "17 nonempty rows; this is a bounded selection failure, not impossibility")

    all_support = {x["rawCoordinate"] for item in targets for x in item["entries"]}
    keep_inverse, lookup_evidence = targeted_keep_inverse(all_support)
    columns = targeted_columns(all_support)
    # Attach the exact source literal to the compact Columns record as well.
    producers = target_relation_inputs({item["row"]["sourceRow"] for item in targets})
    attempts = []
    processing_errors = []
    resource_stop = None
    for item in targets:
        row = item["row"]
        k = row["selectedResidualK"]
        if time.process_time() - CPU0 > MAX_CPU_SECONDS or time.perf_counter() - WALL0 > MAX_WALL_SECONDS:
            resource_stop = {"stoppedBeforeSelectedK": k, "cpuBudgetSeconds": MAX_CPU_SECONDS,
                             "wallBudgetSeconds": MAX_WALL_SECONDS}
            break
        source = row["sourceRow"]
        producer = producers[source]
        entries = item["entries"]
        a, b = producer["producerMetadata"][:2]
        s = a*frozen.C1 - b*frozen.K
        norm = s**3 + frozen.CUB_A*s*b**2 + frozen.CUB_C*b**3
        if not (a != 0 or b != 0) or norm == 0:
            record = failure_record(row, producer, entries,
                                    "zero a,b pair or zero linearNorm; exact norm/factor protocol requires a nonzero value")
        else:
            occurrence = [{"family": "residual", "candidateK": row["certifiedResidualPosition"],
                           "residualIndex": row["residualTableIndex"], "sourceRow": source,
                           "selectedK": k}]
            record = frozen.build_record(
                source, producer, entries, keep_inverse, columns, occurrence)
            record.update(row)
            record = enrich_record(record, row, keep_inverse)
        attempts.append(record)
    skipped_for_resource = [item["row"] for item in targets[len(attempts):]] if resource_stop else []
    hashes = source_hashes()
    evidence_by_raw = {x["rawCoordinate"]: x for x in lookup_evidence}
    validations = [independent_record_check(record, evidence_by_raw, hashes)
                   for record in attempts]
    accepted = [record for record in attempts if record.get("acceptedExactData")]
    rejected = [record for record in attempts if not record.get("acceptedExactData")]
    scalar_before_bound = sum(1 for _, source in enumerate(residual_rows[:non_scalar_positions[-1][0] + 1])
                              if source >= NON_SCALAR_CUTOFF) if non_scalar_positions else 0
    # These anchors are only quoted consistency observations, never input data.
    quoted_nonzero_anchors = {0: 34672, 1: 34772, 2: 44860, 3: 46162}
    anchor_observations = []
    for k, expected in quoted_nonzero_anchors.items():
        actual = selected[k]["row"]["sourceRow"] if k < len(selected) else None
        anchor_observations.append({"selectedResidualK": k, "briefingSourceMention": expected,
                                    "actualDecodedSource": actual, "matches": actual == expected})
    status = "complete" if bounded_selection_complete and len(attempts) == 16 and resource_stop is None else "boundedPartial"
    result = {
        "schema": "elkies28.localized-residual-relation-batch.worker-a.exact-data.v1",
        "status": status,
        "discoveryStatus": "external exact data only; new rows are not compiled Lean theorems",
        "scope": {
            "worker": "worker-a",
            "assignedSelectedResidualK": list(ASSIGNED_K),
            "selectedKRule": "increase k exactly at residual positions with source < 133640 and nonempty decoded signed raw CSR",
            "sourceOnlyNonScalarOrdinalRule": "separate diagnostic ordinal ignoring CSR emptiness; not the assigned k",
            "candidateKVsSourceRow": "selectedResidualK is not a matrix row; residualTableIndex j gives certifiedResidualPosition 83418+j; sourceRow is FullData.rowCode input",
            "k0SkippedBecauseAlreadyCertified": prior_k0,
            "maximumNonScalarCSRRowsDecoded": MAX_CANDIDATE_ROWS,
            "nonScalarCSRRowsDecoded": len(inspections),
            "maximumArithmeticMaterializedRows": 16,
            "arithmeticMaterializedRows": len(attempts),
            "residualTableSlotsDecoded": len(residual_rows),
            "scalarTailPositionsSkippedBeforeInspectionBound": scalar_before_bound,
            "noResidualSourceAtLeast133640Accepted": True,
            "noFullMatrixRawRelationOutput": True,
            "noClassGroupBNFGeneralFactorizationOrGF2Recomputation": True,
            "noLeanOrGpLaunched": True,
            "noGenerationOrOrdinaryIntegralRowTheoremClaimed": True,
            "ordinaryModTwoGenerationGapExplicitlySeparate": True,
            "cpuBudgetSeconds": MAX_CPU_SECONDS,
            "wallBudgetSeconds": MAX_WALL_SECONDS,
        },
        "indexMapVerification": {
            "actualResidualTableSource": relative(RESIDUAL),
            "actualResidualTableLookup": "private residualRowPage, 64 slots/page, 18 bits/slot, least-significant first; residualRow(i)=149155 only for i>=9200",
            "probeReceiptSource": relative(PROBE),
            "probeFirst32": probe_first32,
            "literalFirst32": literal_first32,
            "probeFirst32MatchesLiteralSource": probe_first32 == literal_first32,
            "probeFirstFourSourceOnlyNonScalarResidualIndices": probe_first4,
            "literalFirstFourSourceOnlyNonScalarResidualIndices": literal_first4,
            "probeNonScalarFilterMatchesLiteralSource": probe_first4 == literal_first4,
            "quotedAnchorObservationsNotHardcodedAsMap": anchor_observations,
            "nonzeroSelectedMapFound": [item["row"] for item in selected],
            "boundedSelectionCompleteThroughK16": bounded_selection_complete,
            "mapWarning": map_warning,
        },
        "boundedCSRInspections": inspections,
        "targetedKeepLookups": lookup_evidence,
        "targetedColumnLiterals": {str(raw): value["columnsLiteral"]
                                    for raw, value in sorted(columns.items())},
        "attempts": attempts,
        "acceptedCandidates": accepted,
        "rejectedCandidates": rejected,
        "independentIntegerAndArtifactChecks": validations,
        "boundedFailure": {
            "selectionFailure": map_warning,
            "resourceStop": resource_stop,
            "unprocessedAssignedRowsAfterResourceStop": skipped_for_resource,
            "rejectedCandidateCount": len(rejected),
            "rejectedReasons": [{"selectedResidualK": x.get("selectedResidualK"),
                                 "sourceRow": x["sourceRowTested"],
                                 "remainingCofactor": x.get("remainingCofactor"),
                                 "obstacles": x["obstacles"]} for x in rejected],
            "meaning": "absence here is only a failure under these exact checks/bounds, never an impossibility claim",
            "processingErrors": processing_errors,
        },
        "inputSha256": hashes,
        "resourceUse": resource_use(),
    }
    return result


def main() -> None:
    try:
        result = run()
    except Exception as exc:
        # Tool/decode failures are explicit; never silently relabel them as
        # failed number theory.  The nonzero exit and traceback remain visible.
        traceback.print_exc()
        result = {
            "schema": "elkies28.localized-residual-relation-batch.worker-a.exact-data.v1",
            "status": "toolingOrDataDecodeError",
            "errorType": type(exc).__name__,
            "errorMessage": str(exc),
            "traceback": traceback.format_exc(),
            "mathematicalConclusion": None,
            "inputSha256": source_hashes(),
            "resourceUse": resource_use(),
        }
        PILOT_JSON.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n",
                              encoding="utf-8")
        print(json.dumps({"status": result["status"], "errorType": result["errorType"],
                          "errorMessage": result["errorMessage"], "output": str(PILOT_JSON)}, indent=2))
        raise SystemExit(2) from exc
    # Re-read the actual emitted document and repeat its compact summary checks.
    PILOT_JSON.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n",
                          encoding="utf-8")
    reread = json.loads(PILOT_JSON.read_text(encoding="utf-8"))
    assert reread == result
    print(json.dumps({
        "status": result["status"],
        "output": str(PILOT_JSON),
        "selectedMap": result["indexMapVerification"]["nonzeroSelectedMapFound"],
        "probeFirst32MatchesLiteralSource": result["indexMapVerification"]["probeFirst32MatchesLiteralSource"],
        "quotedAnchorObservations": result["indexMapVerification"]["quotedAnchorObservationsNotHardcodedAsMap"],
        "boundedSelectionCompleteThroughK16": result["indexMapVerification"]["boundedSelectionCompleteThroughK16"],
        "inspectedNonScalarRows": len(result["boundedCSRInspections"]),
        "arithmeticMaterializedRows": len(result["attempts"]),
        "accepted": [{"selectedResidualK": x["selectedResidualK"], "sourceRow": x["sourceRowTested"],
                      "rawEntries": x["rawCSR"]["entryCount"], "selected": len(x["selectedDatumCoordinates"]),
                      "smallNine": x["localizedFiniteSupportExactData"]["smallNineCount"],
                      "remainingCofactor": x["remainingCofactor"]}
                     for x in result["acceptedCandidates"]],
        "rejectedReasons": result["boundedFailure"]["rejectedReasons"],
        "resourceUse": result["resourceUse"],
        "caveat": "external exact data only; no new Lean row relation or mod-two generation theorem",
    }, indent=2))


if __name__ == "__main__":
    main()
