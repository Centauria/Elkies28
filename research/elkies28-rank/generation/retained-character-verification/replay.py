#!/usr/bin/env python3
"""Bounded external residue-character search on genuine raw columns.

This is exact discovery arithmetic, not a Lean proof or a class-group rank theorem.
Only the standard library is used.  Searches stop at 22 independent rows;
--check revalidates stored records read-only, including partial results.  The
special raw columns are explicit omissions from this generic Datum search, not
claims that their underlying primes are absent.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PROOF = ROOT / "proof"
ARCHIVE = ROOT / "proof" / "NonScalar" / "GeneratedColumns"
RESULT = HERE / "result.json"
SIZE = 22
RAW_SCAN_LIMIT = 92945
RAW_LEAF_SIZE = 200
SPECIAL_RAW = frozenset([*range(15), 4899, 4900])


def read_text(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def relative(path: Path) -> str:
    return path.relative_to(ROOT).as_posix()


def integer_definition(text: str, name: str) -> int:
    match = re.search(rf"^def {re.escape(name)}\s*:\s*ℤ\s*:=\s*(-?\d+)\s*$", text, re.M)
    assert match is not None, name
    return int(match[1])


def load_constants() -> dict[str, int]:
    cubic = read_text(PROOF / "K28Cubic.lean")
    eta = read_text(PROOF / "K28EtaGenerator.lean")
    names = ("c1", "c2", "c3", "c4", "k", "cubA", "cubC")
    out = {name: integer_definition(cubic, name) for name in names}
    out["xiD"] = integer_definition(eta, "xiD")
    assert 3 * out["k"] == out["c2"]
    return out


def load_short_elements() -> dict[str, list[tuple[int, int, int]]]:
    text = read_text(PROOF / "K28ActualTwoTorsionShort.lean")
    output = {}
    for name in ("shortZ", "shortU", "shortV", "shortA", "shortB"):
        start = text.index(f"def {name} : Fin 22 → T := ![")
        end = text.find("\ndef ", start + 4)
        assert end > start, name
        # T is a product, so the literal outer ![...] contains parenthesized
        # triples, not nested ![...] rows.  Accept optional whitespace without
        # evaluating any Lean expression.
        rows = [tuple(map(int, match)) for match in re.findall(
            r"\(\s*(-?\d+)\s*,\s*(-?\d+)\s*,\s*(-?\d+)\s*\)", text[start:end])]
        assert len(rows) == SIZE and all(len(row) == 3 for row in rows), name
        output[name] = rows
    return output


def triple_mul(x: tuple[int, int, int], y: tuple[int, int, int], c: dict[str, int]):
    """The literal K28IntegralTriple.mul formula, on Python integers."""
    v = (-c["c3"] - 1) // 3
    assert 3 * v == -c["c3"] - 1
    u = c["c1"] * c["c4"] + c["k"] * v
    w = (2 * v + 1) * v - 2 * c["k"] * c["c4"]
    x0, x1, x2 = x
    y0, y1, y2 = y
    tt, te, ee = x1 * y1, x1 * y2 + x2 * y1, x2 * y2
    return (
        x0 * y0 + 2 * c["xiD"] * tt + u * te + w * ee,
        x0 * y1 + x1 * y0 + c["k"] * tt + v * te + c["c4"] * ee,
        x0 * y2 + x2 * y0 + c["c1"] * tt - c["k"] * te - (v + 1) * ee,
    )


def replay_short_identities(short, c: dict[str, int]) -> None:
    for i in range(SIZE):
        z, u, v, a, b = (short[name][i] for name in ("shortZ", "shortU", "shortV", "shortA", "shortB"))
        assert triple_mul(u, u, c) == triple_mul(z, v, c), f"square {i}"
        left, right = triple_mul(a, z, c), triple_mul(b, v, c)
        assert tuple(left[j] + right[j] for j in range(3)) == (1, 0, 0), f"Bezout {i}"


def is_prime_trial(p: int) -> bool:
    if p < 2:
        return False
    if p % 2 == 0:
        return p == 2
    return all(p % d for d in range(3, math.isqrt(p) + 1, 2))


class DatumReader:
    """Read only the literal raw leaf and root modules needed by the scan."""
    DATUM = re.compile(
        r"def datum(\d{3}) : Datum :=\s*\n\s*"
        r"⟨(\d+), (\d+), (\d+), (\d+), prime_(\d+), exponent_(\d+), "
        r"by decide, by decide, by decide⟩")

    def __init__(self, c: dict[str, int]):
        self.c = c
        self.modules = {}

    def module(self, name: str):
        if name not in self.modules:
            path = PROOF / "roots" / f"{name}.lean"
            records = {}
            for match in self.DATUM.finditer(read_text(path)):
                number, raw, p, r, t, pp, pe = map(int, match.groups())
                assert p == pp == pe
                records[number] = dict(
                    raw=raw, rationalPrime=p, rawRoot=r, translatedRoot=t,
                    datum=f"Elkies28.{name}.datum{number:03d}",
                    dataSource=relative(path),
                    primeProof=f"Elkies28.{name}.prime_{p}",
                    exponentProof=f"Elkies28.{name}.exponent_{p}",
                )
            self.modules[name] = records
        return self.modules[name]

    def validate_root(self, record):
        c, p, r, t = self.c, record["rationalPrime"], record["rawRoot"], record["translatedRoot"]
        assert is_prime_trial(p) and p > 2
        assert 0 <= r < p and 0 <= t < p and c["c1"] % p != 0
        assert (c["c1"] * r**3 + c["c2"] * r**2 + c["c3"] * r + c["c4"]) % p == 0
        assert (t**3 + c["cubA"] * t + c["cubC"]) % p == 0
        assert (-(c["c1"] * r + c["k"]) - t) % p == 0
        s = ((t * t - c["k"] * t - 2 * c["xiD"]) * pow(c["c1"], -1, p)) % p
        assert (c["c1"] * s - (t * t - c["k"] * t - 2 * c["xiD"])) % p == 0
        record["etaRoot"] = s

    def raw_records(self):
        for leaf_number in range((RAW_SCAN_LIMIT + RAW_LEAF_SIZE - 1) // RAW_LEAF_SIZE):
            module = f"K28C{leaf_number:03d}"
            path = PROOF / "raw" / f"{module}.lean"
            text = read_text(path)
            base = RAW_LEAF_SIZE * leaf_number
            length_match = re.search(
                r"theorem rawData_length\s*:\s*rawData.length\s*=\s*(\d+)", text)
            assert length_match is not None, path
            leaf_size = int(length_match.group(1))
            assert f"List.range' {base} {leaf_size} := by decide" in text
            body = text.split("def rawData : List Column := [", 1)[1].split("]", 1)[0]
            entries = [line.strip().rstrip(",") for line in body.splitlines() if line.strip()]
            assert len(entries) == leaf_size, (path, len(entries), leaf_size)
            for position, entry in enumerate(entries):
                raw = base + position
                if raw >= RAW_SCAN_LIMIT:
                    return
                if raw in SPECIAL_RAW:
                    assert entry == f"Elkies28.K28Special.column{raw:03d}", (raw, entry)
                    continue
                match = re.fullmatch(
                    r"Elkies28.K28Column.ofDatum Elkies28\.(K28[A-Z]\d{3})\.datum(\d{3})", entry)
                assert match is not None, (raw, entry)
                module_name, datum_number = match[1], int(match[2])
                record = dict(self.module(module_name)[datum_number])
                assert record["raw"] == raw
                record.update(rawLeaf=relative(path),
                              rawTreeConstructor="Elkies28.K28Column.ofDatum")
                self.validate_root(record)
                yield record


class RetainedArchive:
    """Cross-check actual keep/rootCert/ordinaryPrime wrappers in line2."""
    def __init__(self):
        self.blocks = {}

    def block(self, retained: int):
        base = 1000 * (retained // 1000)
        end = min(base + 1000, 92638)
        if base not in self.blocks:
            path = ARCHIVE / "Blocks" / f"R{base:05d}R{end:05d}.lean"
            text = read_text(path)
            keeps = {}
            pattern = (r"theorem keep_(\d{5})\s*:\s*FullData.keep\s*"
                       r"⟨(\d+), by decide⟩\s*=\s*⟨(\d+), by decide⟩\s*:=\s*by decide")
            for match in re.finditer(pattern, text):
                j, lhs, raw = map(int, match.groups())
                assert j == lhs
                keeps[raw] = j
            self.blocks[base] = (path, text, keeps)
        return self.blocks[base]

    def identify(self, raw: int, datum: str, translated_root: int):
        # Blocks are indexed by retained coordinate. Find this raw coordinate
        # through the literal keep wrapper; never assume raw == retained.
        found = None
        for delta in (0, 1000, 2000):
            if raw < delta:
                continue
            path, text, keeps = self.block(raw - delta)
            if raw in keeps:
                found = path, text, keeps[raw]
                break
        assert found is not None, ("raw coordinate absent from literal keep blocks", raw)
        path, text, retained = found
        name = f"rootCert_{retained:05d}"
        cert_pattern = (rf"def {name}\s*:\s*RootCert\s*:=\s*certOfDatum\s+"
                        rf"{re.escape(datum)}\s+⟨{raw}, by decide⟩")
        assert re.search(cert_pattern, text), (datum, raw)
        prime_pattern = (rf"theorem ordinaryPrime_{retained:05d}\s*:\s*"
                         rf"K28OrdinaryPresentation\.ordinaryPrime\s*⟨{retained}, by decide⟩\s*=\s*"
                         rf"primeOfCert {name}\s*:=\s*by\s*exact")
        assert re.search(prime_pattern, text), (retained, raw)
        comment = (rf"p=(\d+), rawRoot=(\d+),\s*translatedRoot=(\d+), original={raw}")
        match = re.search(comment, text)
        assert match is not None and int(match[3]) == translated_root
        return dict(retained=retained, raw=raw,
                    archiveSource=relative(path), keepProof=f"keep_{retained:05d}",
                    rootCertificate=f"rootCert_{retained:05d}",
                    ordinaryPrimeProof=f"ordinaryPrime_{retained:05d}")


def character_row(record, short_z):
    p, t, s = record["rationalPrime"], record["translatedRoot"], record["etaRoot"]
    residues = [(z[0] + z[1] * t + z[2] * s) % p for z in short_z]
    assert all(residues), (record["raw"], "zero short-element residue")
    bits = []
    for residue in residues:
        symbol = pow(residue, (p - 1) // 2, p)
        assert symbol in (1, p - 1)
        bits.append(0 if symbol == 1 else 1)  # 1 means nonsquare
    return residues, bits


def bits_of(row: list[int]) -> int:
    assert len(row) == SIZE and all(bit in (0, 1) for bit in row)
    return sum(bit << i for i, bit in enumerate(row))


def row_list(bits: int) -> list[int]:
    return [(bits >> i) & 1 for i in range(SIZE)]


def exact_rank(rows: list[int]) -> int:
    pivots = {}
    for value in rows:
        value = bits_of(value) if isinstance(value, list) else value
        for pivot in sorted(pivots):
            if (value >> pivot) & 1:
                value ^= pivots[pivot]
        if value:
            pivots[value.bit_length() - 1] = value
    return len(pivots)


def independent(row: int, selected: list[int]) -> bool:
    return exact_rank(selected + [row]) == len(selected) + 1


def matrix_product(a: list[int], b: list[int]) -> list[int]:
    columns = [sum(((b[k] >> j) & 1) << k for k in range(SIZE)) for j in range(SIZE)]
    return [sum(((a[i] & column).bit_count() & 1) << j for j, column in enumerate(columns))
            for i in range(SIZE)]


def gauss_jordan_inverse(a: list[int]):
    n = SIZE
    aug = [a[i] | (1 << (n + i)) for i in range(n)]
    for column in range(n):
        pivot = next((i for i in range(column, n) if (aug[i] >> column) & 1), None)
        assert pivot is not None, "singular matrix"
        aug[column], aug[pivot] = aug[pivot], aug[column]
        for i in range(n):
            if i != column and ((aug[i] >> column) & 1):
                aug[i] ^= aug[column]
    return [(row >> n) & ((1 << n) - 1) for row in aug]


def verify_certificate(selected, short_z):
    assert len(selected) == SIZE
    assert len({record["raw"] for record in selected}) == SIZE
    assert len({record["retained"] for record in selected}) == SIZE
    rows = []
    for record in selected:
        residues, row = character_row(record, short_z)
        assert row == record["characterBits"]
        assert residues == record["shortZResidues"]
        rows.append(row)
    assert exact_rank(rows) == SIZE
    packed = list(map(bits_of, rows))
    inverse = gauss_jordan_inverse(packed)
    identity = [1 << i for i in range(SIZE)]
    assert matrix_product(inverse, packed) == identity
    assert matrix_product(packed, inverse) == identity
    return rows, [row_list(row) for row in inverse], packed, inverse


def lean_matrix(rows):
    return "![\n" + ",\n".join("  ![" + ", ".join(map(str, row)) + "]" for row in rows) + "\n]"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def search() -> int:
    started = time.perf_counter()
    c = load_constants()
    short = load_short_elements()
    replay_short_identities(short, c)
    datums, archive = DatumReader(c), RetainedArchive()
    selected, evaluations = [], []
    rank = 0
    last_raw = None
    for record in datums.raw_records():
        last_raw = record["raw"]
        # Only p = 1 mod 4 is tested; this is used downstream to exclude -1
        # local-square signs, not to pretend every odd prime was exhausted.
        if record["rationalPrime"] % 4 != 1:
            continue
        # This is a deliberately restricted nonzero-residue search.  Zero
        # residues need separate valuation data and are not square/non-square
        # Euler characters, so skip that candidate rather than treating 0 as a
        # character value or aborting the bounded enumeration.
        p, t, s = record["rationalPrime"], record["translatedRoot"], record["etaRoot"]
        if not all((z[0] + z[1] * t + z[2] * s) % p for z in short["shortZ"]):
            continue
        residues, row = character_row(record, short["shortZ"])
        packed = bits_of(row)
        is_independent = independent(packed, list(map(bits_of, [r["characterBits"] for r in selected])))
        evaluations.append(dict(raw=record["raw"], p=record["rationalPrime"],
                                translatedRoot=record["translatedRoot"],
                                rowHex=f"0x{packed:06x}", independent=is_independent))
        if not is_independent:
            continue
        record.update(archive.identify(record["raw"], record["datum"], record["translatedRoot"]))
        record["shortZResidues"] = residues
        record["characterBits"] = row
        selected.append(record)
        rank += 1
        if rank == SIZE:
            break
    if rank < SIZE:
        partial = {
            "schema": "retained-character-search-v1-partial",
            "status": "initial-window-exhausted-below-rank-22",
            "interpretation": "A finite best rank in the initial window only; no inverse certificate and no nonexistence conclusion.",
            "rank": rank,
            "search": {"rawScanLimit": RAW_SCAN_LIMIT, "lastRawVisited": last_raw,
                       "specialRawColumnsExcluded": sorted(SPECIAL_RAW),
                       "primeFilter": "p odd and p % 4 == 1",
                       "eligibleCandidates": len(evaluations)},
            "integralReplay": "all 22 literal square and Bezout identities passed",
            "evaluatedCandidates": evaluations,
            "selectedRecords": selected,
            "runtimeSeconds": round(time.perf_counter() - started, 6),
        }
        RESULT.write_text(json.dumps(partial, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        print(f"best exact initial rank={rank}; candidates={len(evaluations)}; output=result.json")
        return rank
    rows, inverse, packed, packed_inverse = verify_certificate(selected, short["shortZ"])
    result = {
        "schema": "retained-character-search-v1",
        "status": "rank-22-external-discovery",
        "interpretation": "M[j,i]=0 iff z_i is a nonzero square at retained datum j; 1 iff nonsquare. N is an exact two-sided GF(2) inverse. This is not a class-group rank or generation certificate.",
        "sources": [
            {"path": "proof/K28ActualTwoTorsionShort.lean", "sha256": sha256(PROOF / "K28ActualTwoTorsionShort.lean"), "arrays": ["shortZ", "shortU", "shortV", "shortA", "shortB"]},
            {"path": "proof/K28IntegralTriple.lean", "purpose": "exact triple.mul and residueMap_eval semantics"},
            {"path": "proof/K28RootDatum.lean", "purpose": "actual degree-one Datum prime"},
            {"path": "proof/NonScalar/GeneratedColumns/Common.lean", "repository": "Elkies28-line2", "purpose": "Source-coordinate lookup API; this replay's archive is directly under proof/NonScalar"}
        ],
        "search": {"rawScanLimit": RAW_SCAN_LIMIT, "lastRawVisited": last_raw,
                   "specialRawColumnsExcluded": sorted(SPECIAL_RAW), "primeFilter": "p odd and p % 4 == 1",
                   "eligibleCandidates": len(evaluations), "stoppingRule": "stop immediately at exact GF(2) rank 22"},
        "integralReplay": {"squareIdentities": 22, "bezoutIdentities": 22, "result": "all passed literal triple arithmetic"},
        "evaluatedCandidates": evaluations,
        "selected": selected,
        "rank": exact_rank(rows),
        "characterMatrix": rows,
        "characterMatrixHex": [f"0x{row:06x}" for row in packed],
        "inverseMatrix": inverse,
        "inverseMatrixHex": [f"0x{row:06x}" for row in packed_inverse],
        "inverseMatrixTimesCharacterMatrix": [row_list(1 << i) for i in range(SIZE)],
        "characterMatrixTimesInverseMatrix": [row_list(1 << i) for i in range(SIZE)],
        "characterMatrixLeanLiteral": lean_matrix(rows),
        "inverseMatrixLeanLiteral": lean_matrix(inverse),
        "runtimeSeconds": round(time.perf_counter() - started, 6),
    }
    RESULT.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"rank={rank}; candidates={len(evaluations)}; lastRaw={last_raw}; "
          f"selectedRaw={[r['raw'] for r in selected]}; seconds={result['runtimeSeconds']}; output={RESULT.name}")
    return SIZE


def check(result_path: Path = RESULT) -> None:
    c = load_constants()
    short = load_short_elements()
    replay_short_identities(short, c)
    result = json.loads(read_text(result_path))
    assert result["schema"] in {
        "retained-character-search-v1", "retained-character-search-v1-partial",
        "retained-residue-detection-rank20-v1",
    }
    datums, archive = DatumReader(c), RetainedArchive()
    rows = []
    for record in result.get("selected", result.get("selectedRecords", [])):
        module_name, datum_suffix = record["datum"].removeprefix("Elkies28.").split(".datum")
        live = dict(datums.module(module_name)[int(datum_suffix)])
        for key in ("raw", "rationalPrime", "rawRoot", "translatedRoot"):
            assert live[key] == record[key]
        expected_eta = record["etaRoot"]
        datums.validate_root(record)
        assert record["etaRoot"] == expected_eta
        actual = archive.identify(record["raw"], record["datum"], record["translatedRoot"])
        assert actual["retained"] == record["retained"]
        residues, row = character_row(record, short["shortZ"])
        assert residues == record["shortZResidues"]
        assert row == record["characterBits"]
        rows.append(row)
    rank = exact_rank(rows)
    assert rank == result["rank"] and rank == len(rows)
    if result["status"] == "initial-window-exhausted-below-rank-22":
        print(f"PARTIAL CHECK PASSED: 22 literal triple identities; {len(rows)} source-linked retained root records; all selected residues nonzero; rank {rank}; no generation or class-rank conclusion; no files written")
        return
    if result["schema"] == "retained-residue-detection-rank20-v1":
        assert result["status"] == "external-discovery-not-Lean-not-generation"
        assert result["search"]["rawScanLimit"] == RAW_SCAN_LIMIT
        print(f"COMPACT CHECK PASSED: 22 literal triple identities; {len(rows)} source-linked retained root records; all selected residues nonzero; rank {rank}; no generation or class-rank conclusion; no files written")
        return
    assert result["status"] == "rank-22-external-discovery", "no accepted complete or partial certificate"
    rows, inverse, packed, packed_inverse = verify_certificate(result["selected"], short["shortZ"])
    assert rows == result["characterMatrix"] and inverse == result["inverseMatrix"]
    identity = [row_list(1 << i) for i in range(SIZE)]
    assert matrix_product(packed_inverse, packed) == identity
    assert matrix_product(packed, packed_inverse) == identity
    result["rank"] = exact_rank(rows)
    print("CHECK PASSED: 22 exact square+Bezout identities; 22 source-linked retained root records; "
          "all residues nonzero; rank 22; independently recomputed two-sided GF(2) inverse; no files written")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="revalidate result.json read-only")
    parser.add_argument("--file", type=Path, default=RESULT, help="raw or compact certificate JSON")
    args = parser.parse_args()
    assert (PROOF / "K28Cubic.lean").is_file()
    assert ARCHIVE.is_dir(), f"missing read-only retained archive: {ARCHIVE}"
    if args.check:
        check(args.file)
    else:
        if search() == SIZE:
            check()


if __name__ == "__main__":
    main()
