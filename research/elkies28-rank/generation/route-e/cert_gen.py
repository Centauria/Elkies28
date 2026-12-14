#!/usr/bin/env python3
"""Generate exact E3 root and prime-classification certificates below 501264.

External arithmetic only, not a Lean proof.  The ordinary records contain the
retained Datum provenance and a uniform identity h | R-U*(X^p-X).  In addition,
one-root records carry an Euler discriminant witness so the Lean checker need
not compute Frobenius; zero-root records carry the reduced Frobenius value and
U, with the exponentiation chain determined by p.  Run with `python -B`.
"""
from __future__ import annotations

import argparse
import array
import hashlib
import json
import math
import re
import sys
from collections import Counter
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import coverage_probe as cp  # noqa: E402

ROOT = cp.ROOT
PROOF = cp.PROOF
OUT = HERE / "cert"
CUTOFF = cp.CUTOFF
EXCLUDED_SPECIAL = {3, 48463}
EXPECTED_HISTOGRAM = {0: 14011, 1: 20678, 3: 6945}
EXPECTED_C1_PRIMES = [2, 5, 7, 11, 13, 17, 19]
EXPECTED_DFIELD_PRIMES = [2, 17, 19, 48463]
EXPECTED_ALL_PRIMES = 41643
EXPECTED_PRATT_MISSING = 10050

# Every displayed special column has inertia degree one and absNorm p.  The
# theorem names are checked against the current proof sources during design,
# while raw/prime/retention are checked mechanically from the literal tables.
SPECIAL_COVERAGE = [
    {
        "p": 2,
        "columns": [
            {"raw": 0, "name": "column000", "factor": "theta+1", "role": "unramified"},
            {"raw": 1, "name": "column001", "factor": "theta", "role": "ramified"},
        ],
        "cardinality": "Elkies28.K28PrimeTwo.card_primesOver_two",
        "exhaustion": "Elkies28.K28ScalarFactorization.Dyadic.primesOver_two_eq_dyadic_pair",
        "distinctness": "Elkies28.K28ScalarFactorization.Dyadic.dyadicThetaIdeal_ne_thetaAddOneIdeal",
    },
    {
        "p": 3,
        "columns": [
            {"raw": 2, "name": "column002", "factor": "X-C2", "t": 2, "role": "simple"},
            {"raw": 3, "name": "column003", "factor": "X-C1", "t": 1, "role": "simple"},
            {"raw": 4, "name": "column004", "factor": "X", "t": 0, "role": "simple"},
        ],
        "cardinality": "Elkies28.K28PrimeThree.card_primesOver_three",
        "exhaustion": "Elkies28.K28KummerThree.eq_root_of_liesOver_three",
        "distinctness": "K28ThreeFibreExhaustion.roots_ne (private), instantiated for roots 0,1,2",
    },
    {
        "p": 5,
        "columns": [
            {"raw": 5, "name": "column005", "factor": "Qadd4", "role": "simple"},
            {"raw": 6, "name": "column006", "factor": "Qadd2", "role": "simple"},
            {"raw": 7, "name": "column007", "factor": "Qadd3", "role": "simple"},
        ],
        "cardinality": "Elkies28.K28PrimeFive.card_primesOver_five",
        "exhaustion": "Elkies28.K28SmallRamifiedScout.PrimeFive.primesOverFive_eq_triple; Elkies28.K28ScalarFactorization.SpecialThreeFive.span_five_factorization",
        "distinctness": "Elkies28.K28ScalarFactorization.SpecialThreeFive.primeQ_ne_of_map_ne applied to Qadd4/Qadd2/Qadd3",
    },
    {
        "p": 7,
        "columns": [{"raw": 8, "name": "column008", "factor": "Qadd4", "role": "linear"}],
        "other_factors": "sevenQuadratic=X^2+C4*X+C1, irreducible, inertia 2, absNorm 49",
        "cardinality": "Elkies28.K28PrimeSeven.card_primesOver_seven",
        "exhaustion": "Elkies28.K28SmallResidueTwo.Seven.primesOverSeven_eq_pair",
        "distinctness": "Elkies28.K28SmallResidueTwo.Seven.primeOne_ne_primeTwo (inertia 1 versus 2)",
    },
    {
        "p": 11,
        "columns": [{"raw": 9, "name": "column009", "factor": "Qadd3", "role": "linear"}],
        "other_factors": "quadratic=X^2+C9*X+C2, irreducible, inertia 2, absNorm 121",
        "cardinality": "Elkies28.K28PrimeElevenThirteen.Eleven.card_primesOver",
        "exhaustion": "Elkies28.K28SmallResidueTwo.Eleven.primesOverEleven_eq_pair",
        "distinctness": "Elkies28.K28SmallResidueTwo.Eleven.primeOne_ne_primeTwo (inertia 1 versus 2)",
    },
    {
        "p": 13,
        "columns": [{"raw": 10, "name": "column010", "factor": "Qadd9", "role": "linear"}],
        "other_factors": "quadratic=X^2+C5*X+C5, irreducible, inertia 2, absNorm 169",
        "cardinality": "Elkies28.K28PrimeElevenThirteen.Thirteen.card_primesOver",
        "exhaustion": "Elkies28.K28SmallResidueTwo.Thirteen.primesOverThirteen_eq_pair",
        "distinctness": "Elkies28.K28SmallResidueTwo.Thirteen.primeOne_ne_primeTwo (inertia 1 versus 2)",
    },
    {
        "p": 17,
        "columns": [
            {"raw": 11, "name": "column011", "factor": "Qadd4", "role": "repeated, ramification 2"},
            {"raw": 12, "name": "column012", "factor": "Qadd9", "role": "simple"},
        ],
        "cardinality": "Elkies28.IntermediatePrimes.card_primesOver_seventeen",
        "exhaustion": "Elkies28.SeventeenFibre.primesOver_eq_pair",
        "distinctness": "Elkies28.SeventeenFibre.w_ne_u (ramification 2 versus 1)",
    },
    {
        "p": 19,
        "columns": [
            {"raw": 13, "name": "column013", "factor": "Qadd4", "role": "simple"},
            {"raw": 14, "name": "column014", "factor": "Qadd18", "role": "repeated, ramification 2"},
        ],
        "cardinality": "Elkies28.IntermediatePrimes.card_primesOver_nineteen",
        "exhaustion": "Elkies28.K28SpecialRow19.primesOver_eq_pair",
        "distinctness": "Elkies28.K28SpecialRow19.w_ne_u (ramification 2 versus 1)",
    },
    {
        "p": 48463,
        "columns": [
            {"raw": 4899, "name": "column4899", "factor": "X-C5956", "t": 5956, "role": "repeated, ramification 2"},
            {"raw": 4900, "name": "column4900", "factor": "X-C36551", "t": 36551, "role": "simple"},
        ],
        "cardinality": "Elkies28.K28RepeatedRoots.Big48463.card_primesOver",
        "exhaustion": "Elkies28.K28Small48463.All48463.primesOver_eq_pair",
        "distinctness": "Elkies28.K28Small48463.All48463.ramified_ne_simple",
    },
]


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def read_source(path: Path, input_hashes: dict[str, str]) -> str:
    data = path.read_bytes()
    input_hashes[path.relative_to(ROOT).as_posix()] = sha256_bytes(data)
    return data.decode("utf-8")


def parse_constants(input_hashes: dict[str, str]) -> dict[str, int]:
    text = read_source(PROOF / "K28Cubic.lean", input_hashes)
    out: dict[str, int] = {}
    for name in ("c1", "k", "cubA", "cubC", "Dfield"):
        match = re.search(rf"\bdef {name} : ℤ :=\s*(-?\d+)", text)
        assert match, f"missing integer constant {name}"
        out[name] = int(match[1])
    return out


def parse_root_module(module: str, input_hashes: dict[str, str]):
    text = read_source(PROOF / "roots" / f"{module}.lean", input_hashes)
    records = {}
    lines = iter(text.splitlines())
    for line in lines:
        head = cp.DATUM_HEAD.fullmatch(line.strip())
        if not head:
            continue
        number = int(head[1])
        body_line = next(lines).strip()
        body = cp.DATUM_BODY.fullmatch(body_line)
        assert body is not None, (module, number, body_line)
        p = int(body["p"])
        assert p == int(body["pp"]) == int(body["pe"])
        assert body_line.endswith("by decide, by decide, by decide⟩")
        records[number] = {
            "raw_index": int(body["raw"]),
            "p": p,
            "raw_root": int(body["r"]),
            "t": int(body["t"]),
            "datum_module": module,
            "datum_number": number,
        }
    return records


def parse_raw_datums(input_hashes: dict[str, str]):
    consts = parse_constants(input_hashes)
    c1, k, A, C = (consts[x] for x in ("c1", "k", "cubA", "cubC"))
    records = {}
    cached_module = None
    cached_data = None
    raw_files = (cp.RAW_COUNT + cp.LEAF_SIZE - 1) // cp.LEAF_SIZE
    for leaf_number in range(raw_files):
        path = PROOF / "raw" / f"K28C{leaf_number:03d}.lean"
        text = read_source(path, input_hashes)
        start = leaf_number * cp.LEAF_SIZE
        entries = []
        in_data = False
        for line in text.splitlines():
            stripped = line.strip().rstrip(",")
            if stripped == "def rawData : List Column := [":
                in_data = True
                continue
            if in_data:
                if stripped == "]":
                    in_data = False
                elif stripped:
                    entries.append(stripped)
        for position, entry in enumerate(entries):
            raw = start + position
            datum_match = cp.RAW_DATUM.fullmatch(entry)
            special_match = cp.RAW_SPECIAL.fullmatch(entry)
            assert bool(datum_match) != bool(special_match), (raw, entry)
            if special_match:
                continue
            module, number = datum_match[1], int(datum_match[2])
            if module != cached_module:
                cached_data = parse_root_module(module, input_hashes)
                cached_module = module
            record = dict(cached_data[number])
            assert record["raw_index"] == raw, (raw, record)
            p, t, r = record["p"], record["t"], record["raw_root"]
            assert 0 <= r < p, record
            assert (-c1 * r - k) % p == t % p, ("modelChange", record)
            assert (t ** 3 + A * t + C) % p == 0, ("Datum.root", record)
            assert c1 % p != 0, ("Datum.leading", record)
            assert raw not in records
            records[raw] = record
    assert len(records) == cp.RAW_COUNT - 17, len(records)
    return consts, records


# ---------- exact polynomial arithmetic, coefficients low -> high ----------

def poly_sub(a, b, p):
    n = max(len(a), len(b))
    return cp.trim([((a[i] if i < len(a) else 0) -
                     (b[i] if i < len(b) else 0)) % p for i in range(n)])


def ordinary_mul(a, b, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % p
    return cp.trim(out)


def poly_divmod(a, b, p):
    a = cp.trim([x % p for x in a])
    b = cp.trim([x % p for x in b])
    assert not cp.is_zero(b)
    q = [0] * max(1, len(a) - len(b) + 1)
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b) and not cp.is_zero(a):
        d = len(a) - len(b)
        c = a[-1] * inv % p
        q[d] = c
        if c:
            for i, x in enumerate(b):
                a[d + i] = (a[d + i] - c * x) % p
        cp.trim(a)
    return cp.trim(q), a


def inverse_mod(a, m, p):
    """Inverse of a modulo m; assert the Bézout identity by direct remainder."""
    old_r, r = cp.trim([x % p for x in a]), cp.trim([x % p for x in m])
    old_s, s = [1], [0]
    while not cp.is_zero(r):
        q, rem = poly_divmod(old_r, r, p)
        old_r, r = r, rem
        old_s, s = s, poly_sub(old_s, ordinary_mul(q, s, p), p)
    assert len(old_r) == 1 and old_r[0] != 0, (a, m, old_r, p)
    scale = pow(old_r[0], -1, p)
    inv = [(x * scale) % p for x in old_s]
    _, remainder = poly_divmod(ordinary_mul(a, inv, p), m, p)
    assert remainder == [1], (a, m, inv, remainder, p)
    return cp.poly_mod(inv, m, p)


def fixed_three(a, p):
    a = cp.trim([x % p for x in a])
    assert len(a) <= 3, a
    return (a + [0, 0, 0])[:3]


def root_product(roots, p):
    product = [1]
    for root in roots:
        product = ordinary_mul(product, [(-root) % p, 1], p)
    return product


def frobenius_chain(p, h):
    """Left-to-right X^p mod h, starting at X for the leading bit.

    Only (p,A,C) is needed to replay it.  `steps` is not emitted: it is used to
    measure the exact cost and to compare against an independent pow routine.
    """
    assert p >= 2
    acc = [0, 1]
    steps = []
    squarings = 0
    x_multiplications = 0
    for bit in bin(p)[3:]:  # skip 0b and the leading one
        acc = cp.poly_mul_mod(acc, acc, h, p)
        squarings += 1
        steps.append(tuple(fixed_three(acc, p)))
        if bit == "1":
            acc = cp.poly_mul_mod(acc, [0, 1], h, p)
            x_multiplications += 1
            steps.append(tuple(fixed_three(acc, p)))
    assert acc == cp.poly_pow_mod([0, 1], p, h, p), (p, acc)
    return acc, steps, squarings, x_multiplications


def make_certificate(p, roots, A, C):
    """Build R,U and optional Euler/Frobenius data; verify the uniform identity."""
    h = [C % p, A % p, 0, 1]
    roots = sorted(set(roots))
    assert len(roots) in (0, 1, 3), (p, roots)
    for root in roots:
        assert (root ** 3 + A * root + C) % p == 0
    rpoly = root_product(roots, p)
    if len(roots) == 3:
        assert rpoly == h, (p, roots, rpoly, h)
        return {
            "case": "split", "u": [0, 0, 0], "chain_steps": 0,
            "squarings": 0, "x_multiplications": 0,
        }

    xp, steps, squarings, x_multiplications = frobenius_chain(p, h)
    s = list(xp)
    while len(s) < 2:
        s.append(0)
    s[1] = (s[1] - 1) % p
    s = cp.trim(s)
    if len(roots) == 0:
        case = "zero"
        u = inverse_mod(s, h, p)
        disc = None
        euler = None
    else:
        root = roots[0]
        quotient = cp.synthetic_div(h, root, p)
        assert quotient == [(root * root + A) % p, root, 1]
        disc = (-3 * root * root - 4 * A) % p
        assert disc == (quotient[1] * quotient[1] - 4 * quotient[0]) % p
        euler = pow(disc, (p - 1) // 2, p)
        # A one-root cubic has a quadratic non-residue discriminant.  If this
        # ever failed, retain the full Frobenius witness as an automatic fallback.
        case = "one" if euler == p - 1 else "one_frob"
        inverse = inverse_mod(cp.poly_mod(s, quotient, p), quotient, p)
        u = cp.poly_mod(ordinary_mul([(-root) % p, 1], inverse, p), quotient, p)
    us = cp.poly_mul_mod(u, s, h, p)
    residual = cp.poly_mod(poly_sub(rpoly, us, p), h, p)
    assert cp.is_zero(residual), (p, roots, rpoly, u, s, residual)
    result = {
        "case": case,
        "u": fixed_three(u, p),
        "s": fixed_three(s, p),
        "chain_steps": len(steps),
        "squarings": squarings,
        "x_multiplications": x_multiplications,
    }
    if disc is not None:
        result["disc"] = disc
        result["euler"] = euler
    return result


# ---------- all-integer prime/composite completeness ----------

def smallest_factor_table(n):
    """least[n]=least prime divisor for composites, zero for 0,1 and primes."""
    least = [0] * n
    for d in range(2, math.isqrt(n - 1) + 1):
        if least[d] == 0:
            for multiple in range(d * d, n, d):
                if least[multiple] == 0:
                    least[multiple] = d
    primes = [i for i in range(2, n) if least[i] == 0]
    for i in range(2, n):
        if least[i]:
            assert 1 < least[i] < i and i % least[i] == 0
            assert least[i] <= math.isqrt(i) <= 707
    packed = array.array("H", least)
    assert packed.itemsize == 2 and max(least) < 65536
    if sys.byteorder != "little":
        packed.byteswap()
    return primes, least, packed.tobytes()


def parse_pratt_primes(input_hashes):
    primes = set()
    paths = sorted((PROOF / "pratt").glob("K28P*.lean"))
    assert len(paths) == 67, len(paths)
    for path in paths:
        text = read_source(path, input_hashes)
        for match in re.finditer(r"theorem prime_(\d+) : Nat\.Prime (\d+)", text):
            assert match[1] == match[2]
            primes.add(int(match[1]))
    return primes


# ---------- serialization ----------

def compact_root(root):
    return (f"{root['raw_index']}/{root['retained_index']}/{root['raw_root']}/"
            f"{root['t']}/{root['datum_module']}/{root['datum_number']}")


def compact_record(record):
    case = record["case"]
    if case == "split":
        witness = "-"
    elif case == "one":
        witness = f"D:{record['disc']}"
    else:
        prefix = f"D:{record['disc']},E:{record['euler']}," if case == "one_frob" else ""
        witness = (prefix + f"S:{','.join(map(str, record['s']))},"
                   f"N:{record['chain_steps']},{record['squarings']},{record['x_multiplications']}")
    roots = ";".join(map(compact_root, record["roots"])) or "-"
    return (f"{record['p']}\t{case}\tU:{','.join(map(str, record['u']))}"
            f"\tW:{witness}\tR:{roots}")


def expected_outputs(records, summary, special_records, prime_factor_bytes,
                     pratt_missing, input_hashes):
    jsonl = ("\n".join(json.dumps(r, ensure_ascii=False, separators=(",", ":"))
                       for r in records) + "\n").encode("utf-8")
    compact = ("# p<TAB>case<TAB>U:u0,u1,u2<TAB>W:case witness<TAB>"
               "R:raw/retained/rawroot/t/module/datum_number;...\n" +
               "\n".join(map(compact_record, records)) + "\n").encode("utf-8")
    special_bytes = (json.dumps(special_records, indent=2, ensure_ascii=False) + "\n").encode("utf-8")
    missing_bytes = ("".join(f"{p}\n" for p in pratt_missing)).encode("utf-8")
    summary_bytes = (json.dumps(summary, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
    inputs_bytes = "".join(f"{digest}  {path}\n" for path, digest in sorted(input_hashes.items())).encode("utf-8")
    outputs = {
        "certificates.jsonl": jsonl,
        "certificates.txt": compact,
        "special_coverage.json": special_bytes,
        "prime_composites.u16le": prime_factor_bytes,
        "pratt_missing.txt": missing_bytes,
        "summary.json": summary_bytes,
        "inputs.sha256": inputs_bytes,
    }
    manifest = "".join(f"{sha256_bytes(data)}  {name}\n"
                       for name, data in sorted(outputs.items())).encode("utf-8")
    outputs["manifest.sha256"] = manifest
    return outputs


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="regenerate in memory and compare every output byte")
    args = parser.parse_args()

    input_hashes: dict[str, str] = {}
    projection_text = read_source(PROOF / "FullData" / "Projection.lean", input_hashes)
    assert "private def keepCodePage" in projection_text and "private def invCodePage" in projection_text
    special_text = read_source(PROOF / "K28Special.lean", input_hashes)
    keep = cp.packed_table("keepCodePage", cp.RETAINED_COUNT)
    inverse = cp.packed_table("invCodePage", cp.RAW_COUNT)
    retained_index = {raw: j for j, raw in enumerate(keep)}
    assert len(retained_index) == cp.RETAINED_COUNT
    for raw, j in retained_index.items():
        assert inverse[raw] == j, (raw, j, inverse[raw])
    special_prime = cp.parse_special()
    assert sorted(set(special_prime.values())) == [2, 3, 5, 7, 11, 13, 17, 19, 48463]

    special_records = []
    for info in SPECIAL_COVERAGE:
        item = dict(info)
        item["columns"] = []
        for column in info["columns"]:
            enriched = dict(column)
            raw = column["raw"]
            assert special_prime[raw] == info["p"], (raw, special_prime[raw], info["p"])
            assert f"noncomputable def {column['name']}" in special_text
            assert raw in retained_index, ("special column not retained", raw)
            enriched["retained_index"] = retained_index[raw]
            enriched["inertia_degree"] = 1
            enriched["absNorm"] = info["p"]
            item["columns"].append(enriched)
        special_records.append(item)
    assert sum(len(x["columns"]) for x in special_records) == 17

    consts, raw_datums = parse_raw_datums(input_hashes)
    by_prime = {}
    for raw, datum in raw_datums.items():
        if raw in retained_index:
            item = dict(datum)
            item["retained_index"] = retained_index[raw]
            by_prime.setdefault(datum["p"], []).append(item)

    primes, least_factors, prime_factor_bytes = smallest_factor_table(CUTOFF)
    assert len(primes) == EXPECTED_ALL_PRIMES, len(primes)
    prime_set = set(primes)
    pratt_primes = parse_pratt_primes(input_hashes)
    pratt_below = sorted(p for p in pratt_primes if p < CUTOFF)
    assert set(pratt_below) <= prime_set
    pratt_missing = sorted(prime_set - set(pratt_below))
    assert len(pratt_below) == EXPECTED_ALL_PRIMES - EXPECTED_PRATT_MISSING, len(pratt_below)
    assert len(pratt_missing) == EXPECTED_PRATT_MISSING
    assert pratt_missing[0] == 19697, pratt_missing[:5]

    c1_primes = [p for p in primes if consts["c1"] % p == 0]
    dfield_primes = [p for p in primes if consts["Dfield"] % p == 0]
    assert c1_primes == EXPECTED_C1_PRIMES, c1_primes
    assert dfield_primes == EXPECTED_DFIELD_PRIMES, dfield_primes
    eligible = [p for p in primes if consts["c1"] % p != 0 and p not in EXCLUDED_SPECIAL]
    assert len(eligible) == sum(EXPECTED_HISTOGRAM.values())

    records = []
    histogram = Counter()
    euler_fallbacks = []
    zero_squarings = zero_xmuls = zero_steps = zero_max_steps = 0
    seen_raw = set()
    for p in eligible:
        actual_roots = cp.h_roots(consts["cubA"], consts["cubC"], p)
        roots = sorted(by_prime.get(p, []), key=lambda item: (item["t"] % p, item["raw_index"]))
        listed_roots = [item["t"] % p for item in roots]
        assert len(listed_roots) == len(set(listed_roots)), ("duplicate retained root", p, roots)
        assert set(listed_roots) == set(actual_roots), ("root coverage", p, actual_roots, listed_roots)
        assert len(roots) == len(actual_roots), (p, actual_roots, roots)
        histogram[len(actual_roots)] += 1
        cert = make_certificate(p, actual_roots, consts["cubA"], consts["cubC"])
        if cert["case"] == "one_frob":
            euler_fallbacks.append(p)
        if len(actual_roots) == 0:
            zero_squarings += cert["squarings"]
            zero_xmuls += cert["x_multiplications"]
            zero_steps += cert["chain_steps"]
            zero_max_steps = max(zero_max_steps, cert["chain_steps"])
        for item in roots:
            assert item["raw_index"] not in seen_raw
            seen_raw.add(item["raw_index"])
            assert item["p"] == p and item["raw_index"] in retained_index
        record = {"p": p, "root_count": len(roots), **cert, "roots": roots}
        # Split certificates do not carry a vacuous Frobenius triple.
        if cert["case"] == "split":
            record.pop("s", None)
            record.pop("disc", None)
            record.pop("euler", None)
        records.append(record)
    assert dict(sorted(histogram.items())) == EXPECTED_HISTOGRAM, histogram

    special_root_counts = {str(p): len(cp.h_roots(consts["cubA"], consts["cubC"], p))
                           for p in sorted(EXCLUDED_SPECIAL)}
    assert special_root_counts == {"3": 3, "48463": 2}
    for p in (3, 48463):
        assert not by_prime.get(p, []), ("special prime has ordinary retained Datum", p)

    composite_count = CUTOFF - 2 - len(primes)
    summary = {
        "status": "external exact arithmetic certificate; not a Lean proof",
        "cutoff_exclusive": CUTOFF,
        "eligibility": "prime p < cutoff, c1 % p != 0, p not in {3,48463}",
        "eligible_prime_count": len(eligible),
        "root_count_histogram": dict(sorted(histogram.items())),
        "total_retained_root_incidences": sum(histogram[n] * n for n in histogram),
        "smallest_certified_prime": min(r["p"] for r in records),
        "largest_certified_prime": max(r["p"] for r in records),
        "c1_prime_divisors_below_cutoff": c1_primes,
        "Dfield_prime_divisors_below_cutoff": dfield_primes,
        "excluded_special_theta_root_counts": special_root_counts,
        "retained_count": cp.RETAINED_COUNT,
        "raw_count": cp.RAW_COUNT,
        "ordinary_datum_count": len(raw_datums),
        "special_retained_column_count": 17,
        "one_root_euler_success_count": histogram[1] - len(euler_fallbacks),
        "one_root_euler_fallback_count": len(euler_fallbacks),
        "one_root_euler_fallback_primes": euler_fallbacks,
        "zero_root_frobenius": {
            "prime_count": histogram[0],
            "total_squarings": zero_squarings,
            "total_x_multiplications": zero_xmuls,
            "total_chain_steps": zero_steps,
            "max_chain_steps": zero_max_steps,
            "deterministic_chain_storage_bytes": 0,
            "avoided_packed_intermediate_triple_bytes": 12 * zero_steps,
            "note": "Each avoided intermediate is three little-endian UInt32 coefficients; operation kinds are determined by p.",
        },
        "prime_completeness": {
            "classified_integer_count": CUTOFF - 2,
            "prime_count": len(primes),
            "composite_count": composite_count,
            "prime_composites_encoding": "501264 little-endian UInt16 entries indexed by n; zero for n<2 and primes, least prime divisor for composites",
            "prime_composites_bytes": len(prime_factor_bytes),
            "pratt_prime_theorems_below_cutoff": len(pratt_below),
            "pratt_missing_count": len(pratt_missing),
            "first_pratt_missing": pratt_missing[0],
        },
        "u_encoding": "u0,u1,u2, low degree first, canonical residues modulo p",
        "root_product_encoding": "product over distinct listed t mod p of (X-Ct); empty product is 1",
        "identity_verified_externally": "h | rootProduct - U*(X^p-X) in (ZMod p)[X] for every ordinary record",
        "lean_root_exhaustion_plan": "split: R=h; one: Euler discriminant; zero: deterministic Frobenius chain and U*S=1",
        "constants": consts,
        "generator_sha256": sha256_bytes(Path(__file__).read_bytes()),
        "parsed_input_file_count": len(input_hashes),
    }
    outputs = expected_outputs(records, summary, special_records, prime_factor_bytes,
                               pratt_missing, input_hashes)
    if args.check:
        for name, expected in outputs.items():
            path = OUT / name
            assert path.exists(), f"missing {path}"
            assert path.read_bytes() == expected, f"output mismatch: {path}"
        print(f"OK: regenerated all {len(outputs)} outputs byte-for-byte")
    else:
        OUT.mkdir(parents=True, exist_ok=True)
        for name, data in outputs.items():
            (OUT / name).write_bytes(data)
        print(f"wrote {len(outputs)} files under {OUT}")
    print("eligible primes:", len(eligible))
    print("root histogram:", dict(sorted(histogram.items())))
    print("root incidences:", sum(histogram[n] * n for n in histogram))
    print("Euler fallbacks:", len(euler_fallbacks), euler_fallbacks[:20])
    print("zero-root Frobenius steps/squarings/X-multiplications/max:", zero_steps, zero_squarings, zero_xmuls, zero_max_steps)
    print("all primes/composites:", len(primes), composite_count)
    print("Pratt present/missing/first missing:", len(pratt_below), len(pratt_missing), pratt_missing[0])
    for name, data in sorted(outputs.items()):
        print(sha256_bytes(data), name, len(data))


if __name__ == "__main__":
    main()
