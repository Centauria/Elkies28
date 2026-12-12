#!/usr/bin/env python3
"""Level-1 external discovery for the 22 K28 short square-root ideals.

No Lean declarations are generated or proved.  The script reads the literal
Lean inputs, computes exact integer norms from the K28IntegralTriple tensor,
checks an independent theta-power-basis resultant, factors only within an
explicit bound, and tests the actual root-labelled raw columns by residues.
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
import json
import math
from pathlib import Path
import random
import re
import time

ROOT = Path(__file__).resolve().parents[4]
PROOF = ROOT / "proof"
RAW_COUNT = 92945
RETAINED_COUNT = 92638
LEAF_SIZE = 200
MR64_BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
SMALL_MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def integer_def(text: str, name: str) -> int:
    matches = re.findall(r"\bdef " + re.escape(name) + r" : ℤ :=\s*(-?\d+)", text)
    assert len(matches) == 1, (name, len(matches))
    return int(matches[0])


def short_vector(text: str, name: str) -> list[tuple[int, int, int]]:
    """AST-parse the entire balanced simple vector, never regex a triple."""
    prefix = f"def {name} : Fin 22 → T := !["
    assert text.count(prefix) == 1, name
    tail = text.split(prefix, 1)[1]
    # Entries are integer parenthesized triples, so the first closing bracket
    # after the literal prefix is the vector delimiter, not an entry delimiter.
    body, separator, _ = tail.partition("]\n")
    assert separator, name
    rows = ast.literal_eval("[" + body + "]")
    assert isinstance(rows, list) and len(rows) == 22
    for row in rows:
        assert isinstance(row, tuple) and len(row) == 3
        assert all(type(x) is int for x in row)
    return rows


def constants_and_rows(indices: list[int]):
    cubic_text = (PROOF / "K28Cubic.lean").read_text(encoding="utf-8")
    eta_text = (PROOF / "K28EtaGenerator.lean").read_text(encoding="utf-8")
    c = {name: integer_def(cubic_text, name)
         for name in ("c1", "c2", "c3", "c4", "k", "cubA", "cubC", "Dfield")}
    c["d"] = integer_def(eta_text, "xiD")
    assert c["c2"] == 3 * c["k"]
    numerator = -c["c3"] - 1
    assert numerator % 3 == 0
    c["v"] = numerator // 3
    c["u0"] = c["c1"] * c["c4"] + c["k"] * c["v"]
    c["w"] = (2 * c["v"] + 1) * c["v"] - 2 * c["k"] * c["c4"]
    text = (PROOF / "K28ActualTwoTorsionShort.lean").read_text(encoding="utf-8")
    zs, us = short_vector(text, "shortZ"), short_vector(text, "shortU")
    return c, [(zs[i], us[i]) for i in indices]


# Sparse polynomials in (a,b,c): exponent triple -> exact integer coefficient.
def padd(*ps: dict[tuple[int, int, int], int]):
    out: Counter = Counter()
    for p in ps:
        out.update(p)
    return {e: n for e, n in out.items() if n}


def pmul(p: dict[tuple[int, int, int], int], q: dict[tuple[int, int, int], int]):
    out: Counter = Counter()
    for e, n in p.items():
        for f, m in q.items():
            out[tuple(e[i] + f[i] for i in range(3))] += n * m
    return {e: n for e, n in out.items() if n}


def pneg(p):
    return {e: -n for e, n in p.items()}


def linear(const: int, a=0, b=0, c=0):
    return {(i, j, k): n for (i, j, k), n in
            (((0, 0, 0), const), ((1, 0, 0), a),
             ((0, 1, 0), b), ((0, 0, 1), c)) if n}


def norm_polynomial(c):
    """det(left multiplication), columns x*1,x*theta,x*eta from Lean mul."""
    d, k, c1, v, u0, w, c4 = (c[n] for n in ("d", "k", "c1", "v", "u0", "w", "c4"))
    a, b, e = linear(0, a=1), linear(0, b=1), linear(0, c=1)
    # Coercion-free transcription of K28IntegralTriple.mul, lines 31--37.
    m00 = a
    m01 = padd(pmul(linear(2 * d), b), pmul(linear(u0), e))
    m02 = padd(pmul(linear(u0), b), pmul(linear(w), e))
    m10 = b
    m11 = padd(a, pmul(linear(k), b), pmul(linear(v), e))
    m12 = padd(pmul(linear(v), b), pmul(linear(c4), e))
    m20 = e
    m21 = padd(pmul(linear(c1), b), pmul(linear(-k), e))
    m22 = padd(a, pmul(linear(-k), b), pmul(linear(-v - 1), e))
    return padd(
        pmul(m00, padd(pmul(m11, m22), pneg(pmul(m12, m21)))),
        pneg(pmul(m01, padd(pmul(m10, m22), pneg(pmul(m12, m20))))),
        pmul(m02, padd(pmul(m10, m21), pneg(pmul(m11, m20)))))


def poly_eval(poly, x):
    a, b, c = x
    return sum(n * a**e * b**f * c**g for (e, f, g), n in poly.items())


def tensor_mul(x, y, c):
    """Literal integer implementation of K28IntegralTriple.mul."""
    a, b, e = x
    q, r, s = y
    d, k, c1, v, u0, w, c4 = (c[n] for n in ("d", "k", "c1", "v", "u0", "w", "c4"))
    tt, te, ee = b * r, b * s + e * r, e * s
    return (a * q + 2 * d * tt + u0 * te + w * ee,
            a * r + b * q + k * tt + v * te + c4 * ee,
            a * s + e * q + c1 * tt - k * te - (v + 1) * ee)


def theta_mul(x, y, c):
    """Independent multiplication in 1,theta,theta^2 modulo h."""
    a, b, e = x
    q, r, s = y
    A, C = c["cubA"], c["cubC"]
    r2, r3 = b * s + e * r, e * s
    return (a * q - C * r2,
            a * r + b * q - A * r2 - C * r3,
            a * s + b * r + e * q - A * r3)


def eta_power(x, c):
    a, b, e = x
    return (c["c1"] * a - 2 * c["d"] * e,
            c["c1"] * b - c["k"] * e, e)


def scalar(n, x):
    return tuple(n * a for a in x)


def det_exact(matrix: list[list[int]]) -> int:
    """Fraction-free Gaussian (Bareiss) determinant over the integers."""
    n = len(matrix)
    a = [row[:] for row in matrix]
    sign, previous = 1, 1
    for k in range(n - 1):
        if a[k][k] == 0:
            pivot = next((i for i in range(k + 1, n) if a[i][k]), None)
            if pivot is None:
                return 0
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                numerator = a[i][j] * pivot - a[i][k] * a[k][j]
                assert numerator % previous == 0
                a[i][j] = numerator // previous
            a[i][k] = 0
        previous = pivot
    return sign * a[n - 1][n - 1]


def norm_resultant(x, c):
    """Independent N(x) via Res(h,c1*x(theta))/c1^3.

    c1*x(theta) = e*theta^2 + (c1*b-k*e)*theta + (c1*a-2*d*e).
    The Sylvester matrix uses two h-rows followed by three g-rows.
    """
    a, b, e = x
    A, C, c1, k, d = (c[n] for n in ("cubA", "cubC", "c1", "k", "d"))
    r, s, q = e, c1 * b - k * e, c1 * a - 2 * d * e
    sylvester = [[1, 0, A, C, 0], [0, 1, 0, A, C],
                 [r, s, q, 0, 0], [0, r, s, q, 0], [0, 0, r, s, q]]
    numerator = det_exact(sylvester)
    denominator = c1**3
    assert numerator % denominator == 0, (x, numerator, denominator)
    return numerator // denominator


def cross_checks(c, poly, cases=32):
    rng = random.Random(280122)
    triples = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    triples += [tuple(rng.randrange(-4, 5) for _ in range(3)) for _ in range(cases)]
    for x in triples:
        assert poly_eval(poly, x) == norm_resultant(x, c)
        for y in triples[:4]:
            xy = tensor_mul(x, y, c)
            assert scalar(c["c1"], eta_power(xy, c)) == theta_mul(
                eta_power(x, c), eta_power(y, c), c)
            # The eval_mul implications, checked independently in both bases.
            assert norm_resultant(xy, c) == norm_resultant(x, c) * norm_resultant(y, c)
            assert poly_eval(poly, xy) == poly_eval(poly, x) * poly_eval(poly, y)
    return {"deterministic_random_cases": cases,
            "eval_mul_pairs_checked": len(triples) * 4,
            "theta_tensor_and_resultant": "all passed"}


def sieve(limit: int):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if flags[p]:
            flags[p * p:limit + 1:p] = b"\x00" * (((limit - p * p) // p) + 1)
    return [i for i in range(limit + 1) if flags[i]]


def strong_mr(n: int, bases) -> tuple[bool, int | None]:
    if n < 2:
        return False, None
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p, None if n == p else p
    d, s = n - 1, 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in bases:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False, a
    return True, None


def pollard_rho(n: int, iteration_limit: int, deadline: float):
    """Small bounded search only; failure is reported, never guessed away."""
    if n % 2 == 0:
        return 2
    for seed in range(1, 7):
        x = y = seed + 1
        g = 1
        for iteration in range(iteration_limit):
            if iteration % 4096 == 0 and time.monotonic() > deadline:
                return None
            x = (x * x + seed) % n
            y = (y * y + seed) % n
            y = (y * y + seed) % n
            g = math.gcd(abs(x - y), n)
            if g != 1:
                break
        if 1 < g < n:
            return g
    return None


def factor_bounded(n: int, small_primes, trial_limit: int, rho_iterations: int, deadline: float):
    """Return proven prime factors and any explicitly unresolved cofactor."""
    original = n
    factors = Counter()
    proofs = {}
    for p in small_primes:
        if p * p > n:
            break
        while n % p == 0:
            factors[p] += 1
            proofs[p] = "proved_prime_by_sieve"
            n //= p
    if n > 1 and n <= trial_limit:
        # It survived every smaller sieve prime, hence is prime.
        factors[n] += 1
        proofs[n] = "proved_prime_by_sieve"
        n = 1
    unresolved = None
    if n > 1:
        deadline_hit = time.monotonic() > deadline
        passes, witness = strong_mr(n, MR64_BASES if n < 2**64 else SMALL_MR_BASES)
        if passes and n < 2**64:
            factors[n] += 1
            proofs[n] = "proved_prime_by_deterministic_MR_below_2^64"
            n = 1
        elif passes:
            unresolved = {"value": n, "status": "probable_prime_not_proved",
                          "mr_bases": list(SMALL_MR_BASES)}
        else:
            divisor = pollard_rho(n, rho_iterations, deadline) if rho_iterations else None
            if divisor is not None:
                # Recursion is bounded by the same trial/rho/time limits.
                sub1 = factor_bounded(divisor, small_primes, trial_limit,
                                      rho_iterations, deadline)
                sub2 = factor_bounded(n // divisor, small_primes, trial_limit,
                                      rho_iterations, deadline)
                for sub in (sub1, sub2):
                    for p, exponent in sub["factors"].items():
                        factors[p] += exponent
                proofs.update(sub1["proofs"])
                proofs.update(sub2["proofs"])
                leftovers = [x for x in (sub1["unresolved"], sub2["unresolved"]) if x]
                if leftovers:
                    flat_parts = []
                    for leftover in leftovers:
                        if leftover["status"] == "partially_factored_with_unresolved_parts":
                            flat_parts.extend(leftover["parts"])
                        else:
                            flat_parts.append(leftover)
                    unresolved = {"value": math.prod(x["value"] for x in flat_parts),
                                  "status": "partially_factored_with_unresolved_parts",
                                  "parts": flat_parts}
                n = 1 if not leftovers else unresolved["value"]
            else:
                unresolved = {"value": n,
                              "status": "proved_composite_no_factor_within_bound",
                              "mr_compositeness_witness": witness,
                              "bounded_pollard_rho_iterations_per_seed": rho_iterations,
                              "deadline_hit": deadline_hit}
    product = math.prod(p**e for p, e in factors.items())
    assert product * (unresolved["value"] if unresolved else 1) == original
    return {"factors": dict(sorted(factors.items())), "proofs": proofs,
            "complete": unresolved is None, "unresolved": unresolved,
            "product_of_proven_factors": product}


def decode_packed_table(path: Path, page: str, count: int, per_page: int, width: int):
    """Decode only a literal packed Lean table; this is not a matrix rebuild."""
    body = path.read_text(encoding="utf-8").split(
        f"private def {page} (p : Nat) : Nat :=\n", 1)[1].split("\n\n", 1)[0]
    lines = iter(body.splitlines())
    out = []

    def go(lo, hi):
        line = next(lines).strip()
        match = re.fullmatch(r"if p < ([0-9]+) then", line)
        if match:
            mid = int(match[1])
            assert lo < mid < hi
            go(lo, mid)
            assert next(lines).strip() == "else"
            go(mid, hi)
        else:
            assert hi == lo + 1 and re.fullmatch(r"0x[0-9a-fA-F]+", line)
            value = int(line, 16)
            assert value >> (width * per_page) == 0
            for _ in range(min(per_page, count - lo * per_page)):
                out.append(value & ((1 << width) - 1))
                value >>= width

    go(0, (count + per_page - 1) // per_page)
    assert len(out) == count and next(lines, None) is None
    assert all(0 <= x < RAW_COUNT for x in out)
    assert len(set(out)) == count
    return out


@dataclass(frozen=True)
class Datum:
    module: str
    number: int
    raw: int
    p: int
    raw_root: int
    translated_root: int


DATUM_RE = re.compile(
    r"def datum(?P<num>\d{3}) : Datum :=\s*"
    r"⟨(?P<raw>\d+), (?P<p>\d+), (?P<r>\d+), (?P<t>-?\d+), "
    r"prime_(?P<pp>\d+), exponent_(?P<pe>\d+),")


def scan_root_datums(targets: set[int], deadline: float):
    found = {p: [] for p in targets}
    scanned = 0
    for path in sorted((PROOF / "roots").glob("K28*.lean")):
        if time.monotonic() > deadline:
            raise TimeoutError("deadline while streaming proof/roots")
        text = path.read_text(encoding="utf-8")
        matches = list(DATUM_RE.finditer(text))
        assert len(matches) == text.count(" : Datum :="), path
        scanned += len(matches)
        for m in matches:
            p = int(m["p"])
            assert p == int(m["pp"]) == int(m["pe"])
            if p in targets:
                found[p].append(Datum(path.stem, int(m["num"]), int(m["raw"]),
                                      p, int(m["r"]), int(m["t"])))
    for rows in found.values():
        rows.sort(key=lambda d: (d.raw, d.module, d.number))
    return found, scanned


def raw_leaf_entries(raw: int):
    """Resolve the actual rawData list position to its root Datum declaration."""
    leaf, position = divmod(raw, LEAF_SIZE)
    path = PROOF / "raw" / f"K28C{leaf:03d}.lean"
    text = path.read_text(encoding="utf-8")
    body = text.split("def rawData : List Column := [", 1)[1].split("]\n\ntheorem rawData_length", 1)[0]
    entries = [line.strip().rstrip(",") for line in body.splitlines() if line.strip()]
    expected_length = min(LEAF_SIZE, RAW_COUNT - leaf * LEAF_SIZE)
    assert len(entries) == expected_length and 0 <= position < len(entries)
    start = leaf * LEAF_SIZE
    assert f"rawData.map Column.rawColumn = List.range' {start} {expected_length}" in text
    entry = entries[position]
    match = re.fullmatch(
        r"Elkies28.K28Column.ofDatum Elkies28.(K28[A-Z]\d{3}).datum(\d{3})", entry)
    assert match, (raw, entry)
    return match[1], int(match[2]), f"proof/raw/K28C{leaf:03d}.lean"


def certify_datum(d: Datum, z, u, c, retained_inverse):
    p, t, r = d.p, d.translated_root, d.raw_root
    assert d.raw < RAW_COUNT and 0 <= r < p and 0 <= t < p
    assert c["c1"] % p != 0
    assert (t**3 + c["cubA"] * t + c["cubC"]) % p == 0
    assert (-c["c1"] * r - c["k"] - t) % p == 0
    module, number, leaf_path = raw_leaf_entries(d.raw)
    assert (module, number) == (d.module, d.number), (d, module, number)
    eta = ((t * t - c["k"] * t - 2 * c["d"]) * pow(c["c1"], -1, p)) % p
    assert (c["c1"] * eta - (t * t - c["k"] * t - 2 * c["d"])) % p == 0
    residue = lambda x: (x[0] + x[1] * t + x[2] * eta) % p
    zr, ur = residue(z), residue(u)
    return {"rawColumn": d.raw, "p": p, "rawRoot": r, "translatedRoot": t,
            "etaRes": eta, "datum": f"{d.module}.datum{d.number:03d}",
            "raw_table_entry": leaf_path, "raw_table_entry_verified": True,
            "retainedOrdinaryIndex": retained_inverse.get(d.raw),
            "zResidue": zr, "uResidue": ur, "bothZero": zr == 0 and ur == 0}


def source_digests():
    names = ["K28ActualTwoTorsionShort.lean", "K28IntegralTriple.lean",
             "K28EtaGenerator.lean", "K28Cubic.lean", "K28OrdinaryPresentation.lean",
             "K28RootDatum.lean", "K28Column.lean", "K28SquareIdealPair.lean"]
    paths = [PROOF / n for n in names]
    paths += [PROOF / "FullData" / "Matrix.lean", PROOF / "FullData" / "Projection.lean"]
    return {str(p.relative_to(ROOT)).replace("\\", "/"): sha256(p.read_bytes()).hexdigest()
            for p in paths}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--indices", default="0,1,2", help="zero-based comma-separated pilot indices")
    parser.add_argument("--all", action="store_true", help="use all 22 rows (overrides --indices)")
    parser.add_argument("--trial-limit", type=int, default=200440)
    parser.add_argument("--rho-iterations", type=int, default=20000,
                        help="per-seed bound, only after a residual is proved composite")
    parser.add_argument("--deadline-seconds", type=float, default=90)
    parser.add_argument("--skip-roots", action="store_true")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    assert __debug__, "run without Python optimization"
    started = time.monotonic()
    deadline = started + args.deadline_seconds
    assert args.trial_limit >= 2 and args.rho_iterations >= 0 and args.deadline_seconds > 0
    indices = list(range(22)) if args.all else [int(x) for x in args.indices.split(",") if x]
    assert indices and len(set(indices)) == len(indices) and all(0 <= i < 22 for i in indices)
    c, rows = constants_and_rows(indices)
    poly = norm_polynomial(c)
    checks = cross_checks(c, poly)
    small_primes = sieve(args.trial_limit)
    records = []
    for i, (z, u) in zip(indices, rows):
        if time.monotonic() > deadline:
            raise TimeoutError(f"deadline before row {i}")
        norm_z = poly_eval(poly, z)
        assert norm_z == norm_resultant(z, c)
        root = math.isqrt(abs(norm_z))
        square = root * root == abs(norm_z)
        record = {"i": i, "normZ_signed": norm_z,
                  "independentResultantNormMatched": True,
                  "absNormZ_is_exact_square": square}
        if square:
            ideal = record["idealNorm_from_shortIdeal_sq"] = root
            assert root * root == abs(norm_z)
            factor = factor_bounded(ideal, small_primes, args.trial_limit,
                                    args.rho_iterations, deadline)
            factor["factors"] = {str(p): e for p, e in factor["factors"].items()}
            factor["proofs"] = {str(p): v for p, v in factor["proofs"].items()}
            record["idealNormFactorization"] = factor
        else:
            record["idealNormFactorization"] = None
        records.append(record)

    if not args.skip_roots:
        targets = {int(p) for r in records if r["idealNormFactorization"]
                   for p in r["idealNormFactorization"]["factors"]}
        datum_map, scanned = scan_root_datums(targets, deadline)
        keep = decode_packed_table(PROOF / "FullData" / "Projection.lean",
                                   "keepCodePage", RETAINED_COUNT, 64, 17)
        retained_inverse = {raw: j for j, raw in enumerate(keep)}
        for record, (z, u) in zip(records, rows):
            tests = []
            for p_text in record["idealNormFactorization"]["factors"] if record["idealNormFactorization"] else []:
                p = int(p_text)
                tests.extend(certify_datum(d, z, u, c, retained_inverse) for d in datum_map[p])
            hits = [d for d in tests if d["bothZero"]]
            retained_hits = [d for d in hits if d["retainedOrdinaryIndex"] is not None]
            factors = record["idealNormFactorization"]["factors"] if record["idealNormFactorization"] else {}
            hit_primes = {d["p"] for d in hits}
            retained_primes = {d["p"] for d in retained_hits}
            complete = bool(record["idealNormFactorization"] and
                            record["idealNormFactorization"]["complete"])
            record["rawDatumCountAtFactoredPrimes"] = len(tests)
            record["rawRootDatumsTested"] = tests
            record["rawMembershipEvidence"] = {
                "completeIdealNormFactorization": complete,
                "raw_covered_every_proven_factor": bool(factors) and hit_primes == set(map(int, factors)),
                "retained_covered_every_proven_factor":
                    bool(factors) and retained_primes == set(map(int, factors)),
                "fully_raw_covered_candidate": complete and bool(factors) and
                    hit_primes == set(map(int, factors)),
                "fully_retained_covered_candidate": complete and bool(factors) and
                    retained_primes == set(map(int, factors)),
                "meaning": "residue evidence only; no ideal-product/class equality is asserted"
            }
            chosen = []
            if record["rawMembershipEvidence"]["fully_retained_covered_candidate"]:
                for p_text, exponent in factors.items():
                    p = int(p_text)
                    d = next(d for d in retained_hits if d["p"] == p)
                    chosen.append({"p": p, "exponent_in_idealNorm": exponent,
                                   "rawColumn": d["rawColumn"],
                                   "retainedOrdinaryIndex": d["retainedOrdinaryIndex"],
                                   "translatedRoot": d["translatedRoot"], "etaRes": d["etaRes"]})
            record["selectedRetainedResidueHits"] = chosen
        scan_metadata = {"rootDatumRowsScanned": scanned,
                         "rawPrimesMayBeNonInjective": "not assumed or tested",
                         "rawIndicesAreNotRetainedIndices": "explicit keepCode inverse used"}
    else:
        scan_metadata = {"skipped": True}

    result = {
        "level": "1 external mathematical discovery; not a Lean certificate",
        "method": {
            "norm": "det(left multiplication) in (1,theta,eta), transcribed from K28IntegralTriple.mul",
            "independentNorm": "Res(h,c1*x(theta))/c1^3 by exact Bareiss determinant",
            "squareUse": "only after abs(N(z))=N(I)^2; span(shortUnit)=shortIdeal^2",
            "membership": "K28IntegralTriple.residue on both shortZ and shortU at actual raw Datum rows",
            "factorBound": args.trial_limit,
            "boundedPollardRhoIterationsPerSeed": args.rho_iterations,
            "deadlineSeconds": args.deadline_seconds,
            "noClassGroupOrFullMatrixRebuild": True
        },
        "crossChecks": checks,
        "normPolynomial_exponent_triple_to_coefficient": {
            "".join(map(str, e)): n for e, n in sorted(poly.items())},
        "records": records,
        "rawScan": scan_metadata,
        "elapsedSeconds": time.monotonic() - started,
        "sourceSha256": source_digests(),
    }
    rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.out:
        args.out.write_text(rendered, encoding="utf-8", newline="\n")
    for r in records:
        f = r["idealNormFactorization"]
        factor_text = "NOT_SQUARE" if f is None else (
            "*".join(f"{p}^{e}" for p, e in f["factors"].items()) +
            ("" if f["complete"] else f" * UNRESOLVED({f['unresolved']})"))
        membership = r.get("rawMembershipEvidence", {})
        print(json.dumps({"i": r["i"], "square": r["absNormZ_is_exact_square"],
                          "idealNorm": r.get("idealNorm_from_shortIdeal_sq"),
                          "completeFactorization": f and f["complete"], "factors": factor_text,
                          "largeFactorsOver200440": [int(p) for p in (f["factors"] if f else {}) if int(p) > 200440],
                          "rawCovered": membership.get("fully_raw_covered_candidate"),
                          "retainedCovered": membership.get("fully_retained_covered_candidate"),
                          "selectedRetainedHits": r.get("selectedRetainedResidueHits", [])}, sort_keys=True))
    print(f"DISCOVERY_DONE rows={len(records)} elapsed={result['elapsedSeconds']:.3f}s"
          + (f" out={args.out}" if args.out else ""))


if __name__ == "__main__":
    main()
