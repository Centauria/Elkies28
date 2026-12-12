#!/usr/bin/env python3
"""Validate a discover.py JSON result and render a compact, human-readable table.

This is an arithmetic consistency check, not a Lean checker and not a proof of
ideal factorization or class membership.  It uses only the Python standard
library and does not read or rebuild either full relation matrix.
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path

import discover


def unresolved_leaves(u):
    if u is None:
        return []
    if u["status"] == "partially_factored_with_unresolved_parts":
        return [leaf for part in u["parts"] for leaf in unresolved_leaves(part)]
    return [u]


def validate(data):
    records = data["records"]
    indices = [r["i"] for r in records]
    assert len(set(indices)) == len(indices)
    c, rows = discover.constants_and_rows(indices)
    poly = {tuple(map(int, key)): int(value)
            for key, value in data["normPolynomial_exponent_triple_to_coefficient"].items()}
    assert poly == discover.norm_polynomial(c)
    assert data["crossChecks"]["eval_mul_pairs_checked"] == 140
    keep = discover.decode_packed_table(
        discover.PROOF / "FullData" / "Projection.lean", "keepCodePage",
        discover.RETAINED_COUNT, 64, 17)
    retained_inverse = {raw: j for j, raw in enumerate(keep)}
    for record, (z, u) in zip(records, rows):
        norm_z = int(record["normZ_signed"])
        assert norm_z == discover.poly_eval(poly, z) == discover.norm_resultant(z, c)
        assert record["independentResultantNormMatched"]
        ideal = int(record["idealNorm_from_shortIdeal_sq"])
        assert record["absNormZ_is_exact_square"] and ideal * ideal == abs(norm_z)
        f = record["idealNormFactorization"]
        known = math.prod(int(p) ** exponent for p, exponent in f["factors"].items())
        assert known == int(f["product_of_proven_factors"])
        for p_text, proof in f["proofs"].items():
            p = int(p_text)
            assert proof in {"proved_prime_by_sieve",
                             "proved_prime_by_deterministic_MR_below_2^64"}
            if proof == "proved_prime_by_sieve":
                assert p in discover.sieve(p)
            else:
                assert p < 2**64
                passes, witness = discover.strong_mr(p, discover.MR64_BASES)
                assert passes and witness is None
        leaves = unresolved_leaves(f["unresolved"])
        assert f["complete"] == (not leaves)
        assert ideal == known * math.prod(int(leaf["value"]) for leaf in leaves)
        for leaf in leaves:
            n = int(leaf["value"])
            bases = discover.MR64_BASES if n < 2**64 else discover.SMALL_MR_BASES
            if leaf["status"] == "proved_composite_no_factor_within_bound":
                passes, witness = discover.strong_mr(n, bases)
                assert not passes and witness == leaf["mr_compositeness_witness"]
            else:
                assert leaf["status"] == "probable_prime_not_proved"
                passes, witness = discover.strong_mr(n, bases)
                assert passes
        hits = 0
        for d in record.get("rawRootDatumsTested", []):
            p, t, eta = int(d["p"]), int(d["translatedRoot"]), int(d["etaRes"])
            assert c["c1"] % p != 0
            assert (t**3 + c["cubA"] * t + c["cubC"]) % p == 0
            assert (-c["c1"] * int(d["rawRoot"]) - c["k"] - t) % p == 0
            assert (c["c1"] * eta - (t * t - c["k"] * t - 2 * c["d"])) % p == 0
            residue = lambda x: (x[0] + x[1] * t + x[2] * eta) % p
            assert int(d["zResidue"]) == residue(z)
            assert int(d["uResidue"]) == residue(u)
            assert d["bothZero"] == (residue(z) == residue(u) == 0)
            assert d["retainedOrdinaryIndex"] == retained_inverse.get(int(d["rawColumn"]))
            hits += int(d["bothZero"])
        if not data.get("rawScan", {}).get("skipped"):
            expected = sum(int(d["bothZero"]) for d in record["rawRootDatumsTested"])
            assert hits == expected


def hit_text(record):
    chunks = []
    for d in record.get("rawRootDatumsTested", []):
        if not d["bothZero"]:
            continue
        retained = d["retainedOrdinaryIndex"]
        target = str(retained) if retained is not None else "not retained"
        chunks.append(f"{d['p']}: {d['rawColumn']}→{target}")
    return "; ".join(chunks) if chunks else "—"


def render(data):
    records = data["records"]
    complete = [r["i"] for r in records if r["idealNormFactorization"]["complete"]]
    raw_full = [r["i"] for r in records
                if r.get("rawMembershipEvidence", {}).get("fully_raw_covered_candidate")]
    retained_full = [r["i"] for r in records
                     if r.get("rawMembershipEvidence", {}).get("fully_retained_covered_candidate")]
    large_rows = sum(1 for r in records
                     if any(int(p) > 200440 for p in r["idealNormFactorization"]["factors"]))
    large_occurrences = sum(1 for r in records
                            for p in r["idealNormFactorization"]["factors"] if int(p) > 200440)
    lines = [
        "# Short-class discovery: verified external arithmetic summary",
        "",
        "This is **level-1 external discovery**, not a Lean certificate. "
        "It does not prove ideal factorization or class membership.",
        "",
        f"Rows: {len(records)} (indices {', '.join(str(r['i']) for r in records)}). "
        "Every `abs(Norm(shortZ))` is an exact square, independently checked by the "
        "theta-polynomial resultant; `Norm(shortIdeal)` below uses `shortIdeal_sq` explicitly.",
        "",
        f"Completely factored ideal norms: **{len(complete)}** {complete}.",
        f"Fully raw-root-covered candidates: **{len(raw_full)}** {raw_full}.",
        f"Fully retained-root-covered candidates: **{len(retained_full)}** {retained_full}.",
        f"Rows with at least one proven prime factor >200440: **{large_rows}**; "
        f"distinct `(i,p)` occurrences: **{large_occurrences}**.",
        "",
        "Every unresolved cofactor shown below was proved composite by Miller–Rabin but "
        "not split within trial division through 200440 plus at most 20,000 Pollard-rho "
        "iterations per seed (six seeds). It is not a prime. `known` denotes the product "
        "of all proven prime powers; full factors, exponents, norms of `shortZ`, source "
        "digests, `(rawRoot,translatedRoot,etaRes)`, and nonzero residues are in `all22.json`.",
        "",
        "Raw hits list only both-zero residue evidence, as `p: rawColumn→retainedIndex`; "
        "`not retained` means absent from `keepCode`. Raw and retained indices were "
        "translated explicitly, and no injectivity of `rawPrime` was assumed. The generic "
        "root scan has no Datum at exceptional primes handled by `K28Special.lean`.",
        "",
        "| i | Norm(shortIdeal) = sqrt(abs(Norm(shortZ))) | proven prime factors >200440 | unresolved composite cofactor C; Norm(I)=known*C | raw zero-residue hits |",
        "|---:|---:|---|---|---|",
    ]
    for r in records:
        f = r["idealNormFactorization"]
        large = ", ".join(str(p) for p in sorted(map(int, f["factors"])) if p > 200440) or "—"
        leaves = unresolved_leaves(f["unresolved"])
        if leaves:
            assert len(leaves) == 1, "expand report formatting if a row has several cofactors"
            cofactor = str(leaves[0]["value"])
        else:
            cofactor = "—"
        lines.append(f"| {r['i']} | {r['idealNorm_from_shortIdeal_sq']} | {large} | "
                     f"{cofactor} | {hit_text(r)} |")
    lines += [
        "",
        "## What the residue table does and does not say",
        "",
        "For each shown Datum row, both `K28IntegralTriple.residue (shortZ i)` and the "
        "corresponding residue of `shortU i` are zero modulo `p`, using `t=translatedRoot` "
        "and the certified eta relation. The root and actual rawData coordinate were checked. "
        "This is evidence of membership of the two generators in that named prime ideal.",
        "",
        "It does **not** determine valuations, select among multiple primes above a rational "
        "prime, exclude other prime ideals, or prove equality of ideals. Consequently an empty "
        "`fully_retained_covered_candidate` list is a negative computational screen, not a proof "
        "that a class is outside the range of `ordinaryPi`.",
        "",
    ]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=Path("all22.json"))
    parser.add_argument("--out", type=Path, default=Path("SUMMARY.md"))
    args = parser.parse_args()
    data = json.loads(args.input.read_text(encoding="utf-8"))
    validate(data)
    text = render(data)
    args.out.write_text(text, encoding="utf-8", newline="\n")
    print(f"REPORT_VALIDATED rows={len(data['records'])} out={args.out}")


if __name__ == "__main__":
    main()
