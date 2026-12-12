#!/usr/bin/env python3
"""Exact, bounded arithmetic for zero-based shortIdeal 0 only.

External mathematical discovery, not a Lean build.  This script does no integer
factor search.  It independently checks the literal ideal by a Z-basis HNF,
divides out four retained degree-one primes using exact ideal colons, and tries
only 26 nonzero (-1,0,1)-coefficient vectors as possible principal generators
of the residual ideal.  All assertions are required (run without python -O).
"""
from __future__ import annotations

import hashlib
import importlib.util
import itertools
import json
import math
from pathlib import Path
import sys

# Read-only use of the prior discovery implementation must not create pycache.
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PROOF = ROOT / "proof"
DISCOVERY = HERE.parent / "short-class-discovery"
MODULE_PATH = DISCOVERY / "discover.py"
spec = importlib.util.spec_from_file_location("short_class_previous", MODULE_PATH)
assert spec and spec.loader
previous = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = previous
spec.loader.exec_module(previous)


def add_rows(a, b, sa=1, sb=1):
    return [sa * x + sb * y for x, y in zip(a, b)]


def mat_rows_mul(a, b):
    bt = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in bt] for row in a]


def xgcd(a: int, b: int):
    old_r, r, old_s, s, old_t, t = a, b, 1, 0, 0, 1
    while r:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        old_r, old_s, old_t = -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def hnf_rows(vectors):
    """Canonical positive upper-triangular row HNF, with elementary witnesses."""
    basis = [list(map(int, v)) for v in vectors]
    original = [v[:] for v in basis]
    ops = [[int(i == j) for j in range(len(basis))] for i in range(len(basis))]

    def transform(i, j, a, b, c, d):
        # [[a,b],[c,d]] applied to rows i,j.
        ri, rj = basis[i][:], basis[j][:]
        oi, oj = ops[i][:], ops[j][:]
        basis[i] = add_rows(ri, rj, a, b)
        basis[j] = add_rows(ri, rj, c, d)
        ops[i] = add_rows(oi, oj, a, b)
        ops[j] = add_rows(oi, oj, c, d)

    m = len(basis)
    for col in range(3):
        pivot = next((i for i in range(col, m) if basis[i][col]), None)
        assert pivot is not None, ("rank below 3", col)
        if pivot != col:
            transform(col, pivot, 0, 1, 1, 0)
        for j in range(col + 1, m):
            if not basis[j][col]:
                continue
            a, b = basis[col][col], basis[j][col]
            g, s, t = xgcd(a, b)
            transform(col, j, s, t, -b // g, a // g)
            assert basis[j][col] == 0
        if basis[col][col] < 0:
            basis[col] = [-x for x in basis[col]]
            ops[col] = [-x for x in ops[col]]
    assert all(x == 0 for row in basis[3:] for x in row), basis[3:]
    # Reduce above each positive pivot.  This does not change the lattice.
    for col in (1, 2):
        for i in range(col):
            q = basis[i][col] // basis[col][col]
            if q:
                transform(i, col, 1, -q, 0, 1)
    basis = basis[:3]
    ops = ops[:3]
    assert mat_rows_mul(ops, original) == basis
    assert all(basis[i][i] > 0 and basis[j][i] == 0
               for i in range(3) for j in range(i + 1, 3))
    assert all(0 <= basis[i][j] < basis[j][j]
               for j in range(3) for i in range(j)), basis
    return basis


def determinant_hnf(basis):
    return math.prod(basis[i][i] for i in range(3))


def coordinates(v, basis):
    """Exact row-basis coordinates, or None."""
    a, b, e = map(int, v)
    if a % basis[0][0]:
        return None
    x = a // basis[0][0]
    b -= x * basis[0][1]
    e -= x * basis[0][2]
    if b % basis[1][1]:
        return None
    y = b // basis[1][1]
    e -= y * basis[1][2]
    if e % basis[2][2]:
        return None
    z = e // basis[2][2]
    assert [x, y, z]
    return [x, y, z]


def ring_generators(elements, c):
    theta, eta = (0, 1, 0), (0, 0, 1)
    out = []
    for x in elements:
        out.extend((tuple(x), previous.tensor_mul(theta, x, c),
                    previous.tensor_mul(eta, x, c)))
    return out


def nullspace_mod(matrix, p):
    a = [[x % p for x in row] for row in matrix]
    rank, pivots = 0, []
    for col in range(3):
        pivot = next((i for i in range(rank, 3) if a[i][col]), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        inv = pow(a[rank][col], -1, p)
        a[rank] = [x * inv % p for x in a[rank]]
        for i in range(3):
            if i != rank and a[i][col]:
                q = a[i][col]
                a[i] = [(x - q * y) % p for x, y in zip(a[i], a[rank])]
        pivots.append(col)
        rank += 1
    free = [j for j in range(3) if j not in pivots]
    vectors = []
    for f in free:
        v = [0] * 3
        v[f] = 1
        for i in range(rank - 1, -1, -1):
            col = pivots[i]
            v[col] = -sum(a[i][j] * v[j] for j in range(col + 1, 3)) % p
        assert all(sum(row[j] * v[j] for j in range(3)) % p == 0 for row in matrix)
        vectors.append(v)
    return vectors


def colon_degree_one(basis, p, t, c):
    """Return L:(p,theta-t), with exact generators and division-by-p norm."""
    theta_minus_t = tuple((-t if i == 0 else 1 if i == 1 else 0) for i in range(3))
    # For y in L, y/p automatically satisfies (y/p)*p in L.  The other
    # condition is y*(theta-t) in pL.  Read it as a 3x3 linear system mod p.
    membership = []
    for b in basis:
        w = previous.tensor_mul(b, theta_minus_t, c)
        coords = coordinates(w, basis)
        assert coords is not None
        membership.append(coords)
    matrix = [[membership[i][j] % p for i in range(3)] for j in range(3)]
    kernel = nullspace_mod(matrix, p)
    assert len(kernel) == 1, ("unexpected colon kernel dimension", p, len(kernel))
    coeff = kernel[0]
    y = [sum(coeff[i] * basis[i][j] for i in range(3)) for j in range(3)]
    assert all(v % p == 0 for v in y), (p, coeff, y)
    x = tuple(v // p for v in y)
    new_basis = hnf_rows(basis + [x])
    assert determinant_hnf(new_basis) * p == determinant_hnf(basis)
    # Every new-basis element times each P generator lies in the old ideal.
    for b in new_basis:
        for g in ((p, 0, 0), theta_minus_t):
            assert coordinates(previous.tensor_mul(b, g, c), basis) is not None
    # The intermediate list generates more than an additive lattice: explicitly
    # check that it is a genuine fractional ideal, even with rational coeff.
    for b in new_basis:
        for g in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
            assert coordinates(previous.tensor_mul(b, g, c), new_basis) is not None
    return new_basis, {"fractional_ideal_closed_under_maximal_order_multiplication": True,
        "p": p,
        "kernel_coefficients_mod_p": coeff,
        "new_element_y_over_p": list(x),
        "colon_generators_old_HNF_plus_new_element": True,
        "products_with_both_prime_generators_in_old_ideal": True,
        "norm_divides_exactly_by_p": True,
    }


def main():
    assert __debug__
    c, [(z, u)] = previous.constants_and_rows([0])
    poly = previous.norm_polynomial(c)
    old = json.loads((DISCOVERY / "all22.json").read_text(encoding="utf-8"))
    record = old["records"][0]
    assert record["i"] == 0
    norm_z = previous.poly_eval(poly, z)
    assert norm_z == previous.norm_resultant(z, c) == record["normZ_signed"]
    ideal_norm = math.isqrt(abs(norm_z))
    assert ideal_norm**2 == abs(norm_z)
    assert ideal_norm == record["idealNorm_from_shortIdeal_sq"]

    # A direct ideal-lattice norm, independent of shortIdeal_sq and element norm.
    i_generators = ring_generators([z, u], c)
    i_basis = hnf_rows(i_generators)
    assert determinant_hnf(i_basis) == ideal_norm
    # Also replay the square identity as two explicit ideal Z-lattices.
    square_elements = [previous.tensor_mul(a, b, c) for a in (z, u) for b in (z, u)]
    square_basis = hnf_rows(ring_generators(square_elements, c))
    principal_z_basis = hnf_rows(ring_generators([z], c))
    assert square_basis == principal_z_basis
    assert determinant_hnf(square_basis) == abs(norm_z)

    # Use only existing proven/sieved factors; do not run trial division/rho.
    fdata = record["idealNormFactorization"]
    known_product = math.prod(int(p)**e for p, e in fdata["factors"].items())
    unresolved = fdata["unresolved"]
    assert known_product == fdata["product_of_proven_factors"]
    assert known_product * unresolved["value"] == ideal_norm
    assert unresolved["status"] == "proved_composite_no_factor_within_bound"
    is_composite, witness = previous.strong_mr(unresolved["value"], previous.SMALL_MR_BASES)
    assert not is_composite and witness == unresolved["mr_compositeness_witness"]

    selected_records = [d for d in record["rawRootDatumsTested"] if d["bothZero"]]
    assert [(d["p"], d["translatedRoot"]) for d in selected_records] == [
        (137, 130), (263, 37), (643, 274), (33647, 10680)]
    # Independently decode keepCode, not rawIndex == retainedIndex.
    keep = previous.decode_packed_table(PROOF / "FullData" / "Projection.lean",
                                        "keepCodePage", previous.RETAINED_COUNT, 64, 17)
    retained_inverse = {raw: j for j, raw in enumerate(keep)}
    selected = []
    for expected in selected_records:
        module, number_text = expected["datum"].split(".datum")
        root_text = (PROOF / "roots" / f"{module}.lean").read_text(encoding="utf-8")
        matches = [m for m in previous.DATUM_RE.finditer(root_text)
                   if int(m["num"]) == int(number_text)]
        assert len(matches) == 1
        m = matches[0]
        datum = previous.Datum(module, int(number_text), int(m["raw"]), int(m["p"]),
                               int(m["r"]), int(m["t"]))
        checked = previous.certify_datum(datum, z, u, c, retained_inverse)
        for key in ("rawColumn", "p", "rawRoot", "translatedRoot", "etaRes",
                    "retainedOrdinaryIndex", "zResidue", "uResidue"):
            assert checked[key] == expected[key], (key, checked[key], expected[key])
        p = checked["p"]
        assert fdata["factors"][str(p)] == 1
        # absNorm(P)=p is proved by K28RootDatum.primeIdeal_absNorm; both ideal
        # generators in ker residueMap give v_P(I)>=1.  Since v_p(N(I))=1,
        # unique factorization forces v_P(I)=1 and all other valuations at p=0.
        valuation = 0
        n = ideal_norm
        while n % p == 0:
            valuation += 1
            n //= p
        assert valuation == 1
        selected.append(checked)

    # Sequential exact colons give R with I = R * product(selected P).
    r_basis = i_basis
    colon_steps = []
    for d in selected:
        r_basis, step = colon_degree_one(r_basis, d["p"], d["translatedRoot"], c)
        step["retainedOrdinaryIndex"] = d["retainedOrdinaryIndex"]
        step["translatedRoot"] = d["translatedRoot"]
        colon_steps.append(step)
    retained_product = math.prod(d["p"] for d in selected)
    assert ideal_norm % retained_product == 0
    residual_norm = ideal_norm // retained_product
    assert determinant_hnf(r_basis) == residual_norm
    remaining_known = {p: e for p, e in fdata["factors"].items()
                       if int(p) not in {d["p"] for d in selected}}
    assert math.prod(int(p)**e for p, e in remaining_known.items()) * unresolved["value"] == residual_norm

    # A tiny, sharply bounded principal-generator attempt in the exact R basis.
    # If x in R and |N(x)|=N(R), then (x)=R and I=(x)*product(P), a complete
    # retained-prime class representative.  No smoothness/class-group claim.
    candidates = []
    for coeff in itertools.product((-1, 0, 1), repeat=3):
        if coeff == (0, 0, 0):
            continue
        x = tuple(sum(coeff[i] * r_basis[i][j] for i in range(3)) for j in range(3))
        assert coordinates(x, r_basis) is not None
        nx = previous.poly_eval(poly, x)
        if abs(nx) == residual_norm:
            assert nx == previous.norm_resultant(x, c)
            candidate_basis = hnf_rows(ring_generators([x], c))
            assert candidate_basis == r_basis
            candidates.append({"coefficients": list(coeff), "triple": list(x),
                               "signedNorm": nx, "principalHnfEqualsResidual": True})

    source_paths = [
        PROOF / "K28ActualTwoTorsionShort.lean", PROOF / "K28IntegralTriple.lean",
        PROOF / "K28RootDatum.lean", PROOF / "FullData" / "Projection.lean",
        DISCOVERY / "discover.py", DISCOVERY / "all22.json", Path(__file__)]
    result = {
        "level": "1 external exact arithmetic; no new Lean/kernel verification",
        "selected_shortIdeal_zero_based": 0,
        "selection_reason": "zero-based row 0 from the existing all22.json; no widening to all22",
        "z": list(z), "u": list(u),
        "idealNorm": ideal_norm,
        "independentChecks": {
            "elementNormTensorAndResultantMatch": True,
            "directIdealHnfNorm": determinant_hnf(i_basis),
            "shortIdealSquareHnfEqualsPrincipalZHnf": True,
            "existingIncompleteFactorizationReplayedWithoutFactorSearch": True,
            "unresolvedCofactorMillerRabinWitnessReplayed": witness,
        },
        "idealHnfRowBasisIn_1_theta_eta": i_basis,
        "idealHnfConvention": "rows are (1,theta,eta) triples; upper triangular positive diagonal",
        "selectedRetainedPrimes": selected,
        "valuationArgument": "both generators vanish in checked residueMap; absNorm(P)=p and v_p(N(I))=1 imply exact exponent 1 and no other prime above p divides I",
        "residualDefinition": "R=I*P137^-1*P263^-1*P643^-1*P33647^-1, with translated-root prime labels as listed",
        "residualHnfRowBasisIn_1_theta_eta": r_basis,
        "residualNorm": residual_norm,
        "residualKnownNormFactorizationWithoutSearch": {
            "factors": remaining_known, "unresolvedComposite": unresolved["value"]},
        "colonSteps": colon_steps,
        "classReduction": "I=R*product(selected P), with each colon/product certified by generator products and norms. In C/2C, q([I])=[R]+sum([P])+2C, where [P] terms are in range(ordinaryPiModTwo). Hence q([I]) lies in that range iff [R]+2C does; R is not asserted two-torsion and q([R]) is not being written.",
        "preciseRemainingSearch": "Find integral x in R whose valuations strictly exceeding those of R occur only at retained ordinary primes. Then R*(x)^-1 is supported on retained primes. Equivalently |N(x)|=N(R)*S with S a positive integer supported on rational primes <=200440. This is not proved impossible.",
        "boundedPrincipalAttempt": {
            "coefficientBox": "[-1,1]^3 in the displayed residual HNF row basis",
            "nonzeroVectorsTested": 26,
            "acceptance": "abs(N(x))=N(R), independent resultant, and principal ideal HNF equality",
            "candidates": candidates,
        },
        "sourceSha256": {str(p.relative_to(ROOT)).replace("\\", "/"):
                            hashlib.sha256(p.read_bytes()).hexdigest() for p in source_paths},
    }
    out = HERE / "residual.json"
    out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps({"idealNorm": ideal_norm, "residualNorm": residual_norm,
                      "residualHnf": r_basis, "selectedRetainedIndices":
                      [d["retainedOrdinaryIndex"] for d in selected],
                      "principalCandidates": len(candidates), "out": str(out)}, indent=2))


if __name__ == "__main__":
    main()
