#!/usr/bin/env python3
"""Exact modular power-residue tests for the two literal signed raw units.

No BNF, class group, GRH, ideal search, or full-unit claim is used.  All field
arithmetic in the actual test is in explicitly constructed prime fields F_q.
The raw relation is exactly a+b*iso, iso=-(theta+K)/INDEX, with no /dn or c1
factor.  The signed integer weights are streamed from the audited support file.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import sys
import time

os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
sys.set_int_max_str_digits(20000)
# All inputs are supplied by replay.py. No private checkout path is assumed.

A = -35676022072134269484503481261046298223875964999429256003
C = -81734190921553911625559669772737848345984148653181341176726216553622238508296306498
INDEX = 64023127168000
SHIFT = 3436517841995946837496929249
D = 306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184
H_INT = [C, A, 0, 1]  # ascending
F_INT = [
    -69043295714402138353376748510210837676894689434302674,
    -3858878002265332645698861066081585182608,
    10309553525987840512490787747,
    INDEX,
]


def trim(p):
    p = p[:]
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def addmod(a, b, q):
    n = max(len(a), len(b))
    return trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % q
                 for i in range(n)])


def submod(a, b, q):
    n = max(len(a), len(b))
    return trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % q
                 for i in range(n)])


def mulmod(a, b, q, modulus=None):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] = (c[i + j] + x * y) % q
    c = trim(c)
    return rem(c, modulus, q) if modulus is not None else c


def divmod_poly(a, b, q):
    a = trim([x % q for x in a])
    b = trim([x % q for x in b])
    if b == [0]:
        raise ZeroDivisionError("polynomial modulus zero")
    inv = pow(b[-1], -1, q)
    out = [0] * max(1, len(a) - len(b) + 1)
    while len(a) >= len(b) and a != [0]:
        d = len(a) - len(b)
        v = a[-1] * inv % q
        out[d] = v
        for j in range(len(b)):
            a[d + j] = (a[d + j] - v * b[j]) % q
        a = trim(a)
    return trim(out), a


def rem(a, b, q):
    return divmod_poly(a, b, q)[1]


def gcd_poly(a, b, q):
    a = trim([x % q for x in a])
    b = trim([x % q for x in b])
    while b != [0]:
        a, b = b, rem(a, b, q)
    if a == [0]:
        return a
    inv = pow(a[-1], -1, q)
    return trim([x * inv % q for x in a])


def powmod_poly(a, n, modulus, q):
    assert n >= 0
    out = [1]
    a = rem(a, modulus, q)
    while n:
        if n & 1:
            out = mulmod(out, a, q, modulus)
        n //= 2
        if n:
            a = mulmod(a, a, q, modulus)
    return out


def eval_poly(p, x, q=None):
    out = 0
    for v in reversed(p):
        out = out * x + v
        if q is not None:
            out %= q
    return out


def inverse(a, q):
    return pow(a, -1, q)


def is_prime_proven_32(q):
    """Small exact primality proof by trial division; no probable-prime test."""
    if not 2 <= q < 2**32:
        raise ValueError("this driver restricts q to the proved 32-bit range")
    if q % 2 == 0:
        return q == 2
    d = 3
    while d * d <= q:
        if q % d == 0:
            return False
        d += 2
    return True


def split_distinct_roots(q):
    """Return three F_q roots, with every algebraic step replayed exactly."""
    h = [x % q for x in H_INT]
    hp = [A % q, 0, 3 % q]  # A+3*x^2
    assert gcd_poly(h, hp, q) == [1], "h is not squarefree modulo q"
    xq = powmod_poly([0, 1], q, h, q)
    if xq != [0, 1]:
        return None

    shift_state = itertools.count()

    def split(g):
        if len(g) == 2:
            return [(-g[0] * inverse(g[1], q)) % q]
        for shift in shift_state:
            y = powmod_poly([shift % q, 1], (q - 1) // 2, g, q)
            y = submod(y, [1], q)
            d = gcd_poly(g, y, q)
            if 1 < len(d) < len(g):
                other, check = divmod_poly(g, d, q)
                assert other != [0] and check == [0], (q, g, d, other, check)
                assert mulmod(d, other, q) == g, (q, g, d, other)
                return split(d) + split(other)
        raise AssertionError("deterministic shifts failed to split a polynomial")

    roots = sorted(split(h))
    assert len(roots) == 3 and len(set(roots)) == 3
    assert all(eval_poly(h, r, q) == 0 for r in roots)
    assert gcd_poly(h, hp, q) == [1]
    # Reverse the construction to certify complete splitting, not just roots.
    rebuilt = [1]
    for r in roots:
        rebuilt = mulmod(rebuilt, [(-r) % q, 1], q)
    assert rebuilt == h  # h is monic of degree three
    return roots


def h_scaled(x, s):
    # h(x/s)*s^3 for integer x, s; useful for exact real-root isolation.
    return x * (x * x + A * s * s) + C * s * s * s


def isolate_real_roots(bits=96):
    """Exact integer signed bisection, same open intervals as audited logs."""
    s = 1 << bits
    initial = [-10**28, -34 * 10**26, 0, 10**28]
    out = []
    for left, right in zip(initial, initial[1:]):
        lo, hi = left * s, right * s
        pos_lo = h_scaled(lo, s) > 0
        assert h_scaled(lo, s) * h_scaled(hi, s) < 0
        while hi - lo > 1:
            mid = (lo + hi) // 2
            v = h_scaled(mid, s)
            assert v != 0
            if (v > 0) == pos_lo:
                lo = mid
            else:
                hi = mid
        assert hi == lo + 1
        assert h_scaled(lo, s) * h_scaled(hi, s) < 0
        out.append((lo, hi))
    assert len(out) == 3
    return s, out


def exact_real_signs(a, b, scale, roots):
    """Signs of a+b*iso at all real roots using dyadic enclosures only."""
    # iso has denominator INDEX*scale.  Reverse endpoints because of minus.
    den = INDEX * scale
    signs = []
    for rlo, rhi in roots:
        ilo = -(rhi + SHIFT * scale)
        ihi = -(rlo + SHIFT * scale)
        if b >= 0:
            zlo, zhi = a * den + b * ilo, a * den + b * ihi
        else:
            zlo, zhi = a * den + b * ihi, a * den + b * ilo
        assert zlo <= zhi
        if zlo > 0:
            signs.append(1)
        elif zhi < 0:
            signs.append(-1)
        else:
            raise ArithmeticError("real sign enclosure straddles zero; increase bits")
    return signs


def raw_norm_numerator(a, b):
    s = b * SHIFT - INDEX * a
    return -s**3 - A * s * b**2 + C * b**3


def raw_rows(raw_input):
    rows = []
    with raw_input.open(encoding="ascii") as f:
        for i, line in enumerate(f):
            assert line.startswith("[") and line.endswith("]\n"), i
            t = line[1:-2].split(",")
            assert len(t) == 4, (i, line)
            a, b, nn, dn = map(int, t)
            assert (a, b) != (0, 0) and dn > 0 and nn != 0
            N = raw_norm_numerator(a, b)
            assert N * dn == nn * INDEX**3, ("exact raw norm mismatch", i)
            sg = 1 if N > 0 else -1
            assert N and nn * sg > 0
            rows.append((a, b, sg))
    assert len(rows) == 149155
    return rows


def finite_field_self_test():
    """Small exact semantics checks for signed exponents and Euler characters."""
    q = 13
    for z in range(1, q):
        for w in (-27, -13, -2, -1, 0, 1, 2, 13, 27):
            direct = pow(pow(z, -1, q), -w, q) if w < 0 else pow(z, w, q)
            assert direct == pow(z, w % (q - 1), q)
        assert pow(z * z % q, (q - 1) // 2, q) == 1
        assert pow(pow(z, 3, q), (q - 1) // 3, q) == 1
    assert {pow(z, (q - 1) // 2, q) for z in range(1, q)} == {1, q - 1}
    cubes = {pow(z, 3, q) for z in range(1, q)}
    assert len(cubes) == 4
    assert all(pow(z, (q - 1) // 3, q) == 1 for z in cubes)
    # gcd/pow semantics on a separate squarefree polynomial with known roots.
    q = 13
    g = [(-2 * 3 * 5) % q, (2 * 3 + 2 * 5 + 3 * 5) % q,
         (-(2 + 3 + 5)) % q, 1]
    assert gcd_poly(g, [(2 * 3 + 2 * 5 + 3 * 5), -2 * (2 + 3 + 5), 3], q) == [1]
    assert all(eval_poly(g, r, q) == 0 for r in (2, 3, 5))
    assert [pow(r, q, q) for r in (2, 3, 5)] == [2, 3, 5]
    print("FINITE_FIELD_SMALL_EXAMPLE_SELF_TEST_OK q=13 signed_powers=True Euler_p2_p3=True", flush=True)


def literal_gp_weights(directory):
    """Every decimal digit of GP's own evaluated weights, in LF wire format."""
    for k in (3, 4):
        for part in range(1, 9):
            with (directory / f"v{k}-{part:02d}.gp").open(encoding="ascii", newline="") as stream:
                for line in stream:
                    if not line.startswith("assignweight(") or not line.endswith(");\n"):
                        raise AssertionError("non-canonical or incomplete GP weight line")
                    yield line


def run(q, raw_input, weights, gp_weights=None, want_root_search=True,
        saturation_primes=(2,3), expected_support=None, expected_union=None,
        expected_weight_l1_bits=None, expected_digest=None):
    start = time.perf_counter()
    finite_field_self_test()
    base_mode = {2, 3}.issubset(saturation_primes)
    assert base_mode or all(p >= 3 for p in saturation_primes)
    assert len(set(saturation_primes)) == len(saturation_primes)
    assert all(is_prime_proven_32(p) and q % p == 1 for p in saturation_primes)
    print(f"REQUESTED_INDEX_PRIMES {list(saturation_primes)}", flush=True)
    assert q % 12 == 1, "selected primes unify q=1 mod 4 and q=1 mod 3"
    assert INDEX % q != 0 and D % q != 0
    print(f"Q_BEGIN q={q} q_mod_12={q%12}", flush=True)
    print(f"Q_PRIME_TRIAL_DIVISION_PROVEN q={q} result={is_prime_proven_32(q)}", flush=True)
    assert is_prime_proven_32(q)
    roots = split_distinct_roots(q) if want_root_search else None
    if roots is None:
        raise ValueError("q does not split h into three distinct roots")
    roots = list(roots)
    inv_index = inverse(INDEX % q, q)
    isos = [(-(r + SHIFT) * inv_index) % q for r in roots]
    assert len(set(isos)) == 3
    assert all(eval_poly(F_INT, z, q) == 0 for z in isos)
    # Exact literal identity with no dn and no c1 multiplier:
    # c1*(a+b*iso) = (a*c1-b*SHIFT)-b*theta.
    for r, z in zip(roots, isos):
        assert (INDEX * z + r + SHIFT) % q == 0
    print(f"SPLIT_ROOTS_CERTIFIED q={q} roots={roots}", flush=True)
    print(f"RAW_ISO_CERTIFIED q={q} isos={isos} primitive_F_zero_at_all=True", flush=True)

    rows = raw_rows(raw_input)
    # Cheaply exclude any q for which a raw factor vanishes in the residue field.
    # Checking all rows is conservative and avoids denominator/inverse ambiguity.
    bad = []
    for i, (a, b, norm_sign) in enumerate(rows):
        for j, z in enumerate(isos):
            if (a + b * z) % q == 0:
                bad.append((i, j))
                if len(bad) >= 8:
                    break
        if len(bad) >= 8:
            break
    print(f"RAW_FACTOR_RESIDUE_PRECHECK q={q} zero_examples={bad}", flush=True)
    if bad:
        print(f"Q_SKIPPED_ALL_RAW_FACTORS_MUST_BE_NONZERO q={q}", flush=True)
        return False

    scale, real_roots = isolate_real_roots(96)
    print(f"REAL_ROOT_EXACT_ISOLATION_BITS 96", flush=True)
    for i, (a, b, norm_sign) in enumerate(rows):
        sy = exact_real_signs(a, b, scale, real_roots)
        assert math.prod(sy) == norm_sign, ("real signs versus exact norm", i)
    print(f"REAL_NORM_SIGN_CROSSCHECK_ALL_ROWS rows={len(rows)}", flush=True)
    residues = [[1, 1, 1], [1, 1, 1]]
    real_signs = [[1, 1, 1], [1, 1, 1]]
    seen_union = set()
    last = [-1, -1]
    counts = [0, 0]
    weight_l1_bits = [0, 0]
    max_weight_bits = [0, 0]
    negative_counts = [0, 0]
    digest = hashlib.sha256()
    t0 = time.perf_counter()
    own_gp_weights = iter(literal_gp_weights(gp_weights)) if gp_weights is not None else None
    with weights.open(encoding="ascii", newline="") as f:
        for line_no, line in enumerate(f, 1):
            # Canonical logical stream, independent of CRLF versus LF file bytes.
            # GP weight digits are compared separately below.
            digest.update((line.rstrip("\r\n") + "\n").encode("ascii"))
            ks, i_s, ws = line.split()
            k, i, w = int(ks), int(i_s), int(ws)
            if own_gp_weights is not None:
                try:
                    gp_line = next(own_gp_weights)
                except StopIteration as error:
                    raise AssertionError("GP weights end before the matrix-derived stream") from error
                assert gp_line == f"assignweight({k+3},{i},{ws});\n", "GP weight differs from matrix-derived weight"
            assert 0 <= k <= 1 and 0 <= i < len(rows) and w != 0
            assert i > last[k], (k, i, last[k])
            last[k] = i
            counts[k] += 1
            seen_union.add(i)
            weight_l1_bits[k] += abs(w).bit_length()
            max_weight_bits[k] = max(max_weight_bits[k], abs(w).bit_length())
            negative_counts[k] += w < 0
            a, b, norm_sign = rows[i]
            wm = w % (q - 1)
            for j, iso in enumerate(isos):
                z = (a + b * iso) % q
                assert z != 0, (q, k, i, j)
                # Exact Fermat reduction, valid for signed w as well:
                # z^w=z^(w mod(q-1)) because z is nonzero in F_q.
                term = pow(z, wm, q)
                residues[k][j] = residues[k][j] * term % q
            if w & 1:
                signs = exact_real_signs(a, b, scale, real_roots)
                for j in range(3):
                    real_signs[k][j] *= signs[j]
            if line_no % 20000 == 0:
                print(f"RESIDUE_PROGRESS q={q} lines={line_no} seconds={time.perf_counter()-t0:.3f}", flush=True)
    if own_gp_weights is not None:
        try:
            next(own_gp_weights)
        except StopIteration:
            pass
        else:
            raise AssertionError("extra GP weights after the matrix-derived stream")
        print("EVERY_GP_WEIGHT_DIGIT_EQUALS_MATRIX_DERIVED_WEIGHT", flush=True)
    # Existing consumers retain the original authenticated identity.  A new
    # verifier must authenticate its OWN dense stream rather than inherit it.
    if expected_support is None:
        expected_support = [78261, 78262]
        expected_union = 78263
        expected_weight_l1_bits = [2784540248, 2784615673]
        expected_digest = "88fc5090a979c6f6b4b9d127d535f883f0ec71b8719785e20cf88941e93ae114"
    else:
        assert expected_union is not None and expected_weight_l1_bits is not None
        assert expected_digest is not None
    assert counts == expected_support, counts
    assert sum(counts) == sum(expected_support) and len(seen_union) == expected_union
    assert weight_l1_bits == expected_weight_l1_bits, weight_l1_bits
    print(f"SUPPORT_COUNTS {counts} union={len(seen_union)} nonzero_terms={sum(counts)}", flush=True)
    print(f"WEIGHT_L1_BITS {weight_l1_bits} max_abs_weight_bits={max_weight_bits} negative_counts={negative_counts}", flush=True)
    print(f"SUPPORT_LF_SHA256 {digest.hexdigest()}", flush=True)
    assert digest.hexdigest() == expected_digest, digest.hexdigest()
    for k in range(2):
        print(f"UNIT_RESIDUES q={q} candidate={k+3} values={residues[k]}", flush=True)
        print(f"UNIT_REAL_SIGNS candidate={k+3} values={real_signs[k]}", flush=True)
        assert all(x != 0 for x in residues[k])
        norm = math.prod(residues[k]) % q
        print(f"UNIT_NORM_MOD q={q} candidate={k+3} value={norm} expected=1_or_{q-1}", flush=True)
        assert norm in (1, q - 1), (q, k, norm)

    certificates = {p: [] for p in saturation_primes}
    for p in saturation_primes:
        reps = ({2: ((1, 0), (0, 1), (1, 1)),
                 3: ((1, 0), (0, 1), (1, 1), (1, 2))}
                .get(p, tuple((1, b) for b in range(p)) + ((0, 1),)))
        print(f"P_BEGIN p={p} quotient_exponent={(q-1)//p}", flush=True)
        for aa, bb in reps:
            values = [pow(residues[0][j], aa, q) * pow(residues[1][j], bb, q) % q
                      for j in range(3)]
            chi = [pow(x, (q - 1) // p, q) for x in values]
            nonpower = any(x != 1 for x in chi)
            signs = [real_signs[0][j]**aa * real_signs[1][j]**bb for j in range(3)]
            mixed_signs = len(set(signs)) == 2
            # For q=1 mod 4, -1 is an F_q square.  A non-1 Euler character
            # therefore rejects u and -u simultaneously as global squares.
            # Mixed real signs independently reject both u and -u.
            p2_cert = nonpower or mixed_signs
            # For odd p, any non-1 p-power character also handles the -u twist.
            accepted = nonpower if p >= 3 else p2_cert
            reason = ("FINITE_FIELD_CHARACTER" if nonpower else
                      "MIXED_REAL_SIGNS" if p == 2 and mixed_signs else "UNRESOLVED_AT_THIS_Q")
            print(f"P_CHARACTER p={p} rep={aa},{bb} residues={values} characters={chi}", flush=True)
            print(f"P_REAL_SIGNS p={p} rep={aa},{bb} signs={signs}", flush=True)
            print(f"P_NONPOWER_CERT p={p} rep={aa},{bb} accepted={accepted} reason={reason} "
                  f"torsion_twists_covered={'p_odd' if p >= 3 else 'character_and_mixed_sign_argument'}", flush=True)
            if accepted:
                certificates[p].append((aa, bb, reason, q))
    for p in saturation_primes:
        need = p + 1
        print(f"P_SATURATION_OF_TWO_GENERATOR_SUBGROUP_MOD_TORSION p={p} "
              f"certified={len(certificates[p]) == need} projective_cases={len(certificates[p])}/{need}", flush=True)
    assert all(len(certificates[p]) == p + 1 for p in saturation_primes)
    radical = math.prod(saturation_primes)
    if base_mode:
        print(f"SATURATION_OF_EXPLICIT_RANK_TWO_SUBGROUP gcd_of_unit_index_with_{radical}=1", flush=True)
    else:
        # A higher-only computation proves nonpowers of products of the named
        # units, not their rank or the existence of a finite unit-lattice index.
        # check_higher_q_receipt.py must separately validate the base receipt
        # before combining this with that earlier rank-two/index statement.
        print("NONPOWERS_FOR_GENERATOR_PROJECTIVE_CLASSES "
              f"primes={','.join(str(p) for p in saturation_primes)}", flush=True)
    print(f"REQUESTED_INDEX_PRIMES_EXCLUDED {list(saturation_primes)}", flush=True)
    print("NOT_YET full_saturation full_regulator unit_index classNumber ordinary_generation", flush=True)
    print(f"EXPECTED_END_MARKER RESIDUE_SATURATION_COMPLETE q={q} "
          f"saturation_primes={','.join(str(p) for p in saturation_primes)} seconds={time.perf_counter()-start:.6f}", flush=True)
    return True


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("q", type=int, nargs="?", default=1000001137)
    ap.add_argument("--raw-input", type=Path, required=True)
    ap.add_argument("--weights", type=Path, required=True)
    ap.add_argument("--gp-weights", type=Path,
                    help="if given, check every literal digit passed to GP")
    ap.add_argument("--saturation-primes", default="2,3",
                    help="comma-separated primes; q-1 must be divisible by each")
    args = ap.parse_args()
    primes = tuple(sorted({int(p) for p in args.saturation_primes.split(",")}))
    if not run(args.q, args.raw_input, args.weights, args.gp_weights,
               saturation_primes=primes):
        raise SystemExit(2)


if __name__ == "__main__":
    main()
