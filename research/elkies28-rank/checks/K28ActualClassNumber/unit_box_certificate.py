#!/usr/bin/env python3
"""Exact exclusion of nonrational K28 units in a bounded log box.

Every certificate test uses Python integers; LLL is only a basis finder.
The post-reduction Gram determinant inequalities are verified independently.
Run without -O (the verifier uses assertions). See README.md for semantics.
"""
from argparse import ArgumentParser
from math import isqrt

A = -35676022072134269484503481261046298223875964999429256003
C = -81734190921553911625559669772737848345984148653181341176726216553622238508296306498
INDEX = 64023127168000
K = 3436517841995946837496929249
ETA_D = -23784014714756179656335654174030865482583998007328560002
DISC = 306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184


def polynomial(x, scale):
    return x * (x * x + A * scale**2) + C * scale**3


def isolate(precision):
    """a_i / 2^precision < root_i < (a_i + 1) / 2^precision."""
    scale = 1 << precision
    initial = [-10**28, -34 * 10**26, 0, 10**28]
    ans = []
    for left, right in zip(initial, initial[1:]):
        l, r = left * scale, right * scale
        pos_left = polynomial(l, scale) > 0
        assert polynomial(l, scale) * polynomial(r, scale) < 0
        while r - l > 1:
            m = (l + r) // 2
            v = polynomial(m, scale)
            assert v != 0
            if (v > 0) == pos_left:
                l = m
            else:
                r = m
        assert polynomial(l, scale) * polynomial(r, scale) < 0
        ans.append(l)
    return scale, ans


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def minus_mult(u, v, q):
    return (u[0] - q * v[0], u[1] - q * v[1], u[2] - q * v[2])


def det(m):
    a, b, c = m
    return (a[0] * (b[1] * c[2] - b[2] * c[1])
            + a[1] * (b[2] * c[0] - b[0] * c[2])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def from_transform(original, transformation):
    columns = tuple(zip(*original))
    return [tuple(dot(row, col) for col in columns) for row in transformation]


def reduce_basis(original, warm):
    """Dim-three LLL with exact integer arithmetic, no dependency on floats."""
    u = warm.copy()
    b = from_transform(original, u)
    k = 1
    while k < 3:
        aa = dot(b[0], b[0])
        assert aa > 0
        if k == 2:
            ab = dot(b[0], b[1])
            bb = dot(b[1], b[1])
            ac = dot(b[0], b[2])
            bc = dot(b[1], b[2])
            d = aa * bb - ab * ab
            assert d > 0
            q = (2 * (aa * bc - ab * ac) + d) // (2 * d)
            if q:
                b[2] = minus_mult(b[2], b[1], q)
                u[2] = minus_mult(u[2], u[1], q)
        ak = dot(b[0], b[k])
        q = (2 * ak + aa) // (2 * aa)
        if q:
            b[k] = minus_mult(b[k], b[0], q)
            u[k] = minus_mult(u[k], u[0], q)
        kk = dot(b[k], b[k])
        if k == 1:
            acceptable = 4 * kk >= 3 * aa
        else:
            ak = dot(b[0], b[2])
            acceptable = 4 * (aa * kk - ak * ak) >= 3 * d
        if acceptable:
            k += 1
        else:
            b[k - 1], b[k] = b[k], b[k - 1]
            u[k - 1], u[k] = u[k], u[k - 1]
            k = max(1, k - 1)
    return b, u


def check_box(original, b, u, max_norm_sq):
    """Verify a lattice basis and exclude all points except the rational line."""
    assert abs(det(u)) == 1 and b == from_transform(original, u)
    gram0 = dot(b[0], b[0])
    g01 = dot(b[0], b[1])
    gram1 = gram0 * dot(b[1], b[1]) - g01 * g01
    gram2 = det(b)**2
    assert gram0 > 0 and gram1 > 0 and gram2 > 0
    # Norm of any vector with last nonzero coordinate in position j is at
    # least the length of b_j^*. The squared lengths are these Gram ratios.
    assert gram2 > max_norm_sq * gram1, ("short plane quotient", u)
    assert gram1 > max_norm_sq * gram0, ("short line quotient", u)
    if gram0 <= max_norm_sq:
        assert u[0] in ((1, 0, 0), (-1, 0, 0)), ("short nonrational line", u[0])
        return 1
    return 0


def run(steps, step_bits):
    assert steps >= 1 and step_bits >= 1
    t = steps * step_bits
    # For |r|<2^94, |k|<2^92, |ETA_D|<2^184 and INDEX>2^45,
    # |eta(r)|<2^145, |eta'(r)|<2^96. Using sqrt(D)>2^228, Cramer's
    # rule gives each integral coefficient of a box point <2^(t+14).
    assert 10**28 < 1 << 94 and abs(K) < 1 << 92 and abs(ETA_D) < 1 << 184
    assert INDEX > 1 << 45 and DISC > 1 << 456
    assert -4 * A**3 - 27 * C**2 == INDEX**2 * DISC
    s = t + 20
    precision = s + t + 100
    scale, roots = isolate(precision)
    # Rounded(2^(s-q_i) * entries of the embedding column), with each
    # entry absolute error <2; s-q_i>=20.
    eta0 = [r*r - K*r*scale + ETA_D*scale**2 for r in roots]
    denom = INDEX * scale**2
    embedding_columns = []
    for r, e in zip(roots, eta0):
        embedding_columns.append({
            i: (m, m * r // scale, m * e // denom)
            for i in range(-steps, steps+1) for m in [1 << (s-step_bits*i)]
        })
    norm_sq = 12 << (2*s)
    total = 0
    rational_line = 0
    start = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for i in range(-steps, steps+1):
        lo = max(-steps, 2-i-steps)
        hi = min(steps, 2-i+steps)
        js = range(lo, hi+1) if i % 2 == 0 else range(hi, lo-1, -1)
        for j in js:
            k = 2-i-j
            assert -steps <= k <= steps
            original = list(zip(embedding_columns[0][i], embedding_columns[1][j],
                                embedding_columns[2][k]))
            b, start = reduce_basis(original, start)
            try:
                rational_line += check_box(original, b, start, norm_sq)
            except AssertionError as e:
                raise RuntimeError(f'certificate failed at box {(i,j,k)}') from e
            total += 1
    assert total == 3*steps*(steps+1)-3
    # log(2) > 2/3 follows at once from its atanh series at 1/3.
    # Its next two positive terms even give log(2) > 69/100.
    from fractions import Fraction
    assert sum((Fraction(2, (2*j+1)*3**(2*j+1)) for j in range(3))) > Fraction(69, 100)
    regulator_floor = 3 * t*t * 69*69 // 40_000
    sqrt_disc_hi = isqrt(DISC) + 1
    assert (sqrt_disc_hi - 1)**2 < DISC < sqrt_disc_hi**2
    print(f"t={t}; step_bits={step_bits}; precision={precision}; boxes={total}")
    print(f"boxes_allowing_rational_line={rational_line}")
    print(f"no nonrational integral point in any tested box (hence no nontorsion unit with max |log2| <= {t})")
    print(f"K28 regulator > {regulator_floor}; sqrt(discriminant) < {sqrt_disc_hi}")
    return regulator_floor, sqrt_disc_hi


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Do not use -O: assertions are certificate checks')
    p = ArgumentParser(description=__doc__)
    p.add_argument('--steps', type=int, default=32)
    p.add_argument('--step-bits', type=int, default=72)
    args = p.parse_args()
    run(args.steps, args.step_bits)
