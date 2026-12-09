#!/usr/bin/env python3
"""Bound the actual K28 zeta residue using finite Euler data at s=81/80.

The analytic justification (including the unconditional step from s>1 to
s=1) is in README.md. No matrix or sampling assumption is used.
"""
from collections import Counter
from math import isqrt

from unit_box_certificate import A, C, DISC, ETA_D, INDEX, K

LIMIT = 65_536
SCALE = 1 << 40
POWER = 80


def primes(limit):
    table = bytearray(b'\1') * (limit+1)
    table[0:2] = b'\0\0'
    for p in range(2, isqrt(limit)+1):
        if table[p]:
            table[p*p::p] = b'\0' * (1 + (limit-p*p)//p)
    return (p for p in range(2, limit+1) if table[p])


def mul(u, v, a, c, p):
    x0, x1, x2 = u
    y0, y1, y2 = v
    z4 = x2*y2
    z3 = x1*y2 + x2*y1
    return ((x0*y0 - c*z3) % p,
            (x0*y1 + x1*y0 - a*z3 - c*z4) % p,
            (x0*y2 + x1*y1 + x2*y0 - a*z4) % p)


def trim(u):
    while u and u[-1] == 0:
        u.pop()
    return u


def rem(u, v, p):
    u = u.copy()
    inv = pow(v[-1], -1, p)
    while len(u) >= len(v):
        degree = len(u)-len(v)
        q = inv*u[-1] % p
        for i, v_i in enumerate(v):
            u[degree+i] = (u[degree+i]-q*v_i) % p
        trim(u)
    return u


def roots_mod_p(p):
    # deg gcd(X^p-X, X^3+A*X+C), counting distinct F_p roots.
    a, c = A % p, C % p
    x, y, k = (0, 1, 0), (1, 0, 0), p
    while k:
        if k & 1:
            y = mul(y, x, a, c, p)
        x = mul(x, x, a, c, p)
        k >>= 1
    f, g = [c, a, 0, 1], trim([y[0], (y[1]-1) % p, y[2]])
    while g:
        f, g = g, rem(f, g, p)
    count = len(f)-1
    if p <= 1024:
        assert count == sum((x*(x*x+a)+c) % p == 0 for x in range(p))
    return count


def div_exact(n):
    q, r = divmod(n, INDEX)
    assert r == 0
    return q


def maximal_order_homs_mod_p(p):
    # Three products in the certifiably maximal basis (1, alpha, eta).
    g, h = div_exact(K*ETA_D-C), div_exact(ETA_D-A-K*K)
    s, t, u = (div_exact(-h*ETA_D-2*K*g), div_exact(g-h*K),
               div_exact(h*INDEX+2*K*K+ETA_D))
    return [(r,e) for r in range(p) for e in range(p)
            if (r*r + ETA_D - K*r - INDEX*e) % p == 0
            and (r*e - g - h*r + K*e) % p == 0
            and (e*e - s - t*r - u*e) % p == 0]


def prime_type(p):
    if INDEX % p:
        degree_one = roots_mod_p(p)
    else:
        homs = maximal_order_homs_mod_p(p)
        degree_one = len(homs)
        print(f'index-exception p={p}: homs={homs}, ramified={DISC%p == 0}')
    if DISC % p == 0:
        assert degree_one in (1,2)
        return 'ram-21' if degree_one == 2 else 'ram-3'
    assert degree_one in (0,1,3)
    return {0:'3', 1:'21', 3:'111'}[degree_one]


def x_lower(p):
    # x/SCALE <= p^(-81/80): use only integer powers and bisection.
    p_pow, max_pow = p**(POWER+1), SCALE**POWER
    a, b = 0, SCALE//p+1
    while b-a > 1:
        m = (a+b)//2
        if m**POWER * p_pow <= max_pow:
            a = m
        else:
            b = m
    assert 0 < a < SCALE and a**POWER*p_pow <= max_pow < (a+1)**POWER*p_pow
    return a


def ratio(kind, a):
    s = SCALE
    if kind == '21':
        return s-a, s+a
    if kind == '3':
        return (s-a)**2, s*s+s*a+a*a
    if kind == 'ram-21':
        return s-a, s
    if kind == 'ram-3':
        return (s-a)**2, s*s
    assert kind == '111'
    return 1, 1


def run():
    assert -4*A**3-27*C**2 == INDEX**2*DISC
    assert isqrt(DISC)**2 < DISC  # the cubic is non-Galois (S_3 closure)
    w = SCALE
    kinds = Counter()
    remaining_index = INDEX
    for p in primes(LIMIT):
        kind = prime_type(p)
        kinds[kind] += 1
        if INDEX % p == 0:
            while remaining_index % p == 0:
                remaining_index //= p
        if kind != '111':
            a = x_lower(p)
            num, den = ratio(kind, a)
            w = (w*num+den-1)//den  # upward rounding for the product
    assert remaining_index == 1
    # D^(1/160) < 29/4, zeta(81/80) < 81 by the integral bound.
    assert 4**(2*POWER)*DISC < 29**(2*POWER)
    num, den = 29 * (POWER+1)**2 * w, 4*SCALE
    upper = (num+den-1)//den
    assert num < upper*den
    print('cutoff:', LIMIT, 's: 81/80, counts:', sorted(kinds.items()))
    print(f'finite Euler ratio product <= {w}/{SCALE}')
    print(f'K28 residue < {num}/{den} < {upper}')
    return num, den


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Do not use -O: assertions are certificate checks')
    run()
