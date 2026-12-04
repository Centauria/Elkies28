#!/usr/bin/env python3
"""GRH-free arithmetic checks for the derivative relation at the three big primes.

This deliberately uses no PARI, linear algebra, class-group algorithm, or search.
For h=x^3+A*x+B and p>3 with repeated reduction, a repeated root r obeys
r=-3*B/(2*A) (mod p), obtained from h-(x/3)h'=(2*A/3)x+B.
"""
from math import gcd

A = -35676022072134269484503481261046298223875964999429256003
B = -81734190921553911625559669772737848345984148653181341176726216553622238508296306498
D = 306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184
INDEX = 64023127168000
BIG = [
    20650099,
    315574902691581877528345013999136728634663121,
    376018840263193489397987439236873583997122096511452343225772113000611087671413,
]
INDEX_FACTORIZATION = {2: 10, 5: 3, 7: 2, 11: 1, 13: 2, 17: 2, 19: 1}
D_FACTORIZATION = {2: 3, 17: 1, 19: 1, 48463: 1, **{p: 1 for p in BIG}}
SMALL_SUPPORT = {2, 5, 7, 11, 13, 17, 19, 48463}

def product_factorization(factors):
    out = 1
    for p, e in factors.items():
        out *= p**e
    return out

def vp(n, p):
    n = abs(n)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e

def h(x):
    return x**3 + A*x + B

def hp(x):
    return 3*x*x + A

disc_h = -4*A**3 - 27*B**2
assert disc_h == D * INDEX**2
assert product_factorization(INDEX_FACTORIZATION) == INDEX
assert product_factorization(D_FACTORIZATION) == D
assert set(INDEX_FACTORIZATION) | {2, 17, 19, 48463} == SMALL_SUPPORT
print(f"disc(h)=D*index^2 verified; index={INDEX}")
print(f"index factorization={INDEX_FACTORIZATION}")
print("D valuations at big primes and coprimality to index:")

for p in BIG:
    assert vp(D, p) == 1 and vp(disc_h, p) == 1
    assert gcd(p, INDEX) == 1 and p > 3 and A % p != 0
    # Exact modular derivation of the repeated root; no factorization/search.
    r = (-3*B * pow(2*A, -1, p)) % p
    s = (-2*r) % p
    assert h(r) % p == 0 and hp(r) % p == 0
    assert hp(s) % p != 0
    # h=(x-r)^2*(x-s) modulo p, using s=-2r.
    assert (2*r + s) % p == 0
    assert (r*r + 2*r*s - A) % p == 0
    assert (-r*r*s - B) % p == 0
    assert len({r % p, s % p}) == 2
    print(f"p={p}: v_p(D)=v_p(disc h)=1, gcd(p,index)=1")
    print(f"  repeated_root={r}")
    print(f"  simple_root={s}; h(r)=h'(r)=0 mod p; h'(s)!=0 mod p")

print("At each big p, the ramified prime divides h'(theta), the unramified degree-one prime does not.")
print("Since v_p(N h'(theta))=1, their valuations are respectively 1 and 0.")
print("Every remaining rational prime dividing Norm(h'(theta)) lies in", sorted(SMALL_SUPPORT))
print("DERIVATIVE_ARITHMETIC_OK")
