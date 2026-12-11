"""Independent low-level check of the accepted q-replay receipt.

This recomputes all Euler characters and field embedding conditions. The
accepted full-stream replay supplies the two unit residues and full weight
provenance. It does not delegate the mathematical conclusions to a printed
certified=True flag.
"""
from pathlib import Path
from math import isqrt
import re

q = 1000001137
import sys

text = Path(sys.argv[1]).resolve(strict=True).read_text(encoding="utf-8")
assert text.splitlines()[-1].startswith("EXPECTED_END_MARKER RESIDUE_SATURATION_COMPLETE q=1000001137 ")
assert all(q % d for d in range(2, isqrt(q) + 1)), "q is composite"
A = -35676022072134269484503481261046298223875964999429256003
C = -81734190921553911625559669772737848345984148653181341176726216553622238508296306498
c1 = 64023127168000
k = 3436517841995946837496929249
D = 306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184
f = (c1, 3*k, -3858878002265332645698861066081585182608,
     -69043295714402138353376748510210837676894689434302674)
assert D % q != 0 and c1 % q != 0

def numbers(prefix):
    line = next(line for line in text.splitlines() if line.startswith(prefix))
    return [int(x) for x in re.search(r"\[([0-9, ]+)\]", line).group(1).split(", ")]

roots = numbers("SPLIT_ROOTS_CERTIFIED")
assert len(roots) == len(set(roots)) == 3
for r in roots:
    assert (r*r*r + A*r + C) % q == 0
# These are the images of -(theta+k)/c1, with no extra dn or c1 factor.
rt = (-pow(c1, -1, q)) % q
isos = [rt * (r + k) % q for r in roots]
assert isos == numbers("RAW_ISO_CERTIFIED")
for z in isos:
    assert sum(t * z**(3-j) for j, t in enumerate(f)) % q == 0
    assert pow(z, 3, q) != 0
u = {3: [], 4: []}
for line in text.splitlines():
    if line.startswith("UNIT_RESIDUES"):
        i = int(re.search(r"candidate=([34])", line).group(1))
        u[i] = [int(x) for x in re.search(r"values=\[([0-9, ]+)\]", line).group(1).split(", ")]
assert set(u) == {3, 4} and all(len(x) == 3 and all(x) for x in u.values())
assert text.count("RESIDUE_PROGRESS") == 7
assert "SUPPORT_COUNTS [78261, 78262] union=78263 nonzero_terms=156523" in text
assert "SUPPORT_LF_SHA256 88fc5090a979c6f6b4b9d127d535f883f0ec71b8719785e20cf88941e93ae114" in text

# q=1 mod 4 makes the torsion twist -1 an F_q square. For cubes,
# -u=(-v)^3 whenever u=v^3, so no extra torsion case is needed.
assert q % 12 == 1 and pow(q-1, (q-1)//2, q) == 1
reps = {2: [(1,0),(0,1),(1,1)], 3: [(1,0),(0,1),(1,1),(1,2)]}
for p, pairs in reps.items():
    for a, b in pairs:
        characters = []
        for j in range(3):
            z = pow(u[3][j], a, q) * pow(u[4][j], b, q) % q
            chi = pow(z, (q-1)//p, q)
            assert pow(chi, p, q) == 1
            characters.append(chi)
        assert any(chi != 1 for chi in characters), ("global p-power is not excluded", p, a, b)
        print(f"INDEPENDENT_NONPOWER_CHECK p={p} representative={a},{b} verified characters={characters}")
# The exact projective representatives cover every nonzero class modulo p,
# up to multiplication by a unit modulo p. Also calculate that set explicitly.
for p in reps:
    seen = set()
    for a in range(p):
        for b in range(p):
            if (a, b) != (0, 0):
                orbit = {(s*a % p, s*b % p) for s in range(1, p)}
                seen.add(min(orbit))
    assert len(seen) == p + 1
    assert seen == set(reps[p]), (p, seen)

# Explicit rank argument, independent of the previous large logarithm data.
# Let chi be the first two quadratic characters. In additive F2 notation,
# chi(u3)=(1,1), chi(u4)=(1,0), with determinant 1. If u3^a*u4^b=+/-1,
# the characters show a,b even. Since K is a REAL cubic, v^2=-1 cannot occur.
# Repeatedly halving any relation between u3,u4 gives infinite 2-divisibility
# of its nonzero exponents, hence a=b=0. Therefore they generate a free rank-two
# subgroup. Dirichlet on the real cubic gives finite, but unknown, unit index I.
assert [pow(u[3][j], (q-1)//2, q) for j in range(2)] == [q-1, q-1]
assert [pow(u[4][j], (q-1)//2, q) for j in range(2)] == [q-1, 1]
real_signs = [1 if x*(x*x+A)+C > 0 else -1 if x*(x*x+A)+C < 0 else 0
              for x in [-10**28, -34*10**26, 0, 10**28]]
assert real_signs == [-1, 1, -1, 1], real_signs
print("REAL_CUBIC_THREE_DISJOINT_INTERVAL_SIGN_CHANGES exact_integer_evaluation=True")
print("RANK_TWO_VIA_TWO_ADIC_CHARACTERS_AND_REAL_FIELD determinant_mod_2=1")
print("SATURATION_OF_THAT_RANK_TWO_SUBGROUP p=2,3 projective_cases=3,4")
print("CONSEQUENCE the finite unknown unit-lattice index I is not divisible by 2 or 3")
print("NOT_SATURATION_AT_OTHER_PRIMES_NOT_FULL_REGULATOR_NOT_CLASS_NUMBER")
print("INDEPENDENT_FINITE_FIELD_RECEIPT_COMPLETE")
