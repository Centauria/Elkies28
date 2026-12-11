"""Independent low-level check of the accepted q-replay receipt.

This recomputes all Euler characters and field embedding conditions. The
accepted full-stream replay supplies the two unit residues and full weight
provenance. It does not delegate the mathematical conclusions to a printed
certified=True flag.
"""
from pathlib import Path
from math import isqrt
import re

import sys

text = Path(sys.argv[1]).resolve(strict=True).read_text(encoding="utf-8")
last = text.splitlines()[-1]
assert last.startswith("EXPECTED_END_MARKER RESIDUE_SATURATION_COMPLETE q=")
q = int(re.fullmatch(r"EXPECTED_END_MARKER RESIDUE_SATURATION_COMPLETE q=(\d+) .*", last).group(1))
assert f"Q_BEGIN q={q} q_mod_12=1" in text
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

# q=1 mod 4 makes the torsion twist -1 an F_q square. For every odd p,
# -u=(-v)^p whenever u=v^p, so no extra torsion case is needed.
assert q % 12 == 1 and pow(q-1, (q-1)//2, q) == 1
reps = {2: [(1,0),(0,1),(1,1)], 3: [(1,0),(0,1),(1,1),(1,2)]}
begins = re.findall(r"^P_BEGIN p=(\d+) quotient_exponent=(\d+)$", text, re.MULTILINE)
primes = [int(p) for p, _ in begins]
assert {2, 3}.issubset(primes) and primes == sorted(set(primes))
assert "saturation_primes=" + ",".join(str(p) for p in primes) in last
for p, exponent_text in begins:
    p = int(p)
    assert all(p % d for d in range(2, isqrt(p) + 1))
    assert q % p == 1 and int(exponent_text) == (q-1)//p
    reps.setdefault(p, [(1, b) for b in range(p)] + [(0, 1)])
for p, pairs in reps.items():
    for a, b in pairs:
        characters = []
        for j in range(3):
            z = pow(u[3][j], a, q) * pow(u[4][j], b, q) % q
            chi = pow(z, (q-1)//p, q)
            assert pow(chi, p, q) == 1
            characters.append(chi)
        assert any(chi != 1 for chi in characters), ("global p-power is not excluded", p, a, b)
        accepted = next(line for line in text.splitlines() if line.startswith(f"P_NONPOWER_CERT p={p} rep={a},{b} "))
        assert "accepted=True" in accepted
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
# This uses the freshly produced residues; it does not re-stream the 1.6 GB
# weight file or claim to recompute its raw inputs a second time.
# Let chi be the first two quadratic characters. In additive F2 notation,
# chi(u3)=(1,1), chi(u4)=(1,0), with determinant 1. If u3^a*u4^b=+/-1,
# the characters show a,b even. Since K is a REAL cubic, v^2=-1 cannot occur.
# Repeatedly halving any relation between u3,u4 gives infinite 2-divisibility
# of its nonzero exponents, hence a=b=0. Therefore they generate a free rank-two
# subgroup. Dirichlet on the real cubic gives finite, but unknown, unit index I.
quadratic = [[int(pow(u[k][j], (q-1)//2, q) == q-1) for k in (3, 4)]
             for j in range(3)]
found = False
for i in range(3):
    for j in range(i+1, 3):
        if (quadratic[i][0]*quadratic[j][1] -
            quadratic[i][1]*quadratic[j][0]) % 2 == 1:
            print(f"RANK_TWO_MINOR embedding_indices={i},{j}")
            found = True
            break
    if found:
        break
assert found, "quadratic characters do not prove rank two at this q"
real_signs = [1 if x*(x*x+A)+C > 0 else -1 if x*(x*x+A)+C < 0 else 0
              for x in [-10**28, -34*10**26, 0, 10**28]]
assert real_signs == [-1, 1, -1, 1], real_signs
print("REAL_CUBIC_THREE_DISJOINT_INTERVAL_SIGN_CHANGES exact_integer_evaluation=True")
print("RANK_TWO_VIA_TWO_ADIC_CHARACTERS_AND_REAL_FIELD determinant_mod_2=1")
print("SATURATION_OF_THAT_RANK_TWO_SUBGROUP p=" + ",".join(map(str, reps)) +
      " projective_cases=" + ",".join(str(len(pairs)) for pairs in reps.values()))
print("CONSEQUENCE the finite unknown unit-lattice index I excludes exactly these tested primes: " +
      ",".join(map(str, reps)))
print("NOT_FULL_SATURATION_NOT_FULL_REGULATOR_NOT_CLASS_NUMBER")
print("INDEPENDENT_FINITE_FIELD_RECEIPT_COMPLETE")
