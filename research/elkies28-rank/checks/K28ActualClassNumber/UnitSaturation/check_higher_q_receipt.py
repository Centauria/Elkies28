"""Combine a verified base certificate with a higher-only finite-field receipt.

This independently checks all higher prime character values and projective
classes. It first reruns the adjacent low-level checker on the supplied base
receipt, which is what proves rank two and hence a finite unit-lattice index.
A higher-only receipt alone never establishes that index or a class number.
"""
from math import isqrt, prod
from pathlib import Path
import os
import re
import subprocess
import sys

higher_path = Path(sys.argv[1]).resolve(strict=True)
base_path = Path(sys.argv[2]).resolve(strict=True)
base_text = base_path.read_text(encoding="utf-8")
base_last = base_text.splitlines()[-1]
assert base_last.startswith("EXPECTED_END_MARKER RESIDUE_SATURATION_COMPLETE q=1000001137 saturation_primes=2,3 "), base_last
python = Path(getattr(sys, "_base_executable", sys.executable)).resolve(strict=True)
environment = dict(os.environ)
environment.pop("PYTHONOPTIMIZE", None)
base_check = subprocess.run(
    [str(python), "-B", str(Path(__file__).with_name("check_q_receipt.py")), str(base_path)],
    stdin=subprocess.DEVNULL, capture_output=True, text=True,
    encoding="utf-8", errors="strict", env=environment, check=False)
if base_check.returncode or base_check.stderr or "INDEPENDENT_FINITE_FIELD_RECEIPT_COMPLETE" not in base_check.stdout:
    raise AssertionError("base receipt did not pass its independent checker:\n" +
                         base_check.stdout + base_check.stderr)
print("VERIFIED_BASE_RECEIPT", base_path)
print(base_check.stdout, end="")
# These markers come from a successful base checker invocation; they are
# not inferred from the higher-only receipt.
assert "RANK_TWO_VIA_TWO_ADIC_CHARACTERS_AND_REAL_FIELD determinant_mod_2=1" in base_check.stdout
assert "REAL_CUBIC_THREE_DISJOINT_INTERVAL_SIGN_CHANGES exact_integer_evaluation=True" in base_check.stdout

text = higher_path.read_text(encoding="utf-8")
lines = text.splitlines()
last = re.fullmatch(r"EXPECTED_END_MARKER RESIDUE_SATURATION_COMPLETE q=(\d+) "
                    r"saturation_primes=([0-9,]+) seconds=[0-9.]+", lines[-1])
assert last, "higher receipt has no complete terminal record"
q = int(last.group(1))
assert 2 < q < 2**32 and all(q % d for d in range(2, isqrt(q) + 1))
assert q % 12 == 1 and f"Q_BEGIN q={q} q_mod_12=1" in lines
begin = re.findall(r"^P_BEGIN p=(\d+) quotient_exponent=(\d+)$", text, re.MULTILINE)
primes = [int(p) for p, _ in begin]
assert primes == sorted(set(primes)) and all(p >= 5 for p in primes)
assert last.group(2).split(",") == [str(p) for p in primes]
assert f"NONPOWERS_FOR_GENERATOR_PROJECTIVE_CLASSES primes={last.group(2)}" in lines
assert "SATURATION_OF_EXPLICIT_RANK_TWO_SUBGROUP" not in text

# Keep the field and raw-object identities explicit. These are the images of
# rawAlpha = -(theta+k)/c1, not the previously rejected extra/dn object.
A = -35676022072134269484503481261046298223875964999429256003
C = -81734190921553911625559669772737848345984148653181341176726216553622238508296306498
c1 = 64023127168000
k = 3436517841995946837496929249
D = 306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184
f = (c1, 3*k, -3858878002265332645698861066081585182608,
     -69043295714402138353376748510210837676894689434302674)
assert D % q != 0 and c1 % q != 0

def numbers(prefix):
    matches = [line for line in lines if line.startswith(prefix)]
    assert len(matches) == 1, (prefix, len(matches))
    return [int(x) for x in re.search(r"\[([0-9, ]+)\]", matches[0]).group(1).split(", ")]

roots = numbers("SPLIT_ROOTS_CERTIFIED")
assert len(roots) == len(set(roots)) == 3
for r in roots:
    assert (r*r*r + A*r + C) % q == 0
rt = -pow(c1, -1, q)
isos = [rt * (r + k) % q for r in roots]
assert isos == numbers("RAW_ISO_CERTIFIED")
assert len(set(isos)) == 3
for z in isos:
    assert sum(t * z**(3-j) for j, t in enumerate(f)) % q == 0

u = {3: [], 4: []}
for line in lines:
    if line.startswith("UNIT_RESIDUES"):
        candidate = int(re.search(r"candidate=([34])", line).group(1))
        u[candidate] = [int(x) for x in re.search(r"values=\[([0-9, ]+)\]", line).group(1).split(", ")]
assert set(u) == {3, 4}
assert all(len(values) == 3 for values in u.values())
for values in u.values():
    assert all(0 < z < q for z in values)
    assert prod(values) % q in (1, q-1)
# The two freshly run producers must report the same canonical weight stream
# and real-root indices. This receipt checker links those identities; it does
# NOT claim to recompute the 1.6 GB stream, all-row norms, or real signs.
weight_digest = "88fc5090a979c6f6b4b9d127d535f883f0ec71b8719785e20cf88941e93ae114"
for checked in (text, base_path.read_text(encoding="utf-8")):
    assert f"SUPPORT_LF_SHA256 {weight_digest}" in checked
    assert "SUPPORT_COUNTS [78261, 78262] union=78263 nonzero_terms=156523" in checked
    assert "REAL_ROOT_EXACT_ISOLATION_BITS 96" in checked
    assert "REAL_NORM_SIGN_CROSSCHECK_ALL_ROWS rows=149155" in checked

# Check every character and its projective coverage independently.
for p, exponent in begin:
    p, exponent = int(p), int(exponent)
    assert all(p % d for d in range(2, isqrt(p) + 1))
    assert q % p == 1 and exponent == (q-1)//p
    assert f"P_SATURATION_OF_TWO_GENERATOR_SUBGROUP_MOD_TORSION p={p} certified=True projective_cases={p+1}/{p+1}" in lines
    representatives = [(1, b) for b in range(p)] + [(0, 1)]
    for a, b in representatives:
        characters = []
        for j in range(3):
            z = pow(u[3][j], a, q) * pow(u[4][j], b, q) % q
            chi = pow(z, exponent, q)
            assert pow(chi, p, q) == 1
            characters.append(chi)
        assert any(chi != 1 for chi in characters), (p, a, b, characters)
        claimed = [line for line in lines if line.startswith(f"P_NONPOWER_CERT p={p} rep={a},{b} ")]
        assert len(claimed) == 1 and "accepted=True" in claimed[0]
        print(f"INDEPENDENT_HIGHER_NONPOWER_CHECK p={p} representative={a},{b} characters={characters}")
    classes = set()
    for a in range(p):
        for b in range(p):
            if (a, b) != (0, 0):
                orbit = {(s*a % p, s*b % p) for s in range(1, p)}
                classes.add(min(orbit))
    assert classes == set(representatives) and len(classes) == p+1

# Base proves free rank two inside U_K/{±1}, hence finite index I by Dirichlet.
# If a higher p divides I, a nonzero projective class is a pth power in U_K;
# -u=(-v)^p handles the torsion twist. A split finite field would retain it.
radical = 6 * prod(primes)
print("HIGHER_CHECK_REQUIRED_AND_VERIFIED_BASE_Q=1000001137")
print(f"COMPOSITE_COPRIMALITY_UNIT_INDEX gcd(I,{radical})=1")
print("HIGHER_Q_RECEIPT", higher_path)
print(f"EXCLUDED_PRIMES_BASE=2,3 HIGHER={','.join(map(str, primes))}")
print("NOT_FULL_SATURATION_NOT_EXACT_UNIT_INDEX_NOT_REGULATOR_NOT_CLASS_NUMBER")
print("INDEPENDENT_HIGHER_AND_BASE_RECEIPTS_COMPLETE")
