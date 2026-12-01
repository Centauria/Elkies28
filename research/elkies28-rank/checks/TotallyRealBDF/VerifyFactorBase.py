"""Cross-check BDF's small norms against the retained KSW degree-one columns.

This is a finite exhaustive-label check, not a fresh class-group computation.
The polynomial-root and special-prime branches use the separately interval-tested
prime-norm implementation in bdf-200440-certificate.py.
"""
from pathlib import Path
import importlib.util
import math
from collections import defaultdict

HERE = Path(__file__).resolve().parent
ROOT = Path.cwd()
assert (ROOT / "research/elkies28-rank/problem.md").is_file()
BOUND = 200440
spec = importlib.util.spec_from_file_location("bdf_interval_certificate", HERE / "bdf-200440-certificate.py")
bdf = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bdf)
assert bdf.R.a > 0
# These are the same exceptional-prime cases used in the interval certificate.
SPECIAL = {5:[5,5,5], 7:[7,49], 11:[11,121], 13:[13,169],
           2:[2,2], 17:[17,17], 19:[19,19], 48463:[48463,48463]}

by_prime = defaultdict(set)
columns = []
for line in (ROOT / "research/elkies28-rank/checks/FullMatrix/data/Columns.txt").read_text().splitlines():
    i, p, label = line.split()
    i, p = int(i), int(p)
    assert i == len(columns)
    columns.append((p, label))
    if p <= BOUND:
        by_prime[p].add(label)
        if label.startswith("r"):
            r = int(label[1:])
            assert sum(a * r**j for j, a in enumerate(reversed(bdf.COEFF))) % p == 0

unoccupied = set(range(len(columns)))
with (ROOT / "research/elkies28-rank/checks/FullMatrix/data/RelationInteger.csr").open() as f:
    assert f.readline().split() == ["#", "rows", "149155", "columns", "92945"]
    rows = 0
    for line in f:
        rows += 1
        for term in line.split():
            j, value = map(int, term.split(":"))
            if value % 2:
                unoccupied.discard(j)
assert rows == 149155
assert len(unoccupied) == 307
assert min(columns[j][0] for j in unoccupied) == 504817
assert all(columns[j][0] > BOUND for j in unoccupied)

norms = bdf.norm_list(BOUND)
all_small = []
for n in norms:
    if n >= BOUND:
        continue
    if bdf.primes[n]:
        all_small.append((n, n))
    else:
        p = math.isqrt(n)
        if p*p == n and bdf.primes[p]:
            all_small.append((p, n))
        else:
            p = int(round(n**(1/3)))
            assert p**3 == n and bdf.primes[p]  # principal degree-three ideal
expected = {p: sum(n == p for n in norms) for p in by_prime}
for p, labels in sorted(by_prime.items()):
    if p not in SPECIAL:
        expected[p] = {0: 0, 1: 1, 3: 3}[bdf.root_count_monic(*(c % p for c in bdf.COEFF), p)]
    else:
        assert all(x.startswith("j") for x in labels)
# At special small primes, fbase's j-labels are the exact idealprimedec fibres
# certified by the earlier GP replay.  There is no other residue label.
for p in (2, 3, 5, 7, 11, 13, 17, 19, 48463):
    assert len(by_prime[p]) == expected[p], (p, by_prime[p], expected[p])

covered = 0
for original_p, n in all_small:
    if n == original_p:
        assert len(by_prime[original_p]) == expected[original_p], (original_p, n, by_prime[original_p], expected[original_p])
        assert by_prime[original_p]
        covered += 1
    else:
        # A degree-two ideal J and a degree-one ideal I above p satisfy
        # IJ = (p) in the remaining unramified cubic fibre, so [J]=[I]^-1.
        assert n == original_p*original_p and by_prime[original_p], (original_p, n)
        covered += 1
print("prime ideals over rational primes <= bound:", len(norms))
print("small prime ideals with norm <", BOUND, ":", sum(n < BOUND for n in norms))
print("small norms whose classes reduce to degree-one ideals:", covered)
print("all generic degree-one root labels present and all special fibres present: PASS")
print("retained columns:", len(columns)-len(unoccupied))
print("every empty column lies above BDF threshold: PASS")
print("final KSW factor base includes every needed degree-one class modulo two: PASS")
