"""Merge two successfully checked, disjoint higher-prime receipts.

The caller runs check_higher_q_receipt.py on the underlying full-stream
receipts first.  This script combines only their independently checked
results; it does not promote finite-field nonpowers to a fundamental basis.
"""
from math import isqrt, prod
from pathlib import Path
import re
import sys

assert sys.flags.optimize == 0
assert sys.version_info[:2] == (3, 12), sys.version
base = None
all_primes = []
for argument in sys.argv[1:]:
    lines = Path(argument).resolve(strict=True).read_text(encoding="utf-8").splitlines()
    assert lines[-1] == "INDEPENDENT_HIGHER_AND_BASE_RECEIPTS_COMPLETE"
    prefix = "EXCLUDED_PRIMES_BASE="
    excluded = [line for line in lines if line.startswith(prefix)]
    assert len(excluded) == 1, excluded
    match = re.fullmatch(re.escape(prefix) + r"(\d+(?:,\d+)*?) HIGHER=(\d+(?:,\d+)*)", excluded[0])
    assert match, excluded[0]
    this_base = tuple(map(int, match.group(1).split(",")))
    higher = tuple(map(int, match.group(2).split(",")))
    if base is None:
        base = this_base
    assert this_base == base
    assert higher == tuple(sorted(set(higher)))
    assert all(p >= 5 and all(p % d for d in range(2, isqrt(p) + 1)) for p in higher)
    radical = 6 * prod(higher)
    expected = f"COMPOSITE_COPRIMALITY_UNIT_INDEX gcd(I,{radical})=1"
    assert expected in lines, (expected, argument)
    assert "NOT_FULL_SATURATION_NOT_EXACT_UNIT_INDEX_NOT_REGULATOR_NOT_CLASS_NUMBER" in lines
    all_primes.extend(higher)
assert base == (2, 3) and all_primes
assert len(all_primes) == len(set(all_primes)), "overlap is not an independent new exclusion"
radical = prod(base + tuple(all_primes))
print("CHECKED_DISJOINT_BASE_AND_HIGHER_PRIMES", base + tuple(all_primes))
print(f"UNIT_INDEX_COPRIMALITY gcd(I,{radical})=1")
print("This describes the already certified two-generator rank-two unit subgroup, not all units.")
print("NOT_YET all_primary_saturation exact_index regulator ordinary_classNumber kernel_equality")
print("SELECTED_PRIMES_COMBINED_COMPLETE")
