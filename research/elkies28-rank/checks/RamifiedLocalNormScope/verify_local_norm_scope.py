#!/usr/bin/env python3
"""Check exactly the decomposition coverage used by RamifiedLocalNormScope.md.

This is not a new splitting computation.  It authenticates and parses the existing
GP output split3.stdout.  The field-discriminant identification and every ideal
decomposition remain external GP facts; the integer factorisation itself is also
independently proved in RamifiedLocalNormScope.lean.
"""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import re

D = 306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184
BIG = (
    20650099,
    315574902691581877528345013999136728634663121,
    376018840263193489397987439236873583997122096511452343225772113000611087671413,
)
FACTORS = {2: 3, 17: 1, 19: 1, 48463: 1, **{p: 1 for p in BIG}}
EXPECTED_SPLIT3_SHA256 = "4e19c195b52b44f90b80823f2bc6d2602fa2bd1e5bc3863fd6502a2d76071aed"
LINE = re.compile(
    r"^p=(\d+) #ideals=(\d+) idealdeg=\[([0-9, ]*)\] "
    r"hmodpdeg=\[([0-9, ]*)\] e=\[([0-9, ]*)\]$"
)


def numbers(s: str) -> list[int]:
    return [int(x.strip()) for x in s.split(",") if x.strip()]


def main() -> None:
    default_root = Path(__file__).resolve().parents[3]
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--split3",
        type=Path,
        default=default_root / "research/elkies28-rank/checks/LeadRankCert/split3.stdout",
    )
    args = parser.parse_args()
    raw = args.split3.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    assert digest == EXPECTED_SPLIT3_SHA256, (digest, EXPECTED_SPLIT3_SHA256)

    rows: dict[int, tuple[int, list[int], list[int], list[int]]] = {}
    for text in raw.decode("utf-8").splitlines():
        match = LINE.match(text)
        if match is None:
            assert text.startswith("D_K/ disc(h) = "), text
            continue
        p = int(match.group(1))
        row = (
            int(match.group(2)),
            numbers(match.group(3)),
            numbers(match.group(4)),
            numbers(match.group(5)),
        )
        count, ideal_degrees, polynomial_degrees, ramification = row
        assert count == len(ideal_degrees) == len(ramification)
        assert polynomial_degrees and all(d >= 1 for d in ideal_degrees + polynomial_degrees)
        assert all(e >= 1 for e in ramification)
        assert p not in rows
        rows[p] = row

    assert D == __import__("math").prod(p**e for p, e in FACTORS.items())
    ramified = set(FACTORS)
    assert len(ramified) == 7
    assert ramified <= rows.keys()
    for p in sorted(ramified):
        count, ideal_degrees, _, ramification = rows[p]
        assert any(f == 1 and e == 1 for f, e in zip(ideal_degrees, ramification))
        print(f"RAMIFIED p={p}: f={ideal_degrees}, e={ramification}; an e=f=1 split factor exists")
    for p in BIG:
        count, ideal_degrees, _, ramification = rows[p]
        assert count == 2 and ideal_degrees == [1, 1]
        assert sorted(ramification) == [1, 2]
        print(
            f"TARGET p={p}: at q=p use Norm(pi_r)=p*c and the split factor c^-1; "
            "at every other ramified q put p in a split factor and 1 elsewhere"
        )
    print("At every unramified finite q, each target p is a q-adic unit; use surjectivity of the unramified norm on integral units, componentwise.")
    print("At infinity use one real component (the field is cubic, hence has a real embedding) and 1 in all other components.")
    print("COVERAGE_OK: no local norm-congruence obstruction exists for any of the three targets.")
    print("EXTERNAL_SCOPE: D_K=named Dfield and all ideal splitting rows are existing GP facts, not Lean theorems.")
    print(f"INPUT split3={args.split3} sha256={digest}")


if __name__ == "__main__":
    main()
