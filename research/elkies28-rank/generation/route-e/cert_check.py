#!/usr/bin/env python3
"""Read-only independent verifier for the E3 certificate data. Run `python -B`.

No Lean or build command is invoked.  Besides rechecking the emitted equations,
this script verifies every integer's prime/composite classification, all Pratt
missing indices, retained/raw positions, and each emitted Datum declaration.
"""
from __future__ import annotations

import array
import hashlib
import json
import math
import re
import sys
from collections import Counter
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PROOF = ROOT / "proof"
OUT = HERE / "cert"
N = 501264
sys.path.insert(0, str(HERE))
import coverage_probe as cp  # noqa: E402


def sha(data):
    return hashlib.sha256(data).hexdigest()


def trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def mul_mod(a, b, h, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % p
    # h is monic cubic, so reduction needs no field inversions.
    while len(out) > 3:
        k = len(out) - 1
        c = out.pop()
        if c:
            for j in range(3):
                out[k - 3 + j] = (out[k - 3 + j] - c * h[j]) % p
    return trim(out)


def sub_mod(a, b, p):
    n = max(len(a), len(b))
    return trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p
                 for i in range(n)])


def root_product(roots, p):
    result = [1]
    for t in roots:
        factor = [(-t) % p, 1]
        product = [0] * (len(result) + 1)
        for i, x in enumerate(result):
            for j, y in enumerate(factor):
                product[i + j] = (product[i + j] + x * y) % p
        result = trim(product)
    return result


def replay_frobenius(p, h):
    acc = [0, 1]
    squarings = xmuls = steps = 0
    for bit in bin(p)[3:]:
        acc = mul_mod(acc, acc, h, p)
        squarings += 1
        steps += 1
        if bit == "1":
            acc = mul_mod(acc, [0, 1], h, p)
            xmuls += 1
            steps += 1
    return acc, steps, squarings, xmuls


def triple(a, p):
    a = trim([x % p for x in a])
    assert len(a) <= 3
    return (a + [0, 0, 0])[:3]


def is_prime_trial(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for d in range(3, math.isqrt(n) + 1, 2):
        if n % d == 0:
            return False
    return True


def parse_constants():
    text = (PROOF / "K28Cubic.lean").read_text(encoding="utf-8")
    result = {}
    for name in ("c1", "k", "cubA", "cubC", "Dfield"):
        match = re.search(rf"\bdef {name} : ℤ :=\s*(-?\d+)", text)
        assert match, name
        result[name] = int(match[1])
    return result


def compact_root(root):
    return (f"{root['raw_index']}/{root['retained_index']}/{root['raw_root']}/"
            f"{root['t']}/{root['datum_module']}/{root['datum_number']}")


def compact_record(record):
    case = record["case"]
    if case == "split":
        witness = "-"
    elif case == "one":
        witness = f"D:{record['disc']}"
    else:
        prefix = f"D:{record['disc']},E:{record['euler']}," if case == "one_frob" else ""
        witness = (prefix + f"S:{','.join(map(str, record['s']))},"
                   f"N:{record['chain_steps']},{record['squarings']},{record['x_multiplications']}")
    roots = ";".join(map(compact_root, record["roots"])) or "-"
    return (f"{record['p']}\t{case}\tU:{','.join(map(str, record['u']))}"
            f"\tW:{witness}\tR:{roots}")


def verify_source_datums(records):
    """Independently match every emitted root to its raw leaf and Datum text."""
    by_raw = {}
    for record in records:
        for root in record["roots"]:
            assert root["raw_index"] not in by_raw
            by_raw[root["raw_index"]] = root
    remaining = set(by_raw)
    root_text_cache = {}
    for leaf in range((cp.RAW_COUNT + cp.LEAF_SIZE - 1) // cp.LEAF_SIZE):
        text = (PROOF / "raw" / f"K28C{leaf:03d}.lean").read_text(encoding="utf-8")
        entries = []
        inside = False
        for line in text.splitlines():
            stripped = line.strip().rstrip(",")
            if stripped == "def rawData : List Column := [":
                inside = True
            elif inside and stripped == "]":
                inside = False
            elif inside and stripped:
                entries.append(stripped)
        for pos, entry in enumerate(entries):
            raw = leaf * cp.LEAF_SIZE + pos
            if raw not in by_raw:
                continue
            expected = by_raw[raw]
            wanted = (f"Elkies28.K28Column.ofDatum Elkies28.{expected['datum_module']}."
                      f"datum{expected['datum_number']:03d}")
            assert entry == wanted, (raw, entry, wanted)
            module = expected["datum_module"]
            if module not in root_text_cache:
                root_text_cache[module] = (PROOF / "roots" / f"{module}.lean").read_text(encoding="utf-8")
            pattern = re.compile(
                rf"def datum{expected['datum_number']:03d} : Datum :=\s*\n\s*"
                rf"⟨{raw}, {expected['p']}, {expected['raw_root']}, {expected['t']}, "
                rf"prime_{expected['p']}, exponent_{expected['p']}, by decide, by decide, by decide⟩")
            assert pattern.search(root_text_cache[module]), ("Datum declaration mismatch", raw, expected)
            remaining.remove(raw)
    assert not remaining, sorted(remaining)[:10]
    return len(by_raw)


def main():
    # Manifest and parsed-source integrity.
    manifest_lines = (OUT / "manifest.sha256").read_text(encoding="utf-8").splitlines()
    manifest = {}
    for line in manifest_lines:
        digest, name = line.split("  ", 1)
        manifest[name] = digest
    expected_names = {
        "certificates.jsonl", "certificates.txt", "special_coverage.json",
        "prime_composites.u16le", "pratt_missing.txt", "summary.json", "inputs.sha256",
    }
    assert set(manifest) == expected_names
    for name, digest in manifest.items():
        assert sha((OUT / name).read_bytes()) == digest, name
    for line in (OUT / "inputs.sha256").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        assert sha((ROOT / name).read_bytes()) == digest, name
    print(f"manifest OK: {len(manifest)} data files; parsed-source hashes OK")

    summary = json.loads((OUT / "summary.json").read_text(encoding="utf-8"))
    assert summary["generator_sha256"] == sha((HERE / "cert_gen.py").read_bytes())
    consts = parse_constants()
    assert summary["constants"] == consts
    A, C, c1, k = (consts[x] for x in ("cubA", "cubC", "c1", "k"))
    records = [json.loads(line) for line in (OUT / "certificates.jsonl").read_text(encoding="utf-8").splitlines()]
    compact_lines = (OUT / "certificates.txt").read_text(encoding="utf-8").splitlines()
    assert compact_lines[0].startswith("# p<TAB>case<TAB>")
    assert compact_lines[1:] == list(map(compact_record, records))
    print(f"certificate syntax OK: {len(records)} JSONL records and matching compact text")

    # Every integer n in [2,N) is classified.  A zero table entry is
    # independently trial-divided here; a nonzero entry is a direct factor witness.
    packed = array.array("H")
    packed.frombytes((OUT / "prime_composites.u16le").read_bytes())
    assert packed.itemsize == 2 and len(packed) == N
    if sys.byteorder != "little":
        packed.byteswap()
    assert packed[0] == packed[1] == 0
    all_primes = []
    composites = 0
    for n in range(2, N):
        d = packed[n]
        if d:
            assert 1 < d < n and n % d == 0 and d <= math.isqrt(n), (n, d)
            composites += 1
        else:
            assert is_prime_trial(n), ("zero entry is not prime", n)
            all_primes.append(n)
    assert len(all_primes) == N - 2 - composites == 41643
    assert summary["prime_completeness"]["prime_count"] == len(all_primes)
    assert summary["prime_completeness"]["composite_count"] == composites
    print(f"integer classification OK: {N - 2} integers = {len(all_primes)} primes + {composites} composites")

    pratt = set()
    for path in sorted((PROOF / "pratt").glob("K28P*.lean")):
        text = path.read_text(encoding="utf-8")
        for match in re.finditer(r"theorem prime_(\d+) : Nat\.Prime (\d+)", text):
            assert match[1] == match[2]
            p = int(match[1])
            if p < N:
                pratt.add(p)
    missing = sorted(set(all_primes) - pratt)
    emitted_missing = [int(x) for x in (OUT / "pratt_missing.txt").read_text(encoding="utf-8").split()]
    assert emitted_missing == missing
    assert len(pratt) == 31593 and len(missing) == 10050 and missing[0] == 19697
    print("Pratt coverage OK: 31593 present, 10050 missing, first missing 19697")

    keep = cp.packed_table("keepCodePage", cp.RETAINED_COUNT)
    inverse = cp.packed_table("invCodePage", cp.RAW_COUNT)
    source_root_count = verify_source_datums(records)
    print(f"Datum/raw provenance OK: {source_root_count} unique retained roots")

    eligible = [p for p in all_primes if c1 % p != 0 and p not in {3, 48463}]
    assert [r["p"] for r in records] == eligible
    assert len(records) == 41634
    histogram = Counter()
    case_counts = Counter()
    zero_squarings = zero_xmuls = zero_steps = zero_max = 0
    fallbacks = []
    seen_raw = set()
    for record in records:
        p = record["p"]
        h = [C % p, A % p, 0, 1]
        roots = record["roots"]
        listed = [root["t"] % p for root in roots]
        assert listed == sorted(set(listed)), (p, listed)
        assert len(roots) == record["root_count"]
        assert set(listed) == set(cp.h_roots(A, C, p)), ("root set mismatch", p)
        histogram[len(roots)] += 1
        case_counts[record["case"]] += 1
        assert len(record["u"]) == 3 and all(0 <= x < p for x in record["u"])
        for root in roots:
            raw = root["raw_index"]
            retained = root["retained_index"]
            assert raw not in seen_raw
            seen_raw.add(raw)
            assert keep[retained] == raw and inverse[raw] == retained
            assert root["p"] == p and 0 <= root["raw_root"] < p
            assert (root["t"] ** 3 + A * root["t"] + C) % p == 0
            assert (-c1 * root["raw_root"] - k) % p == root["t"] % p
        rpoly = root_product(listed, p)
        case = record["case"]
        if case == "split":
            assert len(roots) == 3 and record["u"] == [0, 0, 0]
            assert rpoly == h and record["chain_steps"] == 0
            continue
        xp, steps, squarings, xmuls = replay_frobenius(p, h)
        s = list(xp)
        while len(s) < 2:
            s.append(0)
        s[1] = (s[1] - 1) % p
        s = trim(s)
        assert record["s"] == triple(s, p)
        assert (record["chain_steps"], record["squarings"], record["x_multiplications"]) == (steps, squarings, xmuls)
        product = mul_mod(record["u"], s, h, p)
        # Reduce R-U*S modulo h by multiplying the monic quotient where needed.
        difference = sub_mod(rpoly, product, p)
        # deg difference <= 4; repeated monic-cubic reduction is enough.
        while len(difference) > 3:
            degree = len(difference) - 1
            coefficient = difference.pop()
            for j in range(3):
                difference[degree - 3 + j] = (difference[degree - 3 + j] - coefficient * h[j]) % p
            trim(difference)
        assert difference == [0] or difference == [], (p, case, difference)
        if case in ("one", "one_frob"):
            assert len(roots) == 1
            t = listed[0]
            q = [(t * t + A) % p, t, 1]
            disc = (-3 * t * t - 4 * A) % p
            assert record["disc"] == disc == (q[1] * q[1] - 4 * q[0]) % p
            euler = pow(disc, (p - 1) // 2, p)
            assert record["euler"] == euler
            if case == "one":
                assert euler == p - 1
            else:
                fallbacks.append(p)
        else:
            assert case == "zero" and not roots
            assert product == [1], (p, product, s, record["u"])
            zero_squarings += squarings
            zero_xmuls += xmuls
            zero_steps += steps
            zero_max = max(zero_max, steps)
    assert dict(sorted(histogram.items())) == {0: 14011, 1: 20678, 3: 6945}
    assert case_counts == Counter({"one": 20678, "zero": 14011, "split": 6945})
    assert not fallbacks
    assert len(seen_raw) == 41513
    fz = summary["zero_root_frobenius"]
    assert (zero_squarings, zero_xmuls, zero_steps, zero_max) == (
        fz["total_squarings"], fz["total_x_multiplications"], fz["total_chain_steps"], fz["max_chain_steps"])
    assert fz["avoided_packed_intermediate_triple_bytes"] == 12 * zero_steps
    print("root certificates OK: histogram {0:14011, 1:20678, 3:6945}; 41513 retained roots")
    print("Euler witnesses OK: 20678/20678; fallback count 0")
    print(f"zero-root chains OK: {zero_steps} steps = {zero_squarings} squarings + {zero_xmuls} X-multiplications; max {zero_max}")

    special = json.loads((OUT / "special_coverage.json").read_text(encoding="utf-8"))
    assert {x["p"] for x in special} == {2, 3, 5, 7, 11, 13, 17, 19, 48463}
    special_prime = cp.parse_special()
    special_columns = [column for item in special for column in item["columns"]]
    assert len(special_columns) == 17
    for item in special:
        for column in item["columns"]:
            raw = column["raw"]
            assert special_prime[raw] == item["p"]
            assert keep[column["retained_index"]] == raw and inverse[raw] == column["retained_index"]
            assert column["inertia_degree"] == 1 and column["absNorm"] == item["p"]
    for p in (3, 48463):
        item = next(x for x in special if x["p"] == p)
        assert {column["t"] for column in item["columns"]} == set(cp.h_roots(A, C, p))
    print("special table OK: 9 primes, 17 retained degree-one columns; no missing fibre cardinality theorem")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
