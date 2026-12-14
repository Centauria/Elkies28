#!/usr/bin/env python3
"""External probe: are all degree-one roots below a cutoff retained?

Reads the literal keep table and raw leaves/root modules, checks for every
prime p < CUTOFF whether every root of h mod p is a retained datum root.
Exploration only, not a Lean proof.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PROOF = ROOT / "proof"
RAW_COUNT = 92945
RETAINED_COUNT = 92638
LEAF_SIZE = 200
WIDTH = 17
PER_PAGE = 64
CUTOFF = 501264

DATUM_HEAD = re.compile(r"def datum(\d{3}) : Datum :=")
DATUM_BODY = re.compile(
    r"⟨(?P<raw>\d+), (?P<p>\d+), (?P<r>\d+), (?P<t>-?\d+), "
    r"prime_(?P<pp>\d+), exponent_(?P<pe>\d+), by decide, by decide, by decide⟩")
RAW_DATUM = re.compile(
    r"Elkies28\.K28Column\.ofDatum Elkies28\.(K28[A-Z]\d{3})\.datum(\d{3})")
RAW_SPECIAL = re.compile(r"Elkies28\.K28Special\.column(\d{3,5})")
SPECIAL_DEF = re.compile(
    r"noncomputable def column(?P<num>\d{3,5}) : Column :=\s*"
    r"(?:(?:thetaColumn|qColumn)\s+(?P<qr>\d+)\s+(?P<qp>\d+)|"
    r"ofPrime\s+(?P<or>\d+)\s+(?P<op>\d+))")


def packed_table(page: str, count: int):
    path = PROOF / "FullData" / "Projection.lean"
    marker = f"private def {page} (p : Nat) : Nat :="
    out = []
    with path.open(encoding="utf-8") as stream:
        for line in stream:
            if line.strip() == marker:
                break
        else:
            raise AssertionError(f"missing packed table {page}")
        lines = iter(stream)

        def go(lo: int, hi: int):
            line = next(lines).strip()
            match = re.fullmatch(r"if p < ([0-9]+) then", line)
            if match:
                mid = int(match[1])
                go(lo, mid)
                assert next(lines).strip() == "else"
                go(mid, hi)
            else:
                assert hi == lo + 1 and re.fullmatch(r"0x[0-9a-fA-F]+", line)
                value = int(line, 16)
                for _ in range(min(PER_PAGE, count - lo * PER_PAGE)):
                    out.append(value & ((1 << WIDTH) - 1))
                    value >>= WIDTH

        go(0, (count + PER_PAGE - 1) // PER_PAGE)
    assert len(out) == count
    return out


def parse_special():
    text = (PROOF / "K28Special.lean").read_text(encoding="utf-8")
    records = {}
    for match in SPECIAL_DEF.finditer(text):
        records[int(match["num"])] = int(match["qp"] or match["op"])
    assert len(records) == 17
    return records


def root_module(module: str):
    path = PROOF / "roots" / f"{module}.lean"
    records = {}
    with path.open(encoding="utf-8") as stream:
        lines = iter(stream)
        for line in lines:
            head = DATUM_HEAD.fullmatch(line.strip())
            if not head:
                continue
            number = int(head[1])
            body = DATUM_BODY.fullmatch(next(lines).strip())
            assert body is not None, (module, number)
            p = int(body["p"])
            assert p == int(body["pp"]) == int(body["pe"])
            records[number] = (p, int(body["t"]))
    return records


def constants():
    text = (PROOF / "K28Cubic.lean").read_text(encoding="utf-8")
    out = {}
    for name in ("c1", "cubA", "cubC", "Dfield"):
        m = re.search(rf"\bdef {name} : ℤ :=\s*(-?\d+)", text)
        assert m, name
        out[name] = int(m[1])
    return out


# ---------- polynomial arithmetic over F_p: lists low->high, trimmed ----------

def trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def is_zero(a):
    return len(a) == 1 and a[0] == 0


def poly_mod(a, b, p):
    a = [x % p for x in a]
    trim(a)
    b = trim([x % p for x in b])
    db = len(b) - 1
    inv = pow(b[-1], p - 2, p)
    while len(a) - 1 >= db and not is_zero(a):
        d = len(a) - 1
        c = a[d] * inv % p
        if c:
            for i, y in enumerate(b):
                a[d - db + i] = (a[d - db + i] - c * y) % p
        trim(a)
    return a


def poly_mul_mod(a, b, h, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] = (res[i + j] + x * y) % p
    return poly_mod(res, h, p)


def poly_gcd(a, b, p):
    a = trim([x % p for x in a])
    b = trim([x % p for x in b])
    while not is_zero(b):
        a, b = b, poly_mod(a, b, p)
    inv = pow(a[-1], p - 2, p)
    return [(x * inv) % p for x in a]


def poly_pow_mod(base, e, h, p):
    res = [1]
    base = poly_mod(base, h, p)
    while e:
        if e & 1:
            res = poly_mul_mod(res, base, h, p)
        e >>= 1
        if e:
            base = poly_mul_mod(base, base, h, p)
    return res


def tonelli(n, p):
    n %= p
    if n == 0:
        return 0
    assert pow(n, (p - 1) // 2, p) == 1
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tt = 0, t
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r


def sqrt_mod(n, p):
    """Return a square root of n mod p or None."""
    n %= p
    if n == 0:
        return 0
    if p == 2:
        return n
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    return tonelli(n, p)


def roots_of_poly(g, p):
    """Find all roots in F_p of a polynomial g (degree <= 3) over F_p."""
    g = trim([x % p for x in g])
    if is_zero(g):
        return None
    d = len(g) - 1
    if d == 0:
        return []
    if p <= 3:
        return [x for x in range(p) if sum(c * pow(x, i, p) for i, c in enumerate(g)) % p == 0]
    inv_lead = pow(g[-1], p - 2, p)
    g = [(x * inv_lead) % p for x in g]
    if d == 1:
        return [(-g[0]) % p]
    if d == 2:
        b, c = g[1], g[0]
        disc = (b * b - 4 * c) % p
        r = sqrt_mod(disc, p)
        if r is None:
            return []
        inv2 = pow(2, p - 2, p)
        return sorted({((-b + r) * inv2) % p, ((-b - r) * inv2) % p})
    # degree 3: split via gcd with x^((p-1)/2) - 1
    xp = poly_pow_mod([0, 1], (p - 1) // 2, g, p)
    xp[0] = (xp[0] - 1) % p
    d1 = poly_gcd(g, xp, p)
    if len(d1) == 1:
        # no root is a quadratic residue; g is assumed to split (from gcd)
        return split_cubic(g, p)
    if len(d1) == 2:
        r = (-d1[0] * pow(d1[1], p - 2, p)) % p
        # divide g by (x - r)
        q = synthetic_div(g, r, p)
        return sorted([r] + roots_of_poly(q, p))
    if len(d1) == 3:
        # d1 is quadratic: two residue roots; the third root is non-residue
        rs2 = roots_of_poly(d1, p)
        q = poly_div_exact(g, d1, p)
        rs3 = roots_of_poly(q, p)
        return sorted(rs2 + rs3)
    # d1 has degree 3: all three roots are quadratic residues
    return split_cubic(g, p)


def split_cubic(g, p):
    """Split a monic degree-3 polynomial known to split over F_p."""
    if len(g) <= 3:
        return roots_of_poly(g, p)
    for a in range(1, p):
        t = poly_pow_mod([a % p, 1], (p - 1) // 2, g, p)
        t[0] = (t[0] - 1) % p
        d = poly_gcd(g, t, p)
        if 1 < len(d) < len(g):
            return sorted(roots_of_poly(d, p) + roots_of_poly(poly_div_exact(g, d, p), p))
    raise RuntimeError("cubic split failed")


def poly_div_exact(a, b, p):
    a = trim([x % p for x in a])
    b = trim([x % p for x in b])
    inv = pow(b[-1], p - 2, p)
    db = len(b) - 1
    q = [0] * max(1, len(a) - db)
    while len(a) - 1 >= db and not is_zero(a):
        d = len(a) - 1
        c = a[d] * inv % p
        q[d - db] = c
        for i, y in enumerate(b):
            a[d - db + i] = (a[d - db + i] - c * y) % p
        trim(a)
    assert is_zero(a), "not exact"
    return trim(q)


def brute_roots(g, p):
    return [x for x in range(p) if sum(c * pow(x, i, p) for i, c in enumerate(g)) % p == 0]


def synthetic_div(g, r, p):
    """Divide monic (or any) g by (x - r); return quotient."""
    q = [0] * (len(g) - 1)
    acc = 0
    for i in range(len(g) - 1, 0, -1):
        acc = (acc * r + g[i]) % p
        q[i - 1] = acc
    # remainder should be 0
    rem = (acc * r + g[0]) % p
    assert rem == 0, (g, r, p, rem)
    return trim(q)


def h_roots(A, C, p):
    if p <= 3:
        return [t for t in range(p) if (t ** 3 + A * t + C) % p == 0]
    h = [C % p, A % p, 0, 1]
    xp = poly_pow_mod([0, 1], p, h, p)
    while len(xp) < 2:
        xp.append(0)
    xp[1] = (xp[1] - 1) % p
    g = poly_gcd(h, xp, p)
    return roots_of_poly(g, p)


def main():
    keep = packed_table("keepCodePage", RETAINED_COUNT)
    inverse = packed_table("invCodePage", RAW_COUNT)
    retained_set = set(keep)
    special = parse_special()
    consts = constants()
    c1, A, C, D = consts["c1"], consts["cubA"], consts["cubC"], consts["Dfield"]
    raw_p = {}
    raw_t = {}
    retained_roots = {}
    all_roots = {}
    raw_files = (RAW_COUNT + LEAF_SIZE - 1) // LEAF_SIZE
    cached_module = None
    cached_data = None
    for leaf_number in range(raw_files):
        leaf_path = PROOF / "raw" / f"K28C{leaf_number:03d}.lean"
        start = leaf_number * LEAF_SIZE
        entries = []
        in_data = False
        with leaf_path.open(encoding="utf-8") as stream:
            for line in stream:
                stripped = line.strip().rstrip(",")
                if stripped == "def rawData : List Column := [":
                    in_data = True
                    continue
                if in_data:
                    if stripped == "]":
                        in_data = False
                        continue
                    if stripped:
                        entries.append(stripped)
        for position, entry in enumerate(entries):
            raw = start + position
            dm = RAW_DATUM.fullmatch(entry)
            sm = RAW_SPECIAL.fullmatch(entry)
            if dm:
                module, number = dm[1], int(dm[2])
                if module != cached_module:
                    cached_data = root_module(module)
                    cached_module = module
                p, t = cached_data[number]
                raw_p[raw] = p
                raw_t[raw] = t
                all_roots.setdefault(p, set()).add(t)
                if raw in retained_set:
                    retained_roots.setdefault(p, set()).add(t)
            elif sm:
                p = special[int(sm[1])]
                raw_p[raw] = p
    print("parsed rows:", len(raw_p))

    N = CUTOFF
    sieve = bytearray([1]) * N
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(N ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:N:i] = bytearray(len(sieve[i * i:N:i]))
    primes = [i for i in range(N) if sieve[i]]
    print("primes below cutoff:", len(primes))
    c1_div = [q for q in primes if c1 % q == 0]
    D_div = [q for q in primes if D % q == 0]
    print("primes dividing c1 (<cutoff):", c1_div)
    print("primes dividing Dfield (<cutoff):", D_div)

    missing = []
    total_roots = 0
    # check every prime not dividing c1 (Kummer-Dedekind applicable)
    for p in primes:
        if c1 % p == 0:
            continue
        rs = h_roots(A, C, p)
        total_roots += len(rs)
        rset = set(rs)
        ret = retained_roots.get(p, set())
        if not rset <= ret:
            missing.append((p, sorted(rset - ret), sorted(ret)))
    print("total F_p roots below cutoff (p not in c1):", total_roots)
    print("missing coverage count:", len(missing))
    for row in missing[:50]:
        print("  MISS", row)
    bad_ret = [(raw_p[r], r) for r in range(RAW_COUNT)
               if r in raw_t and raw_p[r] < CUTOFF and r not in retained_set]
    print("raw datums below cutoff not retained:", len(bad_ret), bad_ret[:10])
    extra = []
    for p in primes:
        if c1 % p == 0:
            continue
        rs = set(h_roots(A, C, p))
        ret = retained_roots.get(p, set())
        if ret - rs:
            extra.append((p, sorted(ret - rs)))
    print("retained roots not actual F_p roots:", len(extra), extra[:10])
    print("special primes:", sorted(special.values()))
    # counts of root multiplicities for ramified primes
    print("ramified root counts:",
          [(p, len(h_roots(A, C, p))) for p in D_div if p not in c1_div])
    # how many primes have 0,1,2,3 roots
    from collections import Counter
    cnt = Counter()
    for p in primes:
        if c1 % p == 0:
            continue
        cnt[len(h_roots(A, C, p))] += 1
    print("root count histogram (p not in c1):", dict(cnt))


if __name__ == "__main__":
    main()
