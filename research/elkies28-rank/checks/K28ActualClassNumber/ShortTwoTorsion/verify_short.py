"""Independent exact arithmetic verifier for the 22 short square-ideal rows."""
from functools import reduce
from math import isqrt, prod
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[5]
SELECTED = (0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 19,
            21, 22, 24, 25, 27, 28, 30, 33)


def zdef(text, name):
    return int(re.search(r'\bdef ' + name + r' : ℤ :=\s*(-?\d+)', text)[1])


def source():
    cubic = (ROOT / 'proof/K28Cubic.lean').read_text(encoding='utf-8')
    vals = {n: zdef(cubic, n) for n in ('c1', 'c2', 'c3', 'c4', 'k',
                                        'cubA', 'cubC', 'Dfield')}
    vals['d'] = zdef((ROOT / 'proof/K28EtaGenerator.lean').read_text(encoding='utf-8'), 'xiD')
    c1, c2, c3, c4, d = (vals[n] for n in ('c1', 'c2', 'c3', 'c4', 'd'))
    assert c2 == vals['k'] * 3 and 4*vals['cubA']**3 + 27*vals['cubC']**2 < 0
    # Check integrality, not just formal polynomial arithmetic modulo h.
    assert all((c1*t**3 + c2*t**2 + c3*t + c4) % 23 for t in range(23))
    assert all(t**3 + vals['cubA']*t + vals['cubC'] for t in range(23))
    A, C, k = vals['cubA'], vals['cubC'], vals['k']
    def eta_power(v):
        a, b, c = v
        return c1*a - 2*d*c, c1*b - k*c, c
    def power_mul(v, w):
        a, b, c = v
        x, y, z = w
        r2, r3 = b*z+c*y, c*z
        return a*x-C*r2, a*y+b*x-A*r2-C*r3, a*z+b*y+c*x-A*r3
    def scalar(n, v):
        return tuple(n*t for t in v)
    def add(*vs):
        return tuple(map(sum, zip(*vs, strict=True)))
    # Three reduction relations, in the actual power basis.  No candidate
    # ideal valuation or class-group function is used here.
    theta, eta = (0, 1, 0), (0, 0, 1)
    assert power_mul(eta_power(theta), eta_power(theta)) == scalar(c1, eta_power((2*d, k, c1)))
    assert power_mul(eta_power(theta), eta_power(eta)) == scalar(c1, eta_power((
        (-C-2*k*d)//c1, (-A-k*k-2*d)//c1, -k)))
    x = eta_power((0, 0, 1))
    claimed = ((2*d*((-A-k*k-2*d)//c1)-2*k*((-C-2*k*d)//c1))//c1,
               (((-C-2*k*d)//c1)-k*((-A-k*k-2*d)//c1))//c1,
               (c1*((-A-k*k-2*d)//c1)+2*k*k-2*d)//c1)
    assert power_mul(x, x) == scalar(c1, eta_power(claimed))
    return vals, claimed


def triple_mul(v, w, constants):
    A, C, d, c1, k = (constants[n] for n in ('cubA', 'cubC', 'd', 'c1', 'k'))
    a, b, c = v
    x, y, z = w
    m, r = divmod(-C-2*k*d, c1)
    n, r2 = divmod(-A-k*k-2*d, c1)
    assert not r and not r2
    tt, tx, xx = (2*d, k, c1), (m, n, -k), ((2*d*n-2*k*m)//c1,
                 (m-k*n)//c1, (c1*n+2*k*k-2*d)//c1)
    assert xx == source()[1]
    return (a*x + 2*d*b*y + m*(b*z+c*y) + xx[0]*c*z,
            a*y+b*x + k*b*y + n*(b*z+c*y) + xx[1]*c*z,
            a*z+c*x + c1*b*y - k*(b*z+c*y) + xx[2]*c*z)


def add(v, w):
    return tuple(x+y for x, y in zip(v, w, strict=True))


def mul_all(vs, constants):
    return reduce(lambda a, b: triple_mul(a, b, constants), vs, (1, 0, 0))


def eta_lifts(root, rows=None):
    cubic = (root / 'proof/K28Cubic.lean').read_text(encoding='utf-8')
    c1, k = zdef(cubic, 'c1'), zdef(cubic, 'k')
    d = zdef((root / 'proof/K28EtaGenerator.lean').read_text(encoding='utf-8'), 'xiD')
    text = (root / 'proof/K28CheckedCharacterPrimes.lean').read_text(encoding='utf-8')
    rows = re.findall(r'def checkedCharacter(\d{3}) : Datum :=\s*⟨\d+, (\d+), (\d+), (\d+)', text)
    assert len(rows) == 36
    result = []
    for _, ps, _, ts in rows:
        p, t = int(ps), int(ts)
        result.append((t*t-k*t-2*d)*pow(c1, -1, p) % p)
    return result


def inverse(masks, n=22):
    pivots = {}
    selected = []
    for j, original in enumerate(masks):
        v, m = original, 1 << j
        for i in range(n):
            if not (v >> i) & 1:
                continue
            if i not in pivots:
                pivots[i] = (v, m)
                selected.append(j)
                break
            w, s = pivots[i]
            v ^= w
            m ^= s
    assert len(pivots) == n
    for i in reversed(range(n)):
        v, m = pivots[i]
        for j in range(i+1, n):
            if (v >> j) & 1:
                v ^= pivots[j][0]
                m ^= pivots[j][1]
        assert v == 1 << i
        pivots[i] = v, m
    return selected, [pivots[i][1] for i in range(n)]


def character_certificate(rows):
    constants, _ = source()
    c1, k, disc = (constants[n] for n in ('c1', 'k', 'Dfield'))
    A, C = constants['cubA'], constants['cubC']
    text = (ROOT / 'proof/K28CheckedCharacterPrimes.lean').read_text(encoding='utf-8')
    records = [(int(n), int(p), int(raw), int(t)) for n, p, raw, t in re.findall(
        r'def checkedCharacter(\d{3}) : Datum :=\s*⟨\d+, (\d+), (\d+), (\d+)', text)]
    assert len(records) == 36
    assert [n for n, _, _, _ in records] == list(range(36))
    eta = eta_lifts(ROOT)
    masks = []
    for num, p, raw, t in records:
        assert p > 1 and all(p % d for d in range(2, isqrt(p)+1))
        assert p % 4 == 1 and disc % p and c1 % p
        assert (t**3+A*t+C) % p == 0 and (c1*raw+t+k) % p == 0
        assert 0 <= raw < p and 0 <= t < p
        mask = 0
        for i, (idx, (z, u, v, a, b)) in enumerate(rows):
            aa, bb, cc = z
            val = (aa+bb*t+cc*eta[num]) % p
            assert val != 0
            char = pow(val, (p-1)//2, p)
            if char == p-1:
                mask |= 1 << i
            else:
                assert char == 1
        masks.append(mask)
    pivots, inv = inverse(masks)
    assert pivots == list(SELECTED)
    assert N_times_M(inv, [masks[i] for i in SELECTED]) == identity22()
    return inv, [masks[i] for i in SELECTED], pivots


def identity22():
    return [[int(i == j) for j in range(22)] for i in range(22)]


def N_times_M(inv, row_masks):
    return [[sum(((inv[i] >> SELECTED[j]) & 1) * ((row_masks[j] >> c) & 1)
                 for j in range(22)) % 2 for c in range(22)]
            for i in range(22)]


def export_candidate(path, output):
    """One-time literal adapter; no JSON is needed by replay or compilation."""
    import json
    cert = json.loads(path.read_text(encoding='ascii'))
    assert len(cert) == 22
    lines = ['K28SHORT1 22']
    for idx, *vec in cert:
        assert len(idx) in (2, 3) and len(vec) == 5
        assert all(type(i) is int and 0 <= i < 28 for i in idx)
        assert all(len(v) == 3 and type(x) is int for v in vec for x in v)
        lines.append('(' + ','.join(map(str, idx)) + ') | ' + ' | '.join(
            ','.join(map(str, v)) for v in vec))
    output.write_text('\n'.join(lines) + '\n', encoding='ascii', newline='\n')


def main():
    assert __debug__, 'run without optimization'
    import generate_lean
    constants, _ = source()
    rows = generate_lean.parse((Path(__file__).parent / 'witnesses.txt').read_text(encoding='ascii'))
    for idx, (z, u, v, a, b) in rows:
        assert triple_mul(u, u, constants) == triple_mul(z, v, constants)
        assert add(triple_mul(a, z, constants), triple_mul(b, v, constants)) == (1, 0, 0)
    _, _, pivots = character_certificate(rows)
    print('SHORT_EXACT_ARITHMETIC_OK rows=22 square=22 coprime=22 character_inverse=22x22')
    print('SELECTED_CHECKED_DATUMS_0_BASED', pivots)


if __name__ == '__main__':
    main()
