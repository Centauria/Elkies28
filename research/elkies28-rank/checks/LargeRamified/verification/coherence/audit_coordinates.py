"""Exact integer replay of the K28 coordinate identities (no floats)."""
from pathlib import Path
import re
from fractions import Fraction

ROOT = Path(r"D:/Spaces/Lean/Elkies28/research/elkies28-rank")

def constants(path, names):
    text = (ROOT / path).read_text(encoding="utf-8")
    ans = []
    for name in names:
        m = re.search(r"\bdef\s+" + re.escape(name) + r"\s*:\s*ℤ\s*:=\s*(-?\d+)", text)
        assert m, (path, name)
        ans.append(int(m.group(1)))
    return ans

c1, k, A, C = constants("formal/K28Cubic.lean", ["c1", "k", "cubA", "cubC"])
U, V, dA, dC, dB = constants("formal/IntermediateDelta.lean",
                             ["deltaU", "deltaV", "deltaA", "deltaC", "deltaB"])
qA, qB, qC, xiD = constants("formal/K28EtaGenerator.lean", ["qA", "qB", "qC", "xiD"])
tD, tC0, tC1 = constants(
    "checks/ClassCharacterDimTwo/local-replay/completeness-scout/prime17-root4/DeltaTransport.lean",
    ["transportD", "transportC0", "transportC1"])
eD, eC, eB = constants(
    "checks/LargeRamified/small-five-square-scout/P5VTwo.lean", ["basisDen", "basisC", "basisB"])

# Ascending integer coefficients.
def trim(p):
    p = p[:]
    while len(p) > 1 and p[-1] == 0: p.pop()
    return p

def add(p, q):
    r = [0] * max(len(p), len(q))
    for i, v in enumerate(p): r[i] += v
    for i, v in enumerate(q): r[i] += v
    return trim(r)

def smul(a, p): return trim([a * v for v in p])
def mul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q): r[i+j] += a*b
    return trim(r)

def divmod_exact(n, h):
    assert h[-1] == 1
    n = n[:]
    q = n[-1:] and [0] * (len(n) - len(h) + 1)
    while len(n) >= len(h) and not (len(n) == 1 and n[0] == 0):
        a = n[-1]
        q[len(n)-len(h)] = a
        for j, v in enumerate(h): n[len(n)-len(h)+j] -= a*v
        n = trim(n)
    return trim(q), trim(n)

h = [C, A, 0, 1]
P = [V, U, 1]
P2, P3 = mul(P, P), mul(mul(P, P), P)
n = add(P3, smul(c1*dB, P2))
n = add(n, smul(c1*c1*dA, P))
n = add(n, [c1**3*dC])
qDelta, rDelta = divmod_exact(n, h)
expectedDelta = [
    81734190921552886779517223304858631086852654695679962229532383433484660435472612996,
    -35676022072134269484503481258570668641693143439395328000,
    86179398620253, 1]
assert qDelta == expectedDelta and rDelta == [0]

# This is the exact signed/scaled replacement for delta_model_probe.py:23-24.
def broken_delta_numerator():
    p, p2, p3 = P, P2, P3
    n = add(add(p3, smul(-dB, p2)), smul(dA, p))
    return add(n, [-dC])
assert broken_delta_numerator() != n

# Minimal sign-only repair of the existing rational delta_model_probe.
pFrac = [Fraction(V,c1), Fraction(U,c1), Fraction(1,c1)]
pFrac2, pFrac3 = mul(pFrac,pFrac), mul(mul(pFrac,pFrac),pFrac)
nFrac = add(pFrac3, smul(dB,pFrac2))
nFrac = add(nFrac, smul(dA,pFrac))
nFrac = add(nFrac, [Fraction(dC)])
qFrac, rFrac = divmod_exact(nFrac, [Fraction(C),Fraction(A),0,1])
assert rFrac == [0]
assert [v*c1**3 for v in qFrac] == qDelta

P = [-2*xiD, -k, 1]
P2, P3 = mul(P, P), mul(mul(P, P), P)
n = add(P3, smul(c1*qA, P2))
n = add(n, smul(c1*c1*qB, P))
n = add(n, [c1**3*qC])
qEta, rEta = divmod_exact(n, h)
expectedEta = [
    163751387606598024254626067380387328929715640583664518732918210534499558615568612996,
    -247057437064831184053400070266505379609136485894144000,
    -10309553525987840512490787747, 1]
assert qEta == expectedEta and rEta == [0]

# P5 is NOT the c1/k/xiD generator used by P7 or K28EtaGenerator:
# K28PrimeFive.eta = (theta^2+theta-2)/125.
P = [-2, 1, 1]
P2 = mul(P, P)
n = smul(eD*125*125, [0, 1])
n = add(n, [-eC*125*125])
n = add(n, smul(-eB*125, P))
n = add(n, smul(-1, P2))
qP5Transport, rP5Transport = divmod_exact(n, h)
assert qP5Transport == [-2, -1] and rP5Transport == [0]

P = [V, U, 1]
P2 = mul(P, P)
n = smul(tD*c1*c1, [0, 1])
n = add(n, [-tC0*c1*c1])
n = add(n, smul(-tC1*c1, P))
n = add(n, smul(-1, P2))
qDeltaTransport, rDeltaTransport = divmod_exact(n, h)
assert qDeltaTransport == [-2*U, -1] and rDeltaTransport == [0]

print("PASS: delta numerator = deltaLeanQuotient*h; both integer lists exact")
print("PASS: minimal rational sign-only delta repair has zero remainder and Lean quotient/c1^3")
print("PASS: eta numerator = etaLeanQuotient*h; both integer lists exact")
print("PASS: P5 Dtheta=C+B*eta+eta^2, eta=(theta^2+theta-2)/125, quotient=(-2-theta)*h")
print("PASS: transportD*theta=transportC0+transportC1*delta+delta^2, quotient=(-theta-2deltaU)*h")
print("PASS: exact rational and integer normalizations agree")
