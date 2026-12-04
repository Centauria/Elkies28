from sage.all import EllipticCurve, Qp, QQ

CUSPS4 = (85, 77, 213, 205)
CUSPS2 = (85, 77)


def four_sum(ms):
    return sum((ms(QQ(a) / 256) for a in CUSPS4), QQ(0))


def two_sum(ms):
    return sum((ms(QQ(a) / 128) for a in CUSPS2), QQ(0))


def check_u2(label, rs):
    E = EllipticCurve(label)
    assert E.conductor() % 2 == 0
    a2 = E.ap(2)
    assert abs(a2) == 1
    ms = E.modular_symbol(sign=1, implementation="eclib")
    for r in rs:
        lhs = ms(r) + ms(r + QQ(1) / 2)
        rhs = a2 * ms(2 * r)
        assert lhs == rhs, (label, r, lhs, rhs)
        print(f"U2 {label} a2={a2} r={r}: {ms(r)} + {ms(r + QQ(1)/2)} = {lhs}; a2*[2r]^+ = {rhs}")


print("Sage exact U2 controls (eclib backend)")
for label in ("14a1", "26a1", "34a1", "38a1"):
    check_u2(label, (QQ(1) / 8, QQ(3) / 16, QQ(85) / 256))

print("\nSame-index B controls and the reduced pair")
for label in ("158a1", "346a1", "142d1", "26b1"):
    E = EllipticCurve(label)
    assert E.ap(2) == 1
    ms = E.modular_symbol(sign=1, implementation="eclib")
    vals4 = [ms(QQ(a) / 256) for a in CUSPS4]
    vals2 = [ms(QQ(a) / 128) for a in CUSPS2]
    b4, b2 = sum(vals4), sum(vals2)
    assert b4 == b2
    print(f"{label}: four={vals4}, B4={b4}; two={vals2}, B2={b2}")

print("\nIndependent numerical modular-symbol backend cross-check on 34a1")
E = EllipticCurve("34a1")
exact = E.modular_symbol(sign=1, implementation="eclib")
numerical = E.modular_symbol(sign=1, implementation="num")
for r in [QQ(a) / 256 for a in CUSPS4] + [QQ(a) / 128 for a in CUSPS2]:
    xe, xn = exact(r), numerical(r)
    assert xe == xn, (r, xe, xn)
    print(f"34a1 r={r}: eclib={xe}, num={xn}")
assert four_sum(numerical) == two_sum(numerical) == 0

print("\nA tiny rank-zero normalization control on 11a1")
E = EllipticCurve("11a1")
exact = E.modular_symbol(sign=1, implementation="eclib")
numerical = E.modular_symbol(sign=1, implementation="num")
for r in (QQ(0), QQ(1) / 3):
    xe, xn = exact(r), numerical(r)
    assert xe == xn
    print(f"11a1 r={r}: eclib={xe}, num={xn}")
print("11a1 numerical L(1)/Omega+ =", E.lseries()(1) / E.period_lattice().real_period())

print("\nThe successful odd control, using only the reduced pair")
E = EllipticCurve("158a1")
ms = E.modular_symbol(sign=1, implementation="eclib")
b2 = two_sum(ms)
a29 = E.padic_lseries(2).series(n=8, prec=32)[29]
delta = a29 - Qp(2, 40, print_mode="series")(b2)
assert b2 == 1 and delta.valuation() >= 1
print(f"158a1: reduced_B={b2}, A29={a29}, v2(A29-reduced_B)={delta.valuation()}")
print("PASS: U2 identity, two independent control backends, and reduced odd-parity control")
print("No Elkies modular-symbol value or rank upper bound is computed here.")
