from sage.all import EllipticCurve

A4 = -20067762415575526585033208209338542750930230312178956502
A6 = 34481611795030556467032985690390720374855944359319180361266008296291939448732243429
E = EllipticCurve([1, -1, 1, A4, A6])

# These are two different objects: a Weierstrass coefficient and the
# L-series/newform coefficient at the bad prime.  Do not identify them.
assert E.a2() == -1
assert E.ap(2) == 1
assert E.has_split_multiplicative_reduction(2)
assert not E.has_nonsplit_multiplicative_reduction(2)
assert E.q_eigenform(8)[2] == 1
assert E.q_eigenform(8)[4] == 1
assert str(E.local_data(2).kodaira_symbol()) == "I15"

print("model a-invariants:", E.a_invariants())
print("Weierstrass coefficient E.a2():", E.a2())
print("newform/L-series coefficient E.ap(2):", E.ap(2))
print("split multiplicative:", E.has_split_multiplicative_reduction(2))
print("nonsplit multiplicative:", E.has_nonsplit_multiplicative_reduction(2))
print("newform q-expansion:", E.q_eigenform(8))
print("local reduction at 2:", E.local_data(2))
print("PASS: U2 eigenvalue is +1, distinct from Weierstrass coefficient -1")
