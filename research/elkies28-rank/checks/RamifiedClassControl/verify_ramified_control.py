#!/usr/bin/env python3
"""Exact arithmetic for the small ramified-principal control (no PARI)."""
import sympy as sp

x = sp.symbols("x")
h = x**3 - 2*x - 5
q = 2 - 3*x**2
p, r, s = 643, 157, 329
hp = sp.diff(h, x)

# Cubic discriminant, repeated/simple root factorization, and irreducibility.
assert sp.discriminant(h, x) == -p
assert sp.Poly((x-r)**2 * (x-s) - h, x, modulus=p).is_zero
assert hp.subs(x, r) % p == 0
assert hp.subs(x, s) % p != 0
# By the rational-root theorem these four checks prove irreducibility over Q.
assert all(h.subs(x, a) != 0 for a in (1, -1, 5, -5))

# The generator belongs to R=(p,theta-r), and its norm has absolute value p.
assert q.subs(x, r) == -115*p
norm = sp.resultant(h, q, x)  # h is monic, so this is Norm(q(theta)).
assert norm == -p

# -643 is squarefree, hence disc(h)=disc(K) and Z[theta] is maximal here.
assert sp.factorint(p) == {p: 1}
print("disc(h) = -643 = -p")
print(f"h = (x-{r})^2 (x-{s}) modulo {p}; h'({s}) != 0 modulo {p}")
print(f"alpha(r) = {q.subs(x, r)} = -115*{p}")
print("Norm(alpha) = resultant(h,2-3*x^2) =", norm)
print("CONTROL_ARITHMETIC_OK")
print("As R=(p,theta-r) has norm p, alpha in R and |Norm alpha|=p imply (alpha)=R.")
print("No bnf, class-group algorithm, GRH, BSD, or numerical rank computation is used.")
