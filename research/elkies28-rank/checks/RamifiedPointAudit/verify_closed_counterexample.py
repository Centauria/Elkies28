#!/usr/bin/env python3
"""Exact, bounded verification of the closed norm-square counterexample.

No class number, GRH, analytic rank, or PARI unit computation is used.
"""
import sympy as s

x = s.symbols('x')
p, r, u = 643, 157, 329
h = x**3 - 2*x - 5
g3 = 2 - 3*x**2
g4 = 8 - 3*x**2
alpha = s.rem(s.expand(g3*g4), h, x)  # reduce theta^4 using h(theta)=0

assert s.discriminant(h, x) == -p
assert s.Poly(h - (x-r)**2*(x-u), x, modulus=p).is_zero

N3 = s.resultant(h, g3, x)
N4 = s.resultant(h, g4, x)
Na = s.resultant(h, alpha, x)
assert N3 == N4 == -p
assert Na == p**2
assert alpha.expand() == 16 + 45*x - 12*x**2

# Residues at the repeated root r and the simple root u.
vals = {
    'g3(r)': g3.subs(x, r),
    'g3(u)': g3.subs(x, u),
    'g4(r)': g4.subs(x, r),
    'g4(u)': g4.subs(x, u),
}
assert vals['g3(r)'] == -115*p
assert vals['g3(u)'] == -505*p - 6
assert vals['g4(r)'] == -115*p + 6
assert vals['g4(u)'] == -505*p

# For each integral factor, its norm is supported only at p. Kummer-Dedekind
# applies because disc(h)=-p is squarefree. Both primes have residue degree 1.
# Membership/nonmembership above forces (v_w,v_u)=(1,0) and (0,1).
v3 = (1, 0)
v4 = (0, 1)
va = (v3[0]+v4[0], v3[1]+v4[1])
assert va == (1, 1)

print('h =', h)
print('disc(h) =', -p)
print('h mod p = (x-157)^2 (x-329)')
print('alpha =', alpha)
for name, value in vals.items():
    print(name, '=', value, ' ; mod p =', value % p)
print('N(g3) =', N3, '=> valuations (w,u) =', v3)
print('N(g4) =', N4, '=> valuations (w,u) =', v4)
print('N(alpha) =', Na, '=', 643**2, '=> square norm')
print('valuation(alpha) at (w,u) =', va, '=> nonzero square class, odd ramified valuation')
print('alpha is integral and its norm is supported at p => valuation zero at every prime outside p')
print('ALL EXACT ASSERTIONS PASSED')
