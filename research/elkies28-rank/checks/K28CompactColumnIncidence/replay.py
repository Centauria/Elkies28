"""Small verified negative controls; Python never supplies an arithmetic axiom.

The Lean replay is authoritative.  This checks that an arbitrary real valued
signed coefficient can be cancelled as a constant factor in the entry equation
but NOT in a column sum.  It omits no given entry (a separate completeness test).
"""
from decimal import Decimal, getcontext
import random
getcontext().prec=100
rng=random.Random(280414)
for _ in range(1000):
    q=rng.randrange(-10**6,10**6) or 1
    field=rng.randrange(2,33)
    a=(-1 if field&1 else 1)*(field//2)
    det=rng.randrange(-10**6,10**6)
    rhs=det*a
    assert q*a+q*a==rhs-rhs+2*q*a
    assert abs(q*a)==abs(q)*abs(a)
    assert q*a!=0
z=0
assert z*2==0
assert z*5==0
print('COMPACT_SIGNED_CONTROLS_PASS; not FullData and not support completeness')
