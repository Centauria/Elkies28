#!/usr/bin/env python3
"""Exact K28 residue lower-bound arithmetic; see RESIDUE_LOWER.md."""
from fractions import Fraction as Q
from math import factorial, isqrt

from residue_upper_certificate import DISC, INDEX, prime_type, primes

SCALE = 1 << 56
LIMIT = 65536


def exp_upper(z, n=14):
    assert 0 <= z < n+2
    return sum((z**j/factorial(j) for j in range(n+1)), Q(0)) + (
        z**(n+1) / factorial(n+1) / (1-z/(n+2)))


def ceil_div(a, b):
    return (a+b-1)//b


def scaled_multiply(acc, factor, upwards):
    n, d = factor.numerator, factor.denominator
    return ceil_div(acc*n,d) if upwards else acc*n//d


def x_lower(p, den):
    # exp(-z) >= 1-z and log(p) < 7/10 * bitlength(p).
    x = Q(10*den-7*p.bit_length(),10*den*p)
    assert 0 < x < Q(1,p)
    return x


def zetaM_local(kind, x):
    assert kind in {'111','21','3','ram-21'}  # no other ramification at the cutoff
    e, f = {'111':(6,1),'21':(3,2),'3':(2,3),'ram-21':(3,1)}[kind]
    return 1/(1-x**f)**e


def inert_relative(kind, x):
    f = {'111':(1,1,1),'21':(1,2),'3':(3,),'ram-21':(1,1)}[kind]
    r = 1-x**3
    for j in f:
        r /= 1-x**j
    return r


def F_relative(kind, x):
    if kind == '21':
        return (1-x)/(1+x)
    if kind == 'ram-21':
        return 1-x
    return Q(1)


def run():
    if not __debug__:
        raise RuntimeError('do not disable certificate checks')
    e_upper = exp_upper(Q(1))
    e_lower = sum((Q(1, factorial(j)) for j in range(8)), Q(0))
    assert e_upper < Q(68,25) and e_lower == Q(685,252)
    assert Q(68,25)**316 < DISC < Q(685,252)**317
    assert sum((Q(7,10)**j/factorial(j) for j in range(4)), Q(0)) > 2
    assert sum((Q(3,2)**j/factorial(j) for j in range(4)), Q(0)) > 4
    # Therefore 316 < log D < 317, log(2)<7/10, log(pi)<3/2.
    # For 1<=s<=2, the logarithmic derivative of the Artin gamma/conductor
    # factor exceeds 316/2 - 3/2 - (1+2*7/10) = 154.1 > 154.
    c = Q(953,2)
    r, exclusion_d = Q(1,2800), Q(1,1150)
    assert r < exclusion_d and 2/(exclusion_d+r) > 1/exclusion_d+c

    def E(den):
        d = Q(1,den)
        return (d+d*d/(2*r))*(1/d+c)/2-154*d

    beta, beta_direct, eta = 2000, 1300, 160
    assert DISC*10**(2*eta) < 27**(2*eta) # D^(1/320)<27/10
    assert eta < beta
    m, f, direct = SCALE, SCALE, SCALE
    n = 0
    exceptions = []
    for p in primes(LIMIT):
        kind = prime_type(p)
        # The script's sign characters must agree with the Kronecker symbol
        # of the fundamental discriminant, including the dyadic exception.
        if DISC%p == 0:
            chi = 0
        else:
            assert p != 2
            legendre = pow(DISC%p, (p-1)//2, p)
            assert legendre in (1,p-1)
            chi = 1 if legendre == 1 else -1
        assert chi == {'111':1,'21':-1,'3':1,'ram-21':0}[kind]
        z = x_lower(p,beta)
        y = x_lower(p,eta)
        x = x_lower(p,beta_direct)
        m = scaled_multiply(m,zetaM_local(kind,z),False)
        f = scaled_multiply(f,F_relative(kind,y),True)
        direct = scaled_multiply(direct,inert_relative(kind,x),False)
        n += 1
        if INDEX%p == 0:
            exceptions.append(p)
    assert n == 6542 and exceptions == [2,5,7,11,13,17,19]
    assert 0 < f <= SCALE <= direct and SCALE <= m
    zetaF_upper = (1+beta) * (1+eta) * Q(27,10) * Q(f,SCALE)
    eu = exp_upper(E(beta))
    direct_l = Q(direct,SCALE)/(1+beta_direct)/exp_upper(E(beta_direct))
    lower_sq = Q(m,SCALE) / zetaF_upper / eu**2
    print(f'log D in (316,317); no completed L zeros within {r} of 1')
    print(f'(sigma=1+1/{beta}): log L(sigma)/L(1) < {E(beta)}')
    print(f'zeta_M lower at 1+1/{beta}: {m}/{SCALE}')
    print(f'L_quadratic/zeta Euler-ratio upper product at 1+1/{eta}: {f}/{SCALE}')
    print(f'direct inert-tail lower product at 1+1/{beta_direct}: {direct}/{SCALE}')
    print(f'zeta_F upper at 1+1/{beta}: {zetaF_upper}')
    scale = 10**6
    print(f'direct lower L(1) > {direct_l.numerator*scale//direct_l.denominator}/{scale}')
    a = isqrt((lower_sq.numerator*scale**2)//lower_sq.denominator)
    assert Q(a,scale)**2 <= lower_sq < Q(a+1,scale)**2
    print(f'final lower L(1) > {a}/{scale}')
    root_floor = isqrt(DISC)
    assert root_floor**2 < DISC and Q(a*root_floor,4*scale) > 0
    print(f'ordinary h*R > {a*root_floor//(4*scale)}')
    return a, scale


if __name__ == '__main__':
    run()
