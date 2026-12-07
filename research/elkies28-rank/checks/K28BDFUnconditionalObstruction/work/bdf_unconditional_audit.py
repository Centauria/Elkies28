"""Interval audit of BDF Corollary 5.2 for K28 at T=200440.

Sources: KSW arXiv:1606.07178v1 p.8 (polynomial), and BDF author
OnBach.pdf pp.11-12 (unconditional criterion and constants). No class group routine is used.
Exact modular arithmetic enumerates ideal norms; mpmath.iv controls rounding.
"""
import math
import sympy as sp
import mpmath as mp

T = 200440
D = 306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184
COEFF = (64023127168000,10309553525987840512490787747,-3858878002265332645698861066081585182608,-69043295714402138353376748510210837676894689434302674)

# Cubic residue arithmetic x^3 + c0*x^2 + c1*x + c2, low-to-high vectors.
def mul3(a,b,coeff,p):
    t=[0]*5
    for i in range(3):
        for j in range(3):
            t[i+j]=(t[i+j]+a[i]*b[j])%p
    for k in (4,3):
        q=t[k]%p; t[k]=0
        t[k-1]=(t[k-1]-q*coeff[0])%p
        t[k-2]=(t[k-2]-q*coeff[1])%p
        t[k-3]=(t[k-3]-q*coeff[2])%p
    return t[:3]

def pow_x(ep, coeff, p):
    r=[1,0,0]; b=[0,1,0]
    while ep:
        if ep&1:r=mul3(r,b,coeff,p)
        ep//=2
        if ep:b=mul3(b,b,coeff,p)
    return r

def divmod_poly(a,b,p):
    a=[z%p for z in a]; b=[z%p for z in b]
    while len(a)>1 and a[0]==0:a.pop(0)
    while len(b)>1 and b[0]==0:b.pop(0)
    while len(a)>=len(b) and not(len(a)==1 and a[0]==0):
        q=a[0]*pow(b[0],-1,p)%p; shift=len(a)-len(b)
        if q:
            for j in range(1,len(b)):
                a[j]=(a[j]-q*b[j])%p
        a[0]=0
        while len(a)>1 and a[0]==0:a.pop(0)
    return a

def gcd_poly(a,b,p):
    while not(len(b)==1 and b[0]==0):
        a,b=b,divmod_poly(a,b,p)
    while len(a)>1 and a[0]==0:a.pop(0)
    if len(a)==1:return 0
    return len(a)-1

def root_count_monic(c3,c2,c1,c0,p):
    inv=pow(c3,-1,p)
    aa=(c2*inv)%p; bb=(c1*inv)%p; cc=(c0*inv)%p
    coeff=(aa,bb,cc)
    z=pow_x(p,coeff,p)
    if z == [0,1,0]: return 3
    rem=[z[2],(z[1]-1)%p,z[0]]
    return gcd_poly([1,aa,bb,cc],rem,p)

def norm_list(upto):
    out=[]
    # At 17,19,48463, v_p(D)=1: one tame e=2 and one unramified f=1 prime.
    # At 2, v_2(D)=3: one wild e=2 and one unramified f=1 prime.
    # The other exceptional lead-coefficient primes don't divide D, so their
    # listed unramified types follow from their modular factorization.
    special={5:[5,5,5],7:[7,49],11:[11,121],13:[13,169],
             2:[2,2],17:[17,17],19:[19,19],48463:[48463,48463]}
    for p in (q for q in range(2, upto+1) if primes[q]):
        if p in special:
            out.extend(special[p]); continue
        assert D%p != 0, p
        assert COEFF[0]%p != 0, p
        r=root_count_monic(*(c%p for c in COEFF),p)
        if r==3:out.extend([p,p,p])
        elif r==1:out.extend([p,p*p])
        elif r==0:out.append(p**3)
        else:raise AssertionError((p,r))
    return out

# Confirm the ramified-discriminant valuations used above, as integers.
for p,e in [(2,3),(17,1),(19,1),(48463,1)]:
    q=D; v=0
    while q%p==0: v+=1; q//=p
    assert v==e,(p,v,e)

primes=bytearray(b"\x01")*(T+1)
primes[:2]=b"\x00\x00"
for q in range(2, math.isqrt(T)+1):
    if primes[q]: primes[q*q:T+1:q]=b"\x00"*(((T-q*q)//q)+1)
norm_list(10000)  # fail fast before the real calculation
norms=norm_list(T)
mp.iv.prec=200; iv=mp.iv
logT=iv.log(T); pi=iv.pi; n=r1=3
gamma=iv.mpf(['0.577215664901532860606512090082402430',
              '0.577215664901532860606512090082402432'])
# Cor 5.2: h1=pi^2/4, h2=log 4.
h1=pi**2/4; h2=iv.log(4)
A=n*h1+r1*h2
prime_sum=iv.mpf(0)
count=0
for N0 in norms:
    N=iv.mpf(N0); lnN=iv.log(N); q0=N0; q=N
    while q0<T:
        prime_sum+=4*lnN/(1+q)*(1-iv.log(q)/logT)
        count+=1; q0*=N0; q*=N
S=prime_sum-A/logT
DK=iv.log(D)-n*(gamma+iv.log(4*pi))-r1
R=S-DK
upper=4*n*(logT+1)  # New.vonMangoldtK_le_finrank_mul_vonMangoldt + sum_vonMangoldt_div_le
print('summands:',count)
print('unconditional prime sum =',prime_sum)
print('archimedean correction A/log T =',A/logT)
print('S_uncond(200440) =',S)
print('D_uncond(K) =',DK)
print('S_uncond(200440)-D_uncond(K) =',R)
print('interval upper endpoint negative:',R.b<0)
print('universal elementary upper 12*(log T + 1) =',upper)
print('universal upper minus D_uncond =',upper-DK)
print('universal upper certainly below D_uncond:',(upper-DK).b<0)
assert R.b<0
assert (upper-DK).b<0
