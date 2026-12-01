import math
import sympy as sp
from mpmath import iv

D = 306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184
COEFF = (64023127168000,10309553525987840512490787747,-3858878002265332645698861066081585182608,-69043295714402138353376748510210837676894689434302674)
NMAX = 200440

def mul3(a,b,coeff,p):
    """multiply degree<3 residues modulo x^3+coeff[0]x^2+coeff[1]x+coeff[2]"""
    t=[0]*5
    for i in range(3):
        for j in range(3):
            t[i+j]=(t[i+j]+a[i]*b[j])%p
    for k in (4,3):
        q=t[k]%p
        t[k]=0
        if k-1>=0:t[k-1]=(t[k-1]-q*coeff[0])%p
        if k-2>=0:t[k-2]=(t[k-2]-q*coeff[1])%p
        t[k-3]=(t[k-3]-q*coeff[2])%p
    return t[:3]

def mod3(a, coeff, p):
    # generic long division if needed; inputs deg <=3
    t=list(a)
    if len(t)>=4:
        q=t[3]%p
        t[3]=0
        t[2]=(t[2]-q*coeff[0])%p
        t[1]=(t[1]-q*coeff[1])%p
        t[0]=(t[0]-q*coeff[2])%p
    return t[:3]+[0]*(3-len(t))

def pow_x(ep, coeff, p):
    # x^ep modulo monic cubic
    r=[1,0,0]; b=[0,1,0]
    while ep:
        if ep&1:r=mul3(r,b,coeff,p)
        ep//=2
        if ep:b=mul3(b,b,coeff,p)
    return r

def divmod_poly(a,b,p):
    # lists high-to-low, b monic, return remainder high-to-low
    a=[z%p for z in a]
    b=[z%p for z in b]
    while len(a)>1 and a[0]==0:a.pop(0)
    while len(b)>1 and b[0]==0:b.pop(0)
    db=len(b)-1
    while len(a)>=len(b) and not(len(a)==1 and a[0]==0):
        q=a[0]*pow(b[0],-1,p)%p
        shift=len(a)-len(b)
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
    # c3 nonzero modulo p, normalize into high-to-low monic cubic
    inv=pow(c3,-1,p)
    aa=(c2*inv)%p;bb=(c1*inv)%p;cc=(c0*inv)%p
    coeff=(aa,bb,cc)
    z=pow_x(p,coeff,p) # low-to-high residue of x^p modulo f
    if z == [0,1,0]:
        return 3  # x^p-x is zero modulo f
    rem=[z[2],(z[1]-1)%p,z[0]] # (x^p-x) mod f, high-to-low
    return gcd_poly([1,aa,bb,cc],rem,p)

def norm_list(upto):
    out=[]
    special={5:[5,5,5],7:[7,49],11:[11,121],13:[13,169],
             2:[2,2],17:[17,17],19:[19,19],48463:[48463,48463]}
    for p in sp.primerange(2,upto+1):
        if p in special:
            out.extend(special[p])
            continue
        assert D%p != 0, p
        assert COEFF[0]%p != 0, p
        r=root_count_monic(*(c%p for c in COEFF),p)
        if r==3:out.extend([p,p,p])
        elif r==1:out.extend([p,p*p])
        elif r==0:out.append(p**3)
        else:raise AssertionError((p,r))
    return out


# Exact integer splitting list, followed by interval-enclosed evaluation.
norms=norm_list(NMAX)
terms=[]
for N in norms:
    q=N
    while q<NMAX:
        terms.append((N,q))
        q*=N
terms.sort(key=lambda z:z[1])
assert len(norms)==33053
assert sum(N<=200440 for N in norms)==18106
assert len(terms)==18300
print('prime ideals over rational primes <=NMAX:',len(norms))
print('prime ideals of norm <=200440:',sum(N<=200440 for N in norms))
print('BDF summands q<NMAX:',len(terms))
iv.dps=70
Dint=iv.mpf(D)
DK=iv.log(Dint)-3*(iv.euler+iv.log(8*iv.pi))-3*iv.pi/2
print('D(K28) interval:',DK)

def S_interval(T):
    lt=iv.log(T)
    total=-(3*iv.pi**2/2+12*iv.catalan)/lt
    lnT=iv.log(T)
    for N,q in terms:
        if q>=T:break
        total+=2*iv.log(N)/iv.sqrt(q)*(1-iv.log(q)/lnT)
    return total

for T in (200438,200439,200440):
    delta=S_interval(T)-DK
    print('T=',T,'S(T)-D(K28) interval=',delta)
    assert delta.a>0, ('lower endpoint not positive',T,delta)
    print('CERTIFIED LOWER ENDPOINT POSITIVE; lower endpoint =',delta.a)
