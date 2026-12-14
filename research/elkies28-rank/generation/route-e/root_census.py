import json, sys, time
from collections import Counter
sys.dont_write_bytecode = True
HERE = "research/elkies28-rank/generation/route-e"
c = {}
text = open("proof/K28Cubic.lean", encoding="utf-8").read()
import re
for name in ("cubA","cubC","Dfield","c1"):
    m = re.search(rf"\bdef {name} : ℤ :=\s*(-?\d+)", text); c[name]=int(m[1])
A,C,D,c1 = c["cubA"], c["cubC"], c["Dfield"], c["c1"]
N = 501264
sieve = bytearray([1])*N; sieve[0:2]=b"\x00\x00"
for i in range(2,int(N**0.5)+1):
    if sieve[i]: sieve[i*i:N:i]=bytearray(len(sieve[i*i:N:i]))
primes=[i for i in range(N) if sieve[i]]
print("primes",len(primes))
bad = {2,5,7,11,13,17,19}
# cubic poly mod p ops as tuples length 3 [c0,c1,c2], modulus x^3 + A x + C
def mulmod(u,v,p,Ap,Cp):
    # u,v len 3 low->high; product deg<=4; reduce x^3=-Ap*x-Cp
    r=[0]*5
    for i in range(3):
        ui=u[i]
        if ui:
            for j in range(3):
                r[i+j]=(r[i+j]+ui*v[j])%p
    # reduce deg 4: x^4 = x*x^3 = -Ap x^2 - Cp x
    # reduce deg 3: x^3 = -Ap x - Cp
    for d in (4,3):
        cd=r[d]%p
        if cd:
            # x^d = x^(d-3) * (-Ap x - Cp)
            if d==4:
                r[2]=(r[2]-Ap*cd)%p
                r[1]=(r[1]-Cp*cd)%p
            else:
                r[1]=(r[1]-Ap*cd)%p
                r[0]=(r[0]-Cp*cd)%p
            r[d]=0
    return (r[0]%p,r[1]%p,r[2]%p)
def powmod_x(e,p,Ap,Cp):
    res=(1,0,0); base=(0,1,0)
    while e:
        if e&1: res=mulmod(res,base,p,Ap,Cp)
        e>>=1
        if e: base=mulmod(base,base,p,Ap,Cp)
    return res
def leg(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1
def roots(p,Ap,Cp):
    # gcd(h, x^p - x)
    xp=powmod_x(p,p,Ap,Cp)
    rp=((xp[0]-0)%p,(xp[1]-1)%p,xp[2])  # x^p - x
    # gcd of h=[Cp,Ap,0,1] and rp (as tuple possibly deg<3)
    # use list ops
    def trim(a):
        while a and a[-1]%p==0: a.pop()
        return a
    a=trim([Cp%p,Ap%p,0,1]); b=trim([rp[0],rp[1],rp[2]])
    def pmod(a,b):
        a=a[:]
        inv=pow(b[-1],p-2,p)
        while len(a)>=len(b) and a:
            d=len(a)-len(b); c=a[-1]*inv%p
            for i in range(len(b)): a[d+i]=(a[d+i]-c*b[i])%p
            trim(a)
        return a
    while b:
        a,b=b,pmod(a,b)
    inv=pow(a[-1],p-2,p); g=[x*inv%p for x in a]
    d=len(g)-1
    if d==0: return []
    if d==1: return [(-g[0])%p]
    if d==2:
        b0=g[1]; c0=g[0]; disc=(b0*b0-4*c0)%p
        if leg(disc,p)!=1: return []
        r=pow(disc,(p+1)//4,p) if p%4==3 else None
        if r is None:
            # tonelli
            q,s=p-1,0
            while q%2==0: q//=2; s+=1
            z=2
            while leg(z,p)!=-1: z+=1
            m,cc,t,rr=s,pow(z,q,p),pow(disc,q,p),pow(disc,(q+1)//2,p)
            while t!=1:
                i,tt=0,t
                while tt!=1: tt=tt*tt%p; i+=1
                b=pow(cc,1<<(m-i-1),p); m,cc,t,rr=i,b*b%p,t*b*b%p,rr*b%p
            r=rr
        inv2=pow(2,p-2,p)
        return sorted({((-b0+r)*inv2)%p, ((-b0-r)*inv2)%p})
    return None
import coverage_probe as cp
hist=Counter(); anomalies=[]; start=time.time()
for idx,p in enumerate(primes):
    if p in bad: continue
    Ap=A%p; Cp=C%p
    disc=(-4*pow(Ap,3,p)-27*pow(Cp,2,p))%p
    if disc==0:
        anomalies.append((p,"disc0")); continue
    if leg(disc,p)==-1:
        rs=roots(p,Ap,Cp)
    else:
        xp=powmod_x(p,p,Ap,Cp); rp=((xp[0])%p,(xp[1]-1)%p,xp[2])
        def trim2(a):
            while a and a[-1]%p==0: a.pop()
            return a
        a=trim2([Cp%p,Ap%p,0,1]); b=trim2([rp[0],rp[1],rp[2]])
        def pmod2(a,b):
            a=a[:]; inv=pow(b[-1],p-2,p)
            while len(a)>=len(b) and a:
                d=len(a)-len(b); c=a[-1]*inv%p
                for i in range(len(b)): a[d+i]=(a[d+i]-c*b[i])%p
                trim2(a)
            return a
        while b: a,b=b,pmod2(a,b)
        g=[x*pow(a[-1],p-2,p)%p for x in a]
        rs=[] if len(g)==1 else cp.roots_of_poly(g,p)
    n=len(rs)
    hist[n]+=1
    ls=leg(disc,p)
    if (n==1) != (ls==-1):
        anomalies.append((p,n,ls))
    if idx%5000==0: print(idx,p,n,round(time.time()-start,1), flush=True)
print("hist",dict(hist),"anomalies",len(anomalies),anomalies[:10],"time",round(time.time()-start,1))
json.dump({"hist":dict(hist),"anomalies":anomalies[:20],"bad":sorted(bad)}, open(HERE+"/root_census.json","w"))
