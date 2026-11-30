# Exact (GRH-free, height-free, class-group-free) certificate that the 28 published
# rational points on the Elkies curve elkies28 are Z-linearly independent.
#
#   sage -q certificate.sage        (SageMath 10.8, ~30 s)
#
# Writes certificate.txt with the 28 x 28 F_2 matrix and aborts if the rank is not 28.
from sage.all import *

A4 = -20067762415575526585033208209338542750930230312178956502
A6 = 34481611795030556467032985690390720374855944359319180361266008296291939448732243429
E = EllipticCurve([1, -1, 1, A4, A6])          # elkies28 from the pinned FormalConjectures file

PTS = [
(-2124150091254381073292137463, 259854492051899599030515511070780628911531),
(2334509866034701756884754537, 18872004195494469180868316552803627931531),
(-1671736054062369063879038663, 251709377261144287808506947241319126049131),
(2139130260139156666492982137, 36639509171439729202421459692941297527531),
(1534706764467120723885477337, 85429585346017694289021032862781072799531),
(-2731079487875677033341575063, 262521815484332191641284072623902143387531),
(2775726266844571649705458537, 12845755474014060248869487699082640369931),
(1494385729327188957541833817, 88486605527733405986116494514049233411451),
(1868438228620887358509065257, 59237403214437708712725140393059358589131),
(2008945108825743774866542537, 47690677880125552882151750781541424711531),
(2348360540918025169651632937, 17492930006200557857340332476448804363531),
(-1472084007090481174470008663, 246643450653503714199947441549759798469131),
(2924128607708061213363288937, 28350264431488878501488356474767375899531),
(5374993891066061893293934537, 286188908427263386451175031916479893731531),
(1709690768233354523334008557, 71898834974686089466159700529215980921631),
(2450954011353593144072595187, 4445228173532634357049262550610714736531),
(2969254709273559167464674937, 32766893075366270801333682543160469687531),
(2711914934941692601332882937, 2068436612778381698650413981506590613531),
(20078586077996854528778328937, 2779608541137806604656051725624624030091531),
(2158082450240734774317810697, 34994373401964026809969662241800901254731),
(2004645458247059022403224937, 48049329780704645522439866999888475467531),
(2975749450947996264947091337, 33398989826075322320208934410104857869131),
(-2102490467686285150147347863, 259576391459875789571677393171687203227531),
(311583179915063034902194537, 168104385229980603540109472915660153473931),
(2773931008341865231443771817, 12632162834649921002414116273769275813451),
(2156581188143768409363461387, 35125092964022908897004150516375178087331),
(3866330499872412508815659137, 121197755655944226293036926715025847322531),
(2230868289773576023778678737, 28558760030597485663387020600768640028531)]
P = [E(x, y) for x, y in PTS]

# bad primes of the given (non-minimal at 2,17,19) model: we only use other primes
BAD = {2, 3, 5, 7, 11, 13, 17, 19, 48463, 20650099}
S = [29, 31, 41, 43, 47, 59, 67, 71, 83, 89, 101, 103, 107, 109, 131, 137, 139, 157, 163,
     181, 197, 211, 227]        # good primes, found by greedy search; see certificate.txt
assert not (set(S) & BAD)
DELTA = E.discriminant()
assert all(DELTA % p != 0 for p in S), "need good reduction at every prime used"

# E[2](Q) = O: the 2-division cubic 4x^3 + b2 x^2 + 2 b4 x + b6 has no rational root
# (irreducible modulo 23, checked below).
R = PolynomialRing(GF(23), 'x'); x = R.gen()
b2, b4, b6 = A4*0 - 3, 2*A4 + 1, 1 + 4*A6
div2 = R([b6 % 23, (2*b4) % 23, b2 % 23, 4])
assert div2.is_irreducible(), "rational 2-torsion?"

def two_quotient(Ep):
    """F_2-basis of E(F_p)/2E(F_p) and coordinates of every point, by coset enumeration."""
    els = list(Ep)
    idx = {Q: i for i, Q in enumerate(els)}
    twoE = set(2*Q for Q in els)
    rep = {Q: min(idx[Q + H] for H in twoE) for Q in els}
    span = {rep[Ep(0)]: ()}
    k = 0
    for Q in els:
        c = rep[Q]
        if c in span:
            continue
        new = {s: v + (0,) for s, v in span.items()}
        for s, v in span.items():
            new[rep[els[s] + Q]] = v + (1,)
        span = new
        k += 1
    return k, {Q: span[rep[Q]] for Q in els}

cols, lines = [], []
for p in S:
    Ep = E.change_ring(GF(p))
    k, cls = two_quotient(Ep)
    vec = {i: cls[Ep(P[i])] for i in range(28)}
    for t in range(k):
        cols.append((p, t, tuple(vec[i][t] for i in range(28))))
    lines.append("p=%d  #E(F_p)=%d  dim E(F_p)/2E(F_p)=%d" % (p, Ep.cardinality(), k))

M = matrix(GF(2), 28, len(cols), lambda i, j: cols[j][2][i])
with open('certificate.txt', 'w') as f:
    f.write("Elkies curve elkies28: independence certificate for the 28 published points\n")
    f.write("method: their classes in E(Q)/2E(Q) have F_2-independent images in the product\n")
    f.write("of E(F_p)/2E(F_p) over the good primes below; a nonzero relation mod 2 would\n")
    f.write("map to a nontrivial F_2-relation there, and E[2](Q)=O upgrades mod-2\n")
    f.write("independence of the points to Z-independence.\n\n")
    f.write("\n".join(lines) + "\n\n")
    f.write("columns (prime, index in E(F_p)/2E(F_p)) and their 28-bit vectors, 1 = i-th point:\n")
    for (p, t, c) in cols:
        f.write("  p=%3d  t=%d  %s\n" % (p, t, ''.join(str(b) for b in c)))
    f.write("\n28 x %d matrix over F_2 has rank %d\n" % (len(cols), M.rank()))

print("\n".join(lines))
print("total F_2 dimension:", M.ncols(), " rank of the 28 class vectors:", M.rank())
assert M.rank() == 28, "certificate failed"
print("CERTIFICATE OK: 28 points are Z-linearly independent, so rank(E(Q)) >= 28")
