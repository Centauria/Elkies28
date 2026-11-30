"""Count affine points of elkies28 modulo small primes, plus infinity.

No packages used. Two independent loops verify the result: the original
Weierstrass equation and the completed-square form of the same equation.
"""
A4 = -20067762415575526585033208209338542750930230312178956502
A6 = 34481611795030556467032985690390720374855944359319180361266008296291939448732243429
DISCRIMINANT = (
    2**15 * 3**6 * 5**6 * 7**4 * 11**2 * 13**4 * 17**5 * 19**3
    * 48463 * 20650099 * 315574902691581877528345013999136728634663121
    * 376018840263193489397987439236873583997122096511452343225772113000611087671413
)


def counts(p):
    direct = 1
    completed = 1
    for x in range(p):
        rhs = (x**3 - x*x + A4*x + A6) % p
        q = (4*x**3 - 3*x*x + (4*A4+2)*x + (4*A6+1)) % p
        for y in range(p):
            direct += (y*y + x*y + y - rhs) % p == 0
            completed += ((2*y+x+1)**2 - q) % p == 0
    return direct, completed


if __name__ == "__main__":
    for prime in (23, 29, 31, 37, 41, 43, 47):
        assert DISCRIMINANT % prime != 0, "not a good prime"
        direct, completed = counts(prime)
        assert direct == completed
        print(prime, direct)
