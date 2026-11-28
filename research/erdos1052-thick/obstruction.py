from fractions import Fraction
from math import isqrt, prod

def prime(q):
    return q > 1 and all(q % d for d in range(2, isqrt(q) + 1))


P = (3, 5, 7, 19, 31, 223, 607)
w, z = S = (10007, 7340033)
missing = 13631489
a0 = 1835008
assert all(prime(q) for q in (*S, *P, missing))
assert z % 3 == 2 and a0 == 7 * 262144
assert all(q % 3 != 2 or q < 128 for q in P)
assert pow(2, a0, z) == z - 1
assert pow(2, 262144, missing) == missing - 1
assert missing not in (*P, *S)
Y = prod(1 + Fraction(5, q) for q in S)
U = prod(Fraction(q+1, q-4) for q in S)
assert Y > Fraction(5001, 5000) and U <= Fraction(2101, 2097)
print(f"For a={a0}*(2j+1), n=2^a*prod({P})*({w}*{z})^2.")
print(f"S={S}, Y={Y}, admissibility product={U}.")
print(f"{missing} divides 2^a+1 but not n.")
