from functools import cache
from math import comb

order = 20
one = (1,) + (0,) * order
zero = (0,) * (order + 1)


def add(a, b, sign=1):
    return tuple(x + sign * y for x, y in zip(a, b))


def mul(a, b):
    return tuple(sum(a[i] * b[n-i] for i in range(n+1)) for n in range(order+1))


def inv(a):
    assert a[0] == 1
    b = [1]
    for n in range(1, order + 1):
        b.append(-sum(a[i] * b[n-i] for i in range(1, n+1)))
    return tuple(b)


@cache
def power(e):
    if e == 0:
        return one
    if e == 1:
        return tuple(0 if i % 2 == 0 else comb(i-1, (i-1)//2) // ((i+1)//2)
                     for i in range(order+1))
    return mul(power(e//2), power(e-e//2))


def series():
    alpha = mul(add(one, power(2), -1), add(one, power(2), -1))
    g = zero
    for i in range(order, -1, -1):
        d = (add(add(one, power(2), -1), power(1), -1) if i == 0
             else add(alpha, mul(power(2*i+1), add(one, power(2))), -1))
        g = inv(add(d, mul(power(4*i+6), g), -1))
    return mul(add(one, power(4), -1), g)


def involutions(n):
    p = [-1] * n

    def complete():
        try:
            i = p.index(-1)
        except ValueError:
            yield tuple(p)
            return
        for j in range(i, n):
            if p[j] == -1:
                p[i], p[j] = j, i
                yield from complete()
                p[i] = p[j] = -1

    yield from complete()


def avoids(p):
    return all(sum(low < middle < high for middle in p[i+1:j]) < 2
               for i, high in enumerate(p) for j, low in enumerate(p[i+3:], start=i+3))


values = series()
for n in range(11):
    actual = sum(avoids(p) for p in involutions(n))
    assert actual == values[n], (n, actual, values[n])
print("Continued-fraction coefficients and direct involution counts, n=0..10:", values[:11])
