from math import isqrt


def prime(q):
    return q >= 2 and all(q % d for d in range(2, isqrt(q) + 1))


def odd_parts(p):
    primes = [q for q in range(3, p + 1, 2) if prime(q)]

    def visit(u, denominator, start):
        yield u
        for i in range(start, len(primes)):
            q = primes[i]
            if u * q > p * denominator:
                break
            yield from visit(u * q, 2 * denominator, i)

    return list(visit(1, 1, 0))


if __name__ == "__main__":
    for p, expected in [(41, 49), (43, 54), (47, 61)]:
        parts = odd_parts(p)
        assert len(parts) == len(set(parts)) == expected
        x = (expected + 1) // 2 - 1
        cubes = [v for v in range(p) if pow(v, 3, p) == 15]
        assert bool(cubes) != (expected % 2 == 0)
        print(p, expected, x, p << x, cubes)
