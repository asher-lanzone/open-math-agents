"""Enumerate actual chord intersections, using exact cyclotomic coordinates."""

from functools import cache


def quotient(a, b):
    a = a[:]
    result = [0] * (len(a) - len(b) + 1)
    for i in reversed(range(len(result))):
        result[i] = a[i + len(b) - 1]
        for j, value in enumerate(b):
            a[i + j] -= result[i] * value
    assert not any(a)
    return result


@cache
def cyclotomic(n):
    poly = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d == 0:
            poly = quotient(poly, cyclotomic(d))
    return poly


def twice_cosines(period):
    poly = cyclotomic(period)
    power = [1] + [0] * (len(poly) - 2)
    powers = []
    for _ in range(period):
        powers.append(power)
        high = power[-1]
        power = [a - high*b for a, b in zip([0] + power[:-1], poly)]
    assert power == powers[0]
    return [tuple(a+b for a, b in zip(powers[i], powers[-i])) for i in range(period)]


def intersects(first, second, period):
    a, b = first
    p, q = second
    if a in second or b in second:
        return True
    arc = (b - a) % period
    return ((p - a) % period < arc) != ((q - a) % period < arc)


def family(n, g, cosines):
    period = 6*n
    sizes = list(range(2 - g, 3*n, 2))
    roots = [cosines[i] for i in sizes]
    index = {root: i for i, root in enumerate(roots)}
    chords = [
        [((center - i) % period, (center + i) % period) for i in sizes]
        for center in [g, g + 2*n, g + 4*n]
    ]
    masks = [
        [sum(1 << k for k, c in enumerate(chords[2]) if intersects(first, c, period))
         for first in group]
        for group in chords[:2]
    ]
    count = 0
    for i, first in enumerate(chords[0]):
        for j, second in enumerate(chords[1]):
            if not intersects(first, second, period):
                continue
            thirds = masks[0][i] & masks[1][j]
            count += thirds.bit_count()
            needed = tuple(-a-b for a, b in zip(roots[i], roots[j]))
            k = index.get(needed)
            if k is not None and (thirds >> k) & 1:
                count -= 1
    return count


def exact(n):
    cosines = twice_cosines(6*n)
    if n % 2:
        return n * family(n, 0, cosines)
    return n // 2 * sum(family(n, g, cosines) for g in (0, 1))


if __name__ == "__main__":
    for n in [*range(1, 21), 101, 102, 110]:
        observed = exact(n)
        if n % 2:
            formula = n * ((n + 1)**3 // 2 - 3*n)
        else:
            formula = n // 2 * ((n + 1)**3 - 9*n + 5 - 12*(n % 5 == 0))
        assert observed == formula, (n, observed, formula)
        print(n, observed)
