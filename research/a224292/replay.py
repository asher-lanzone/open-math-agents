from functools import cache
from itertools import combinations, permutations
from math import comb
from pathlib import Path


def counts(p):
    descending = ascending = 0
    for j, b in enumerate(p):
        left = sum(a < b for a in p[:j])
        if not left:
            continue
        tail = [c for c in p[j + 1:] if c > b]
        pairs = comb(len(tail), 2)
        if left * pairs > 1:
            return False, False
        if pairs:
            if tail[0] > tail[1]:
                descending += left
            else:
                ascending += left
        if descending + ascending > 1:
            return False, False
    return (descending, ascending) == (1, 0), (descending, ascending) == (0, 1)


def direct(p):
    desc = asc = 0
    for a, b, c, d in combinations(p, 4):
        if a < b < min(c, d):
            desc += c > d
            asc += c < d
    return (desc, asc) == (1, 0), (desc, asc) == (0, 1)


@cache
def extensions(h, n):
    if not n:
        return 1
    return 2 * extensions(h + 1, n - 1) + sum(extensions(s, n - 1) for s in range(3, h + 1))


def clean(n):
    return extensions(2, n - 1) if n else 1


def count(n):
    return sum((clean(m + 1) - 2 * clean(m)) // 2 * 2**j * extensions(3 + j, n - m - 2 - j)
               for m in range(2, n - 1) for j in range(n - m - 1))


for n in range(10):
    pairs = [counts(p) for p in permutations(range(n))]
    if n <= 7:
        assert all(direct(p) == t for p, t in zip(permutations(range(n)), pairs))
    assert sum(d for d, _ in pairs) == count(n) == sum(a for _, a in pairs)

for line in Path(__file__).with_name("b224292.txt").read_text().splitlines():
    if line.strip() and not line.startswith("#"):
        n, a = map(int, line.split())
        assert count(n) == a, n
print("Matched direct enumeration through n=9 and every term of the OEIS b-file.")
