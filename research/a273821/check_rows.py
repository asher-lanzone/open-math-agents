from itertools import combinations, permutations
from math import comb


def statistic(p):
    highest_minimum = 0
    for a, b, c in combinations(p, 3):
        if a < b < c:
            return None
        if a < c < b:
            highest_minimum = max(highest_minimum, a)
    return len(p) - highest_minimum


def formula(n, k):
    if n == k:
        return 2 ** (k - 1)
    m = n - k - 1
    return sum(
        2 ** (k - s) * ((s + 1) * comb(2 * m + s + 1, m) // (2 * m + s + 1))
        for s in range(2, k + 1)
    )


for n in range(1, 10):
    counts = [0] * (n + 1)
    for p in permutations(range(1, n + 1)):
        k = statistic(p)
        if k is not None:
            counts[k] += 1
    assert counts[1:] == [formula(n, k) for k in range(1, n + 1)]
    print(n, counts[1:])
