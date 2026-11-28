from itertools import permutations, product
from math import factorial


def twice_area(points):
    points = sorted(set(points))

    def chain(ordered):
        stack = []
        for x, y in ordered:
            while len(stack) >= 2:
                (a, b), (c, d) = stack[-2:]
                if (c-a)*(y-b) - (d-b)*(x-a) > 0:
                    break
                stack.pop()
            stack.append((x, y))
        return stack[:-1]

    hull = chain(points) + chain(reversed(points))
    return sum(x*v-y*u for (x, y), (u, v) in zip(hull, hull[1:]+hull[:1]))


assert twice_area([(0, 0), (2, 0), (0, 3)]) == 6
for n in range(1, 9):
    best = -1
    count = 0
    best_relaxed = -1
    for p in permutations(range(1, n+1)):
        plot = list(enumerate(p, start=1))
        area = twice_area(plot)
        if area > best:
            best, count = area, 0
        count += area == best
        if n >= 4:
            relaxed = twice_area(plot + list(product((2, n-1), repeat=2)))
            best_relaxed = max(best_relaxed, relaxed)
            boundary = {(x, y) for x, y in plot if x in (1,n) or y in (1,n)}
            assert area <= relaxed <= 2*(n-2)**2 + len(boundary)-2
            witness = (p[0], p[1], p[-2], p[-1]) in (
                (2, n, 1, n-1), (n-1, 1, n, 2))
            assert (area == 2*(n-2)**2 + 2) == witness
    if n < 4:
        assert best == (0, 0, 3)[n-1]
    else:
        assert best == best_relaxed == 2*(n-2)**2 + 2
        assert count == 2*factorial(n-4)
    print(f"n={n} max_2area={best} optimizers={count} relaxed={best_relaxed if n>=4 else 'n/a'}")
