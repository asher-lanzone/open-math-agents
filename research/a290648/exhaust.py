from functools import cache
from math import isqrt
from sys import argv


@cache
def vs(f):
    x, y, d = f
    return ((x+1, y), (x, y+1), (x+d, y+d))


@cache
def near(f):
    x, y, d = f
    s = 2*d-1
    return ((x, y, 1-d), (x+s, y, 1-d), (x, y+s, 1-d))


@cache
def star(v):
    x, y = v
    return {(x, y, 0), (x-1, y, 0), (x, y-1, 0),
            (x-1, y-1, 1), (x-1, y, 1), (x, y-1, 1)}


def translated(s):
    x = min(i for i, j, d in s)
    y = min(j for i, j, d in s)
    return frozenset((i-x, j-y, d) for i, j, d in s)


def perimeter(n):
    m = isqrt(6*n-1)+1
    return m+((m-n) % 2)


def predicted(n):
    p = perimeter(n)
    return 2*p + 6 - (perimeter(n+1) < p)


def test(limit):
    current = {frozenset({(0, 0, d)}) for d in (0, 1)}
    print("area fixed_polyiamonds min_edge_perimeter min_layer formula")
    for n in range(1, limit+1):
        next_shapes = set()
        edge_min, layer_min = 3*n, 12*n
        for s in current:
            v = {p for t in s for p in vs(t)}
            layer = len(set().union(*(star(p) for p in v)) - s)
            border = [u for t in s for u in near(t) if u not in s]
            p = len(border)
            projs = list(zip(*((x, y, x+y) for x, y in v)))
            w = sum(max(a)-min(a) for a in projs)
            assert 2*w+6+(p>w) <= layer <= 2*p+6, (s, layer, p, w)
            edge_min = min(p, edge_min)
            layer_min = min(layer, layer_min)
            if n < limit:
                next_shapes.update(translated(s | {u}) for u in set(border))
        print(n, len(current), edge_min, layer_min, predicted(n), flush=True)
        assert (edge_min, layer_min) == (perimeter(n), predicted(n))
        if n == 5:
            assert layer_min != 2*edge_min+6
        current = next_shapes


if __name__ == "__main__":
    test(int(argv[1]) if len(argv)>1 else 12)
