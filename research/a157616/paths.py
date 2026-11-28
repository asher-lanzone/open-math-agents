from itertools import pairwise


def odd(k):
    p = [(0, 0), (1, 0), (1, 1)]
    for r in range(k):
        d = 1 if r % 2 == 0 else -1
        for _ in range(k - 1):
            x, y = p[-1]
            p.extend([(x + d, y), (x + d, y - 1), (x + 2*d, y - 1), (x + 2*d, y)])
        x, y = p[-1]
        p.extend([(x + d, y), (x + d, y + 1), (x, y + 1)])
        if r + 1 < k:
            p.append((x, y + 2))
    return p


def even(n):
    if n == 2:
        return [(1, 0), (1, 1), (0, 1), (0, 0)]
    p = []
    for x in range(n - 1, 0, -1):
        s = (x + 1) % 2
        p.extend([(x, s), (x, 1-s)])
    p.append((0, 1))
    for y in range(2, n - 1):
        s = y % 2
        p.extend([(s, y), (1-s, y)])
    p.append((1, n - 1))
    p.extend((n-1-x, n-1-y) for x, y in even(n-2))
    return p


def check(n, p):
    assert all(i in (0,n-1) for i in p[0]), "first vertex is not a corner"
    assert len(set(p)) == len(p), "repeated vertex"
    assert all(0 <= x < n and 0 <= y < n for x, y in p), "out of board"
    dirs = [(abs(a-x), abs(b-y)) for (a,b), (x,y) in pairwise(p)]
    assert all(s in {(1,0), (0,1)} for s in dirs), "not a unit step"
    assert all(a != b for a,b in pairwise(dirs)), "axes did not alternate"
    assert len(p) == (1 if n == 1 else n*n-n+2 if n % 2 == 0 else n*n-2*n+3)


if __name__ == "__main__":
    for n in range(1, 101):
        check(n, [(0,0)] if n == 1 else odd(n//2) if n % 2 else even(n))
    print("Validated both vertex constructions for every n from 1 through 100.")
