from itertools import combinations


def score(n, p):
    result = 0
    for e in range(max(0, 2*p-2).bit_length()):
        t = 1 << e
        first = max(p-n, t-p)
        last = min(p-1, (t-2)//2)
        result += max(0, last-first+1)
    return result


def optimum(n):
    if n < 1:
        raise ValueError("n must be positive")
    if n == 1:
        return 0, 1
    left = (n+1)//2
    candidates = set()
    for h in range((2*left).bit_length(), (2*n-2).bit_length()+1):
        first = max(left, 1 << (h-2))
        last = min(n-1, (1 << (h-1))-1)
        center = (n + (1 << (h//2)) + h%2)//2
        candidates.add(max(first, min(last+1, center)))
    return max((score(n, p), p) for p in candidates)


def original(n):
    k = n.bit_length()
    a = (n+k+bool((n+k) & (1 << k)))//2
    t = 0
    while n >= (1 << (2*(t+2)+1)) - (1 << (t+2)) - 1:
        t += 1
    return a + (1 << t) - 1


def direct(n, start):
    odds = range(2*start+1, 2*(start+n)+1, 2)
    return (sum(v > 0 and v & (v-1) == 0 for x, y in combinations(odds, 2)
                for v in (x+y,)), sum(x > 0 for x in odds))


if __name__ == "__main__":
    for n in range(1, 41):
        assert optimum(n) == max(direct(n, u) for u in range(-n, n+1))
    for n in range(1, 1001):
        assert optimum(n) == max((score(n, p), p) for p in range(1, n+1))
    assert next(n for n in range(1, 1001) if original(n) != optimum(n)[1]) == 57
    for k in range(4, 101):
        n = 4**k
        assert optimum(n)[1] == n//2 + 2**(k-1)
        assert optimum(n)[1] - original(n) == 2**(k-2)-k+1
    print("First mismatch: n=57, prediction 32, optimum", optimum(57))
    print("Length 256: prediction", original(256), "optimum", optimum(256))
