from fractions import Fraction


def minimum(n):
    lo, hi = Fraction(1, 2*n), Fraction(1, 2)
    cuts = {lo, hi}
    for i in range(1, n+1):
        cuts.update(t for j in range(1, i+1, 2) if lo < (t := Fraction(j, 2*i)) < hi)
    cuts = sorted(cuts)
    norm = sum(i*i for i in range(1, n+1))
    values = []
    for left, right in zip(cuts, cuts[1:]):
        middle = (left+right)/2
        z = [int(i*middle+hi) for i in range(1, n+1)]
        best = Fraction(sum(i*j for i, j in enumerate(z, 1)), norm)
        t = min(right, max(left, best))
        values.append((sum((i*t-j)**2 for i, j in enumerate(z, 1)), t))
    return min(values)


if __name__ == "__main__":
    values = ["57/77", "203/253", "288/325", "776/819", "207/203"]
    for n, expected in enumerate(values, 10):
        distance, t = minimum(n)
        assert distance == Fraction(expected)
        print(n, distance, t)
