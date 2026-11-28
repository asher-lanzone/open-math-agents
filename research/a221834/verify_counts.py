from itertools import product


def composition(word):
    parts = [1]
    for cut in word:
        if cut:
            parts.append(1)
        else:
            parts[-1] += 1
    return parts


def column(k, degree):
    coeff = [1] + [0] * degree
    for _ in range(k - 1):
        coeff = [sum(coeff[max(0, i - k + 1):i + 1]) for i in range(degree + 1)]
    return coeff[degree]


def a(n):
    return sum(column(k, n - k) for k in range(1, n + 1))


print('n   a(n)  frozen  a(n+1) excess')
for n in range(1, 17):
    parts = [composition(word) for word in product((0, 1), repeat=n - 1)]
    frozen = sum(p.count(1) != 1 or p[-1] == 1 for p in parts)
    too_large = [sum(x > len(p) + 1 for x in p) for p in parts]
    excess = sum(max(0, t - 1) for t in too_large)
    assert a(n + 1) == too_large.count(0) == frozen + excess
    assert (excess == 0) == (n < 8)
    print(f'{n:2d} {a(n):6d} {frozen:7d} {a(n+1):7d} {excess:5d}')
