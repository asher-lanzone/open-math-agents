from math import isqrt


def counts(limit):
    rows = [[0] * (limit + 1) for _ in range(5)]
    rows[0][0] = 1
    for root in range(1, isqrt(limit) + 1):
        square = root * root
        for length in range(1, 5):
            previous = rows[length-1]
            current = rows[length]
            for value in range(square, limit + 1):
                current[value] += previous[value-square]
    return rows[4]


if __name__ == "__main__":
    a = counts(65535)
    odd = [n for n, v in enumerate(a) if n % 2 == 1 and v == 2]
    even = [n for n, v in enumerate(a) if n % 8 in (2, 4, 6) and v == 2]
    assert odd == [31, 37, 39, 43, 45, 47, 49, 57, 61, 69, 71, 77, 81, 83, 107, 113, 131, 149]
    assert even == [34, 36, 50, 54, 68, 74, 86, 94, 116]
    assert all(a[8*m] == a[2*m] for m in range(1, len(a)//8))
    print("Odd members:", *odd)
    print("Even seeds:", *even)
