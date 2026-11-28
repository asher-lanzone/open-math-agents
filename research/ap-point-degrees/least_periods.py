"""Compute the least eventual periods for odd progression lengths, using exact integers."""
from math import lcm


def maximum(m, n):
    h = 2*m
    midpoint = n//2
    width = m*(m+1)
    return max(
        (n-x)//h + x//h + x//m
        + sum(x//(h-j) + min(x//j, (n-x)//(h-j)) for j in range(1, m))
        for x in range(max(0, midpoint-width+1), midpoint+1)
    )


def least_period(k):
    m = (k-1)//2
    width = m*(m+1)
    safe = 2*(k-1)*width
    full = 2*lcm(*range(m, 2*m+1))
    values = [maximum(m, n) for n in range(safe+full+1)]
    word = [values[n+1]-values[n] for n in range(safe, safe+full)]
    for period in range(1, full+1):
        if full % period == 0 and word == word[:period]*(full//period):
            break
    gain = sum(word[:period])
    start = 0
    for n in range(safe):
        if values[n+period] != values[n]+gain:
            start = n+1
    return period, gain, start


if __name__ == "__main__":
    print("k  least shift  increment  first N in [0,N]")
    for k in range(3, 14, 2):
        print(k, *least_period(k))
