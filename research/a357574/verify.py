from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "a357409"))
from solve import optimum


def maximum(n):
    total = n-1
    z = 2
    while z*z-z <= n:
        total += max(0, n//2 - (z*z-z)//2)
        total += max(0, (n+1)//2 - (2*z*z-z)//2)
        z *= 2
    return total


for n in range(1, 10001):
    assert maximum(n) == optimum(n)[0]
for j in range(1, 81):
    z = 2**j
    for threshold in (z*z-z, 2*z*z-z):
        for n in range(max(1, threshold-2), threshold+3):
            assert maximum(n) == optimum(n)[0]
print("Verified through length 10,000 and on both sides of thresholds through k=80.")
