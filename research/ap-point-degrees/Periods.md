# Least periods of the maximum point degree

Let $M_k(N)$ be the largest number of increasing $k$-term arithmetic progressions through a single point of $[0,N]$. A positive shift $T$ is an eventual additive period if there is a constant $D$ such that $M_k(N+T)=M_k(N)+D$ for all sufficiently large $N$. This is equivalent to ordinary eventual periodicity of the first differences.

Appendix A of [Ahmed, Dybizbański and Snevily (2013)](https://doi.org/10.37236/3007) displays a shift of 6,720 and a gain of 5,104 for $k=9$. That shift works, but it is four times the **least shift, 1,680**. The gain per least shift is **1,276**. In fact the identity with this shift already holds for every interval with at least 25 points.

| Length $k$ | Least shift | Gain | Smallest interval size from which this shift always works |
|---:|---:|---:|---:|
| 3 | 4 | 4 | 1 |
| 5 | 24 | 20 | 6 |
| 7 | 120 | 94 | 10 |
| 9 | 1,680 | 1,276 | 25 |
| 11 | 5,040 | 3,758 | 33 |
| 13 | 55,440 | 40,834 | 62 |

### Why a finite check suffices

Write $k=2m+1$, $h=2m$, $W=m(m+1)$ and $L=\operatorname{lcm}(m,m+1,\ldots,2m)$. By the [paired-slot inequality](README.md#conjecture-2-how-many-points-can-have-equal-degree), moving right by $W$ strictly increases the degree while both positions lie on the left half. Thus there is a maximizer among the last $W$ points of that half for **every** $N$.

Once $N\ge 2hW$, every such candidate $x$ satisfies $0\le N-2x<2W$ and $hx\ge jN$ for each $0\le j<h-j$: indeed $(h-2j)N\ge N\ge2hW>h(N-2x)$. Hence the pair $j,b=h-j$ contributes exactly $\lfloor x/b\rfloor+\lfloor (N-x)/b\rfloor$. The middle slot contributes $\lfloor x/m\rfloor$. Sending $x$ to $x+L$ matches the two candidate bands at $N$ and $N+2L$ and adds the same constant to every degree in them.

The first differences are therefore periodic from that threshold with period $2L$. Their least eventual period divides $2L$: if $s$ is another period eventually, it preserves the word on the cyclic group of order $2L$, and so does $\gcd(s,2L)$. [`least_periods.py`](least_periods.py) computes the word from the actual slot formula, tests its divisors, and checks every smaller interval to find the exact onset. Run `python3 -B least_periods.py`; no external packages are required.

### A short certificate of minimality at length nine

The shift 1,680 gains 1,276. If another positive shift $s$ gains $d$, taking a common multiple of the shifts gives $1680d=1276s$, so $420\mid s$. The only possible least periods smaller than 1,680 are then 420 and 840. Either would make 840 a shift of gain 638.

But $M_9(75600)=57420$ and $M_9(76440)=58057$: the gain there is **637**. Translating both arguments by any multiple of 1,680 preserves that difference. This single witness thus rules out the half-period arbitrarily far out, and also rules out the quarter-period. The discrepancy is about minimality; the printed shift of 6,720 remains valid.

[`NinePeriod.lean`](NinePeriod.lean) checks the 1,680 shift from $N=75600$ and the infinite family of half-shift obstructions in Lean 4.33.1. The earlier onset at interval size 25 and the other table entries use the finite computation above.
