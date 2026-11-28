# The sharp equal-degree bound for thirteen-term progressions is 38

For a fixed odd progression length $k$, let $f(k)$ be the largest possible number of points of equal degree in any finite interval. The degree of a point is the number of increasing, positive-step $k$-term arithmetic progressions in the interval containing that point.

Appendix A, p. 17 of [Ahmed, Dybizbański and Snevily (2013)](https://doi.org/10.37236/3007) lists $f(13)=36$ under “Computed values.” We obtain **$f(13)=38$**. This corrects the appendix; it is consistent with the broader $k^2$ upper bound conjectured in §2. The same computation proves sharp values of 4, 8, 14, 20 and 26 for lengths 3, 5, 7, 9 and 11, respectively, agreeing with their table.

## Lower bound

In $[0,52011]$, each of these 19 points, and each of their 19 distinct reflections about the midpoint, belongs to exactly 37,711 thirteen-term progressions:

```
22440 22441 22442 22443 22450 22451 22452 22453 22454 22455
22456 22457 22458 22459 22460 22461 22462 22468 22469
```

Reflection sends $x$ to $52011-x$. [`Thirteen.lean`](Thirteen.lean) verifies all 38 points against the cardinality of the set of actual progressions, using the [bijection with their slot counts](Bridge.lean). The larger example reported by the enumeration below is unnecessary for the disproof.

## Upper bound for every interval length

Write $k=2m+1$ and take $0\le 2x\le N$ in $[0,N]$. Pair the slots $j$ and $b=2m-j$ for $0\le j<m$. As in the [general proof](README.md#the-paired-slots), the contribution of the pair is

$$\lfloor x/b\rfloor+\lfloor(N-x)/b\rfloor+
\min(0,\lfloor x/j\rfloor-\lfloor(N-x)/b\rfloor).$$

For $j=0$ omit the minimum term. Every minimum term is nondecreasing in $x$. The two floors preceding it sum to $\lfloor N/b\rfloor-[x\bmod b>N\bmod b]$, where brackets denote 0 or 1. With the contribution $\lfloor x/m\rfloor$ of the central slot, the full degree therefore equals

$$B_N(x)+\text{a constant in }x+\text{a nondecreasing function of }x,\qquad
B_N(x)=\lfloor x/m\rfloor-\sum_{b=m+1}^{2m}[x\bmod b>N\bmod b].$$

Along an increasing list of equal-degree positions on the left, the values of $B_N$ must be nonincreasing. Such a list has diameter less than $W=m(m+1)$: across a gap of at least $W$ the floor increases by at least $m+1$, while the sum of the indicators can change by at most $m$.

Let $L=\operatorname{lcm}(m,m+1,\dots,2m)$. The sequence $B_N$ depends on $N$ only through its residue modulo $L$, and $B_N(x+L)=B_N(x)+L/m$. Translate the smallest point of the list down to its residue modulo $L$ and translate the others by the same multiple. This preserves all comparisons. Every translated position is now between 0 and $L+W-2$, inclusive. These two reductions cover arbitrarily large intervals.

For each residue $0\le n<L$, [`levels.cpp`](levels.cpp) partitions that entire finite sequence into strictly increasing subsequences. Each index goes to a chain whose previous value was strictly smaller, or starts a new chain. An equal-degree list can use at most one point from each chain. No optimality assumption about the partition is required.

For $m=6$ there are 27,720 residues and 27,761 positions per residue. For every residue, 19 chains suffice. Reflection gives at most 38 points in the entire interval, even if the midpoint is counted twice. The 38-point example proves sharpness.

## Replay

Run `OMA_FC=/path/to/formal-conjectures sh check.sh` for the Lean disproof of 36. To check the finite upper bound and an attaining witness:

```sh
c++ -std=c++17 -O3 levels.cpp -o levels
./levels 6
```

The output includes `k=13 L=27720 lower=38 upper=38`. Arguments 1 through 5 verify the other five lengths. The upper bound of 38 uses the mathematical reduction and the C++ enumeration; the Lean theorem independently establishes the lower bound of 38. No project credit or historical priority is implied.
