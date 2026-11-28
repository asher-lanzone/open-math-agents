# The sharp equal-degree bound for 15-term progressions is 44

In any finite interval of integers, at most **44** points can have the same number of increasing 15-term arithmetic progressions through them. This is attained: in $[0,190219]$, **44 points each lie in exactly 138,424 progressions**. This extends the table in Appendix A of [Ahmed, Dybizbański and Snevily (2013)](https://doi.org/10.37236/3007), which stops at length 13. It makes no assertion about the overall maximum number of progressions through one point.

### A witness for the lower bound

The following 22 points and their reflections $190219-x$ form the degree class:

```
91910 91911 91912 91920 91921 91923 91924 91925 91926 91927 91928
91929 91930 91931 91932 91933 91934 91935 91940 91941 91942 91943
```

[`Fifteen.lean`](Fifteen.lean) proves that at least 44 distinct points have this degree, using the cardinality of the set of actual progressions. [`Bridge.lean`](Bridge.lean) establishes the equality between this cardinality and the slot formula used in the calculation.

### Why this suffices for every interval

Apply the [paired-slot reduction](Sharp.md#upper-bound-for-every-interval-length) with $m=7$. On the left half of $[0,N]$, positions of equal degree have nonincreasing values of

$$B_N(x)=\lfloor x/7\rfloor-\sum_{b=8}^{14}[x\bmod b>N\bmod b].$$

Such a subsequence has diameter at most 55: across 56 positions the floor increases by at least 8 while the sum of indicators changes by at most 7. Only $N\bmod L$ matters, where $L=\operatorname{lcm}(7,\dots,14)=360360$. Shifting all the positions by $L$ changes every value by the same constant. We may therefore translate the smallest position to $[0,L-1]$ and check only the indices $0,\dots,L+54$, including subsequences that cross the period boundary.

[`fifteen.cpp`](fifteen.cpp) checks all 360,360 possible residues. For each it computes the longest nonincreasing subsequence over these 360,415 positions. The maximum length found is 22. Reflection therefore bounds a degree class on the entire interval by 44. The matching witness proves equality.

The portable scalar implementation computes a longest nondecreasing subsequence of $-B_N$ by binary search with `upper_bound`, allowing ties. The AArch64 implementation tracks eight lengths. In a block where $q=\lfloor x/7\rfloor$ is constant, entry $p$ stores the longest subsequence ending at a value at least $q-p$. On a position of penalty $r$, the best subsequence ending there has length one plus the previous entry $r$; update entries $r,\ldots,7$ with that length. When $q$ increases, shift the entries and reset entry zero. No earlier position can reach the new $q$. Both implementations also check the lower witness using the original 15-slot formula.

### Replay

```sh
c++ -std=c++17 -O3 -pthread fifteen.cpp -o fifteen
./fifteen 5
OMA_FC=/absolute/path/to/formal-conjectures sh check.sh
```

The C++ run checks the universal upper bound and reports [the attaining witness](fifteen.txt). Use `-DSCALAR` to run the scalar algorithm on AArch64. The Lean replay checks the lower witness with only `propext`, `Classical.choice`, and `Quot.sound`.
