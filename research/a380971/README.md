# Two counterexamples to A380971

[A380971](https://oeis.org/A380971) gives two conjectures about its triangle and recalls a separate formula for A380944. Both conjectures fail as printed. The recalled formula has an [independent proof](https://github.com/lefttosolve2/open-math-agents/pull/36008).

1. Set `m=1`, `k=2` in the first identity. The left side is `b(10)=5`. Since `wt(2)=1`, the right side is `b(2)+2*T(2,1)=2+2=4`. In particular this failure does not require an empty row or a boundary index.
2. Set `n=3`, `k=1` in the last identity. [A380179](https://oeis.org/A380179) gives `14`. Under the stated weight cutoff, the only nonzero terms are `T(5,2)=1`, `T(6,2)=4`, `T(9,2)=2`, `T(10,2)=6`, and `T(12,2)=12`. All signs are positive, giving `25`.

The Lean [statement](../../statements/oeis-a380971.lean) translates the source recurrences and A380179's factorial formula. The [proof](../../proofs/oeis-a380971.lean) evaluates both witnesses in the kernel and refutes the full conjunction with the first. The project checker accepted both files locally. Upstream statement review and first-solver credit are separate.
