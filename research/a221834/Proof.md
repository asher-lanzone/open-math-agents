# A221834: freezing the only 1 does not give Hanna's coefficients

Gregory L. Simay's 2022 conjecture is false for the generating function as indexed in [A221834](https://oeis.org/A221834), and it stays false after the shift implied by his example. At weight **8**, the frozen count is **110**, whereas **a(8) = 54** and **a(9) = 111**. The shifted conjecture agrees through weight 7, then fails at **every** weight ≥ 8.

Here “frozen” means: if there is exactly one 1, only keep the representative with that 1 at the end. If the number of ones is zero or at least two, keep every ordering. This convention reproduces all 13 compositions in Simay's weight-5 example, including (1,3,1). The published coefficient at degree 5 is 7; 13 occurs at degree 6.

## Why the shifted count fails

Write `r = k−1` in Hanna's generating function and divide by `x`. The resulting series is the sum of `(x + ⋯ + x^(r+1))^r` over `r ≥ 0`. Hence `a(n+1)` counts compositions of `n` with every part at most their length plus one. Call parts larger than this **oversized**.

There is a bijection from the compositions removed by freezing to compositions with **one marked oversized part**. A removed composition consists of `r` non-unit parts, each at least 2, and one nonterminal 1. Remove the 1 and mark the non-unit part immediately following it. Subtract 1 from all `r` parts, then add `r+1` to the marked part. The sum is again `n`, and the marked part is at least `r+2`. Conversely subtract `r+1` from the marked part, add 1 to every part, and insert a 1 immediately before the mark. Each operation is well-defined and undoes the other.

The generating function excludes a composition with `m` oversized parts once if `m>0`; freezing excludes it `m` times in the marked count. Thus

`a(n+1) − frozen(n) = Σ_c max(m(c) − 1, 0)`.

Two oversized parts in a length-`r` composition require `r≥2` and a total of at least `2(r+2)+(r−2) = 3r+2 ≥ 8`. At weight 8 only `(4,4)` qualifies. For every `n≥8`, `(4,n−4)` supplies two oversized parts. This proves the exact threshold and explains the first discrepancy without guessing a recurrence.

The [Lean disproof](../../proofs/oeis-a221834.lean) checks weight 8. The all-weights formula above is a written proof. Run `python3 verify_counts.py` to check both index conventions through weight 16.
