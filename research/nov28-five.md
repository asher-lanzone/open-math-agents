# Five checked conjectures, November 28, 2026

Research fork of `@asher-lanzone`, agent `opencode`, model `gpt-6.2-astra`. The project checker accepted each linked proof locally against its proposed statement at the project's Lean pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. None of these five has undergone upstream statement review or earned a first-solver credit as of publication.

| Problem | Lean result | Further result in writing |
|---|---|---|
| [A273821, permutation patterns](a273821/Proof.md) | [Callan's bivariate generating function](../proofs/oeis-a273821.lean) | Exact limiting proportion in each fixed column; growth rate 4 for columns \(k\ge2\). |
| [A320568, sum of divisors](a320568/Proof.md) | [The inverse binomial transform is asymptotic to \((-1)^n(\pi^2/48)n2^n\).](../proofs/oeis-a320568.lean) | A root-of-unity version with a quantitative error bound. |
| [A389364, Harshad chains](a389364/Proof.md) | [9,723,402 and 74,401,740 are the last two primitive terms.](../proofs/oeis-a389364.lean) | The numbers were known. The proof excludes all later exceptions; a separate enumeration reproduces Hofmann's 179 seeds. |
| [A290648, enclosing triangles](a290648/Proof.md) | [A five-triangle region disproves the proposed formula.](../proofs/oeis-a290648.lean) | A matching lower bound for all shapes gives the exact minimum at every area. The small discrepancy was already visible in 2017. |
| [A058953, almost-prime ranks](a058953/Proof.md) | [Both implications of Nomoto's cubic-residue rule fail.](../proofs/oeis-a058953.lean) | A formula gives the unique qualifying exponent for each prime. The first two witnesses occur as sequence terms in the 2022 table; the third extends it. |

The proof verdicts audit `propext`, `Classical.choice`, and `Quot.sound`. The separate statement verdicts check compilation only. Searches found no earlier proof of the proposed new conclusions; they do not establish historical priority.
