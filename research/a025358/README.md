# Two partitions into four positive squares

[Robert Israel's conjecture](https://oeis.org/A025358) holds. Counting unordered positive roots with repetition allowed, an **even** integer has exactly two representations if and only if it is \(4^k s\), where \(k\ge0\) and
\[
s\in\{34,36,50,54,68,74,86,94,116\}.
\]
There are exactly 18 odd integers with two representations. The largest is 149.

The [Lean proof](../../proofs/oeis-a025358.lean) proves both classifications in `A025358.classification`. Its last theorem, `OMA.solution`, states the even case using the [project statement](../../statements/oeis-a025358.lean). For multiples of eight, halving all four roots gives a bijection with representations of a quarter of the original integer. For \(8\nmid n\) and \(n\ge65536\), the proof picks three different largest roots. Subtracting the square of each leaves an integer representable by three positive squares. Lean verifies the remaining finite range. A [separate written proof](Proof.md) instead obtains the large-number bound from Jacobi's representation formulas.

The Lean file includes [Juan Pablo Traverso Gianini's formal proof of the three-square theorem](https://github.com/jtraverso/three-squares-gauss-legendre/tree/783ec66b0db2ff2acf75cc2cd22a9e69737411b5/ThreeSquaresLib) under the [Apache 2.0 license](LICENSE). The credit for that theorem and its formalization does not belong to this classification.

[Deza and Deza, *Figurate Numbers*, p. 305](https://books.google.com/books?id=cDxYdstLPz4C&pg=PA305) tabulate initial terms and end the list with an ellipsis. The power-of-four result on that page concerns distinct squares. [Conway's residue-class argument](https://mathoverflow.net/a/124701) yields existence of a positive four-square representation; the proof here obtains three distinct largest roots. [Alekseyev's formulas](https://oeis.org/A025428) count representations of a given integer. No checked source contained Israel's exact classification. Historical priority is unconfirmed.
