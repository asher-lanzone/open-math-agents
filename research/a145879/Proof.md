# Kurkov's recurrence for 321 midpoints (A145879)

Let \(T(n,k)\) count the permutations \(\pi\) of \([n]\) with exactly \(k\) **positions** \(j\) for which some \(i<j<\ell\) satisfy \(\pi_i>\pi_j>\pi_\ell\). A position counts once even if many triples witness it.

**Theorem.** Put \(R(0,q)=1\) for every \(q\ge0\). Define
\[
R(t+1,q)=(1+qz)R(t,q+1)+\sum_{j=0}^{q}R(t,j).
\]
For all \(n\ge1\), \(\sum_k T(n,k)z^k=R(n-1,0)\). This is the December 2023 conjecture in the [catalog entry](https://lefttosolve.com/p/oeis-a145879).

**What the second argument counts.** Expose a permutation from left to right. For a nonempty prefix let its state be the number of unused letters below its largest letter. The state is \(q\) precisely when a prefix of length \(s\) has maximum \(s+q\), using the alphabet \(1,2,\ldots\). Whether an exposed position is a midpoint is already determined: the set of letters still to come is known, even before their order is known.

Fix the alphabet \([N]\). Give every prefix the weight \(z^k\), where \(k\) is its number of exposed midpoint positions in any completion. For \(s\ge1\) and \(0\le q\le N-s\), the sum of weights of length-\(s\) prefixes in state \(q\) is \(R(s-1,q)\). To prove this, a prefix of length one in state \(q\) must consist of the single letter \(q+1\). Its weight is one. For the induction, number the unused letters from rank zero, in increasing order. There are two ways to reach state \(q\):

* From state \(q+1\), choose a letter below the old maximum. Exactly \(q+1\) choices qualify. The least unused letter has no smaller letter to its right. Each of the other \(q\) letters does, and has the old maximum to its left. Their total multiplier is \(1+qz\).
* From any state \(j\le q\), choose the unused letter of rank \(q\). It becomes the new maximum and cannot be a midpoint. Exactly \(q\) smaller letters remain. This is the unique choice from that state that sets a new maximum and leads to \(q\).

Every extension belongs to exactly one case. Earlier positions keep their weights, so summing gives the proposed recurrence. When \(s=N\), the only state is zero, and a prefix is an entire permutation. This proves the theorem.

**Formal statement.** [`statements/oeis-a145879.lean`](../../statements/oeis-a145879.lean) enumerates actual permutations by picking one remaining letter and deleting it. The list of unused letters is represented by the first \(r\) values of a strictly increasing function. Thus each root-to-leaf sequence of choices corresponds to a unique permutation and conversely. The marker tests the chosen letter against the largest preceding and smallest remaining letters. Testing the minimum *before* deletion also works: the chosen letter can never be strictly less than itself. The initial maximum is zero for the zero-based alphabet, so the first letter is never marked.

[`proofs/oeis-a145879.lean`](../../proofs/oeis-a145879.lean) first proves that the continuation count depends only on the number of remaining letters and the state. It then proves the recurrence for arbitrary continuation weights, and hence the polynomial identity and every coefficient. The statement file uses the placeholder required for a project statement submission. The separate proof does not use that placeholder.

Independent enumeration of literal decreasing triples covered all permutations through length eight. The recurrence also matches the first 30 OEIS rows. See the [prior-art discussion](Prior.md) for the distinction from earlier enumerations.
