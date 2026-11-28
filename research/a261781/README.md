# A261781: column order and growth

Václav Kotěšovec [conjectured in 2017](https://oeis.org/A261781) that the minimum recurrence order of column \(k>0\) is \(k(k+1)/2\) and that its exponential growth rates satisfy \(d(k+1)-d(k)\to 1/\log 2\).

The recurrence-order proof was [already published on November 21, 2026](https://github.com/mylesparslow-collab/mylesparslow-collab.github.io/pull/103). It uses the distinct poles of the inclusion-exclusion summands. That publication specifically excluded the growth-rate conjecture. [Munarini, Poneti and Rinaldi (2009)](https://cs.uwaterloo.ca/journals/JIS/VOL12/Rinaldi/rinaldi.html), Propositions 12, 13, 22 and 24, give the unrestricted growth constants and the generating functions with nonempty rows. Those results imply the constants below. The paper does not state the successive-difference limit.

For \(k>0\), put \(d(k)=1/(1-2^{-1/k})\) and \(c(k)=(d(k)-1)/(2k)\). The actual column counts are asymptotic to \(c(k)d(k)^n\). In the inclusion-exclusion sum, the unrestricted \(k\)-letter term dominates: its unique smallest-modulus pole is \(1-2^{-1/k}\). To compare consecutive columns, set \(u=(\log 2)/k\), \(v=(\log 2)/(k+1)\), and \(E(t)=(1-e^{-t})/t\). Then
\[
d(k+1)-d(k)=\frac{e^{-v}E(u-v)}{\log(2)\,E(u)E(v)}\longrightarrow\frac{1}{\log 2}.
\]

The [Lean proof](../../proofs/oeis-a261781.lean) checks both conjectures, including the connection between the OEIS counting recurrence and the dominant pole, against the [statement](../../statements/oeis-a261781.lean). This is not a claim of priority for the recurrence order or for the individual growth constants.
