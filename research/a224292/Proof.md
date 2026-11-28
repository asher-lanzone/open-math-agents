# Permutations avoiding 1234 with exactly one occurrence of 1243

Let \(a_n\) count these permutations, with occurrences counted by increasing quadruples of indices. Here is a derivation of the generating function conjectured by Pedro Ferreira Pereira in [A224292](https://oeis.org/A224292). [Nakamura (2013)](https://arxiv.org/abs/1301.5080) computed initial values by multivariate functional equations and discussed P-recursiveness for this pair in §5.

Build a permutation from largest to smallest. Each insertion history is unique, since deleting its smallest letter undoes the last step. Call a letter **heavy** if at least two larger letters lie to its right. Both forbidden patterns consist of an ascending pair \(a<b\) followed by two letters larger than \(b\). Their order determines which pattern occurs.

### Extensions that add no occurrence

Inserting a new smallest letter can only create occurrences in which it plays the role of \(a\). Thus an insertion adds no occurrence of either kind precisely when it lands after every heavy letter. Let \(h\) be the number of such gaps, counting the end gap. If no letter is heavy, all gaps qualify. A nonempty permutation has \(h\ge2\).

Write \(E_h\) for the generating series of sequences of insertions adding no occurrence, including the empty sequence, starting with \(h\) gaps. The two rightmost gaps leave the new letter nonheavy and raise \(h\) to \(h+1\). In any other qualifying gap, with \(t\) letters to its right, the new letter is the rightmost heavy one and the new label is \(t+1\). Therefore
\[
 E_h=1+x\left(2E_{h+1}+\sum_{s=3}^{h}E_s\right),\qquad h\ge2.
\]
These equations specify every coefficient by induction on the number of insertions. Let \(V(0)=1\) solve \(2xV^2-(1+x)V+1=0\), and put \(E=(1-2xV)^{-1}\). Then \(E_h=EV^{h-2}\): the equation at \(h=2\) reads \(E=1+2xEV\), and the difference between adjacent equations follows from the quadratic. Consequently the series counting permutations with zero occurrences of either pattern is \(C=1+xE\).

### The unique step creating one occurrence

Immediately before the first occurrence is created, inserting the new minimum must put it before exactly one heavy letter \(b\). That letter must have exactly two larger letters on its right, in descending order, to create a single 1243 and no 1234. In particular \(b\) is the rightmost heavy letter.

Trace the construction back to the insertion of \(b\). At that time all existing letters were larger, so \(b\) was inserted with exactly two letters on its right. Those were the last two letters, in descending order. Suppose the parent had label \(h\ge3\). The insertion of \(b\) left exactly \(h-2\) gaps between the previous rightmost heavy letter and \(b\), including the gap immediately before \(b\). If there was no earlier heavy letter, count from the start instead.

Until the insertion creating the occurrence, new letters must go after \(b\), or they would create an earlier occurrence. They must also go into one of the two rightmost gaps, or they would create another heavy letter to its right. These two choices can be repeated \(j\ge0\) times. They preserve the \(h-2\) gaps before \(b\), and the number of qualifying gaps after \(b\) grows from 3 to \(3+j\). The insertion creating the occurrence now has \(h-2\) choices. It does not change the rightmost heavy letter. The remaining extensions are counted by \(E_{3+j}\). This decomposition is reversible, with \(b\) read from the unique occurrence.

For parents of size \(n\ge2\), exchanging their last two letters pairs the ascending and descending cases at each label. Indeed, neither of those two letters is heavy, and for every earlier letter the set of larger letters to its right is unchanged. In particular the property of having zero occurrences of either kind is unchanged. If \(C_n=[x^n]C\), the sum of \(h\) over the parents of size \(n\) is \(C_{n+1}\), by counting all qualifying insertions. Hence the sum of \(h-2\) over descending parents has generating series
\[
 B=\tfrac12\sum_{n\ge1}(C_{n+1}-2C_n)x^n
   =\tfrac12((1-2x)E-1).
\]
The size-one term is zero. The birth of \(b\) and the insertion that creates the occurrence each contribute a factor \(x\). Altogether,
\[
 \sum a_nx^n=x^2 B\sum_{j\ge0}(2x)^j E_{3+j}
   =\tfrac12 x^2VE^2((1-2x)E-1).
\]
Substituting \(V=(1+x-\sqrt{1-6x+x^2})/(4x)\) yields
\[
 \boxed{\displaystyle\sum a_nx^n=
 \frac{1-10x+29x^2-24x^3+4x^4-(1-7x+12x^2-4x^3)\sqrt{1-6x+x^2}}{8x^2}.}
\]

The same proof with the two larger letters in ascending order counts permutations with one 1234 and no 1243. The same \(B\) occurs, giving equinumerosity for all \(n\).

**Both recurrences and the asymptotic.** The [coefficient derivation](Algebra.md) proves the two polynomial recurrences and the stated asymptotic from this generating function. The four-term recurrence holds from \(n=4\) with OEIS offset 1, and the three-term recurrence from \(n=3\). Both need \(a_4=1\) as an initial value.

**Verification.** The [statement](../../statements/oeis-a224292.lean) counts quadruples of positions in permutations of `List.range n`. The [complete Lean proof](../../proofs/oeis-a224292.lean) derives the generating function and both recurrences from that count, with no hypotheses. The proof passed the project checker. The coefficient asymptotic uses the separate written analytic transfer argument; it is not part of the project statement. [`replay.py`](replay.py) checks the counts against every permutation through length nine and all 44 published terms.
