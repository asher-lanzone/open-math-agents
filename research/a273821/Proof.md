# The largest 132-avoiding upper subpermutation of a 123-avoider

David Callan's [A273821](https://oeis.org/A273821) counts 123-avoiders of size \(n\) by the largest \(k\) for which the \(k\) largest letters still avoid 132. Write \(C=1+xC^2\) for the Catalan series. The conjectured bivariate generating function is correct. In fact, each column has the following finite expansion:

\[
\sum_{n\ge k} T(n,k)x^n
 = x^k\left(2^{k-1}+x\sum_{s=2}^k 2^{k-s} C^{s+1}\right)
 \qquad (k\ge1).
\]

**Proof.** Insert the letters from largest to smallest. If the current permutation has a decreasing suffix of maximal length \(h\), the new minimum may have \(s=0,\ldots,h\) letters to its right: an increasing pair to its right would make a 123. Site \(0\) changes the suffix length to \(h+1\); site \(s>0\) changes it to \(s\). Every permutation is generated once, since deleting its minimum recovers both its parent and its site.

Let \(G_h\) count all allowed continuations, including the empty continuation, by number of insertions. The insertion rule gives \(G_h=1+x\sum_{s=1}^{h+1}G_s\). Its solution is \(G_h=C^{h+1}\): the equation at \(h=0\) is \(C=1+xC^2\), and the difference of successive equations is \(C^{h+1}-C^h=xC^{h+2}\). Induction on the degree of \(x\) gives uniqueness even though there are infinitely many labels.

Before the first 132, each insertion after the first has exactly two choices, sites \(0\) and \(1\). All sites \(s\ge2\) make a 132 because the \(s\) letters to the right are decreasing. The first letter has suffix length one; thereafter site \(1\) resets the length to one and site \(0\) increases it by one. Hence there are \(2^{k-1}\) words of size \(k\) that still avoid both patterns. For \(2\le s\le k\), exactly \(2^{k-s}\) of them have suffix length at least \(s\): their last \(s-1\) insertions used site \(0\). Choosing site \(s\) next freezes the statistic at \(k\), leaving \(G_s=C^{s+1}\) continuations. This proves the column formula.

Summing the columns with \(z=xy\) gives
\[
A=\frac{z}{1-2z}+\frac{xz^2 C^3}{(1-2z)(1-zC)}.
\]
Using \(C=1+xC^2\) this is
\[
C-1+\frac{(1-y)(1-z)\bigl(1-(1-z)C\bigr)}
                 {(1-2z)(1-y+xy^2)},
\]
as conjectured. The Lean proof checks the denominator-cleared identity in \(\mathbb Q[y][[x]]\) directly, including every row and column.

**A limiting law.** The same column formula also resolves the OEIS observation about column growth. For fixed \(s\), Lagrange inversion gives
\[
[x^m]C^{s+1}=\frac{s+1}{2m+s+1}\binom{2m+s+1}{m}
\sim \frac{(s+1)2^s}{\sqrt{\pi}}\frac{4^m}{m^{3/2}}.
\]
Thus for every fixed \(k\ge2\),
\[
\lim_{n\to\infty}\frac{T(n,k)}{C_n}=\frac{(k-1)(k+4)}{2^{k+3}}.
\]
In particular the exponential growth rate of each such column is 4. The first column is zero beyond \(n=1\). This corollary is a written consequence, not a separate Lean theorem.
