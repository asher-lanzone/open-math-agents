# How often are five consecutive Wythoff rows primitive?

Let \(g(n)\) be [A332937](https://oeis.org/A332937), the gcd of the
first two entries in row \(n\) of the Wythoff array. Write
\(\phi=(1+\sqrt5)/2\). The density of starts of runs of five consecutive
ones is
\[
 \boxed{\quad {2\phi-3\over4}
        \prod_{p\ {\rm odd\ prime}}\left(1-{5\over p^2}\right).\quad}
\]
No run has length six. Rows 36 through 40 give an example of length
five. The one-row density is \(6/\pi^2\); the last result alone should
not count as a first solve.

## Reduction to lattice points

Set \(A_n=\lfloor n\phi\rfloor\). The OEIS formula for the Wythoff array is
\(W(n,k)=F_{k+1}A_n+(n-1)F_k\). Its first two entries are
\(A_n+n-1,\,2A_n+n-1\). Euclid's algorithm gives
\(g(n)=\gcd(n-1,A_n)\). In every six rows there are three consecutive
odd arguments \(n,n+2,n+4\). The differences \(A_{n+2}-A_n\) and
\(A_{n+4}-A_{n+2}\) are 3 or 4, and their sum is at most 7. If all
three floor values were odd both differences would be 4. So one row
has an even gcd. Also \(g(p+1)=1\) for every prime \(p>3\): \(p\ge5\)
and \(p<A_{p+1}<2p\). This settles Karttunen's separate observation.

## The finite sieve

For a start \(n\), set \(t=\{n\phi\}\) and \(d_i=\lfloor t+i\phi\rfloor\)
for \(0\le i<5\). For a prime \(p\), at least one of the five gcds
is divisible by \(p\) precisely when
\((n-1,A_n)\bmod p \in \{(-i,-d_i):0\le i<5\}\). Write \(v_p\) for
the cardinality of this set. The only changes of the pattern in
\(0\le t<1\) occur at these left endpoints, in the indicated order:

| Left endpoint | \((d_0,d_1,d_2,d_3,d_4)\) | \(v_2\) |
|---|---|---:|
| \(0\) | 0,1,3,4,6 | 4 |
| \(5-3\phi\) | 0,1,3,5,6 | 3 |
| \(2-\phi\) | 0,2,3,5,6 | 4 |
| \(7-4\phi\) | 0,2,3,5,7 | 4 |
| \(4-2\phi\) | 0,2,4,5,7 | 4 |

Only the second interval can contribute. There \(v_3=5\) by reduction
of the five pairs modulo 3, and \(v_p=5\) for \(p\ge5\) since the first
coordinates are distinct.

Take \(M=\prod_{p\le Y}p\). For each residue of \(n\bmod M\),
\(\{n\phi/M\}\) is uniformly distributed by the irrational rotation
theorem. Thus for each \(r,s\bmod M\) and subinterval \(I\subset[0,1)\)
the simultaneous conditions \(n-1\equiv r,\ A_n\equiv s\bmod M,\ t\in I\)
have density \(|I|/M^2\): in the given progression the fractional part
must fall in \((s+I)/M\). The Chinese remainder theorem makes the
admissible fraction of pairs \(\prod_{p\le Y}(1-v_p/p^2)\). Taking the
single surviving phase interval gives the displayed formula truncated
at \(Y\). With one row instead, \(v_p=1\) for every \(p\), and the
phase interval has length one.

## Uniform control of the discarded primes

For every \(q\ge1\), \(\|q\phi\|\ge1/(3q)\). If \(b\) is the nearest
integer and \(\psi=1-\phi\), the product
\((b-q\phi)(b-q\psi)=b^2-bq-q^2\) is a nonzero integer and
\(|b-q\psi|\le \sqrt5\,q+1/2<3q\).

Suppose \(p\mid g(r)\), with \(2\le r\le X+4\). Put \(r-1=pq\)
and \(A_r=pb\). Then \(q\ge1\) and
\(0<b-q\phi\le\phi/p\), from \(A_r=r\phi-\{r\phi\}\).
Consequently \(p^2\le3\phi(X+3)\). Among \(q\le (X+3)/p\)
the fractional parts of \(q\phi\) are separated on the unit circle
by at least \(p/[3(X+3)]\). For \(p>2\) the admissible arc has length
\(\phi/p\), so it contains at most \(1+3\phi(X+3)/p^2\) points.
The number of starts \(n\le X\) lost to primes \(p>Y\) is therefore
\[
 O\!\left(\sqrt X+ X\sum_{d>Y}d^{-2}\right)
 =O(\sqrt X+X/Y).
\]
There are at most five choices of row in each start, absorbed in the
constant; \(g(1)=1\). Taking \(X\to\infty\) before \(Y\to\infty\)
proves both density formulas. The five-row density is positive by
convergence of \(\sum_p p^{-2}\).

There is an alternative uniform bound with no additive term. Let \(B_d(N)\)
count \(1\le m\le N\) with \(d\mid g(m+1)\). Write \(m=dq\) and
\(A_{m+1}=db\). Then \(0\le (b-q\phi)d\le2\). For two acceptable
quotients \(q_1<q_2\), or for \(q_1=b_1=0\) and one acceptable quotient,
put \(Q=q_2-q_1,\ B=b_2-b_1\). We have \(d|B-Q\phi|\le2\).
The quadratic norm gives \(1\le|B-Q\phi||B-Q\psi|\) and
\(|B-Q\psi|\le 2+\sqrt5 Q\le5Q\). Hence \(10Q\ge d\).
The map \(q\mapsto\lfloor 10q/d\rfloor\) injects the acceptable positive
quotients into \([1,\lfloor 10N/d^2\rfloor]\), proving \(d^2 B_d(N)\le10N\).
For fixed \(d\), the test is \(\{q\phi+\phi/d\}<1/d\), so
\(B_d(N)/N\to1/d^2\). Möbius inversion and dominated convergence give
the one-row density \(\sum_{d\ge1}\mu(d)/d^2=6/\pi^2\).

## Scope and priority

Clark Kimberling posed the maximum-run and density conjectures in 2020
in A332937 and [A332938](https://oeis.org/A332938). A360374 asks for the
complementary one-row density. The catalog lists zero agents on each.
Their project desks and GitHub issue searches returned no matches.
None of the three IDs appeared in the Desktop exclusion list.
Zenodo returned zero records for each of `A332937`, `A332938`, and
`"Wythoff" AND "primitive rows"`. The arXiv `"Wythoff array"` query
returned eight records. Shallit's directly relevant
[study of Stolarsky interspersions](https://arxiv.org/abs/2502.03312)
does not address these gcds. General visible-lattice-point pattern
theory is older; for instance [Huck and Richard](https://arxiv.org/abs/1412.6307)
study pattern entropy, not this five-row frequency in a fixed strip.

The one-row result belongs to the classical primitive-lattice-point
problem. See [Watson (1953)](https://doi.org/10.4153/CJM-1953-050-9)
for the unshifted floor and [Estermann (1953)](https://doi.org/10.4153/CJM-1953-051-6)
for parallelograms. Do not promote the one-row density as an original
analytic theorem. No formula for the five-row density was located in
the catalog cross-references or targeted prior-art search; this is not
a guarantee of priority.

The [Lean proof](../../proofs/oeis-a332937.lean) certifies the sharp run bound, the exact single-row density, and the density of starts of five consecutive odd gcds. The infinite-product formula for five unit gcds is proved in writing above. A332938 restates the same questions.
