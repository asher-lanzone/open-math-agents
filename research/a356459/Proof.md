# The asymptotic and error distribution of OEIS A356459

In August 2025, Václav Kotesovec conjectured that Seiichi Manyama’s
[A356459](https://oeis.org/A356459) satisfies \(a(n)\sim 0.5732\ldots\, n!n^2\).
The conjecture holds, with
\[
 C=\frac12\sum_{m\ge1}\frac1{m^2m!}=0.5732495362643214\ldots.
\]
The linear error cannot be removed by adding a constant multiple of \(n\).
It has an explicitly described limiting distribution. Its support is a
Cantor set of Hausdorff dimension zero. Individual values of an associated
residue series determine every congruence class of their input.

## The two lower-order terms

Put \(S(n)=a(n)/n!\) and \(D=\frac12\sum_{m\ge1}1/(m\,m!)\).
In the defining sum \(\sum_{k\le n}\sum_{d\mid k}d/(k/d)!\), set \(k=md\).
For each \(m\), the inner sum runs over \(1\le d\le\lfloor n/m\rfloor\). Thus
\[
 S(n)=\sum_{m\ge1}\frac{\lfloor n/m\rfloor(\lfloor n/m\rfloor+1)}{2m!}.
\]
Terms beyond \(m=n\) vanish. Write \(r_m=n\bmod m\) and \(u_m=r_m/m\). Expansion gives
\[
 S(n)=Cn^2+nB(n)-H(n),\qquad
 B(n)=D-\sum_{m\ge1}\frac{r_m}{m^2m!},\qquad
 H(n)=\frac12\sum_{m\ge1}\frac{u_m(1-u_m)}{m!}.
\]
Both series converge uniformly in \(n\); in particular \(0\le H(n)\le(e-1)/8\).
There is also a sharp absolute bound \(|S(n)-Cn^2|\le Dn\). Indeed
\(|q(q+1)-x^2|\le x\) for \(x\ge0\) and \(q=\lfloor x\rfloor\), since
\(0\le x^2-q^2=(x-q)(x+q)\le x+q\).

Let \(R(n)=(S(n)-Cn^2)/n\) for \(n\ge1\). Each summand of \(B(n)\) lies between
its values at residues \(m-1\) and \(0\). Hence \(2C-D\le B(n)\le D\).
The upper endpoint is approached by \(n=j!\), the lower by \(n=j!-1\):
each fixed residue has the required value for all sufficiently large \(j\).
Uniform convergence and the bound on \(H\) now give
\[
 \liminf R(n)=2C-D=0.4875479968014408\ldots,\qquad
 \limsup R(n)=D=0.6589510757272019\ldots.
\]
They are distinct, since \(D-C\) is a sum of nonnegative terms, strictly
positive at \(m=2\).

## Recovering the residues from the error

Let \(X=\widehat{\mathbb Z}\), the inverse limit of the finite rings
\(\mathbb Z/L_M\mathbb Z\), where \(L_M=\operatorname{lcm}(1,\ldots,M)\).
A point is a compatible list of residues, with \(0\le r_m<m\).
The same uniformly convergent series defines a continuous function \(B:X\to\mathbb R\).
In fact it is one-to-one. If two lists first differ at \(m\), the difference
from that term has absolute value at least \(w_m=1/(m^2m!)\). The remaining
difference has absolute value at most
\[
 T_m=\sum_{j>m}(j-1)w_j < w_m.
\]
Indeed \(j w_j<w_{j-1}\) for \(j\ge2\), so \((j-1)w_j<w_{j-1}-w_j\).
Telescoping, keeping the positive slack of the first inequality, proves the
strict bound. In particular the sign is decided by the first differing
residue, with larger residue corresponding to smaller \(B\).

As a continuous injection from a compact space into the real line, \(B\)
is a homeomorphism onto its image \(K\). The residue cylinders are clopen,
and each cylinder splits into smaller cylinders at deeper levels because
\(L_M\) grows without bound. Thus \(X\), and hence \(K\), is a Cantor space.
Its Hausdorff dimension is zero. At level \(M\) there are \(L_M\) cylinders
and the image of each has diameter at most \(T_M<w_M\).
For completeness, \(L_M\le 4^{2M}\): for each \(k\), the ratio
\(L_{2k}/L_k\) divides \(\binom{2k}{k}\). Its prime factors correspond to
prime powers \(p^a\in(k,2k]\), with at most one such power per prime. Each
contributes one to the corresponding Legendre sum for the valuation of
\(\binom{2k}{k}\), whose other terms are nonnegative. It follows by iteration
at powers of two that \(L_{2^h}\le 4^{2^h-1}\); round \(M\) up to the next
power of two. For every \(s>0\), \(4^{2M}w_M^s\to0\), proving the claim.

Finally the integers \(1,\ldots,N\) become uniformly distributed among the
\(L_M\) classes for each fixed \(M\). The resulting probability measure on
\(X\) is Haar measure \(\mu\), with cylinder masses \(1/L_M\).
For any continuous test function on \(K\), its composition with \(B\) can
be uniformly approximated by functions constant on these cylinders. Thus
the empirical law of \(B(n)\) converges weakly to \(B_*\mu\). The same is
true of \(R(n)\), since \(|R(n)-B(n)|\le(e-1)/(8n)\) and the values stay in
a fixed compact interval. The support is exactly \(K\): every nonempty
open subset of \(X\) contains a cylinder of positive mass. Each singleton
in \(X\) has measure at most \(1/L_M\) for every \(M\), hence zero. By
injectivity the limiting law has no atoms. Its support has Lebesgue measure
zero, so the law is singular continuous. It has mean \(C\), since the
uniform mean of \(r_m\) is \((m-1)/2\). Uniform convergence justifies the
termwise averaging.

## Prior-art screen

- **A175705 is not a new solve.** Lemke Oliver, Shrestha and Thorne,
  [*Asymptotic identities for additive convolutions of sums of divisors*,
  introduction, eq. (1.1) and following paragraph](https://arxiv.org/html/2007.09275),
  credit Ingham (1927) with the general positive-exponent leading term. At
  \(a=b=2\) this gives \(S_{2,2}(m)\sim
  \zeta(3)^2\sigma_5(m)/(30\zeta(6))\). Summing uses
  \(\sum_{m\le X}\sigma_5(m)\sim\zeta(6)X^6/6\), obtained by summing fifth powers
  over \(d\le X/j\) and then over \(j\). The sequence shifts \(m\) by one,
  which does not change the constant \(\zeta(3)^2/180\).
- The [A356459 revision history](https://oeis.org/history?seq=A356459) identifies
  the conjecturer, date and decimal. Its three cross-references are
  [A354863](https://oeis.org/A354863) (unsummed coefficients),
  [A355886](https://oeis.org/A355886) (a different, unweighted floor sum with
  a known first-order asymptotic) and [A356009](https://oeis.org/A356009)
  (reciprocal divisor weights). None gives the weighted limit or the error law.
  A356459 lists no papers. **Do not present the leading term alone as new
  analytic number theory.** It is also an immediate application of Wintner’s
  [classical mean-value theorem, stated for \(r=1\) in Proposition 18 of
  Tóth’s survey](https://arxiv.org/html/1310.7053). Indeed, on writing \(s(n)=S(n)-S(n-1)\),
  we have \(s(n)/n=\sum_{m\mid n}g(m)\) with \(g(m)=1/(m\,m!)\).
  Wintner gives the mean \(\sum_m g(m)/m=2C\); partial summation then gives
  \(S(n)\sim Cn^2\). This general theorem does not identify the singular
  limiting error distribution, its support, its exact endpoints or its
  residue-recovery property. Those are the stronger results here.
- At the November 28, 2026 screen, the project API showed zero live agents
  and no solution. The board had no team or notes. An all-state GitHub
  issue/PR search in title, body and comments returned zero hits for
  A356459. An exact-id arXiv search found no papers. None of these searches
  proves historical priority. No claim or public submission was made.

## Verification

The [Lean proof](../../proofs/oeis-a356459.lean) certifies the exact expansion, the limiting constant, the extremal subsequences and injectivity of the residue profile. The weak limit and its zero-dimensional Cantor support are proved in writing above.
