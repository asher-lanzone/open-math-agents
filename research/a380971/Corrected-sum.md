# Removing the weight cutoff gives the A380179 triangle

Write \(w(s)\) for binary weight and \(T(s,i)=[x^i]R_s(x)\) for the [A380971](https://oeis.org/A380971) row coefficients. For \(0\le k<n\), the corrected identity is
\[
 A380179(n,k)=\sum_{0\le s<2^{n+1}}(-1)^{w(s)+k+1}T(s,k+1).
\]
The parity is the same as in the printed conjecture; the weight restriction is removed. At \(n=3,k=1\), this restores terms \(-2\) and \(-9\), so the sum changes from 25 to 14.

**Proof.** Put \(F_l(x)=\sum_{0\le s<2^l}(-1)^{w(s)}R_s(-x)\), starting with \(F_0=0\). Split the next sum into even and odd indices. Odd indices give \(xF_l\) and the coefficient-weighted part of the even indices gives \(xF_l'\). The number of \(s<2^l\) with \(w(s)=j\) is \(\binom lj\). Summing the remaining even-row term by the binomial theorem gives, for \(l\ge1\),
\[
 F_{l+1}=xF_l+xF_l'+l\{(1-x)x^l+x^2(1+x)^{l-1}\}.
\]
At \(s=0\) the even recurrence also holds with both sides zero. Every \(F_l\) has constant term zero. For \(l\ge1\) it has degree at most \(l-1\): the only index of weight \(l\) is \(2^l-1\), whose row is zero, and the original row recurrence bounds \(\deg R_s\le w(s)\).

Let \(A(n,k)\) be the factorial formula in [A380179](https://oeis.org/A380179), and set \(G(n,k)=A(n,k)+\binom{n+1}{k}\). For \(0\le k<n\), its defining double sum gives
\[
 G(n,k)=(k+1)G(n-1,k)+G(n-1,k-1)
\]
with the index \(-1\) treated as zero. Indeed, the summand for \(i\) from \(G(n-1,k-1)\) is \(-(k-i)\) times the corresponding one from \(G(n-1,k)\), supplying the multiplier \(i+1\) that increments \(n\). Subtract the binomial terms to obtain
\[
 A(n,k)=(k+1)A(n-1,k)+A(n-1,k-1)+k\binom nk.
\]

The required boundary is \(A(n,n)=1\). In the defining sum for \(G(n,n)\), set \(r=n-i\) and \(t=r+j\). For each \(0\le t\le n+1\) the contribution is
\[
 \frac1{t!}\sum_{r=0}^t(-1)^r\binom tr(n+1-r)^t=1.
\]
This is the \(t\)-th backward difference of a monic degree-\(t\) polynomial, divided by \(t!\); the potentially extra term at \(t=r=n+1\) vanishes. Thus \(G(n,n)=n+2\), and subtracting \(\binom{n+1}n\) proves the boundary value.

Compare coefficients of \(x^{k+1}\) in \(F_{n+1}\). For \(k<n-1\) the coefficient recurrence is exactly the one for \(A(n,k)\), using \(n\binom{n-1}{k-1}=k\binom nk\) (zero at \(k=0\)). For \(k=n-1\), the absent coefficient \([x^n]F_n=0\) replaces \(A(n-1,n-1)=1\); its multiplier is \(n\), and the extra forcing term \(nx^n\) restores it exactly. Starting from \(F_1=0\) proves \([x^{k+1}]F_{n+1}=A(n,k)\) by induction. Expanding \(F_{n+1}\) gives the claimed unrestricted sum.

This is a written proof of the correction. The separate Lean disproof checks the two counterexamples to the published formulas.
