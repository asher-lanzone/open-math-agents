# A320568: the signed binomial mean of the sum of divisors

Let \(\sigma(k)=\sum_{d\mid k}d\). The conjecture of [Vaclav Kotesovec (2018)](https://oeis.org/A320568) holds. More generally, for any fixed root of unity \(\omega\) of order \(m\),
\[
 \frac{1}{n2^{n-1}}\sum_{k=1}^n {n\choose k}\omega^k\sigma(k)
 =\frac{\zeta(2)}{m^2}+O\!\left(\frac{m\log(2n)}{\sqrt n}\right).
\]
Taking \(\omega=-1\) and restoring the factor \((-1)^n\) yields \(a(n)\sim(-1)^n(\pi^2/48)n2^n\). At \(\omega=1\) one recovers the asymptotic already recorded for [A185003](https://oeis.org/A185003).

Write \(X=1+\operatorname{Binomial}(n-1,\tfrac12)\). The identity \(k{n\choose k}=n{n-1\choose k-1}\) and \(\sigma(k)/k=\sum_{d\mid k}1/d\) turn the left-hand side into
\[
 \sum_{d=1}^n\frac1d\,\mathbb E[\omega^X\,\mathbf1_{d\mid X}].
\]
Let \(M=\max_x\Pr(X=x)\). For any modulus \(D\), the probability mass in any one residue class differs from \(1/D\) by at most \(M\). Indeed, each nonempty superlevel set of the unimodal mass function is an interval. On an interval of length \(L\) the count in a given residue class differs from \(L/D\) by less than one. Integrating these inequalities over levels from zero to \(M\) proves the assertion. Estimates for binomial masses in progressions are classical; see also [Hong, Wu and Zhu (2023)](https://arxiv.org/abs/2307.02750) for average estimates and random-walk applications.

For \(D=\mathrm{lcm}(d,m)\), at most \(m\) classes modulo \(D\) are multiples of \(d\). Replacing their masses by \(1/D\) incurs an error at most \(mM\). The uniform average of \(\omega^x\mathbf1_{d\mid x}\) is \(1/d\) when \(m\mid d\), and zero otherwise, by the finite geometric sum over those classes. Consequently the total deviation from \(\sum_{d\ge1,\,m\mid d} d^{-2}=\zeta(2)/m^2\) is at most
\[
 m M \sum_{d=1}^n \frac1d+\sum_{d>n} \frac1{d^2}
 \le mM(1+\log n)+1/n.
\]
Finally \(M=O(n^{-1/2})\) by the central binomial coefficient bound, proving the claim. The error term is absolute; the stated asymptotic equivalence is for fixed \(m\).
