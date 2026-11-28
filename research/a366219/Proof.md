# A366219: every positive integer is a least coprime divisor shift

**PASS, affirmative.** Fix a positive integer \(s\). There is a positive integer \(N\) such that \(\gcd(d+s,N)=1\) for every divisor \(d\mid N\), and for every \(0\le t<s\) at least one divisor \(d\mid N\) satisfies \(\gcd(d+t,N)>1\). This proves [M. Farrokhi D. G.'s 2023 conjecture](https://oeis.org/A366219). By well-ordering, the least such \(N\), which is the OEIS term \(a(s)\), exists.

## Proof

Call a shift *admissible* for \(n\) if it works for every divisor of \(n\). If a shift fails for \(n\), it fails for every multiple of \(n\): the same divisor and the same common prime factor still witness failure.

Start with a prime \(n>s+1\). Its divisors are \(1,n\), so \(s\) is admissible and \(0\) fails. Maintain a second condition: each divisor \(a\mid n\) is either \(1\) or greater than \(s\).

Suppose \(1\le t<s\). Choose primes \(p,q\) satisfying

\[
p>ns+n+s,\qquad p\equiv1\pmod n,
\qquad q>np+s,\qquad q\equiv1\pmod n,\qquad q\equiv-t\pmod p.
\]

Dirichlet's theorem gives \(p\). Since \(p>n\), the Chinese remainder theorem combines the two conditions on \(q\) into one residue class modulo \(np\). That class is coprime to \(np\) because it is \(1\) modulo \(n\) and \(0<t<p\). Dirichlet's theorem therefore gives \(q\).

Put \(m=npq\). The divisor \(q\) witnesses failure of shift \(t\), since \(p\mid q+t\). Previously excluded shifts still fail because \(n\mid m\). Every divisor of \(m\) has the form \(d=abc\) with \(a\mid n,\ b\in\{1,p\},\ c\in\{1,q\}\), so every divisor other than \(1\) still exceeds \(s\).

It remains to prove \(s\) admissible for \(m\). Fix such a divisor \(d\).

* **Modulo \(n\):** \(d\equiv a\pmod n\), hence \(\gcd(d+s,n)=\gcd(a+s,n)=1\).
* **Modulo \(q\):** If \(q\mid d\), then \(d+s\equiv s\not\equiv0\pmod q\). Otherwise \(d\mid np\), so \(0<d+s\le np+s<q\).
* **Modulo \(p\):** If \(p\mid d\), use \(0<s<p\). Otherwise \(d=a\) or \(aq\). In the first case \(0<a+s\le n+s<p\). In the second, \(d+s\equiv s-at\pmod p\). Both \(s\) and \(at\) are less than \(p\). They are unequal: if \(a=1\), then \(at=t<s\); if \(a>1\), then \(at\ge a>s\).

Thus \(\gcd(d+s,m)=1\). Apply this step for \(t=1,\ldots,s-1\). The resulting integer admits \(s\) and excludes every smaller nonnegative shift. For \(s=1\) the initial prime already suffices. ∎

## Lean verification

The [statement](../../statements/oeis-a366219.lean) expresses the minimum as `IsLeast {t : ℕ | Shift n t} s`. In particular, it excludes zero as a smaller shift. The [proof](../../proofs/oeis-a366219.lean) uses `Nat.chineseRemainder` and `Nat.forall_exists_prime_gt_and_modEq` from Mathlib. It requires neither computed sequence values nor a search cutoff.

The scheme uses the Chinese remainder theorem and primes in arithmetic progressions. The [fixed-modulus CRT construction](https://oeis.org/A366251) finds a shift for a given integer; this proof constructs the integer for a prescribed *least* shift.
