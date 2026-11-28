# A058953: one term per prime, with the correct parity rule

[A058953](https://oeis.org/A058953) asks about \(k=p2^x\). Write \(\Omega(j)\) for the number of prime factors with multiplicity and \(B(k)=\#\{j\le k:\Omega(j)=\Omega(k)\}\) for [A058933](https://oeis.org/A058933). A term qualifies when \(\tau(k)-B(k)\) is 0 or 1. Nomoto conjectured that, for odd \(p\), this difference is 0 exactly when 15 is a cube modulo \(p\).

**Exact replacement.** For each odd prime \(p\), form the finite set
\[
 U_p=\{u\ge1:\ u\ {\rm odd},\quad 2u\le p\,2^{\Omega(u)}\},\qquad R(p)=|U_p|.
\]
There is exactly one qualifying exponent:
\[
 x=\lceil R(p)/2\rceil-1,\qquad \tau(k)-B(k)=R(p)\bmod 2.
\]
The only term from \(p=2\) is 2, since a power \(2^d\) ranks first among numbers with \(d\) prime factors and has \(d+1\) divisors.

**Proof.** Put \(t=x+1\). An integer with exactly \(t\) prime factors is uniquely \(2^{t-\Omega(u)}u\), where \(u\) is odd and \(\Omega(u)\le t\). Thus \(B(k)\) counts precisely the elements of \(U_p\) with at most \(t\) prime factors.

Let \(L\) be the largest \(\ell\) with \((3/2)^\ell\le p/2\). Every odd prime factor contributes at least \(3/2\) to \(u/2^{\Omega(u)}\). Thus \(U_p\) contains no element with more than \(L\) prime factors; each of those factors is at most \(p\). In particular \(R(p)\) is finite and \(B(k)=R(p)\) for \(t\ge L\).

If \(1\le t<L\), then \(B(k)>2t=\tau(k)\). For \(t=1\) we have \(p\ge5\), and \(1,3,5\) all qualify as odd parts. For \(t\ge2\), take the \(t+1\) odd parts \(3^j\) with \(0\le j\le t\), the \(t-1\) parts \(5\cdot3^j\) with \(0\le j\le t-2\), and the additional part 7. They are distinct and allowable: \((5/2)(3/2)^{t-2}\le(3/2)^{t+1}\le p/2\), and \(p\ge7\) since \(L\ge3\).

For \(L\ge2\), evaluating that lower bound at \(t=L-1\) gives \(R(p)\ge2L-1\); it also holds when \(L=1\) since \(1\in U_p\). Hence \(t=\lceil R(p)/2\rceil\) is in the stabilized range and is the unique \(t\) satisfying \(0\le2t-R(p)\le1\). Moreover \(R(p)\) strictly increases from one odd prime to the next: all earlier odd parts remain, and the new prime itself enters. This generates the full sequence in increasing order.

| \(p\) | \(R(p)\) | \(x\) | \(p2^x\) | Difference | Is 15 a cube mod \(p\)? |
|---:|---:|---:|---:|---:|---|
| 41 | 49 | 24 | 687865856 | 1 | Yes: \(7^3\equiv15\). |
| 43 | 54 | 26 | 2885681152 | 0 | No: \(15^{14}\not\equiv1\). |
| 47 | 61 | 30 | 50465865728 | 1 | Yes: \(11^3\equiv15\). |

Both directions of the proposed rule fail. The first two integers in the table were already listed in OEIS in 2022, without these rank/parity checks. The third extends the published table. [`verify.py`](verify.py) counts the odd parts directly with integer arithmetic.
