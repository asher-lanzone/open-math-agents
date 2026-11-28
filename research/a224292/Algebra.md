# A224292 after the counting argument

Set \(D=\sqrt{1-6x+x^2}\), with \(D(0)=1\), and put
\[
 P=1-10x+29x^2-24x^3+4x^4,\qquad Q=1-7x+12x^2-4x^3 .
\]
Starting with \(4xV=1+x-D\) and \(E(1-2xV)=1\), we get
\((1-x+D)E=2\). Since \((1-x+D)(1-x-D)=4x\), this gives
\(2xE=1-x-D\). Substitute both identities into
\(2A=x^2VE^2((1-2x)E-1)\). The resulting identity is
\[
 64x^2 A=(1+x-D)(1-x-D)^2((1-2x)(1-x-D)-2x)=8(P-QD).
\]
The second equality follows by replacing \(D^2\) by \(1-6x+x^2\).
This proves the printed generating function. Division by \(x^2\) here is
in the Laurent series field. The counting expression for \(A\) already
belongs to the power series ring.

## Coefficient recurrences

Write \(d_j=[x^j]D\), \(a_j=[x^j]A\). Differentiating \(D^2=1-6x+x^2\)
gives \((1-6x+x^2)D'=(x-3)D\). Its coefficient at \(x^{m-1}\) gives
\[
 H_m = m d_m-(6m-9)d_{m-1}+(m-3)d_{m-2}=0 \quad(m\ge2).
\]
Since \(\deg P=4\), the generating function implies
\(-8a_j=d_{j+2}-7d_{j+1}+12d_j-4d_{j-1}\) for \(j\ge3\).

Let \(L_1(n)\) and \(L_2(n)\) denote the following left-hand sides:
\[
\begin{aligned}
 L_1(n)={}&3(n+2)(n-4)a_n-(17n^2-58n+75)a_{n-1}\\
           &-3(n^2-8n+18)a_{n-2}+(n-3)(n-5)a_{n-3},\\
 L_2(n)={}&(n-4)(n+2)(14n-37)a_n
    -6(14n^3-86n^2+185n-140)a_{n-1}\\
    &+(n-4)(n-2)(14n-23)a_{n-2}.
\end{aligned}
\]
Substitute the formula for \(-8a_j\) and collect like \(d_j\).
The two resulting polynomial identities are
\[
\begin{aligned}
 -8L_1(n)={}&3(n-4)H_{n+2}+(57-20n)H_{n+1}
 +(29n-37)H_n-36H_{n-1}-4(n-3)H_{n-2} &&(n\ge6),\\
 -8L_2(n)={}&(n-4)(14n-37)H_{n+2}
 +(-98n^2+553n-788)H_{n+1}\\
 &+12(14n^2-65n+78)H_n-4(n-2)(14n-23)H_{n-1} &&(n\ge5).
\end{aligned}
\]
Hence both left-hand sides vanish in their indicated ranges. Expansion of
the generating function gives \(a_0=a_1=a_2=a_3=0,\ a_4=1,\ a_5=10\).
These values verify \(L_1(3)=L_1(4)=L_1(5)=L_2(3)=L_2(4)=0\).
With the OEIS offset 1, the full statements are \(L_1(n)=0\) for every
\(n\ge4\) and \(L_2(n)=0\) for every \(n\ge3\). With \(a_0=0\) for the
empty permutation, the first also holds at \(n=3\). Both leading
coefficients vanish at \(n=4\); the initial value \(a_4=1\) is separate.

## Asymptotic

Write \(s=\sqrt2,\ \rho=3-2s=(1+s)^{-2}\) and \(R=\rho^{-1}=3+2s\).
The two zeros of the radicand are \(\rho\) and \(R\). For \(n\ge3\),
\[
 a_n=-\tfrac18[x^{n+2}]
       Q(x)\sqrt{1-x/R}\,(1-x/\rho)^{1/2}.
\]
The factor \(B(x)=Q(x)\sqrt{1-x/R}\) is analytic on \(|x|<R\).
Thus \(\rho\) is the only possible dominant singularity. In a slit disk
of radius strictly between \(\rho\) and \(R\), the branch positive at zero
is analytic away from the cut \([\rho,\infty)\). Since
\(B(x)=B(\rho)+O(1-x/\rho)\), square-root transfer gives the next formula.
Specifically, apply Theorems VI.1 and VI.3 of Flajolet and Sedgewick,
*Analytic Combinatorics*, to the leading singular term and the
\(O((1-x/\rho)^{3/2})\) remainder. Use \(\Gamma(-1/2)=-2\sqrt\pi\).
\[
 a_n=\frac{B(\rho)}{16\rho^2\sqrt\pi}\rho^{-n} n^{-3/2}
       (1+O(n^{-1})).
\]
Here \(Q(\rho)/\rho^2=6s-4>0\) and
\(\sqrt{1-\rho/R}=\sqrt{1-\rho^2}=2^{3/4}(2-s)>0\).
Consequently \(B(\rho)\ne0\), and
\[
 \frac{B(\rho)}{16\rho^2}
    =\frac{(6s-4)2^{3/4}(2-s)}{16}
    =\frac{3-s}{2^{5/4}(1+s)} .
\]
Replacing \(\rho^{-n}\) by \((1+s)^{2n}\) yields the printed asymptotic.

## Scope of the Lean certificate

`Algebra.lean` proves `fromCountingSeries` for rational formal power series.
Its hypotheses are the counting identity for \(A\), the two identities
defining \(E,V\), and the defining square and constant term of \(D\).
The conclusion contains the printed closed form after clearing \(8x^2\)
and both coefficient recurrences at all \(n\ge3\). The proof derives the
six initial coefficients from the same hypotheses.

`transferConstant` verifies the real algebra for the growth rate and
the leading constant. The transfer theorem is applied in the written proof
above, not in Lean. The certificate does not formalize the counting argument.

Rerun from `.oma/formal-conjectures`:

```
lake env lean -DwarningAsError=true ../quiet-nov28/a224292-algebra/Algebra.lean
```
