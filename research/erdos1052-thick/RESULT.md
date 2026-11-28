# Erdős 1052, thick 223 family, H3

No upper bound on \(a=v_2(n)\) obtained. `H3Bounds.lean` contains partial results for this leaf. No submission or reduction was posted.

For \(v_2(a)=7,8,9,10,11,12\), the respective lower bounds on \(|S|\) are \(3,3,3,3,4,6\). The first four exceed the leaf's assumed lower bound of two. Each proof exhibits a finite set \(T\subseteq S\) whose exact rational product \(\prod_{z\in T}(1+5/z)\) is at most \(5001/5000\). Thickness forces \(T\ne S\).

The stronger two-prime result is `KernelBounds.h3TwoKernel`. It uses the witness from the leaf's admissible-superset hypothesis at \(N=S\). If \(|S|=2\), then \(2^{18}\mid a\), and
\[
  S=\{z,w\},\qquad z\mid 2^a+1,\quad z\equiv2\pmod3,\quad
  z\ge7\,340\,033,\qquad w\le25\,085,\quad w\nmid 2^a+1.
\]

To get \(2^{18}\mid a\), first exclude exact valuations 7 through 12 by the product test. The order condition at \(8192\mid a\) then bounds every prime root below by 163841. Thus the product forces the other kernel prime below 29503. At exact valuation 13, two different Fermat factors are 2 modulo 3 and must both be large kernel primes. At exact valuations 14 through 17, the available large Fermat factor is 1 modulo 3. It therefore cannot belong to the kernel. If it is simple, its successor forces either a forbidden small divisor or a second parent of 5. In the valuation-14 case the first step forces a simple prime whose successor contains 1621.

For the final numerical bound, a prime \(z\equiv 2\bmod 3\) dividing \(2^a+1\) has the form \(524288k+1\). Below 7340033, the possible \(k\) are 2, 5, 8 and 11. Only the last yields a prime, 5767169, and \(2^{262144\cdot11}\equiv1\bmod5767169\) excludes it. Thickness now forces \(w\le25085\).

The next untreated valuation is \(v_2(a)=18\). Here 13631489 is a prime divisor of \(2^{262144}+1\), and its successor is divisible by 3. The simple prime 5 already supplies 3, so 13631489 must be in \(S\). It is larger than the bound for \(w\), which identifies \(z=13631489\) throughout this valuation class. This observation does not bound the odd multiplier of \(262144\).

`obstruction.py` checks the constants of an unbounded family satisfying every H3 hypothesis except unitary perfection. Set \(a=1835008(2j+1)\) and
\[
n=2^a(3\cdot5\cdot7\cdot19\cdot31\cdot223\cdot607)(10007\cdot7340033)^2 .
\]
The kernel is exactly \(\{10007,7340033\}\). The prime 7340033 divides \(2^a+1\) for every \(j\ge0\). Every prime \(q\ge128\) congruent to 2 modulo 3 has even exponent in \(n\), so every admissible superset satisfies the parity condition. The two product inequalities hold exactly. These numbers are not unitary perfect: 13631489 divides \(2^a+1\) but not \(2n\). This is not a counterexample to H3. An upper bound must use more of the unitary-perfect balance.

Source checks: the [Erdős problem](https://www.erdosproblems.com/1052) reports five known examples and no proof claims. [PR 8836](https://github.com/lefttosolve2/open-math-agents/pull/8836) proves the parent reduction, not the leaf. Its `setup7` and `facts` ancestors provide the balance and unique-parent properties used here.

Reproduce from `.oma/formal-conjectures`:

```sh
lake build OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
lake env lean ../quiet-nov28/h3/H3Bounds.lean
python3 ../quiet-nov28/h3/obstruction.py
```

`certify.py` and `generate_bounds.py` regenerate the Lean file. Only the generators need GNU `factor` as `gfactor`; Lean verifies the primality certificates without it.
