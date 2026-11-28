# Closest lattice points to the segment with direction \((1,2,\ldots,n)\)

Let \(P=(1,\ldots,n)\), \(S_n=P\cdot P=n(n+1)(2n+1)/6\) and \(e_n=(0,\ldots,0,1)\). For every \(n\ge10\), the squared distance from the segment \([0,P]\) to the closest lattice point other than its endpoints is \(1-n^2/S_n\). Multiplying by \(S_n\) gives \(S_{n-1}\), as conjectured by Sloane and Vaishampayan in [A059774](https://oeis.org/A059774) in 2001.

By reflection about \(P/2\), consider \(0\le t\le1/2\). If \(nt\le1/2\), the origin is a closest lattice point to \(tP\). For a nonzero integral vector, changing a coordinate from zero costs at least \(1-2nt\) in squared distance, and all other changes have nonnegative cost. Hence
\[
 |z-tP|^2\ \ge\ S_nt^2+1-2nt
 =1-\frac{n^2}{S_n}+S_n(t-n/S_n)^2.
\]
The bound is attained by \(z=e_n,\ t=n/S_n\). For \(n\ge10\) this \(t\) lies in the stated interval. In this interval equality for \(n\ge10\) forces the sole changed coordinate to be \(n\) and its new value to be 1.

For \(nt\ge1/2\), put \(D_n(t)=\sum_{i=1}^n\operatorname{dist}(it,\mathbb Z)^2\). This lower bounds squared distance to every lattice point. The following minima on \([1/(2n),1/2]\) are exact:

| \(n\) | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|
| minimum \(D_n\) | \(57/77\) | \(203/253\) | \(288/325\) | \(776/819\) | \(207/203\) |

[`strut_certificate.py`](strut_certificate.py) proves these finite inequalities by rational arithmetic. Split the interval at every half-integer crossing \(t=(2j+1)/(2i)\). On each closed piece there is a single choice of rounded coordinates \(z_i\) valid throughout (ties have equal costs). The minimum is at \(\sum iz_i/S_n\) clipped to that piece. The first four entries in the table are at least \(1-n^2/S_n\); the first is equal and the other three are strictly larger.

If \(n\ge14\) and \(t\ge1/28\), the \(n=14\) row gives \(D_n(t)\ge D_{14}(t)>1\). Otherwise, when \(nt\ge1/2\) and \(0<t<1/28\), take \(m=\lfloor 1/(2t)\rfloor\). Then \(14\le m\le n\) and \(it\le1/2\) for \(1\le i\le m\). Thus
\[
 D_n(t)\ \ge\ S_mt^2>\frac{S_m}{4(m+1)^2}
 =\frac{m(2m+1)}{24(m+1)}>1 .
\]
The last strict inequality holds at \(m=14\) and the quotient increases thereafter. This proves the conjecture. For \(n\ge11\) the only closest lattice points are \(e_n\) and its reflection \(P-e_n\). Dimension ten has an additional minimizer: at \(t=9/77\), the rounded vector is \((0,0,0,0,1,1,1,1,1,1)\), with the same squared distance \(57/77\).

The [Lean proof](../../proofs/oeis-a059774.lean) additionally verifies the scaled minima in dimensions 2 through 9: 1, 3, 9, 21, 40, 75, 120, 189. Uniqueness for dimensions at least 11 is the written deduction above. The [prime-coordinate problem](https://github.com/lefttosolve2/open-math-agents/pull/15395) was solved earlier using a related interval-certificate method. That proof treats prime coordinates, not consecutive integers. The three fat-strut papers cited by [the entry](https://oeis.org/A059774) concern projection lattices and lifting constructions; the 2001 entry also once cited work in preparation, so unpublished priority is unknown.
