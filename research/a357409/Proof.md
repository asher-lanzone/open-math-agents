# Odd intervals with the most pairs summing to a power of two

The conjecture printed in [A357409](https://oeis.org/A357409) gives 32 at length 57; the entry's own table correctly gives 33. Below is an exact replacement requiring at most **two candidate intervals** at any length. It also proves that the error in the conjecture is unbounded. The maximum pair count itself is [A357574](https://oeis.org/A357574); the unrestricted choice of integers studied by [Alekseyev](https://arxiv.org/abs/2303.02872) is a different optimization problem.

Write \(C(n,p)\) for the score of the odds \(2i+1\) with \(p-n\le i<p\). For \(1\le p\le n\) there are exactly \(p\) positive terms. A pair indexed by \(i<j\) is successful exactly when \(i+j+1=t\) is a positive power of two. For any \(t\), its contribution is the number of integers from \(\max(p-n,t-p)\) through \(\min(p-1,\lfloor(t-2)/2\rfloor)\). Sum this for powers \(t\le 2p-2\).

It suffices to consider \(1\le p\le n\). An interval consisting entirely of negative odds scores zero. In an all-positive interval each larger member \(y\) can have at most one smaller partner, since a power of two in \((y,2y)\) is unique if it exists. Thus the score is at most \(n-1\). The interval \(1,3,\ldots,2n-1\) attains that bound: for odd \(y>1\), subtract \(y\) from the next power of two. Its partner is an earlier positive odd. This includes the best possible tie-break \(p=n\) among all-positive intervals.

### Why only two candidates remain

Let \(b(s)\) be the number of positive powers of two (including 1) at most \(s\), zero for \(s<1\). To slide the interval one place right, remove index \(p-n\), keep \(p-n+1,\ldots,p-1\), and add \(p\). Removed pair sums \(i+j+1\) run from \(2p-2n+2\) to \(2p-n\); new ones run from \(2p-n+2\) to \(2p\). For \(1\le p\le n-1\) this gives
\[
 C(n,p+1)-C(n,p)=b(2p)-b(2p-n)-b(2p-n+1).
\]
Before \(p=\lceil n/2\rceil\) the difference is positive. Split the remaining **steps** \(\lceil n/2\rceil\le p<n\) into contiguous blocks \([L,U]\) on which \(h=b(2p)\) is constant. There are at most two, since \(2p\) ranges between \(n\) and \(2n-2\).

Within a block the difference is nonincreasing. For \(r=2p-n\ge0\), \(b(r)+b(r+1)\le h\) precisely when
\[
 r\le 2^{\lfloor h/2\rfloor}-2+(h\bmod 2).
\]
Indeed at \(r=2^j-2,2^j-1,2^j\) the successive bit-length sums are \(2j,2j+1,2j+2\) for \(j\ge1\), except that at \(j=1,r=0\) the sum is 1 rather than 2, which leaves the same cutoffs for \(h\ge2\). The rightmost maximum among the block's **vertices** \(L,\ldots,U+1\) is therefore
\[
 p_h=\operatorname{clamp}_{[L,U+1]}
 \left\lfloor\frac{n+2^{\lfloor h/2\rfloor}+(h\bmod2)}2\right\rfloor .
\]
Compare \((C(n,p_h),p_h)\) lexicographically for the one or two candidates. The larger pair gives A357574 and A357409 respectively. For \(n=1\) the answer is \((0,1)\).

### An infinite family where the prediction fails

Take \(n=4^k\), \(k\ge4\). There is just one block, \(h=2k+1\), so the answer is \(n/2+2^{k-1}\). In [A274089](https://oeis.org/A274089), which lists every positive integer twice except powers of two once, the \(n\)-th value is \(n/2+k\): there are exactly \(2m-2k=n\) terms through \(m=n/2+k\). The threshold count \(t\) in the printed conjecture is \(k-2\), since \(2\cdot4^{k-1}-2^{k-1}-1\le n<2\cdot4^k-2^k-1\). Thus the prediction falls short by \(2^{k-2}-k+1\). Already at \(n=256\) it yields 135 rather than 136.

[`solve.py`](solve.py) implements the formula using integers. It checks against direct pair enumeration for lengths through 40 and every candidate positive count through length 1,000. These finite checks supplement the all-length proof.
