# An exact formula for the maximum number of power-of-two pairs

Let \(M(n)\) be [A357574](https://oeis.org/A357574), the largest number of unordered pairs of distinct members of an interval of \(n\) consecutive odds whose sum is a power of two. Define
\[
 u_k=4^k-2^k,\qquad v_k=2\cdot4^k-2^k,\qquad [z]_+=\max(z,0).
\]
For every \(n\ge1\),
\[
 M(n)=n-1+\sum_{k\ge1}\left(
 [\lfloor n/2\rfloor-u_k/2]_+
 +[\lceil n/2\rceil-v_k/2]_+\right).
\]
Only finitely many summands are nonzero. Thus the first difference is
\[
 M(n+1)-M(n)=
 \begin{cases}
 1+\#\{k\ge1:n\ge v_k\},&n\text{ even},\\
 1+\#\{k\ge1:n\ge u_k+1\},&n\text{ odd}.
 \end{cases}
\]
The even rule agrees with the published conjecture. On odd arguments its thresholds are also correct, but under the [published zero-based indexing of A020515](https://oeis.org/A020515) the difference on \([A020515(k),A020515(k+1))\) is **\(k+1\)**. The smallest nonzero-index example is \(M(4)-M(3)=4-2=2\), whereas \(A020515(1)=3\). This indexing discrepancy was already visible in the published terms. The substantive result here is the proof for all lengths.

### Counting pairs

As in the [companion argument](../a357409/Proof.md), it suffices to consider odds \(2i+1\) with \(p-n\le i<p\) and \(1\le p\le n\). Entirely positive intervals have at most \(n-1\) pairs and the initial positive odds attain that bound. Put \(q=2p-n\) and \(B(s)=\sum_{j\ge0}[s-2^j]_+\).

If the lower endpoint is removed but \(i<j<p\) is retained, a given \(t=2^e=i+j+1\) occurs \([p-\lceil t/2\rceil]_+\) times. Restoring the lower endpoint removes \([q-t]_+\) pairs: the excluded smaller indices run from \(t-p\) to \(p-n-1\) if this interval is nonempty. All such indices are negative, so their partners are larger. Summing gives
\[
 C(n,p)=p-1+B(p)-B(q).
\]
The first two terms equal \(\max_{h\ge1}(hp-2^{h-1})\): summing the first \(h-1\) terms of \(B(p)\) without truncation and maximizing selects exactly its positive terms.

### Maximizing

For fixed \(h\) the score to maximize becomes
\[
 hn/2-2^{h-1}+(hq/2-B(q)),\qquad q\equiv n\pmod2 .
\]
Allow all integers \(q\) for now. The slope of \(B\) on \([2^{k-1},2^k]\) is \(k\), and there \(B(q)=kq-2^k+1\). Thus for \(h=2k\) the maximum is attained throughout that interval; for \(h=2k+1\) it is attained at \(2^k\), or either adjacent integer if parity forbids \(2^k\). For \(k\ge1\) this gives, respectively,
\[
 E_k=kn+2^k-1-2^{2k-1},\qquad
 O_k=kn+\lfloor n/2\rfloor+3\cdot2^{k-1}-1-4^k.
\]
The exceptional \(h=1\) gives \(\lfloor(n-1)/2\rfloor\le E_1=n-1\).

In the list \(E_1,O_1,E_2,O_2,\ldots\), successive differences are
\[
 O_k-E_k=\lfloor n/2\rfloor-u_k/2,\qquad
 E_{k+1}-O_k=\lceil n/2\rceil-v_k/2 .
\]
Since \(u_k<v_k-1<u_{k+1}\), the positive differences form an initial segment (allowing ties at a boundary). The maximum is therefore \(E_1\) plus the sum of the positive parts, as claimed.

Finally, this maximum is attained with the original constraint \(1\le p=(n+q)/2\le n\). If \(E_1\) wins, take \(q=1\) or \(2\) with the parity of \(n\). If \(E_k\) wins for \(k\ge2\), it must at least tie \(O_{k-1}\), so \(n\ge v_{k-1}-1\ge2^{k-1}\); the interval \([2^{k-1},2^k]\) contains a \(q\le n\) of the right parity. If \(O_k\) wins, it must at least tie \(E_k\), so \(n\ge u_k\ge2^k\). Then \(2^k\) or \(2^k-1\) is admissible. This removes the relaxation. Taking a first difference gives the two parity rules.
