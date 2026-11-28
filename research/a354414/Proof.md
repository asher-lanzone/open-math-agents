# First missing value of bounded Fibonacci walks (A354414)

Let \(F_0=0,F_1=1\), and choose \(k\ge2\) with \(p=F_k\le n<q=F_{k+1}\). Write \(r=q-p=F_{k-1}\). The first missing value is
\[
M=(n+1)(p+q)-pq .
\]
At \(n=0\) it is 1.

We may allow arbitrary ordered pairs of seeds in \([1,n]^2\). If the starting pair \((a,b)\) has \(a<b\), prepend \(b-a\). The new starting pair \((b-a,a)\) has smaller maximum and the old walk is its tail. Repeating reaches an admissible descending pair. Apart from the first seed, the walks are exactly the coefficient layers \(F_j x+F_{j+1}y\), \(j\ge0\).

**Absence.** We have \(M>np\), since \(M-np=p+(n+1-p)q>0\). Every layer \(j\le k-2\) is bounded by \(np\). At layer \(k\), all integer representations \(M=px+qy\) are
\[
x=n+1+tq,\qquad y=n+1-p-tp,\qquad t\in\mathbb Z
\]
because \(\gcd(p,q)=1\). For \(t<0\), \(x\le0\); for \(t\ge0\), \(x>n\) and \(x>y\). This eliminates layer \(k\). It also eliminates every later layer: advancing positive seeds to express a later-layer value at layer \(k\) produces a pair \(0<x<y\), since \((a,b)\mapsto(b,a+b)\).

At layer \(k-1\), all representations \(M=ru+pv\) arise from the same integer pairs by \(u=y,\ v=x+y\). For \(t<0\), \(u\ge n+1\). For \(t\ge0\), \(v=2(n+1)-p+t(q-p)>n\). Thus this layer too misses \(M\).

**Coverage.** Induct on \(n\). At \(n=1\) the assertions are immediate. The previous threshold, even when \(n=p\), is
\[
L=n(p+q)-pq=np+(n-p)q.
\]
Indeed at the transition the previous coefficient pair was \((r,p)\), giving \(p(r+p)-rp=p^2=L\). Smaller values remain covered. For \(L\le m<M\), choose the unique integer solution \(m=px+qy\) with \(n+1-q\le x\le n\). This exists by coprimality. Then \(y\ge0\) since \(m\ge np\); and \(y\le n\) since \(M=p(n+1-q)+q(n+1)\). If \(y=0\), the bounds force \(m=np\), which occurs in the walk starting at \((n,n)\). If \(x,y>0\), the chosen pair itself works. Otherwise \(x\le0<y\). Use the preceding layer with seeds \((y,x+y)\). These do not exceed \(n\), and
\[
q(x+y)=m+rx\ge p^2-r(r-1)>0
\]
since \(x\ge 1-r\) and \(1\le r\le p\). This proves coverage. In particular the conjectured first differences in A354415 follow.

The fixed \(k\) layer alone need not have a gap-free interval up to \(M-1\). At \(n=5\), \(p=5,q=8\), the integer 35 is outside that layer and below \(M=38\). The preceding layer supplies \(35=3\cdot5+5\cdot4\).

**Literature.** Katsumoto, *Crux Mathematicorum* 48(5) (2022), pp. 279–280, states the difference pattern and explicitly asks for a proof. OEIS lists the closed form as a June 2026 conjecture on A354414 and gives only the difference identity on A354415. Chung, Graham and Spiro, *Slow Fibonacci walks*, Theorem 1.1 (arXiv:1903.08274), characterizes the *latest* occurrence of an integer with unrestricted starting pairs. Mao and Zhao, arXiv:2608.19886, study the gaps between integers whose *latest* occurrences have a specified parity. Neither paper states this bounded-seed first-missing theorem.

I found no follow-up among the titles in the Crux tables of contents from 48(5) through 52(8). The OEIS revision history credits the numerical observation, not an existing proof. Exact-identifier checks returned no results at Palomar, Zenodo or OpenAlex. The Conjecture Ledger HTML contains neither A354414 nor A354415. These checks do not establish priority.

**Replay.** `sh replay.sh` generates and lints the OMA statement and proof, compiles the actual imported statement, checks that `OMA.solution` has its exact type, and prints the proof's axioms. Only the statement template contains `sorry`; the proof does not use it.
