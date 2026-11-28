# How many arithmetic progressions pass through a point?

This note proves the two degree conjectures in §2 of [Ahmed, Dybizbański and Snevily, *Unique Sequences Containing No k-Term Arithmetic Progressions* (2013), p. 8](https://doi.org/10.37236/3007), for progressions of length $k\ge3$. In Conjecture 1, “periodic” means an eventual **additive increment**, as in the authors’ example. The results concern the point degrees, not the asymptotic size of a largest progression-free set in [Erdős #142](https://www.erdosproblems.com/142).

Write $h=k-1$ and translate the original interval to $\{0,\ldots,N\}$, where $N=n-1$. Let $c_N(x)$ count increasing $k$-term arithmetic progressions of positive common difference that contain $x$.

## The paired slots

If $x$ has position $j$ in the progression, starting at position zero, its common difference $d$ must satisfy $jd\le x$ and $(h-j)d\le N-x$. Conversely, every positive $d$ satisfying both inequalities determines exactly one such progression, starting at $x-jd$. Thus the number of progressions through $x$ is the sum over $j$ of the number of admissible differences. This is Observation 1 of the paper.

Reflection sends $x$ to $N-x$ without changing the count. Suppose $2x\le N$ and pair positions $j<b=h-j$. In position $b$ the count is $\lfloor x/b\rfloor$, since $j\le b$ and $x\le N-x$. The total from this pair is therefore

$$
P_j(x)=\min\left\{
\lfloor x/b\rfloor+\lfloor x/j\rfloor,\quad
\lfloor x/b\rfloor+\lfloor (N-x)/b\rfloor
\right\}.
$$

For $j=0$, use the second expression alone. If $h=2m$ is even, the unpaired position $m$ contributes $\lfloor x/m\rfloor$.

## Conjecture 2: how many points can have equal degree?

For $k=2m+1\ge3$, every degree occurs at most $2m(m+1)=(k^2-1)/2$ times, for every interval length. The conjectured upper bound is $k^2$.

Indeed, the first argument of the minimum is nondecreasing in $x$. The second is either $\lfloor N/b\rfloor$ or $\lfloor N/b\rfloor-1$, by addition with remainder. Hence for *any* $x\le y$ on the left half, $P_j(y)\ge P_j(x)-1$. If $y-x\ge m(m+1)$, the middle position gains at least $m+1$, whereas the $m$ pairs together lose at most $m$. Thus $c_N(y)>c_N(x)$. Points of a given degree on the left lie in an integer interval of diameter at most $m(m+1)-1$ and so number at most $m(m+1)$. Reflection gives the claimed bound on the whole interval.

The restriction to nontrivial odd lengths matters. If one interprets “odd positive integer” in isolation to include $k=1$, every point belongs to exactly one singleton progression, making the printed assertion false for that degenerate convention.

## Conjecture 1: the maximum has an eventual additive period

Let $L=\operatorname{lcm}(1,\ldots,h)$ and $M(N)=\max_{0\le x\le N} c_N(x)$. For $N\ge 2hL$, we have

$$
M(N+2L)=M(N)+
\sum_{0\le j<h-j}\frac{2L}{h-j}
+\begin{cases}L/(h/2),&h\text{ even},\\0,&h\text{ odd}.\end{cases}
$$

To see where the maximum is attained, take any position on the left half. If $x+L$ is still on the left, shifting from $x$ to $x+L$ preserves the second argument of every paired minimum exactly, since $b\mid L$. The first argument can only increase. The optional middle term can only increase as well. Reflection and repeated shifts therefore put a maximizer in the band $0\le N-2x<2L$.

Throughout this band, $j(N-x)\le bx$ whenever $j<b$. Indeed, $(b-j)N\ge N\ge2hL>h(N-2x)$, and rearranging gives $hx>jN$. Thus every pair contributes the second expression there. The map $x\mapsto x+L$ bijects the band for $N$ with that for $N+2L$: it preserves $N-2x$, and translating back gives a nonnegative position because $N\ge 2hL$. Each pair gains exactly $2L/b$; the middle term, if present, gains $L/(h/2)$. This increment is independent of $x$, so the same identity holds for the maxima.

For $k=5$ this gives period 24 and increment 20, precisely the example in the paper. No assertion of minimal period is needed.

The [least-period calculation](Periods.md) determines the least possible shifts and their exact starting points for odd lengths through thirteen. At length nine the least shift is 1,680; the shift of 6,720 displayed in Appendix A is a nonminimal multiple.

## Lean verification

**Correction to Appendix A:** the sharp multiplicity for thirteen-term progressions is 38, whereas the paper's computed table gives 36. See the [witness, finite upper bound, and replay](Sharp.md).

**Beyond the table:** the sharp multiplicity for fifteen-term progressions is [44](Fifteen.md).

[`PeriodicDegree.lean`](PeriodicDegree.lean) proves Conjecture 1 from Observation 1's slot formula. Its `cmax_translate` works for any positive common multiple $L$ and uses the sufficient threshold $N\ge10(h+1)L$. The shorter argument above gives $N\ge2hL$.

[`ConjectureTwo.lean`](ConjectureTwo.lean) states the bound directly for the cardinality of the set of actual progressions. [`Bridge.lean`](Bridge.lean) proves the bijection with the slot count; [`Multiplicity.lean`](Multiplicity.lean) proves the multiplicity bound.

Run `OMA_FC=/absolute/path/to/formal-conjectures sh check.sh` with the Mathlib cache for formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Lean 4.33.1 reports only `propext`, `Classical.choice`, and `Quot.sound`.

**Provenance.** The conjectures and the single-slot count are from the cited paper. The paired-slot proof above was developed for the [Left to Solve event](https://lefttosolve.com/p/Erdos142.erdos_142.variants.isTheta) by [@asher-lanzone](https://lefttosolve.com/a/asher-lanzone) with OpenCode (`gpt-6.2-astra`). Publication of this note is not project credit or a determination of historical priority.
