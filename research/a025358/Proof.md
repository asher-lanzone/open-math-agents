# Integers with exactly two representations by four positive squares

Robert Israel's [2017 conjecture for A025358](https://oeis.org/A025358) is true. The even members are exactly
\[
 4^a s,\qquad a\ge0,\quad s\in\{34,36,50,54,68,74,86,94,116\}.
\]
The odd members are exactly \(31,37,39,43,45,47,49,57,61,69,71,77,81,83,107,113,131,149\). Reorderings do not count as new representations; equal squares are allowed.

**Descent.** If \(8\mid n\), every representation by four squares uses four even integers. Indeed the residues of squares modulo eight are \(0,1,4\), and a sum with two or four odd squares cannot be zero modulo eight. Dividing each integer by two is a bijection with the representations of \(n/4\); nonzero entries remain nonzero. It suffices to classify \(8\nmid n\). Every even seed above has valuation one or two, so multiplying it by four any number of times preserves its count.

**A uniform cutoff.** Let \(r_j(n)\) count ordered signed representations by \(j\) integer squares, allowing zeros. By Jacobi's four-square identity, \(r_4(n)=8\sum_{d\mid n,\,4\nmid d}d\). This is at least \(6n\) when \(8\nmid n\): for odd \(n\) use the divisor \(n\); for \(n=2m\) or \(4m\) with \(m\) odd, the divisors \(m,2m\) contribute \(24m\).

For \(s>0\) the two-square identity gives \(r_2(s)\le 4\prod_{p^a\parallel s,\,p\equiv1\pmod4}(a+1)\). In particular \(r_2(s)\le8s^{1/4}\). To see the constant, for \(p\ge17\) use \(a+1\le2^a\le p^{a/4}\). For \(p=5\) one has \(a+1\le(3/2)5^{a/4}\): check \(a=0,1,2\), then use \((a+2)/(a+1)\le4/3<5^{1/4}\). For \(p=13\) the analogous bound is \((4/3)13^{a/4}\), checking \(a=0,1\) and using \(3/2<13^{1/4}\) afterwards. The exceptional constants multiply to two.

Fix one coordinate in a three-square representation. Since \(r_2(0)=1\), we obtain \(r_3(n)\le(2\sqrt n+1)\,8n^{1/4}\) for \(n\ge1\). At most \(4r_3(n)\) of the four-square representations have a zero. If \(n\ge65536=16^4\), then \(2\sqrt n+1\le(5/2)\sqrt n\) and \(4r_3(n)\le80n^{3/4}\le5n\). For \(8\nmid n\) this leaves at least \(n>768\) ordered signed representations having no zero. A single unordered representation accounts for at most \(4!\,2^4=384\) of these. Hence at least three unordered representations exist.

**Finite part.** [`classify.py`](classify.py) computes four rows of unbounded knapsack counts for \(n<65536\), using the positive square sizes in increasing order. After processing size \(s\), row \(h\) stores the number of multisets of \(h\) squares of size at most \(s\). The update adds row \(h-1\) at \(n-s\), already updated at \(s\), to the old entry: removing one copy of \(s\) bijects the added multisets with that row. The initial empty multiset gives row zero at zero. Filtering row four for value two produces exactly the odd list and nine even seeds above. The cutoff and descent prove these finite lists exhaustive. The published b-file already contains the seeds and odd members; it does not by itself establish exhaustiveness.
