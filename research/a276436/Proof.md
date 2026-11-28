# A276436: exactly four coefficients vanish

For Yuriy Sibirmovsky’s nested generating function

$$F(x)=x+\bigl(x+(x+\cdots)^3\bigr)^2,$$

the zero coefficients have degrees **0, 3, 5, and 8**. This resolves the first of the conjectures in [A276436](https://oeis.org/A276436). It does not settle eventual monotonicity or the existence of the successive-ratio limit.

## Proof

Use [H. H. Rugh’s tree interpretation (2016)](https://math.stackexchange.com/a/1911932). A vertex at level $j$, starting with level 1 at the root, either becomes a leaf or has exactly $j+1$ ordered children. Expanding one such vertex adds $j$ leaves. Hence expanding one vertex at each of the first $k$ levels gives $1+T_k$ leaves, where $T_k=k(k+1)/2$. At any subset of levels $2,\ldots,k$ one may expand **two** vertices instead of one. The preceding level supplies at least two children, so these choices are independent. Every resulting leaf count occurs with positive coefficient.

Write $n-1=T_k+r$ with $0\le r\le k$. For $n\ge9$ we have $k\ge3$. If $r=0$, use the basic construction. If $2\le r\le k$, double the branching at level $r$. If $r=1$, then $k\ge4$ (the $k=3$ case would give $n=8$). Start instead with $k-1$ levels and double the branching at levels $2$ and $k-1$. The excess is $T_{k-1}+2+(k-1)=T_k+1$. This covers every $n\ge9$. Through degree 8 the expansion is $x+x^2+2x^4+x^6+6x^7$.

The [Lean proof](../../proofs/oeis-a276436.lean) proves the zero set directly for the nested polynomial, including stabilization. Independent truncated multiplication reproduced the 50 published coefficients. Rugh's tree interpretation and his observation on the ratio limit are prior work; eventual monotonicity and ratio convergence remain open.
