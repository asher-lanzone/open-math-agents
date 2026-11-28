# Equilateral triangles in a complete odd regular polygon

For odd \(n\ge1\), the sides and diagonals of a regular \(3n\)-gon bound exactly
\[
 n\left(\frac{(n+1)^3}{2}-3n\right)
\]
equilateral triangles. This proves Vilim Lendvaj's 2024 conjecture in [A238822](https://oeis.org/A238822). A side of the triangle may pass through intermediate intersections. Its endpoints must lie on the actual chords.

Write \(N=3n\) and label the polygon vertices by \(\mathbb Z/N\). Each chord has a unique expression joining \(c-i\) to \(c+i\) with \(1\le i\le (N-1)/2\): its midpoint label \(c\) exists because 2 is invertible modulo \(N\). Its perpendicular direction is the unoriented radial line through vertex \(c\). The three directions of an equilateral triangle therefore have labels \(c,c+n,c+2n\). These sets partition the \(N\) directions into \(n\) congruent groups. Fix \(c=0\) and let \(i,j,k\) be the three positive index choices, in this order.

Two of these chords meet, allowing common endpoints, precisely when
\[
 |i-j|\le n,\qquad n\le i+j\le 2n.
\]
Indeed the first chord cuts off the arc \([-i,i]\) in cyclic vertex coordinates. The endpoints of the second have labels \(n-j,n+j\). Their circular distances from zero are \(|n-j|\) and \(\min(n+j,2n-j)\), respectively, in increasing order. They lie on opposite sides of the first chord, or meet it at an endpoint, exactly when \(i\) lies between those distances. Rotation gives the same test for the other two pairs.

The pairwise tests are symmetric in \(i,j,k\). For sorted values \(u\le v\le w\) they reduce to \(u+v\ge n,\ v+w\le2n\), which already imply \(w-u\le n\). Write \(n=2h+1\). The possible medians are \(v=n-s\), \(0\le s\le h\). At a fixed median the smallest index may range from \(\max(1,s)\) to \(v\), and the largest from \(v\) to \(n+s\). Thus there are \(L=n-2s-\mathbf1_{s=0}\) choices strictly below and \(R=2s\) strictly above. Accounting for repeated indices gives \(6LR+3L+3R+1\) **ordered** triples. Their sum is
\[
 \sum_{s=0}^{h}\bigl(12s(n-2s)+3n+1\bigr)-3
 =4(h+1)^3-3=\frac{(n+1)^3}{2}-3.
\]

It remains to remove triples concurrent at one point. By Heineken's odd-polygon theorem, no three diagonals of an odd regular polygon concur in its interior. See [Poonen and Rubinstein, introduction and reference [6] to Heineken (1962)](https://arxiv.org/abs/math/9508209). Polygon sides cannot create interior concurrency. At any polygon vertex \(v\), the unique chord in direction \(c\) incident with it joins \(v\) to \(2c-v\). It exists unless \(v=c\). Exactly \(N-3\) vertices therefore give a concurrent triple in the chosen directions: every vertex except \(0,n,2n\). Different vertices yield different triples. Every remaining triple bounds one equilateral triangle, and that triangle determines its three supporting chords. Subtracting \(N-3\) and multiplying by \(n\) proves the formula, including \(n=1\).

Howroyd's 2024 exact enumeration already groups chords by direction. Heineken's nonconcurrency result is also prior work. The calculation above evaluates the median sum and removes the endpoint degeneracies to obtain Lendvaj's polynomial.

**Verification and sources.** The [Lean statement](../../statements/oeis-a238822.lean) defines the chord segments as slices of the closed unit disk and uses the unique direction-group indexing justified above. The [Lean proof](../../proofs/oeis-a238822.lean) derives the odd-case nonconcurrency needed here by the cyclotomic automorphism that doubles angles; it does not assume Heineken’s theorem. The [even case](Even.md) has a written proof. The original [2013 question](https://web.archive.org/web/20240505232558/http://list.seqfan.eu/oldermail/seqfan/2013-April/011012.html), [Resta’s computed values](https://web.archive.org/web/20240505232558/http://list.seqfan.eu/oldermail/seqfan/2013-April/011022.html) and the [follow-up](https://web.archive.org/web/20240505232609/http://list.seqfan.eu/oldermail/seqfan/2013-April/011024.html) distinguish chords from their infinite extensions. The 32 [OEIS revisions](https://oeis.org/history?seq=A238822) include Lendvaj’s odd formula and Howroyd’s exact computation. No prior proof of the odd formula or closed even formula was found.
