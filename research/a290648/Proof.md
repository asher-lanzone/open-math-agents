# The minimum enclosing layer of a polyiamond

Let \(p(n)\) be the least edge perimeter of an \(n\)-triangle polyiamond (A067628). Let \(a(n)\) be the least number of triangles in the enclosing layer of such a region (A290648). A layer consists of the exterior triangles sharing **at least a vertex** with the region. This is Yang's definition of a layer, not the edge-only site perimeter of Fülep and Sieben. It agrees with the original author's boundary discussion and the value 12 for one triangle. The optimizing regions constructed below have no holes. Allowing holes among the competitors does not improve the answer.

**Theorem.** For every \(n\ge1\),
\[
  a(n)=2p(n)+6-\mathbf 1_{\{p(n+1)<p(n)\}}.
\]
The area's zero convention separately gives \(a(0)=6\). The Harary–Harborth formula says that \(p(n)\) is the least integer of the same parity as \(n\) not below \(\sqrt{6n}\), so the answer contains no further optimization.

At \(n=6k^2-1\), \(k\ge1\), the conjecture predicts \(12k+8\); the answer is \(12k+7\). In particular, the first disagreement \(a(5)=19\), not 20, was already visible in the sequence's original 2017 data. The mathematical contribution here is the matching lower bound for arbitrary polyiamonds and the corrected all-area formula, not discovery of the numbers 19 or 23.

## A lower bound for every shape

Use lattice coordinates with edge directions \(u=(1,0),v=(0,1),z=(-1,1)\). Measure area in unit triangles, twice ordinary coordinate area. For a nonempty connected union \(T\) of unit triangles, write \(P\) for its number of boundary edges, \(b\) for its layer size, and
\[
  w=\operatorname{width}_x(T)+\operatorname{width}_y(T)
      +\operatorname{width}_{x+y}(T),
\]
where width is maximum minus minimum. We prove
\[
 b\ge 2w+6,\qquad P>w\ \Longrightarrow\ b\ge 2w+7. \tag{1}
\]

The regular unit hexagon \(H\) centered at a lattice vertex is a translate of the sum of the three segments \([0,u],[0,v],[0,z]\), and consists of the six incident triangles. Extruding a connected compact polygonal union by one such segment increases normalized area by at least twice its transverse coordinate width. Indeed every nonempty line section parallel to that segment gains at least one unit of length when added to \([0,1]\); the projection of the connected union is an interval. The change of coordinates for each direction has determinant one. On line sections containing two intervals separated by a positive gap, the increase is strictly greater than one. For a convex polygon the bound is an equality.

The filled layer is exactly \(T+H\). It suffices to check a single unit triangle \(\Delta\), because Minkowski addition distributes over unions. The stars at its three vertices lie in \(\Delta+H\) and contain \(3\cdot6-3\cdot2+1=13\) different triangles. The convex set \(\Delta+H\) also has normalized area 13: \(\Delta\) has width one in each coordinate, and each of the three pairs of different extrusion directions adds one to a subsequent transverse width. Thus its area is \(1+2(1+1+1)+2\cdot3\). The closed union of stars exhausts that polygon.

Extrude \(T\) by the same three segments. The successive transverse widths sum to \(w+3\), independently of the order, since the determinant of any two generators is \(\pm1\). This proves \(b\ge2w+6\).

For strictness, dissect the lattice into unit strips parallel to each of its three edge directions. The triangles of a strip form a chain under adjacency across edges not parallel to the strip. In each occupied strip count the maximal consecutive runs of triangles of \(T\). Each run has two ends, each an exposed nonparallel edge. Over all three directions every exposed edge occurs at an end exactly twice, because it is nonparallel to exactly two directions. Thus the total number of runs is \(P\) (also Yang, Theorem 1). The number of occupied strips, summed over the three directions, is \(w\), by connectedness. If \(P>w\), some strip has two runs. A line through the interior of this strip, parallel to its sides, intersects both runs in intervals separated by a gap: each missing triangle between the runs intersects each such line in positive length. Extrude in this direction **first**. The strict area gain on this positive-measure family of sections proves the strict inequality in (1). The layer size is integral.

Let \(Q\) be the intersection of the six supporting halfplanes at the extreme \(x,y,x+y\) coordinates of \(T\). It is a convex lattice polygon tiled by unit triangles: all six bounds are integral, and any nonparallel pair of defining lines meets at a lattice point. It contains \(T\) and has the same three widths. Each occupied strip of \(Q\) has one run, so its edge perimeter is \(w\). Its area \(q\) in unit triangles satisfies
\[
 q\ge n,\qquad q\equiv w\pmod2,\qquad \sqrt{6q}\le w.
\]
The parity follows by counting triangle-edge incidences, and the last bound follows from \(p(q)\le w\) and Harary–Harborth.

Write \(m=\lceil\sqrt{6n}\rceil\). If \(w\ge p(n)\), (1) gives \(b\ge2p(n)+6\). Otherwise \(w\ge m\) and \(p(n)\le m+1\) imply \(w=m=p(n)-1\). The area \(n\) then has the opposite parity to \(w\), so \(q\ge n+1\) and \(w\equiv n+1\pmod2\). Now \(\sqrt{6(n+1)}\le w\); the perimeter formula gives \(p(n+1)=w\) (it cannot be smaller than \(m\)). Also \(P\ge p(n)>w\), so the strict part of (1) gives \(b\ge2p(n)+5\). This proves precisely the claimed lower bound in both cases.

## Matching constructions

For any edge-connected polyiamond \(T\), its layer has at most \(2P+6\) triangles. Here is an incidence proof that also allows holes. Let \(V,E,n\) be the vertex, edge and face counts of its closed cell complex, and \(h\) the number of bounded complementary components. Euler gives \(V-E+n=1-h\); \(2E=3n+P\). Count the incidences between a vertex of \(T\) and a triangle outside \(T\): there are \(6V-3n\). An outside triangle with \(j>0\) vertices in \(T\) is counted \(j-1\) times too many. This surplus is at least the number of its sides exposed by \(T\), except when all three sides are exposed, in which case it is one short. Each such triangle is a distinct one-triangle hole. Hence
\[
 b\le6V-3n-P+h=2P+6-5h\le2P+6.
\]

Take the nested spiral of minimum-perimeter polyiamonds, whose first \(n\) triangles attain \(p(n)\) for **every** \(n\) (Harary–Harborth; stated explicitly in Yang, Theorem 3). The bound just proved gives \(a(n)\le 2p(n)+6\) always.

Suppose \(p(n+1)<p(n)\). The perimeter formula and monotonicity of the square root force \(p(n+1)=p(n)-1\). If the next triangle of the spiral shares \(r\) edges with its prefix \(T\), then the perimeter changes by \(3-2r\), hence \(r=2\). All three vertices of the added face already belong to \(T\). The filled layer is the union of the stars of the vertex set, so the two prefixes have **identical filled layers**. The smaller prefix has one more triangle in its layer than the larger prefix. Applying the general bound to the larger one gives
\[
 a(n)\le 2p(n+1)+6+1=2p(n)+5.
\]
The spiral prefixes are hole-free; the outside fan at each boundary vertex joins the successive boundary edges into an edge-connected enclosing layer. Together with the lower bound this proves the theorem.

## Verification and scope

- At the repository root, run `tools/check.sh statements/oeis-a290648.lean`, then `tools/check.sh proofs/oeis-a290648.lean` with the pinned Lean checkout. The Lean result negates the universal assertion by building a five-cell animal and evaluating its layer. The all-area replacement above has a written proof.
- `python3 exhaust.py 13` enumerates every edge-connected animal up to translation through size 13, keeping rotations distinct. It independently counts the actual vertex stars and exposed edges. The enumeration checks both inequalities in (1), the universal upper bound, and the corrected minimum at each size. At size 13 alone there are 110,194 translation classes. See `exhaustive.txt`.
- `Prior.md` distinguishes the earlier perimeter, layer-growth, and site-perimeter theorems and records the public project/sequence checks.
