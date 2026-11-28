# The smallest triangle determined by grid lines

Let \(a(n)\) be the reciprocal of the least positive area of a triangle bounded by three lines, each through two points of \(\{0,\ldots,n-1\}^2\). The triangle need not be inside the grid. Then **\(a(n)\) is an integer for every \(n\ge2\)**, as Giovanni Resta conjectured in [A234566](https://oeis.org/A234566). Moreover \(a(n)\sim4n^6\).

**Determinants.** Write the three line equations as \(a_i x+b_i y+c_i=0\) with primitive integer normals \(v_i=(a_i,b_i)\). Put \(N=n-1\). Each normal coordinate has absolute value at most \(N\), since a normal can be obtained by rotating an endpoint difference and dividing by its coordinate gcd. Put \(D_{ij}=\det(v_i,v_j)\) and let \(\Delta\) be the determinant of the three rows \((a_i,b_i,c_i)\). The triangle is nondegenerate precisely when \(\Delta D_{12}D_{23}D_{31}\ne0\), and its reciprocal area is
\[
 \frac{2|D_{12}D_{23}D_{31}|}{\Delta^2}.
\]
Indeed, the homogeneous coordinates of the vertices are the cross products of pairs of rows; their last coordinates are the three \(D_{ij}\). The determinant of the three cross products is \(\Delta^2\). Dividing through by the last coordinates gives the ordinary twice-area determinant. There are finitely many grid lines and the unit square already gives a nondegenerate triangle.

**Sharp bound on the numerator.** For three vectors in \([-N,N]^2\),
\[
 |D_{12}D_{23}D_{31}|\le2N^6.
\]
Scale to the unit square, then extend each nonzero vector radially to its boundary; this cannot decrease the product. Flipping individual signs, permuting vectors, and interchanging axes allow two of them to be \((1,x),(1,y)\), with \(x\le y\). If all three have first coordinate 1, the product is the product of the three gaps between their second coordinates. The sum of the two adjacent gaps is at most 2, so their product is at most 1 and the full product is at most 2. Otherwise take the third vector as \((z,1)\). Reflecting the vertical axis and adjusting signs and order if necessary gives \(z\ge0\). Now
\[
 (y-x)(1-xz)(1-yz)\le (1+y)(1+z)(1-yz)
 \le 2(1+yz)(1-yz)\le2.
\]
The middle inequality uses \((1-y)(1-z)\ge0\). The constant is attained by \((1,-1),(1,1),(0,1)\).

Consequently all reciprocal areas are at most \(4N^6\), and whenever \(|\Delta|\ge2\) they are at most \(N^6\). It suffices to exhibit an integral reciprocal greater than this latter bound, or to check a small grid directly.

**Large grids.** Write \(m\) for the largest odd number at most \(n\). Resta's three pairs of points in the \(m\times m\) grid give primitive line rows
\[
 (2-m,m-1,1-m),\quad (2-m,3-m,(m-2)^2),\quad
 (m-1,-1,-(m-1)(m-3)/2).
\]
Substitution gives \(|\Delta|=1\) and reciprocal area
\[
 L(m)=4(m-2)^2(m^2-3m+1)(m^2-3m+3).
\]
For \(m\ge9\), \(1-2/m\ge7/9\), \(1-3/m+1/m^2\ge55/81\), and \(1-3/m+3/m^2\ge57/81\), since all three expressions increase there. Hence \(L(m)/m^6\ge L(9)/9^6=614460/531441>1\). As \(N\le m\), the construction excludes every \(|\Delta|\ge2\) minimizer for \(n\ge9\). It also gives \(L(m)\le a(n)\le4(n-1)^6\); both ends are asymptotic to \(4n^6\).

**Small grids.** For \(n=5,7\), Resta's reciprocals 5148 and 89900 already exceed \((n-1)^6\). These additional witnesses, listed as pairs of grid points on the three lines, cover the remaining cases except \(n=3\):

| \(n\) | first pair | second pair | third pair | reciprocal |
|---|---|---|---|---:|
|2|00–10|00–11|01–10|4|
|4|00–32|01–20|03–10|770|
|6|00–54|04–41|25–30|30566|
|8|02–67|06–74|37–50|219960|

Here \(xy\) denotes \((x,y)\). Each reciprocal exceeds \((n-1)^6\). Finally, the \(3\times3\) grid has only eight possible primitive normals up to sign: \((0,1),(1,0),(1,\pm1),(1,\pm2),(2,\pm1)\). Over their 56 triples the maximum absolute determinant product is 60. Thus \(|\Delta|\ge2\) gives reciprocal at most 30; the three lines 00–12, 02–21, 01–12 achieve 30 with \(|\Delta|=1\). Any better triangle must have \(|\Delta|=1\) and integral reciprocal. This proves the claim in every grid size.

The lower construction and small optimal values are prior work. The universal upper bound, the integrality argument and the resulting sharp asymptotic are the conclusions here. Resta's separate observation about the *largest* area is not needed.

**Verification and sources.** The [Lean statement](../../statements/oeis-a234566.lean) defines area from the actual intersections of pairs of grid lines. The [proof](../../proofs/oeis-a234566.lean) establishes integrality and the sharp determinant inequality; the asymptotic squeeze is the written deduction above. [Resta’s illustration](https://oeis.org/A234566/a234566.pdf) supplies the first nine minima; [the twelve OEIS revisions](https://oeis.org/history?seq=A234566) retain the integrality conjecture. The cited A018808 and A082044 concern related counts, not the integrality proof. The project record, full desk, exact-path histories and all-state PR search were empty for this target. No prior general proof located.
