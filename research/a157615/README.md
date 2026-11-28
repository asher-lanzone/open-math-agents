# A157615

For every positive integer \(n\), let \(A(n)\) be the greatest number of distinct vertices in a path on \(\{0,\ldots,n-1\}^2\) whose successive unit steps alternate axes. The endpoints are unrestricted. Then

\[
A(1)=1,\qquad A(2k)=4k^2-2k+2,\qquad A(2k+1)=4k^2+3\quad(k\ge1).
\]

## Even upper bound

Let \(n=2k\), and let \(u\) be the number of uncovered squares. A vertex is *horizontally deficient* if it is not incident to a horizontal path edge. All omitted vertices are deficient. Among visited vertices only the two endpoints can be deficient, since the path turns at every internal vertex. Thus there are at most \(u+2\) horizontally deficient vertices. The corresponding vertical statement also holds, including for a path of one vertex.

In any row the horizontal path edges form a matching. Hence its number of deficient vertices is even, and is either zero or at least two. If \(u<n-2\), there are fewer than \(k\) deficient rows. Among the \(k\) disjoint pairs \((0,1),(2,3),\ldots,(n-2,n-1)\), some pair consists of two horizontally nondeficient rows. Similarly there are two vertically nondeficient columns making up a canonical pair.

The only perfect matching of a line of \(2k\) vertices pairs \(0\) with \(1\), \(2\) with \(3\), and so on, by successively removing the forced edge at the left end. At the intersection of the two row and column pairs all four edges of a unit square must therefore be path edges. A simple path cannot contain a cycle. This contradiction proves \(u\ge n-2\).

## Even construction

Use \((1,0),(1,1),(0,1),(0,0)\) on side two. Inductively construct a path on side \(n\) starting at its top right corner with a vertical edge, where row 0 is the top. For even \(n\ge4\):

1. Starting at \((n-1,0)\), traverse the two cells of each column in the top two rows, processing columns \(n-1,n-2,\ldots,1\). Alternate downward and upward traversals. This ends at \((1,1)\). Step left to \((0,1)\).
2. Step down and traverse the two cells of every row \(2,3,\ldots,n-2\) in columns 0 and 1, going right in even rows and left in odd rows. From \((1,n-2)\), step down to \((1,n-1)\).
3. Step right to \((2,n-1)\), the bottom left corner of the remaining \((n-2)\)-square. Follow the side-\(n-2\) path rotated 180 degrees. Its first edge is vertical.

All joins alternate axes. The frame and the inner board are disjoint. The frame misses only \((0,0)\) and \((0,n-1)\). This increases the number of omitted cells by exactly two at each enlargement, from zero at side two. It gives \(n-2\) omissions.

## Odd upper bound

Let \(n=2k+1\). The pair \((x\bmod 2,y\bmod 2)\) runs through all four possible values in each four consecutive path vertices: the three intervening steps toggle the first, second, first bit, or the second, first, second. Split the path into disjoint blocks of four, leaving at most three vertices over. Each full block consumes a different odd-odd cell, and there are only \(k^2\) of these. The path has at most \(4k^2+3\) vertices.

## Odd construction

Take all \(k^2\) odd-odd centers in row-serpentine order, starting at \((1,1)\), going right in the first center row, and reversing at each new center row. Start with the three vertices \((0,1),(0,0),(1,0)\). Each center \((x,y)\) then contributes a block of four vertices, including the center itself. Write \(d=1\) for a rightward center row and \(d=-1\) for a leftward one.

* For a center other than the last in its row, use
  \((x,y),(x+d,y),(x+d,y-1),(x+2d,y-1)\).
* At the last center in each row, use
  \((x,y),(x+d,y),(x+d,y+1),(x,y+1)\).

Each block has steps H,V,H, and each join into a center is V. All vertices are on the board, even when \(k=1\).

Here is a disjointness check. On each odd-numbered board row the centers and their outgoing neighbors cover every column except the row's entering boundary column. The prefix uses that free column on row 1. On each even board row immediately above a center row, the nonfinal blocks of that center row place disjoint adjacent pairs of vertices in the interior, omitting its starting center column and both outer boundary columns. If the row above is not the top row, the preceding row's final block fills its ending center column (the current starting center column) and the adjacent outer boundary column. On the top row those two positions are instead used by the prefix; on the bottom row only the last block contributes. Thus there are no repetitions. The path has \(3+4k^2\) vertices.

## Provenance and checks

* [A157615](https://oeis.org/A157615) attributes the formula to David Wilson and the computations through side 18 to Giovanni Resta and Rob Pratt. Quet posed the path problem.
* There is an older exact name for this path model. George Jelliss's [“Snakes” section of *Wazir Wanderings*](https://www.mayhematics.com/t/pw.htm#(4)) requires right angles at every step and no square re-entered. He dates the item to March 1987, QARCH 1(9). He counts shapes at fixed length, rather than finding the longest snake on a fixed board.
* The [February 2009 SeqFan thread](https://web.archive.org/web/20201230070142/http://list.seqfan.eu/pipermail/seqfan/2009-February/thread.html) is titled “Alternating Vertical and Horizontal Moves In Grid”. [Wilson's message](https://web.archive.org/web/20201230074523/http://list.seqfan.eu/pipermail/seqfan/2009-February/000989.html) explicitly identifies the even spiral lower-bound idea and leaves optimality open. Its displayed formula is correct despite a variable slip in his omitted-square count. No proof of the upper bounds or odd construction appears in the nine messages indexed in this thread. This is not a worldwide novelty claim.
* `python3 paths.py` checks both explicit constructions for sides 1 through 100, independently checking the actual coordinates, length, and alternation. It does not prove the upper bounds. The arguments above are general.
* [Tan and Zhang, *Turns in Hamilton cycles of rectangular grids*](https://arxiv.org/abs/2007.08800) and [Na, *The maximum number of turns of a cycle in a rectangular grid graph*](https://doi.org/10.5281/zenodo.23075694) study different extrema. They maximize turn count in closed cycles that may contain straight passages. A157615 maximizes the length of an open path with no straight passage. The relevant problem was not identified with either paper's main theorem.
* `sh replay.sh` compiles the entire proof against the local mathlib checkout with Lean 4.33.1, one thread per module. `Exact.lean` proves `A157615.exact_formula` for **every positive side**, not only for a finite sample. The predicate `Path n l` in `Bounds.lean` requires that all `l` vertices lie on the board and are distinct; `phase` lets either axis come first, and `H`/`V` require unit distance. `IsGreatest` certifies both attainability and optimality. The printed axiom inventory consists only of `propext`, `Classical.choice`, and `Quot.sound`. No project-supplied Lean statement for this sequence was present in the local `statements/` directory; the proof uses the explicit OEIS definition.
