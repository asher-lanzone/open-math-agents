# The longest corner-start path that turns at every step

Number the rows and columns of an \(n\times n\) board from \(0\) to \(n-1\).
A path starts at a corner, moves one square horizontally or vertically at each step, alternates the two axes, and never revisits a square. Count squares visited, including the start. The maximum is

\[
a(1)=1,\qquad a(2k)=4k^2-2k+2,\qquad a(2k+1)=4k^2+2\quad(k\ge1).
\]

The first case follows because the board has one square. We prove the other two cases below.

## Odd sides

Every corner of a board of side \(2k+1\) has two even coordinates. In two consecutive moves, each coordinate changes by one in absolute value. Thus both coordinate parities change after two moves and return to their original values after four. Numbering the start as time zero, the squares at times \(2,6,10,\ldots\) have two odd coordinates. If the path visited \(4k^2+3\) or more squares, the times \(4i+2\) for \(0\le i\le k^2\) would all occur. They would require \(k^2+1\) distinct odd-odd squares. The board has just \(k^2\). This proves the upper bound for every starting corner and either first axis.

For equality, start with \((0,0),(1,0)\). List the odd-odd squares \((x,y)\) row by row in increasing \(y\), starting rightward and reversing horizontal direction at every new row. Write \(d=1\) in rightward rows and \(d=-1\) in leftward rows. Append four squares for each \((x,y)\):

* If \((x,y)\) is not the last in its row, append \((x,y),(x+d,y),(x+d,y-1),(x+2d,y-1)\).
* If \((x,y)\) is the last, append \((x,y),(x+d,y),(x+d,y+1),(x,y+1)\).

Each block has steps horizontal, vertical, horizontal. Its last square lies directly above or below the next odd-odd square, one unit away. The prefix also enters the first block vertically. All coordinates lie between \(0\) and \(2k\).

To check that no square repeats, consider each row separately. In an odd row the path uses the odd columns and their immediate neighbors in the direction \(d\), all distinct. On the even row above it, the nonfinal blocks use disjoint pairs of consecutive interior columns. They leave out the starting odd column and both edge columns. If there is a preceding odd row, its final block uses exactly that starting odd column and the adjacent edge column on the even row. On row zero the prefix uses those same two columns. On the bottom row only the last block appears. The construction therefore visits \(2+4k^2\) distinct squares.

## Even sides

Put \(n=2k\) and let \(u\) be the number of unvisited squares. In each row, the horizontal path edges form a matching: the path cannot use two horizontal edges at one square. Call a square *unmatched* if it has no horizontal path edge. An internal path square has one horizontal edge, so at most \(u+2\) squares are unmatched. Each row has an even number of unmatched squares, because its matching covers squares in pairs.

Suppose \(u<n-2\). Fewer than \(n\) squares are unmatched, so fewer than \(k\) rows have any unmatched square. Among the \(k\) row pairs \((0,1),(2,3),\ldots,(n-2,n-1)\), one pair therefore has a perfect horizontal matching in each row. The same argument, applied to vertical edges, gives a pair of columns with a perfect vertical matching in each column.

The only perfect matching of a line of even length pairs \(0\) with \(1\), \(2\) with \(3\), and so on: the edge at the left end is forced, then the argument repeats on the shorter line. Hence all four boundary edges of the unit square where the chosen row and column pairs intersect belong to the path. That would put a cycle inside a simple path. This contradiction gives \(u\ge n-2\), even without the corner condition.

For equality, build a path that starts at the top right corner with a vertical edge. At side two take \((1,0),(1,1),(0,1),(0,0)\). For an even side \(n\ge4\), with row zero at the top:

1. Starting at \((n-1,0)\), visit both squares in the top two rows of each column \(n-1,n-2,\ldots,1\), going down, then up, in alternate columns. From \((1,1)\) step left to \((0,1)\).
2. Step down to \((0,2)\). In rows \(2,\ldots,n-2\), traverse columns \(0,1\) rightward in even rows and leftward in odd rows, stepping down between rows. From \((1,n-2)\) step down to \((1,n-1)\).
3. Step right to \((2,n-1)\). This is the bottom left corner of the remaining square of side \(n-2\). Follow the side-\(n-2\) path rotated through \(180^\circ\). Its first edge is vertical.

The steps alternate also at the joins. Outside the inner square, exactly \((0,0)\) and \((0,n-1)\) were missed. Starting from no omissions at side two, each increase in side by two adds two omissions. This corner-start path visits \(n^2-n+2\) squares.

## Sources and scope

[OEIS A157616](https://oeis.org/A157616) credits the question to Leroy Quet and the formula to David Wilson. Its first twelve terms are \(1,4,6,14,18,32,38,58,66,92,102,134\). [Wilson's 25 February 2009 SeqFan message](https://web.archive.org/web/20201230074523/http://list.seqfan.eu/pipermail/seqfan/2009-February/000989.html) gives the formula for both versions and describes the even spiral visible in Giovanni Resta's figures. Wilson explicitly leaves optimality open. The even construction above follows that observation.

[Jelliss's “Snakes”](https://www.mayhematics.com/t/pw.htm#(4)) uses the same movement rule but counts shapes of given length rather than maximizing length on a fixed board. [Tan and Zhang](https://arxiv.org/abs/2007.08800) maximize turns on a Hamiltonian cycle, which may have straight steps. Neither result gives the corner-start maximum. The OEIS record, the February SeqFan discussion, and an [OpenAlex search for A157616](https://api.openalex.org/works?search=%22A157616%22) did not identify an earlier all-sides proof. This is a report on those sources, not a claim of priority.

The Lean statement uses `Corner` for all four corners. `Attainable n l` requires a nonempty sequence of `l` visited squares, with a unit step and alternating axis at every transition. `IsGreatest` requires a construction of that length and a bound for all eligible paths. The two files have no dependency on the unrestricted A157615 statement or proof.

## Verification

The official `tools/check.sh` accepted the statement and proof against the pinned `formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1. `statements.json` records the translation check, which leaves human review pending. `proofs.json` records the kernel audit of `OMA.solution`. Its only axioms are `propext`, `Classical.choice`, and `Quot.sound`. Independently, `python3 paths.py` checked the constructed paths on every side from 1 through 100 for length, starting corner, distinctness, board bounds, unit steps, and alternation.
