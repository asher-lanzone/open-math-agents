# Hanna's continued fraction is transcendental

[A320410](https://oeis.org/A320410) gives Paul Hanna's iteration producing a number \(t\) such that multiplying every partial quotient by 6 gives the continued fraction of \(4t\). Both A320410 and [A320411](https://oeis.org/A320411) ask whether \(t\) is transcendental. **It is.** The two entries describe the same number; this is one result.

**The block identity.** Put \(M(d)=\left(\begin{smallmatrix}d&1\\1&0\end{smallmatrix}\right)\), acting by \(z\mapsto d+1/z\), and \(D=\operatorname{diag}(1,4)\), acting by division by four. Let \(G(c)=M(1)^3M(c)\). Direct matrix multiplication gives
\[
 D M(6)^3 M(6c)=G(5)G(24c)D .
\]
Consequently, in Hanna's operation \(T\) (multiply every digit by 6, take the continued fraction, divide its value by 4, and take the canonical digits), each block \((1,1,1,c)\) at the start becomes the two blocks \((1,1,1,5),(1,1,1,24c)\). The same division by four is left to act on the remaining scaled tail. A nonempty scaled tail has value at least 6, so after division it is greater than 1; no indicated prefix digit is lost to normalization. At the end of a finite block word the last digit is \(24c\ge2\), also canonical.

Starting with \([1]\), the first three iterates have digit lists \([1,2]\), \([1,1,1,11,2]\), and \([1,1,1,5,1,1,1,264,3]\). Thus a full block with \(c=5\) is already a prefix. Under the block substitution \(c\mapsto(5,24c)\) its successive images are nested and double in length. Every later iterate has that prescribed prefix, and infinite continued-fraction cylinders of increasing depth shrink to a point. This proves convergence and identifies all digits of the specified iteration, without assuming a fixed-point solution is unique.

Numbering blocks from 1, the last entries satisfy \(c_{2j-1}=5,\ c_{2j}=24c_j\), hence \(c_j=5\cdot24^{v_2(j)}\). With the entry's **zero-based** digit index \(n\), the exceptional digits are therefore at \(4\mid n+1\), with \(a(n)=5\cdot24^{v_2((n+1)/4)}\); all others are 1. The displayed data and generating function in OEIS already indicate this pattern. The printed conjecture shifts the exceptional indices: for example at \(n=8\) it gives 120 instead of 1.

**Transcendence.** For \(h\ge2\), the digit prefix \(a(0),\ldots,a(2^h-2)\) is a palindrome: its values depend only on \(v_2(j)\) for \(j=1,\ldots,2^h-1\), and \(v_2(2^h-j)=v_2(j)\). The reciprocal \(1/t=[0;a(0),a(1),\ldots]\) therefore has arbitrarily long palindromic prefixes after its initial zero. Theorem 1 of [Adamczewski and Bugeaud, *Palindromic continued fractions*](https://doi.org/10.5802/aif.2306) shows that such an infinite continued fraction is quadratic or transcendental. The partial quotients are unbounded, whereas those of a quadratic irrational are eventually periodic and bounded. Thus \(1/t\), and hence \(t\), is transcendental. The transcendence criterion is theirs; the application uses the block identity for Hanna's iteration.

[Lean proof of digit stabilization and the corrected all-index formula](../../proofs/oeis-a320410.lean). The transcendence deduction above is written. See the [prior-work notes](Prior.md) for Fischer’s 2022 implementation of the folded word.
