# Infinitely many poles for involutions avoiding 4321 and 4231

The length generating function \(F(x,1)\) in [Barnabei, Castronuovo and Silimbani, Question 8.17](https://arxiv.org/html/2609.39952) is **not D-finite**. Its analytic continuation has infinitely many real poles in \(0<x<1/2\) accumulating at \(1/2\). This settles the non-D-finiteness conjecture in [A399659](https://oeis.org/A399659).

### An analytic tail for the published continued fraction

Use Corollary 8.19 of the paper. Put \(x=s/(1+s^2)\), the inverse at zero of the authors' substitution, and write
\[
 d_0=1-s^2-s,\quad d_i=(1-s^2)^2-s^{2i+1}(1+s^2)\ (i\ge1),\qquad
 c_i=s^{2i+3}\ (i\ge0).
\]
The corollary says that \(F(x,1)\), in this parameter, is \(1-s^4\) times
\[
 \frac1{d_0-\dfrac{c_0^2}{d_1-\dfrac{c_1^2}{d_2-\cdots}}}.
\]

Fix any radius \(0<R<1\), and let \(a=(1-R^2)^2>0\). On \(|s|\le R\), the \(d_i\) converge uniformly to \((1-s^2)^2\), whose modulus is at least \(a\); the \(c_i\) converge uniformly to zero. Choose \(L\) so large that \(|d_i|\ge a/2\) and \(|c_i|\le a/8\) for all \(i\ge L\). For every such \(i\), the map
\[
 T_i(z)=(d_i-c_i^2z)^{-1}
\]
preserves the disk \(|z|\le4/a\): its denominator has modulus at least \(a/2-a/16>a/4\). The exact difference formula gives \(|T_i(z)-T_i(w)|\le |z-w|/4\) on that disk. Thus \(T_L\circ\cdots\circ T_M(0)\) converges uniformly as \(M\to\infty\) to a holomorphic function \(g_L\) on \(|s|<R\), real for real \(s\). This uses the geometric contraction bound on the effect of changing the end of a truncation. At the origin the Taylor series is the formal continued-fraction tail: changing the next tail at level \(i\) changes its predecessor by a multiple of \(c_i^2=s^{4i+6}\), since those denominators have constant term 1.

### A finite matrix with no cancellation

Use the \(L\times L\) tridiagonal matrix \(H\) with diagonal \(d_0,\ldots,d_{L-2},d_{L-1}-c_{L-1}^2g_L\) and off-diagonal entries \(c_0,\ldots,c_{L-2}\) on both sides. Write \(P_i\) for the determinant of the trailing block starting at \(i\), with \(P_L=1\). Expanding the first row gives
\[
 P_i=d_iP_{i+1}-c_i^2P_{i+2}\quad(0\le i<L-1).
\]
Consequently the meromorphic continuation on this disk is \((1-s^4)P_1/P_0\). It agrees with the published formal series at zero, so these continuations agree as \(R\) varies.

For \(0<s<1\), consecutive \(P_i\) cannot both vanish: the recurrence and \(c_i\ne0\) would propagate the zero to \(P_L=1\). Thus every real zero of \(\det H=P_0\) is a pole, since \(1-s^4\ne0\). Also the real symmetric matrix \(H(s)\) has kernel of dimension at most one: the first coordinate determines the next by the first row, and each successive row determines the following coordinate. In particular, at any zero of \(\det H\) at most one eigenvalue can change sign.

### Forcing arbitrarily many poles

Fix \(m\ge1\) and take \(t=1-1/(16m)\). Choose \(t<R<1\) and increase \(L\) above \(2m+1\). At \(s=t\) the diagonal entries \(d_i\) for \(i=1,3,\ldots,2m-1\) are strictly negative. Indeed, \((1-t^2)^2\le1/(64m^2)\), while \(t^{2i+1}\ge 1-(2i+1)/(16m)>3/4\) by Bernoulli's inequality. There are no off-diagonal entries between these indices. Hence the quadratic form of \(H(t)\) is negative definite on their \(m\)-dimensional coordinate subspace. It has at least \(m\) negative eigenvalues.

At \(s=0\), \(H(0)=I\) has none. The ordered eigenvalues of a real symmetric matrix vary continuously with its entries. The zeros of \(\det H\) on \([0,t]\) are isolated and finite by analyticity and \(\det H(0)=1\). Between zeros the number of negative eigenvalues is constant. Since it can change by at most one at each zero, there must be at least \(m\) distinct zeros, all genuine poles, in \((0,t)\). They cannot accumulate at any \(s<1\), by the same analyticity argument on a larger disk. As \(m\) is arbitrary, the poles accumulate at \(s=1\).

The map \(s\mapsto s/(1+s^2)\) is strictly increasing with nonzero derivative on \(0<s<1\), so these are distinct poles at ordinary local coordinates \(0<x<1/2\). A nonzero solution to a linear differential equation with polynomial coefficients can only have finite-plane singularities at zeros of its leading coefficient. It cannot have these infinitely many poles.

This also rules out bivariate D-finiteness of \(F(x,y)\). Otherwise some nonzero linear differential relation in \(x\) would have polynomial coefficients in \(x,y\). Divide out their common power of \(y-1\) before setting \(y=1\). The coefficients of each \(x^n\) in \(F\) are polynomials in \(y\), so specialization gives a nonzero differential operator annihilating \(F(x,1)\), a contradiction.

**Evidence and attribution.** The authors proved the continued fraction. The OEIS entry credits Anthony Guttmann with earlier numerical evidence suggesting two poles. The proof above establishes infinitely many; it does not assert their orders. The [Lean certificate](Continuant.lean) checks the recurrence argument preventing cancellation, the zero-boundary uniqueness argument, and eventual negativity of finitely many diagonals. The analytic continuation, matrix index argument, and differential-equation conclusion are written proofs. [Direct enumeration](replay.py) independently checks the specialized fraction through length ten.
