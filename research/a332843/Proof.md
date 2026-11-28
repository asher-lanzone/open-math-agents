# A332843: two summands are the entire suffix

Éric Angelini and Tom Duff [asked in 2020](https://oeis.org/A332843) whether a pair of equal summands is forced when an integer \(N\) is written as the sum of three positive substrings of its own decimal expansion. Each admissible parent contributes the lexicographically first such triple to the sequence. A substring means consecutive digits, and the same occurrence may be used more than once: the first block is \(15=5+5+5\).

**Theorem.** Delete the leading digit of \(N\) and interpret the remaining digits as an integer \(s\). Every valid triple is a permutation of
\[
        (s,s,N-2s).
\]
In particular the conjecture holds, and there is at most one unordered triple for each parent. For example \(182\) forces \(82,82,18\). Knowing only that two terms repeat would not identify which substring must be repeated.

**Proof.** Write \(P=10^k\le N<10P\), \(N=dP+s\) with \(1\le d\le9\) and \(0\le s<P\). Positivity of the other two summands makes each summand a proper substring. A substring ending before the last digit is at most \(\lfloor N/10\rfloor\). A proper substring ending at the last digit either has length \(k\), and value \(s\), or has length less than \(k\), and value at most \(P/10\le N/10\). Thus every summand other than \(s\) is at most \(N/10\).

Now \(s<P\le dP=N-s\), so \(s<N/2\). With no copies of \(s\), the sum is at most \(3N/10\). With just one, the sum is at most \(s+2N/10<N\). At least two copies are necessary. Subtracting them determines the third. ∎

The [Lean statement](../../statements/oeis-a332843.lean) takes the lexicographically first positive substring triple for each admitted parent. Those parents form [A330522](https://oeis.org/A330522), the first quadrisection of A332843. Decimal substring extraction uses division to discard digits on the right, then reduction modulo the proper power of ten. The width of the positive target is its own digit length, so a match cannot depend on leading zero padding. The [Lean proof](../../proofs/oeis-a332843.lean) works for **every** triple. `forced_suffix` proves the two-copy theorem; `membership_iff` proves that testing the single displayed triple is both necessary and sufficient; `OMA.solution` specializes the result to the stated conjecture.

## A direct enumeration of the parents

All proper substrings have value less than \(P\). Since one summand equals \(s\), the other two sum to \(dP<2P\). Therefore **\(d=1\)**. Writing the third summand as \(x\) gives \(x=P-s\) and \(N=2P-x\).

There is a formula that generates only quadratically many candidates in the number of digits, rather than scanning every \(N\). Suppose the occurrence of \(x\) has width \(w\ge1\) and \(r\ge0\) digits to its right. Write \(R=10^r\) and \(N=A10^{w+r}+xR+t\), \(0\le t<R\). Substitution gives
\[
  (R+1)x+t = 2P-A10^{w+r}.
\]
If \(w+r=k+1\), the substring begins at the leading digit and the right-hand side is \(2P\). Otherwise it is a positive multiple of \(10^{w+r}\), strictly less than twice that multiple's unit because \(x<10^w\) and \(t<R\). Hence it equals \(10^{w+r}\). In each case division by \(R+1\) determines a single quotient \(x\) and remainder \(t\). Keep the candidate only if \(t<R\), \(x\) has width \(w\), and \(0<x<P\). Conversely these conditions put \(x\) in the specified place of \(2P-x\); its suffix \(P-x\) completes the decomposition. Remove duplicate parents and sort each triple. In particular there are at most \((k+1)(k+2)/2\) such parents of length \(k+1\), and the set of parents has natural density zero.

This enumeration and sparsity corollary are written deductions. An independent implementation checked every positive parent below 10,000 against independently enumerated literal substrings and triples, and reproduced all 64 terms in the A332843 b-file and all 38 terms in the A330522 b-file. The universal repetition and single-triple membership theorems have kernel-checked Lean proofs.

The original Math-Fun discussion is subscriber-only; historical priority has not been confirmed.
