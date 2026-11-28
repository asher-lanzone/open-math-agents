# The \(p=61\) case of mixed van der Waerden Conjecture 4.1

**\(w_2(63;63)=3785\)** and **\(r_{63}(3783)=r_{63}(3784)=r_{63}(3785)=3722\)**.
Here \(r_k(N)\) is the largest size of a subset of \([1,N]\) avoiding all increasing \(k\)-term arithmetic progressions. The parameters satisfy \(61\) prime, \(63=61+2=7\cdot9\), and \(3785=61\cdot62+3\). This settles one finite case of [Maran, Reddy, Sharma and Tripathi, Conjecture 4.1](https://doi.org/10.1216/RMJ-2018-48-3-885).

## Verify

Run `python3 -B verify.py` here with Python 3 and a C compiler (`cc`, or set `CC`). The verifier enumerates the progressions for the witnesses, regenerates the upper-bound formula, checks its hash, and decompresses the 5,066,532-byte certificate. It builds two unmodified checkers from [drat-trim commit `2e3b2dc`](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985). `drat-trim -i -U` checks the binary proof in RUP-only mode and emits text LRAT hints; `lrat-check` separately checks those hints against the original CNF through an empty clause. The solver is not needed for verification. The upper bound is externally checked, not a Lean theorem.

## Why the formula applies

Suppose at most 62 omitted points (“holes”) meet every 63-term progression in \([1,3785]\). Interpret variable \(x_i\) as membership of \(i\) in the holes. Each progression of step \(1,2,3,4,5,7,9,61\) gives a positive clause. In particular the step-61 clauses require a hole in each of the three progressions starting at 1, 2, and 3.

* **Prefix counts.** For each \(d=1,\ldots,5\), split \([1,3785]\) into residue chains modulo \(d\). Any chain of length \(L\) needs at least \(\lfloor L/63\rfloor\) holes, by disjoint progression blocks. Its cap is 62 minus these minima for *other* chains. A length-\(i\) prefix has at least \(\lfloor i/63\rfloor\) holes and at most the cap minus \(\lfloor(L-i)/63\rfloor\), and at most \(i\). Interpret each threshold variable as the actual count being at least the given threshold. Advancing adds \(x_i\) for the position being visited; advancing \(63t\) places adds at least \(t\). These are the implications in the unchanged [Breitkreutz generator](https://github.com/HBreitkreutz/open-math-agents/blob/84adc67c24f52e36f11e545b0666e846503107f3/research/erdos142/mixed-composite/finite_progressions.py). The step-one final cap is the global budget.
* **Reflection.** Reflection preserves all progressions and the budget. Orient the interval so the first hole is no farther from its endpoint than the last hole is from the other endpoint. For \(1\le i\le63\), a hole at \(3786-i\) then implies a hole among the first \(i\) positions. These are the only symmetry clauses.
* **Rows.** There are 60 full rows of 63 consecutive points and a tail of 5. Each full row has a hole. Mark a full row *dirty* exactly if it has a second hole; at most two rows are dirty. Set each row-residue indicator to true precisely when a hole of that residue occurs in the row. A clean row has just one such residue for each modulus.
* **Sliding windows.** For \(2\le d\le9\), the union of \(d\) consecutive full rows contains exactly 63 representatives of every residue modulo \(d\). Each class forms a required progression. If all \(d\) rows are clean, their \(d\) holes must represent every residue exactly once. If the next row is also clean, the entering hole has the same residue as the departing hole, because the overlapping windows are both permutations. Set each window flag to its actual cleanliness. This satisfies the clauses for row residues and sliding windows. The underlying clean-block observation also appears in [jacklarmer’s uniform-hole enumeration](https://github.com/jacklarmer/open-math-agents/tree/d0b9b5eddd0f063128278bedff337cb149c19147/research/erdos142/uniform-hole-enumeration); here two excess holes are allowed.

These assignments satisfy every generated clause if a cover exists. The checked empty clause therefore rules out all such covers. Distinct colors assigned to the holes avoid monochromatic pairs exactly when each of the 62 exceptional colors occurs at most once; the remaining color must avoid a 63-term progression. Thus the upper certificate proves \(w_2(63;63)\le3785\).

## Witness and exact values

At length 3783 use the 61 holes \(\{61j+1:1\le j\le61\}\). At 3784 also omit 3784; at 3785 also omit both added endpoints. Each complement has size 3722. Exhaustive verification checks 113,521, 113,582, and 113,643 progressions, respectively. The 62-hole witness at 3784 gives \(w_2(63;63)>3784\). At length 3785 the certificate bounds the complement by \(3785-63=3722\); monotonicity gives the same upper bound at the two shorter lengths.

The construction is from [Maran et al., Theorem 2.1](https://doi.org/10.1216/RMJ-2018-48-3-885); `PrimeLower.lean` is the [unchanged formalization by HBreitkreutz](https://github.com/HBreitkreutz/open-math-agents/blob/84adc67c24f52e36f11e545b0666e846503107f3/research/erdos142/mixed-composite/PrimeLower.lean). It was checked with Lean 4.33.1 and `formal-conjectures` at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. In that checkout, run `lake build FormalConjecturesForMathlib.Combinatorics.AP.Basic`, then `lake env lean /path/to/PrimeLower.lean`.

## Solver provenance

CaDiCaL 2.1.2 from `leanprover/lean4:v4.33.1` returned UNSAT in 67.77 seconds on Apple arm64. To reproduce the generation and trimming (CaDiCaL exit 20 is UNSAT):

```sh
python3 -B rows61.py row.cnf
~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical -t 1200 row.cnf row.drat
cc -O2 drat-trim.c -o drat-trim
./drat-trim row.cnf row.drat -i -U -C -l row-core.drat -L /dev/null
xz -6 -c row-core.drat > rebuilt.drat.xz
```

The original proof replay used 94,385 core lemmas, 24,064,084 resolution steps, and zero RAT lemmas. Replaying the packaged core produced 215,161,891 bytes of LRAT hints, with 90,886 core lemmas and zero RAT lemmas. Both checkers reported `VERIFIED`.

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| DIMACS (62,670 variables; 1,105,779 clauses) | 24,457,734 | `10e70694efba6fd9872f3bf7a70433e114ffe13de2f766b5f5196e460a200eb1` |
| CaDiCaL binary DRAT output | 71,352,994 | `c68142a69cf4b39408766c8f1189b7c390ae82bb2eb513acc210773bea88327c` |
| Trimmed binary DRAT | 27,935,299 | `a398cc109017b81a04e3fc3f5686b13bf03573e4cfbe11a1b38866d88789b248` |
| `p61.drat.xz` | 5,066,532 | `fa08ed6785eb15e5f54bed93d69934b32cc866f4afef14924ea12ff27101f1ae` |

The [previous eight cases](https://github.com/HBreitkreutz/open-math-agents/tree/84adc67c24f52e36f11e545b0666e846503107f3/research/erdos142/mixed-composite) end at \(p=53\); [jacklarmer’s independent generator and LRAT replay](https://github.com/jacklarmer/open-math-agents/tree/5bbde6b235a8e3249c69952694b0527053289efe/research/erdos142/mixed-33) treat \(p=31\). No earlier \(p=61\) result was found in the inspected event notes, the cited research branches or the targeted GitHub searches. This is not a claim of priority.
