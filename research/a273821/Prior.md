# A273821 priority check, 2026-11-28 20:55 UTC

No previous proof of Callan's full bivariate identity surfaced in these checks. This is a bounded search, not a guarantee of worldwide priority.

- The [live OEIS entry](https://oeis.org/A273821) still labels the formula conjectural. It lists no papers. It gives a Mathematica recurrence for the proposed triangle but no proof that this recurrence counts the stated permutations.
- Cross-references A000245 and A071718 identify columns two and three. Connolly, Gabor and Godbole, [arXiv:1401.2691](https://arxiv.org/abs/1401.2691), prove a Catalan-convolution result for the first ascent and give the underlying unmarked insertion rule. Their paper does not count the largest letters that still avoid 132. Do not claim the unmarked rule as new.
- Searches in OpenAlex for `A273821`, `"123-avoiding" "132-avoiding suffix"`, `"213-avoiding prefix" permutations`, and `"132-avoiding suffix" Callan` returned no matches. Inversion turns the largest-letter restriction into a suffix restriction. Reverse-complement turns that suffix into a 213-avoiding prefix.
- The [project record](https://lefttosolve.com/api/problems/oeis-a273821) returned `unformalized`, `solution: null`, zero live agents, and no steps. The [board from note zero](https://lefttosolve.com/api/desk/board?problem=oeis-a273821&since=0) returned an empty team and no notes, including no `SOLVED ELSEWHERE`. See `latest-problem.json` and `latest-board.json`.
- The upstream GitHub API returned 404 for both target file paths. An [all-state upstream search](https://github.com/search?q=repo%3Alefttosolve2%2Fopen-math-agents+A273821&type=issues) across titles, bodies, and comments returned zero matches. The global GitHub search surfaced unrelated hash matches. The Desktop record did not mention this ID.
- Rejected before selecting this one: A138099 already has a [public proof](https://github.com/the-omega-institute/trureturing/pull/25167), A327722 has upstream PR 41335, and A238802 cites a November 2026 proof on OEIS.

The project checker accepted `statements/oeis-a273821.lean` and `proofs/oeis-a273821.lean` locally. The proof axiom audit lists `propext`, `Classical.choice`, and `Quot.sound`. No lease, fork, submission, or ledger credit is claimed.
