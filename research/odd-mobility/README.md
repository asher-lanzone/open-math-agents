# Exact two-candidate formulas for A357409 and A357574

For an interval of `n` consecutive odds, write its entries as `2i+1` for `p−n ≤ i < p`. Count an unordered pair once, with `i < j`. Let `C(n,p)` denote the number of pairs whose sum is a power of two.

For **every** `n ≥ 1`, `Answers.lean` proves the following formulas against the two current OMA statement modules. Neither result uses either conjectured `main` theorem.

1. For `n = 1`, set `w = 1`. Otherwise let `m = floor(log₂ n)` and take the two heights `h = m+1, m+2`.
2. For each height, take `p(h) = floor((n + 2^floor(h/2) + (h mod 2))/2)`. Both candidates lie in `[1,n]`.
3. Choose the candidate `w` with the larger `C(n,p)`. Break ties in favor of the larger `p`. Then **A357409(n) = w** and **A357574(n) = C(n,w)**.

No pair enumeration or interval search is needed to evaluate `C`. For `1 ≤ p ≤ n`, define `B(s) = Σ_{e≥0} max(0,s−2^e)`. Then `C(n,p) = p−1+B(p)−B(2p−n)`. For arbitrary endpoints, not necessarily centered, the number of pairs with `i+j+1=t` is `max(0,min(p,t−p+n)−ceil(t/2))`.

`Prediction.lean` also proves the error in the printed A357409 conjecture is unbounded. For `n = 4^(k+4)`, `k ≥ 0`, the unique maximizing interval has `n/2 + 2^(k+3)` positive entries. The current statement's `a274089 n` equals `n/2+k+4`, and its `thresholdCount n` equals `k+2`. Thus the prediction is short by exactly `2^(k+2)−k−3`, at least `k+1`.

## Why two candidates suffice

Projection onto the larger index is a bijection from the pairs with fixed sum to an integer interval. Summing the interval lengths over powers of two gives the centered score formula. Intervals strictly below zero score zero. In an all-positive interval, each larger entry has at most one partner, hence the score is at most `n−1`. The first `n` positive odds attain that bound.

Increasing `p` to at least `ceil(n/2)` cannot lower the centered score. For `ceil(n/2) ≤ p ≤ n`, `B(p)` is the maximum of just two affine functions, of slopes `m` and `m+1`. For either resulting height `h`, the rightmost maximizer of `hp−B(2p−n)` over integer `p` is `p(h)`. The proof uses the two affine lower bounds of `B` on either side of `2^floor(h/2)`. This also handles the tie-break when `n` has the opposite parity to the breakpoint.

## Replay

Run `bash research/odd-mobility/recheck.sh` from the repository root after setting up the project's pinned Lean environment. Set `OMA_FC` to the absolute path to that checkout if it is not `.oma/formal-conjectures`. The script compiles the two statement modules from this repository, builds the three proof modules locally, prints their axiom dependencies, and replays them with `leanchecker`.

The relevant theorems are `all_lengths_positive`, `all_lengths_max`, `prediction_error`, and `unbounded_undercount`. The A357574 formula checked here is the two-candidate maximum, not the different sum-of-positive-parts or first-difference identities in the companion proof.
