import Mathlib

open Finset Filter Topology

/-!
# The factorial-weighted divisor sum A356459

Seiichi Manyama defined the sequence in 2022. Václav Kotesovec conjectured
the limit with decimal prefix `0.5732` in 2025. Source: https://oeis.org/A356459.
-/

namespace OMA.S_oeis_a356459

def a (n : ℕ) : ℕ :=
  ∑ k ∈ Icc 1 n, ∑ d ∈ k.divisors, d * (n.factorial / (k / d).factorial)

theorem main : ∃ κ ∈ Set.Ico (0.5732 : ℝ) 0.5733,
    Tendsto (fun n : ℕ ↦ (a n : ℝ) / (n.factorial * (n : ℝ)^2)) atTop (𝓝 κ) := by
  sorry

end OMA.S_oeis_a356459
