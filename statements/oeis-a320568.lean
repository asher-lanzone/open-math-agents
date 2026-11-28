import Mathlib

open Finset Filter
open scoped BigOperators Topology ArithmeticFunction.sigma
namespace OMA.S_oeis_a320568

/-- The inverse binomial transform of the sum-of-divisors function, OEIS A320568. -/
noncomputable def a (n : ℕ) : ℝ :=
  ∑ j ∈ range n, (-1 : ℝ) ^ (n - (j+1)) * n.choose (j+1) * (σ 1 (j+1) : ℕ)

/-- Václav Kotešovec’s conjecture (OEIS A320568, October 16, 2018). -/
theorem main : Tendsto (fun n : ℕ => a n / ((-1 : ℝ)^n * (Real.pi^2/48) * n * 2^n)) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a320568
