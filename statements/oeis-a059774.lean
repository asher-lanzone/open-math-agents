import Mathlib

namespace OMA.S_oeis_a059774

noncomputable def weight (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ((i : ℝ) + 1)^2

noncomputable def sqDist (n : ℕ) (t : ℝ) (z : ℕ → ℤ) : ℝ :=
  ∑ i ∈ Finset.range n, (((i : ℝ) + 1)*t - (z (i+1) : ℝ))^2

/-- Only coordinates 1 through n are used. Both lattice endpoints are excluded. -/
def admissible (n : ℕ) (z : ℕ → ℤ) : Prop :=
  (∃ i ∈ Finset.Icc 1 n, z i ≠ 0) ∧ (∃ i ∈ Finset.Icc 1 n, z i ≠ (i : ℤ))

noncomputable def scaledDistances (n : ℕ) : Set ℝ :=
  {d | ∃ (t : ℝ) (z : ℕ → ℤ), t ∈ Set.Icc 0 1 ∧ admissible n z ∧ d = weight n * sqDist n t z}

noncomputable def conjecturedValue (n : ℕ) : ℝ :=
  match n with
  | 2 => 1
  | 3 => 3
  | 4 => 9
  | 5 => 21
  | 6 => 40
  | 7 => 75
  | 8 => 120
  | 9 => 189
  | _ => weight (n-1)

theorem main : ∀ n : ℕ, 2 ≤ n → IsLeast (scaledDistances n) (conjecturedValue n) := by
  sorry

end OMA.S_oeis_a059774
