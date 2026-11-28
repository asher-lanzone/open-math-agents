import Mathlib

namespace OMA.S_oeis_a261781

open Finset Filter Topology

/-- Counts before requiring every letter to occur, by removing the first marked part. -/
def Counts (A : ℕ → ℕ → ℂ) : Prop :=
  (∀ j, A 0 j = 1) ∧ (∀ n, A (n+1) 0 = 0) ∧
  ∀ n j, A (n+1) (j+1) = ∑ i ∈ range (n+1),
    (Nat.choose (j+(i+1)) j : ℂ) * A (n-i) (j+1)

noncomputable def columnTerm (A : ℕ → ℕ → ℂ) (k n : ℕ) : ℂ :=
  ∑ j ∈ range (k+1), (-1 : ℂ)^(k-j) * Nat.choose k j * A n j

def HasRecurrence (u : ℕ → ℂ) (s : ℕ) : Prop :=
  ∃ q : Polynomial ℂ, q.coeff 0 = 1 ∧ q.natDegree = s ∧
    ∃ m : ℕ, ∀ n ≥ m, ∑ i ∈ range (s+1), q.coeff i * u (n-i) = 0

/-- Kotěšovec's column-order and growth conjectures for the actual inclusion-exclusion counts. -/
theorem main : ∀ A : ℕ → ℕ → ℂ, Counts A →
    (∀ k > 0, IsLeast {s : ℕ | HasRecurrence (columnTerm A k) s} (k*(k+1)/2)) ∧
    ∃ c d : ℕ → ℝ,
      (∀ k > 0, 1 < d k ∧ 0 < c k ∧
        Tendsto (fun n => columnTerm A k n / ((c k : ℂ) * (d k : ℂ)^n)) atTop (𝓝 1)) ∧
      Tendsto (fun k => d (k+1) - d k) atTop (𝓝 (1 / Real.log 2)) := by
  sorry

end OMA.S_oeis_a261781
