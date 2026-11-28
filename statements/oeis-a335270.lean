import Mathlib

namespace OMA.S_oeis_a335270

/-- The positive unitary divisors of `n`. -/
def unitary (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun d => d.Coprime (n / d)

def usigma (n : ℕ) : ℕ := ∑ d ∈ unitary n, d

/-- OEIS A335270. Numbers with at least two distinct prime factors whose proper unitary
divisors have integral harmonic mean have the stated factorization. -/
theorem main : ∀ m : ℕ,
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ m ∧ q ∣ m) →
    0 < m →
    (∃ h : ℕ, (h : ℚ) * (∑ d ∈ (unitary m).erase m, (d : ℚ)⁻¹) =
      ((unitary m).erase m).card) →
    ∃ n : ℕ, (usigma n - 1).Prime ∧ m = n * (usigma n - 1) := by
  sorry

end OMA.S_oeis_a335270
