import Mathlib

namespace OMA.S_oeis_a366219

/-- `s` is admissible when shifting every positive divisor of `n` by `s`
gives a number coprime to `n`. We use this predicate only for positive `n`. -/
def Shift (n s : ℕ) : Prop := ∀ d : ℕ, d ∣ n → (d + s).Coprime n

/-- Farrokhi's conjecture on OEIS A366219: every positive integer is
the least nonnegative coprime divisor shift of some positive integer. -/
theorem main : ∀ s : ℕ, 0 < s → ∃ n : ℕ, 0 < n ∧ IsLeast {t | Shift n t} s := by
  sorry

end OMA.S_oeis_a366219
