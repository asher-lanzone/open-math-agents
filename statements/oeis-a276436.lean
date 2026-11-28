import Mathlib

/-! The zero-set conjecture of Yuriy Sibirmovsky, https://oeis.org/A276436 (2016).
`nested h 1` is the finite nested polynomial starting with `x + (...)²`,
with `h` branching levels and terminal `x`. Each extra level first contributes
in a strictly higher degree; taking `n` levels suffices for degree `n`. -/

namespace OMA.S_oeis_a276436

noncomputable def nested : ℕ → ℕ → Polynomial ℕ
  | 0, _ => Polynomial.X
  | h+1, s => Polynomial.X + (nested h (s+1))^(s+1)

noncomputable def a (n : ℕ) : ℕ := (nested n 1).coeff n

theorem main : ∀ n h : ℕ, n ≤ h →
    ((nested h 1).coeff n = 0 ↔ n = 0 ∨ n = 3 ∨ n = 5 ∨ n = 8) := by sorry

end OMA.S_oeis_a276436
