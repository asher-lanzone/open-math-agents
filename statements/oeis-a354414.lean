import Mathlib

/-!
# The first missing value of bounded addition walks

Hajime Katsumoto posed the difference pattern in *Crux Mathematicorum* 48(5)
(2022), pp. 279–280. Muthu Veerappan Ramalingam conjectured the closed form
on OEIS A354414 in June 2026. Source: https://oeis.org/A354414.
-/

namespace OMA.S_oeis_a354414

/-- The zero-based `j`th term of the addition walk starting at `a,b`. -/
def walk : ℕ → ℤ → ℤ → ℤ
  | 0, a, _ => a
  | j+1, a, b => walk j b (a+b)

/-- Membership in a walk starting with positive seeds `n ≥ a ≥ b`. -/
def Occurs (n m : ℤ) : Prop :=
  ∃ a b j, 0 < b ∧ b ≤ a ∧ a ≤ n ∧ walk j a b = m

theorem main : ∀ n k : ℕ, Nat.fib k ≤ n → n < Nat.fib (k+1) →
    IsLeast {m : ℤ | 0 < m ∧ ¬ Occurs n m}
      (((n:ℤ)+1)*Nat.fib (k+2)-(Nat.fib k:ℤ)*Nat.fib (k+1)) := by
  sorry

end OMA.S_oeis_a354414
