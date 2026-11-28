import Mathlib

/-!
# Repeated summands in OEIS A332843

Source: https://oeis.org/A332843, Éric Angelini and Tom Duff (2020).
Credit: @asher-lanzone
-/

namespace OMA.S_oeis_a332843

/-- Remove `r` rightmost digits and read the final `log₁₀ x + 1` digits. -/
def DecimalSubstring (n x : ℕ) : Prop :=
  0 < x ∧ ∃ r : ℕ, (n / 10^r) % 10^(Nat.log 10 x + 1) = x

def Decomposition (n a b c : ℕ) : Prop :=
  DecimalSubstring n a ∧ DecimalSubstring n b ∧ DecimalSubstring n c ∧ n = a + b + c

/-- The three terms following an admitted parent are its lexicographically first triple. -/
def FirstTriple (n a b c : ℕ) : Prop :=
  Decomposition n a b c ∧
    ∀ x y z : ℕ, Decomposition n x y z → [a,b,c] ≤ [x,y,z]

theorem main : ∀ n a b c : ℕ, FirstTriple n a b c → a = b ∨ a = c ∨ b = c := by
  sorry

end OMA.S_oeis_a332843
