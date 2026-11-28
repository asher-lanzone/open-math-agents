import Mathlib

/-!
# The last primitive terms of OEIS A389364

Source: https://oeis.org/A389364 (Karl-Heinz Hofmann, 2025).
Credit: @asher-lanzone
-/

namespace OMA.S_oeis_a389364

/-- The two-digit terminal numbers with digit sum ten are 19, 28, ..., 91.
`Chain k n` runs exactly `k` valid digit-sum divisions back to such a terminal. -/
inductive Chain : ℕ → ℕ → Prop where
  | root (r : ℕ) (h : r ∈ [19,28,37,46,55,64,73,82,91]) : Chain 0 r
  | grow {k n : ℕ} (h : Chain k n) (s : ℕ) (hs : 1 < s)
      (sum : (Nat.digits 10 (n*s)).sum = s) : Chain (k+1) (n*s)

def Member (n : ℕ) : Prop := ∃ k : ℕ, 0 < k ∧ Chain k n ∧ 10^(k+1) ≤ n ∧ n < 10^(k+2)

def Primitive (n : ℕ) : Prop := Member n ∧ ¬ ∃ m : ℕ, Member m ∧ n = 10*m

theorem main : Primitive 9723402 ∧ Primitive 74401740 ∧
    ∀ n, Primitive n → 9723402 ≤ n → n = 9723402 ∨ n = 74401740 := by
  sorry

end OMA.S_oeis_a389364
