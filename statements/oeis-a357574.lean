import Mathlib

namespace OMA.S_oeis_a357574

/-- A positive power of two contributes one. Zero and negative sums contribute zero. -/
def powerCount (z : ℤ) : ℕ :=
  if z.toNat = 2 ^ z.toNat.log2 then 1 else 0

/-- The interval starts at `2*s+1`. Offsets `i<j` have sum `4*s+2*(i+j+1)`. -/
def score (n : ℕ) (s : ℤ) : ℕ :=
  ((List.range n).map fun j =>
    ((List.range j).map fun i => powerCount (4*s + 2*((i+j+1 : ℕ) : ℤ))).sum).sum

noncomputable def a (n : ℕ) : ℕ := sSup (Set.range (score n))

/-- OEIS A129868 starts at index zero: 0, 5, 27, 119, ... -/
def a129868 (k : ℕ) : ℕ := 2 * 4^k - 2^k - 1

/-- OEIS A020515 starts at index zero: 1, 3, 13, 57, ... -/
def a020515 (k : ℕ) : ℕ := 4^k - 2^k + 1

theorem main : ∀ n k : ℕ, 0 < n →
    ((Even n ∧ 0 < k ∧ a129868 (k-1) < n ∧ n < a129868 k) ∨
     (Odd n ∧ a020515 k ≤ n ∧ n < a020515 (k+1))) →
    a (n+1) = a n + k := by sorry

end OMA.S_oeis_a357574
