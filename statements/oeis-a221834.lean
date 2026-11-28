import Mathlib

/-! A221834, Paul D. Hanna's generating function and Gregory L. Simay's conjecture
    (October 27, 2022), https://oeis.org/A221834. When there is exactly one 1, put it
    last, as in the author's list for weight 5; otherwise keep the composition unchanged. -/

namespace OMA.S_oeis_a221834

noncomputable def geom (k : ℕ) : Polynomial ℕ := ∑ j ∈ Finset.range k, Polynomial.X ^ j

/-- Coefficient of `x^n` in the sum over `k ≥ 1` of `x^k (1 + ⋯ + x^(k-1))^(k-1)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, ((geom (j+1)) ^ j).coeff (n-(j+1))

def retained (l : List ℕ) : Bool := decide (l.count 1 ≠ 1 ∨ l.getLast? = some 1)

def frozenCount (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Composition n)).filter fun c => retained c.blocks).card

theorem main : ∀ n : ℕ, 0 < n → a n = frozenCount n := by sorry

end OMA.S_oeis_a221834
