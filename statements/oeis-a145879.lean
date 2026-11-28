import Mathlib

namespace OMA.S_oeis_a145879

abbrev P := Polynomial ℕ

/-- `r` remaining letters, in increasing order `v 0, ..., v (r-1)`.
    Picking rank `i` deletes that letter and appends it to the permutation.
    `m` is the largest preceding letter (initially zero). -/
noncomputable def words : ℕ → (ℕ → ℕ) → ℕ → P
  | 0, _, _ => 1
  | r+1, v, m => ∑ i ∈ Finset.range (r+1),
      (if v i < m ∧ v 0 < v i then Polynomial.X else 1) *
        words r (fun j => v (if j < i then j else j+1)) (max m (v i))

noncomputable def R : ℕ → ℕ → P
  | 0, _ => 1
  | t+1, q => ((q : P) * Polynomial.X + 1) * R t (q+1) + ∑ j ∈ Finset.range (q+1), R t j

theorem main : ∀ n k : ℕ,
    (words (n+1) id 0).coeff k = (R n 0).coeff k := by
  sorry

end OMA.S_oeis_a145879
