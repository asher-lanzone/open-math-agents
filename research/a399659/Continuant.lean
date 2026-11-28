import Mathlib

namespace A399659

variable {K : Type*} [Field K]

/-- Trailing continuants, ordered from the terminal diagonal back to the first. -/
def continuant (terminal : K) (diag edge : ℕ → K) : ℕ → K
  | 0 => 1
  | 1 => terminal
  | n + 2 =>
    diag n * continuant terminal diag edge (n + 1)
      - edge n ^ 2 * continuant terminal diag edge n

theorem cofactor_ne_zero (terminal : K) (diag edge : ℕ → K)
    (n : ℕ) (edges : ∀ j < n, edge j ≠ 0)
    (zero : continuant terminal diag edge (n + 1) = 0) :
    continuant terminal diag edge n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih =>
    intro left
    have right := ih (fun j hj => edges j (Nat.lt_succ_of_lt hj)) left
    rw [continuant, left, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at zero
    exact zero.elim (pow_ne_zero _ (edges n (Nat.lt_succ_self _))) right

/-- A Jacobi solution on the half-line with zero first coordinate vanishes. -/
theorem zero_boundary (diag edge v : ℕ → K) (edges : ∀ j, edge j ≠ 0)
    (first : diag 0 * v 0 + edge 0 * v 1 = 0)
    (rows : ∀ n, edge n * v n + diag (n + 1) * v (n + 1)
      + edge (n + 1) * v (n + 2) = 0)
    (h : v 0 = 0) : ∀ n, v n = 0 := by
  have pairs : ∀ n, v n = 0 ∧ v (n + 1) = 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨h, ?_⟩
      simpa [h, edges] using first
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      simpa [ih.1, ih.2, edges] using rows n
  exact fun n => (pairs n).1

open Filter Topology

def bulkDiagonal (n : ℕ) (s : ℝ) : ℝ :=
  (1 - s ^ 2) ^ 2 - s ^ (2 * n + 1) * (1 + s ^ 2)

theorem eventually_negative_diagonals (sites : Finset ℕ) :
    ∀ᶠ s in 𝓝 (1 : ℝ), ∀ n ∈ sites, bulkDiagonal n s < 0 := by
  apply (eventually_all_finset sites).mpr
  intro n _
  have h : Continuous (bulkDiagonal n) := by unfold bulkDiagonal; fun_prop
  apply h.continuousAt.eventually_lt continuousAt_const
  norm_num [bulkDiagonal]

#print axioms cofactor_ne_zero
#print axioms zero_boundary
#print axioms eventually_negative_diagonals

end A399659
