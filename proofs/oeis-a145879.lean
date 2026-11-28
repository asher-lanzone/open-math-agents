import OMAStatements.S_oeis_a145879

namespace Midpoints
open OMA.S_oeis_a145879 Finset

private noncomputable def step (r q : ℕ) (f : ℕ → P) : P :=
  ∑ i ∈ range r, (if i < q ∧ 0 < i then Polynomial.X else 1) *
    f (if i < q then q-1 else i)

private noncomputable def tail : ℕ → ℕ → P
  | 0, _ => 1
  | r+1, q => step (r+1) q (tail r)

private theorem compress (r : ℕ) (v : ℕ → ℕ) (m q : ℕ)
    (hv : StrictMono v) (hq : ∀ j < r, v j < m ↔ j < q) :
    words r v m = tail r q := by
  induction r generalizing v m q with
  | zero => rfl
  | succ r ih =>
    unfold words tail step
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    simp only [hq i hi', hv.lt_iff_lt]
    congr 1
    apply ih
    · intro a b hab
      apply hv
      split <;> split <;> omega
    · intro j hj
      let s := if j < i then j else j+1
      have hs : s < r+1 := by dsimp [s]; split <;> omega
      change v s < max m (v i) ↔ _
      rw [lt_max_iff, hq s hs, hv.lt_iff_lt]
      dsimp [s]
      split <;> split <;> omega

private theorem step_zero (r : ℕ) (f : ℕ → P) :
    step r 0 f = ∑ i ∈ range r, f i := by simp [step]

private theorem step_pos {r q : ℕ} (h : q < r) (f : ℕ → P) :
    step r (q+1) f = ((q : P) * Polynomial.X + 1) * f q +
      ∑ i ∈ range r, if q+1 ≤ i then f i else 0 := by
  let g (i : ℕ) : P := if i = 0 then f q else Polynomial.X * f q
  have splitStep : step r (q+1) f =
      (∑ i ∈ range r, if i < q+1 then g i else 0) +
      ∑ i ∈ range r, if q+1 ≤ i then f i else 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i < q+1
    · have hn : ¬ q+1 ≤ i := by omega
      by_cases hz : i = 0
      · subst i
        simp [g]
      · simp only [hi, Nat.pos_of_ne_zero hz, and_self, if_true, Nat.add_one_sub_one,
          hn, if_false, add_zero, g, hz]
    · simp [hi, Nat.le_of_not_lt hi]
  rw [splitStep]
  congr 1
  have trunc : (∑ i ∈ range r, if i < q+1 then g i else 0) =
      ∑ i ∈ range (q+1), g i := by
    rw [← sum_filter]
    congr 1
    ext i
    simp
    omega
  rw [trunc, sum_range_succ']
  simp [g, add_mul, nsmul_eq_mul, mul_assoc]

private theorem mass (t r : ℕ) (f : ℕ → P) :
    ∑ q ∈ range (r+2), R t q * step (r+1) q f =
      ∑ i ∈ range (r+1), R (t+1) i * f i := by
  let low (q : ℕ) := ∑ i ∈ range (r+1), if q ≤ i then f i else 0
  have expand : (∑ q ∈ range (r+2), R t q * step (r+1) q f) =
      (∑ q ∈ range (r+1), R t (q+1) * (((q : P) * Polynomial.X + 1) * f q)) +
      ∑ q ∈ range (r+2), R t q * low q := by
    rw [sum_range_succ' (fun q => R t q * step (r+1) q f),
        sum_range_succ' (fun q => R t q * low q)]
    rw [← add_assoc, ← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro q hq
      rw [step_pos (mem_range.mp hq), mul_add]
    · simp [step_zero, low]
  rw [expand]
  have exchange : (∑ q ∈ range (r+2), R t q * low q) =
      ∑ i ∈ range (r+1), (∑ q ∈ range (i+1), R t q) * f i := by
    simp only [low, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_mul]
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter]
    congr 1
    ext q
    simp
    have := mem_range.mp hi
    omega
  rw [exchange, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [R, add_mul]
  ring

private theorem iterate (r t : ℕ) :
    ∑ q ∈ range (r+1), R t q * tail r q = R (t+r) 0 := by
  induction r generalizing t with
  | zero => simp [tail]
  | succ r ih =>
    simp only [tail]
    rw [mass, ih]
    congr 1
    omega

theorem row (n : ℕ) : words (n+1) id 0 = R n 0 := by
  rw [compress (n+1) id 0 0 strictMono_id (by simp)]
  simp only [tail, step_zero]
  simpa [R] using iterate n 0

end Midpoints

theorem OMA.solution : type_of% @OMA.S_oeis_a145879.main := by
  intro n k
  rw [Midpoints.row]
