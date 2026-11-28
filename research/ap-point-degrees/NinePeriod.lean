import PeriodicDegree

namespace PeriodicDegree

set_option maxRecDepth 8000 in
theorem nine_shift (n : ℕ) (hn : 75600 ≤ n) :
    cmax 8 (n+1680) = cmax 8 n + 1276 := by
  have hd : ∀ d ∈ Finset.Icc 1 8, d ∣ 840 := by decide
  have he : increase 8 840 = 1276 := by decide
  exact (cmax_translate (h := 8) (L := 840) (N := n) (by decide) (by decide)
    (fun d h₁ h₂ => hd d (Finset.mem_Icc.mpr ⟨h₁,h₂⟩)) hn).trans (congrArg (cmax 8 n + ·) he)

private theorem nine_bound (x y : ℕ) :
    degree 8 x y ≤ (x+y)/8+(x+y)/7+(x+y)/6+(x+y)/5+min (x/4) (y/4) := by
  have hb (b : ℕ) : x/b + y/b ≤ (x+y)/b := Nat.div_add_div_le_add_div
  calc
    _ ≤ y/8+y/7+y/6+y/5+min (x/4) (y/4)+x/5+x/6+x/7+x/8 := by
      norm_num [degree, Finset.sum_range_succ, slot]
      gcongr <;> first | apply min_le_right | apply min_le_left
    _ ≤ _ := by linarith only [hb 5, hb 6, hb 7, hb 8]

private theorem max_le {n b : ℕ} (h : ∀ x ≤ n, degree 8 x (n-x) ≤ b) :
    cmax 8 n ≤ b := by
  apply Finset.sup_le
  intro x hx
  exact h x (by simpa using Finset.mem_range.mp hx)

private theorem middle_le (n : ℕ) : degree 8 (n/2) (n-n/2) ≤ cmax 8 n := by
  apply Finset.le_sup (f := fun x => degree 8 x (n-x))
  simp
  omega

theorem nine_half_shift_witness : cmax 8 75600 = 57420 ∧ cmax 8 76440 = 58057 := by
  constructor
  · apply le_antisymm
    · apply max_le
      intro x hx
      have hb := nine_bound x (75600-x)
      rw [Nat.add_sub_of_le hx] at hb
      omega
    · exact (show 57420 = degree 8 (75600/2) (75600-75600/2) by decide).le.trans (middle_le 75600)
  · apply le_antisymm
    · apply max_le
      intro x hx
      by_cases h : x = 38220
      · subst x; decide
      have hb := nine_bound x (76440-x)
      rw [Nat.add_sub_of_le hx] at hb
      omega
    · exact (show 58057 = degree 8 (76440/2) (76440-76440/2) by decide).le.trans (middle_le 76440)

theorem nine_half_shift_fails (t : ℕ) :
    cmax 8 (76440+1680*t) = cmax 8 (75600+1680*t) + 637 := by
  induction t with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, nine_half_shift_witness.1, nine_half_shift_witness.2]
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_assoc,
      nine_shift (76440+1680*t) (by omega), nine_shift (75600+1680*t) (by omega), ih]

end PeriodicDegree
