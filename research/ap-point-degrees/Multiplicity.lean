import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Multiplicities of arithmetic-progression degrees

The slot formula is Observation 1 of Ahmed, Dybizbański and Snevily,
*Unique Sequences Containing No k-Term Arithmetic Progressions* (2013),
doi:10.37236/3007. We use the interval `[0,N]` and length `2*m+1`.
-/

namespace APDegree

open Finset

def slot (N m x j : Nat) : Nat :=
  if j = 0 then (N-x)/(2*m)
  else if j = 2*m then x/(2*m)
  else min (x/j) ((N-x)/(2*m-j))

def degree (N m x : Nat) : Nat := ∑ j ∈ range (2*m+1), slot N m x j

private theorem split_sum (m : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ range (2*m+1), f j =
      (∑ j ∈ range m, (f j + f (2*m-j))) + f m := by
  rw [show 2*m+1 = (m+1)+m by omega, sum_range_add, sum_range_succ,
    sum_add_distrib]
  have h : ∑ j ∈ range m, f (m+1+j) = ∑ j ∈ range m, f (2*m-j) := by
    rw [← sum_range_reflect (fun i => f (m+1+i)) m]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    congr 1
    omega
  rw [h]
  omega

private theorem reflect_degree {N m x : ℕ} (hx : x ≤ N) :
    degree N m (N-x) = degree N m x := by
  unfold degree
  conv_rhs => rw [← sum_range_reflect (slot N m x) (2*m+1)]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  have hj' : 2*m - (2*m-j) = j := by omega
  have hx' : N-(N-x) = x := by omega
  by_cases h0 : j = 0
  · subst j
    by_cases hm : m = 0 <;> simp [slot, hm, hx']
  by_cases ht : j = 2*m
  · subst j
    simp [slot, h0]
  have hb0 : 2*m-j ≠ 0 := by omega
  have hbt : 2*m-j ≠ 2*m := by omega
  simp [slot, h0, ht, hb0, hbt, hx', hj', min_comm]

private theorem upper_slot {N m x j : ℕ} (hm : 0 < m) (hx : 2*x ≤ N)
    (hj : j ≤ m) : slot N m x (2*m-j) = x/(2*m-j) := by
  have hb : 2*m-j ≠ 0 := by omega
  by_cases hz : j = 0
  · subst j
    simp [slot, hm.ne']
  have ht : 2*m-j ≠ 2*m := by omega
  have hsub : 2*m-(2*m-j) = j := by omega
  simp only [slot, if_neg hb, if_neg ht, hsub]
  exact min_eq_left (Nat.div_le_div (by omega) (by omega) hz)

private theorem floor_loss {N b x y : ℕ} (hb : 0 < b) (hx : x ≤ N) (hy : y ≤ N) :
    (N-x)/b + x/b ≤ (N-y)/b + y/b + 1 := by
  calc
    _ ≤ ((N-x)+x)/b := Nat.div_add_div_le_add_div
    _ = ((N-y)+y)/b := by rw [Nat.sub_add_cancel hx, Nat.sub_add_cancel hy]
    _ ≤ _ := by rw [Nat.add_div hb]; split <;> omega

private def pair (N m x j : ℕ) := slot N m x j + slot N m x (2*m-j)

private theorem pair_loss {N m x y j : ℕ} (hxy : x ≤ y) (hy : 2*y ≤ N)
    (hj : j < m) : pair N m x j ≤ pair N m y j + 1 := by
  have hm : 0 < m := by omega
  have hfloor := floor_loss (b := 2*m-j) (x := x) (y := y) (N := N)
    (by omega) (by omega) (by omega)
  unfold pair
  rw [upper_slot hm (by omega : 2*x ≤ N) hj.le, upper_slot hm hy hj.le]
  by_cases hz : j = 0
  · subst j
    simpa [slot] using hfloor
  have ht : j ≠ 2*m := by omega
  simp only [slot, if_neg hz, if_neg ht]
  have ha : x/j ≤ y/j := Nat.div_le_div_right hxy
  have hb : x/(2*m-j) ≤ y/(2*m-j) := Nat.div_le_div_right hxy
  omega

private theorem degree_lt_of_gap {N m x y : ℕ} (hm : 0 < m) (hy : 2*y ≤ N)
    (hgap : x + m*(m+1) ≤ y) : degree N m x < degree N m y := by
  have hs := sum_le_sum (s := range m) (f := pair N m x)
    (g := fun j => pair N m y j + 1)
    (fun j hj => pair_loss (by omega) hy (mem_range.mp hj))
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] at hs
  have hmid : x/m + (m+1) ≤ y/m := by
    rw [← Nat.add_mul_div_left x (m+1) hm]
    exact Nat.div_le_div_right hgap
  have middle (z : ℕ) (hz : 2*z ≤ N) : slot N m z m = z/m := by
    simpa [show 2*m-m = m by omega] using upper_slot (j := m) hm hz le_rfl
  unfold degree
  rw [split_sum, split_sum, middle x (by omega), middle y hy]
  change (∑ j ∈ range m, pair N m x j) + x/m < (∑ j ∈ range m, pair N m y j) + y/m
  omega

/-- At most `2*m*(m+1)` points of `[0,N]` have any one degree. -/
theorem level_bound (N m v : ℕ) (hm : 1 ≤ m) :
    ((range (N+1)).filter (fun x => degree N m x = v)).card ≤ 2*m*(m+1) := by
  let S := (range (N+1)).filter (fun x => degree N m x = v)
  let L := S.filter (fun x => 2*x ≤ N)
  have left_bound : L.card ≤ m*(m+1) := by
    rcases L.eq_empty_or_nonempty with h | h
    · simp [h]
    let a := L.min' h
    have ha : a ∈ L := L.min'_mem h
    have cover : L ⊆ Ico a (a + m*(m+1)) := by
      intro y hy
      refine mem_Ico.mpr ⟨L.min'_le y hy, ?_⟩
      obtain ⟨hyS, hyhalf⟩ := mem_filter.mp hy
      have hadeg := (mem_filter.mp (mem_filter.mp ha).1).2
      have hydeg := (mem_filter.mp hyS).2
      by_contra! hgap
      have := degree_lt_of_gap hm hyhalf hgap
      omega
    simpa using card_le_card cover
  have cover : S ⊆ L ∪ L.image (fun x => N-x) := by
    intro x hx
    obtain ⟨hxr, hxd⟩ := mem_filter.mp hx
    have hxN : x ≤ N := by have := mem_range.mp hxr; omega
    by_cases hhalf : 2*x ≤ N
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, hhalf⟩)
    apply mem_union_right _ (mem_image.mpr ⟨N-x, ?_, by omega⟩)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
    exact (reflect_degree hxN).trans hxd
  calc
    S.card ≤ _ := card_le_card cover
    _ ≤ L.card + (L.image (fun x => N-x)).card := card_union_le _ _
    _ ≤ L.card + L.card := Nat.add_le_add_left card_image_le _
    _ ≤ 2*m*(m+1) := by rw [mul_assoc]; omega

end APDegree
