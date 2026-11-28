import Mathlib

/-!
# Periodic increase of the maximum degree of a point in arithmetic progressions

Ahmed, Dybizbański and Snevily, *Unique Sequences Containing No k-Term
Arithmetic Progressions* (2013), Observation 1 and Conjecture 1.
We translate the paper's interval `[1,n]` to `[0,N]`, where `n = N + 1`.
-/

namespace PeriodicDegree

open Finset

/-- Observation 1: `x,y` are distances to the endpoints and `j,b` are
the numbers of steps to the first and last entries of the progression. -/
def slot (j b x y : ℕ) : ℕ :=
  if j = 0 then y / b else if b = 0 then x / j else min (x / j) (y / b)

/-- The number of progressions of length `h+1` through the distinguished point. -/
def degree (h x y : ℕ) : ℕ := ∑ j ∈ range (h+1), slot j (h-j) x y

/-- Maximum degree on `[0,N]` for progressions of length `h+1`. -/
def cmax (h N : ℕ) : ℕ := (range (N+1)).sup fun x => degree h x (N-x)

/-- Each slot contributes the common multiple divided by its longer arm. -/
def increase (h L : ℕ) : ℕ := ∑ j ∈ range (h+1), L / max j (h-j)

private theorem reflect_sum (h : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ j ∈ range (h+1), f (h-j) j) = ∑ j ∈ range (h+1), f j (h-j) := by
  rw [← sum_range_reflect (fun j => f j (h-j)) (h+1)]
  apply sum_congr rfl
  intro j hj
  simp only [Nat.add_sub_cancel]
  congr 1
  have := mem_range.mp hj
  omega

private theorem slot_reflect (j b x y : ℕ) : slot j b x y = slot b j y x := by
  by_cases hj : j = 0 <;> by_cases hb : b = 0 <;> simp [slot, *, min_comm]

private theorem degree_reflect (h x y : ℕ) : degree h x y = degree h y x := by
  unfold degree
  conv_lhs => enter [2, j]; rw [slot_reflect]
  exact reflect_sum h (fun j b => slot j b y x)

private theorem left_slot {j b x y : ℕ} (hb : 0 < b) (hj : j ≤ b) (hxy : x ≤ y) :
    slot b j x y = x / b := by
  by_cases hz : j = 0
  · simp [slot, hb.ne', hz]
  have hdiv := (Nat.div_le_div_left (a := x) hj (by omega)).trans (Nat.div_le_div_right hxy)
  simp [slot, hb.ne', hz, min_eq_left hdiv]

private theorem paired_step_ordered {j b x y L : ℕ} (hj : j ≤ b) (hb : 0 < b)
    (hd : b ∣ L) (hxy : x + L ≤ y) :
    slot j b x (y+L) + slot b j x (y+L) ≤
      slot j b (x+L) y + slot b j (x+L) y := by
  rw [left_slot hb hj (by omega : x ≤ y+L), left_slot hb hj hxy]
  have hy := Nat.add_div_of_dvd_left (a := y) hd
  have hx := Nat.add_div_of_dvd_left (a := x) hd
  by_cases hz : j = 0
  · simp only [slot, hz, if_true]
    omega
  · simp only [slot, hz, hb.ne', if_false]
    have hm : x/j ≤ (x+L)/j := Nat.div_le_div_right (Nat.le_add_right x L)
    by_cases hl : (x+L)/j ≤ y/b
    · rw [min_eq_left hl]
      exact Nat.add_le_add ((min_le_left ..).trans hm) (Nat.div_le_div_right (Nat.le_add_right x L))
    · rw [min_eq_right (le_of_not_ge hl)]
      exact (Nat.add_le_add_right (min_le_right ..) _).trans (by omega)

private theorem degree_step {h x y L : ℕ} (hh : 0 < h)
    (hd : ∀ d, 0 < d → d ≤ h → d ∣ L) (hxy : x+L ≤ y) :
    degree h x (y+L) ≤ degree h (x+L) y := by
  let f := fun j b => slot j b x (y+L)
  let g := fun j b => slot j b (x+L) y
  have hs : (∑ j ∈ range (h+1), (f j (h-j) + f (h-j) j)) ≤
      ∑ j ∈ range (h+1), (g j (h-j) + g (h-j) j) := by
    apply sum_le_sum
    intro j hj
    have hjh := mem_range.mp hj
    dsimp [f, g]
    by_cases hjb : j ≤ h-j
    · exact paired_step_ordered hjb (by omega) (hd _ (by omega) (by omega)) hxy
    · rw [add_comm, add_comm (slot j _ _ _)]
      exact paired_step_ordered (by omega) (by omega) (hd _ (by omega) (by omega)) hxy
  simp only [sum_add_distrib, reflect_sum] at hs
  change degree h x (y+L) + degree h x (y+L) ≤
    degree h (x+L) y + degree h (x+L) y at hs
  omega

private theorem centralize {h L : ℕ} (hh : 0 < h) (hL : 0 < L)
    (hd : ∀ d, 0 < d → d ≤ h → d ∣ L) (x y : ℕ) (hxy : x ≤ y) :
    ∃ a b, a+b = x+y ∧ a ≤ b ∧ b < a+2*L ∧ degree h x y ≤ degree h a b := by
  by_cases hc : y < x+2*L
  · exact ⟨x, y, rfl, hxy, hc, le_rfl⟩
  · have hs := degree_step hh hd (by omega : x+L ≤ y-L)
    rw [show y-L+L = y by omega] at hs
    obtain ⟨a,b,hab,hle,hn,hm⟩ := centralize hh hL hd (x+L) (y-L) (by omega)
    exact ⟨a,b,by omega,hle,hn,hs.trans hm⟩
termination_by y
decreasing_by omega

private theorem le_cmax (h a b : ℕ) : degree h a b ≤ cmax h (a+b) := by
  have ha : a ∈ range (a+b+1) := mem_range.mpr (by omega)
  simpa [cmax] using (le_sup (f := fun x => degree h x (a+b-x)) ha)

private theorem central_max {h L : ℕ} (hh : 0 < h) (hL : 0 < L)
    (hd : ∀ d, 0 < d → d ≤ h → d ∣ L) (N : ℕ) :
    ∃ a b, a+b = N ∧ a ≤ b ∧ b < a+2*L ∧ cmax h N = degree h a b := by
  obtain ⟨x,hx,hm⟩ := exists_mem_eq_sup (range (N+1)) (by simp) (fun x => degree h x (N-x))
  have hxN := mem_range.mp hx
  change cmax h N = degree h x (N-x) at hm
  suffices ∃ u v, u+v = N ∧ u ≤ v ∧ cmax h N = degree h u v by
    obtain ⟨u,v,hs,huv,he⟩ := this
    obtain ⟨a,b,hab,hle,hn,hm'⟩ := centralize hh hL hd u v huv
    have ht := hab.trans hs
    exact ⟨a,b,ht,hle,hn,le_antisymm (he ▸ hm') (ht ▸ le_cmax h a b)⟩
  by_cases hxy : x ≤ N-x
  · exact ⟨x,N-x,by omega,hxy,hm⟩
  · exact ⟨N-x,x,by omega,by omega,hm.trans (degree_reflect ..)⟩

private theorem div_compare {j b x y : ℕ} (hj : 0 < j) (hb : 0 < b)
    (hc : j*y ≤ b*x) : y/b ≤ x/j := by
  apply (Nat.le_div_iff_mul_le hj).2
  have h := Nat.mul_le_mul_left j (Nat.div_mul_le_self y b)
  exact Nat.le_of_mul_le_mul_left (by nlinarith : b*((y/b)*j) ≤ b*x) hb

private theorem right_slot {j b x y : ℕ} (hjb : j < b) (hc : j*y ≤ b*x) :
    slot j b x y = y/b := by
  by_cases hz : j = 0
  · simp [slot, hz]
  · simp [slot, hz, show b ≠ 0 by omega,
      min_eq_right (div_compare (by omega) (by omega) hc)]

private theorem central_cross {h L j b x y : ℕ} (hj : j ≤ h) (hjb : j < b)
    (hx : 2*h*L ≤ x) (hy : y < x+2*L) : j*y ≤ b*x := by
  have h₁ := Nat.mul_le_mul_left j hy.le
  have h₂ := Nat.mul_le_mul_right (2*L) hj
  have h₃ := Nat.mul_le_mul_right x hjb
  nlinarith

private theorem degree_translate {h L x y : ℕ} (hh : 0 < h)
    (hd : ∀ d, 0 < d → d ≤ h → d ∣ L) (hxy : x ≤ y) (hy : y < x+2*L)
    (hx : 2*h*L ≤ x) : degree h (x+L) (y+L) = degree h x y + increase h L := by
  unfold degree increase
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hjh := mem_range.mp hj
  by_cases hsmall : j < h-j
  · have hb : 0 < h-j := by omega
    rw [right_slot hsmall (central_cross (h := h) (L := L) (by omega) hsmall (by omega) (by omega)),
      right_slot hsmall (central_cross (by omega : j ≤ h) hsmall hx hy), max_eq_right hsmall.le]
    exact Nat.add_div_of_dvd_left (hd _ hb (by omega))
  · have hb : h-j ≤ j := by omega
    have hpos : 0 < j := by omega
    rw [left_slot hpos hb (by omega), left_slot hpos hb hxy, max_eq_left hb]
    exact Nat.add_div_of_dvd_left (hd _ hpos (by omega))

/-- A shift of twice any positive common multiple of the arm lengths gives
an eventual constant increase. -/
theorem cmax_translate {h L N : ℕ} (hh : 0 < h) (hL : 0 < L)
    (hd : ∀ d, 0 < d → d ≤ h → d ∣ L) (hN : 10*(h+1)*L ≤ N) :
    cmax h (N+2*L) = cmax h N + increase h L := by
  apply le_antisymm
  · obtain ⟨a,b,hs,hab,hb,hm⟩ := central_max hh hL hd (N+2*L)
    have ha : 2*h*L + L ≤ a := by nlinarith
    have h₁ : L ≤ a := by omega
    have h₂ : L ≤ b := by omega
    have ht := degree_translate hh hd (by omega : a-L ≤ b-L)
      (by omega : b-L < a-L+2*L) (by omega : 2*h*L ≤ a-L)
    rw [Nat.sub_add_cancel h₁, Nat.sub_add_cancel h₂] at ht
    have hle := le_cmax h (a-L) (b-L)
    rw [show a-L+(b-L) = N by omega] at hle
    omega
  · obtain ⟨a,b,hs,hab,hb,hm⟩ := central_max hh hL hd N
    have ht := degree_translate hh hd hab hb (by nlinarith : 2*h*L ≤ a)
    have hle := le_cmax h (a+L) (b+L)
    rw [show a+L+(b+L) = N+2*L by omega] at hle
    omega

/-- Conjecture 1 in its periodic-increase sense; `N+1` is the paper's `n`. -/
theorem conjecture_one (k : ℕ) (hk : 3 ≤ k) :
    let h := k-1
    let L := h.factorial
    ∀ N ≥ 10*(h+1)*L, cmax h (N+2*L) = cmax h N + increase h L := by
  intro h L N hN
  exact cmax_translate (by dsimp [h]; omega) (Nat.factorial_pos _) (fun _ => Nat.dvd_factorial) hN

end PeriodicDegree
