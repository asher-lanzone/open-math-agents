import Multiplicity
import Mathlib.Tactic

namespace APDegree

/-- Start and positive difference of each `(2*m+1)`-term progression through `x` in `[0,N]`. -/
def progressionsThrough (N m x : Nat) : Finset (Nat × Nat) :=
  ((Finset.range (N+1)) ×ˢ (Finset.Icc 1 N)).filter fun (a, d) =>
    a + 2*m*d ≤ N ∧ ∃ j ∈ Finset.range (2*m+1), a + j*d = x

theorem mem_progressionsThrough {N m x a d : Nat} (hm : 0 < m) :
    (a, d) ∈ progressionsThrough N m x ↔
      0 < d ∧ a + 2*m*d ≤ N ∧ ∃ j ≤ 2*m, a + j*d = x := by
  simp only [progressionsThrough, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hd, _⟩, hlast, hj⟩
    exact ⟨hd, hlast, hj⟩
  · rintro ⟨hd, hlast, hj⟩
    have hlen : 1 ≤ 2*m := by omega
    have hdiff : d ≤ 2*m*d := by simpa using Nat.mul_le_mul_right d hlen
    exact ⟨⟨by omega, hd, by omega⟩, hlast, hj⟩

private theorem le_slot_iff {N m x j d : Nat} (hm : 0 < m) (hj : j ≤ 2*m) :
    d ≤ slot N m x j ↔ j*d ≤ x ∧ (2*m-j)*d ≤ N-x := by
  have hlen : 0 < 2*m := by omega
  by_cases hz : j = 0
  · subst j
    simp [slot, Nat.le_div_iff_mul_le hlen, Nat.mul_comm d]
  by_cases he : j = 2*m
  · subst j
    simp [slot, Nat.ne_of_gt hlen, Nat.le_div_iff_mul_le hlen, Nat.mul_comm d]
  have hleft : 0 < j := by omega
  have hright : 0 < 2*m-j := by omega
  simp [slot, hz, he, Nat.le_div_iff_mul_le hleft,
    Nat.le_div_iff_mul_le hright, Nat.mul_comm d]

private def positions (N m x : Nat) : Finset (Σ _ : Nat, Nat) :=
  (Finset.range (2*m+1)).sigma fun j => Finset.Icc 1 (slot N m x j)

private theorem mem_positions {N m x j d : Nat} (hm : 0 < m) :
    ⟨j, d⟩ ∈ positions N m x ↔
      j ≤ 2*m ∧ 0 < d ∧ j*d ≤ x ∧ (2*m-j)*d ≤ N-x := by
  simp only [positions, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_Icc]
  exact and_congr_right fun hj => and_congr_right fun _ => le_slot_iff hm hj

private theorem split_span {m j : Nat} (hj : j ≤ 2*m) (d : Nat) :
    j*d + (2*m-j)*d = 2*m*d := by
  rw [← Nat.add_mul, Nat.add_sub_of_le hj]

theorem card_progressionsThrough {N m x : Nat} (hm : 0 < m) (hx : x ≤ N) :
    (progressionsThrough N m x).card = degree N m x := by
  have hcard : (positions N m x).card = degree N m x := by
    simp [positions, Finset.card_sigma, Nat.card_Icc, degree]
  rw [← hcard]
  symm
  apply Finset.card_bij (fun p _ => (x-p.1*p.2, p.2))
  · rintro ⟨j, d⟩ hp
    obtain ⟨hj, hd, hl, hr⟩ := (mem_positions hm).mp hp
    have hspan := split_span hj d
    exact (mem_progressionsThrough hm).mpr ⟨hd, by dsimp; omega, j, hj, by dsimp; omega⟩
  · rintro ⟨j, d⟩ hp ⟨k, e⟩ hq heq
    have he : d = e := congrArg Prod.snd heq
    subst e
    obtain ⟨_, hd, hj, _⟩ := (mem_positions hm).mp hp
    obtain ⟨_, _, hk, _⟩ := (mem_positions hm).mp hq
    have hstart : x-j*d = x-k*d := congrArg Prod.fst heq
    have hmul : j*d = k*d := by omega
    have hpos : j = k := Nat.eq_of_mul_eq_mul_right hd hmul
    subst k
    rfl
  · rintro ⟨a, d⟩ hp
    obtain ⟨hd, hlast, j, hj, hxj⟩ := (mem_progressionsThrough hm).mp hp
    have hspan := split_span hj d
    refine ⟨⟨j, d⟩, (mem_positions hm).mpr ⟨hj, hd, by omega, by omega⟩, ?_⟩
    exact Prod.ext (by dsimp; omega) rfl

end APDegree
