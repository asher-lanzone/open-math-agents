import OMAStatements.S_oeis_a221834

namespace OMA.S_oeis_a221834

private def coeff (k : ℕ) : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | r+1, n => ∑ i ∈ Finset.range k, if i ≤ n then coeff k r (n-i) else 0

private theorem pow_coeff (k r n : ℕ) : ((geom k) ^ r).coeff n = coeff k r n := by
  induction r generalizing n with
  | zero => simp [coeff, Polynomial.coeff_one]
  | succ r ih =>
    rw [pow_succ, show geom k = ∑ j ∈ Finset.range k, Polynomial.X ^ j from rfl,
      Finset.mul_sum, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_mul_X_pow', coeff, ← ih, geom]

private def bump : List ℕ → List ℕ
  | [] => [1]
  | x :: l => (x + 1) :: l

private def lists : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n+1 => (lists n).image (1 :: ·) ∪ (lists n).image bump

private theorem lists_spec (n : ℕ) (l : List ℕ) :
    l ∈ lists n ↔ (∀ x ∈ l, 0 < x) ∧ l.sum = n := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp [lists]
    | cons x xs => simp [lists]; omega
  | succ n ih =>
    rw [lists, Finset.mem_union]
    simp only [Finset.mem_image, ih]
    constructor
    · rintro (⟨xs, ⟨hp, hs⟩, rfl⟩ | ⟨xs, ⟨hp, hs⟩, rfl⟩)
      · simp_all [Nat.add_comm]
      · cases xs with
        | nil => simp_all [bump, Nat.add_comm]
        | cons x xs => simp_all [bump, Nat.add_right_comm]
    · rintro ⟨hp,hs⟩
      cases l with
      | nil => simp at hs
      | cons x xs =>
        have hx := hp x (by simp)
        have ht : ∀ j ∈ xs, 0 < j := fun j hj => hp j (by simp [hj])
        simp only [List.sum_cons] at hs
        obtain _ | x := x
        · omega
        obtain _ | x := x
        · exact Or.inl ⟨xs, ⟨ht, by omega⟩, rfl⟩
        · exact Or.inr ⟨(x+1) :: xs, ⟨by simpa using ht, by simp; omega⟩, rfl⟩

private theorem frozen_formula (n : ℕ) : frozenCount n = ((lists n).filter (fun l => retained l)).card := by
  let s := (Finset.univ : Finset (Composition n)).filter fun c => retained c.blocks
  have h : s.image Composition.blocks = (lists n).filter (fun l => retained l) := by
    ext l
    simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, lists_spec]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨⟨fun _ => c.blocks_pos, c.blocks_sum⟩, hc⟩
    · rintro ⟨⟨hp, hs⟩, hr⟩; exact ⟨⟨l, fun {x} => hp x, hs⟩, hr, rfl⟩
  rw [← h, Finset.card_image_of_injective s (fun _ _ => Composition.ext)]
  rfl

private theorem count_at_eight : frozenCount 8 = 110 := by
  rw [frozen_formula]; decide +kernel

private theorem generated_eight : a 8 = 54 := by
  simp only [a, pow_coeff]; decide +kernel

private theorem generated_nine : a 9 = 111 := by
  simp only [a, pow_coeff]; decide +kernel

/-- The index shift needed to match Simay's displayed example does not repair the conjecture. -/
theorem shifted_disproof : ¬ ∀ n : ℕ, 0 < n → a (n+1) = frozenCount n := by
  intro h
  have bad : a 9 = frozenCount 8 := h 8 (by decide)
  rw [count_at_eight, generated_nine] at bad
  contradiction

end OMA.S_oeis_a221834

open OMA.S_oeis_a221834 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a221834.main) := by
  intro h
  have bad := h 8 (by decide)
  rw [count_at_eight, generated_eight] at bad
  contradiction
