import OMAStatements.S_oeis_a357574

open OMA.S_oeis_a357574

private theorem one_bound (z : ℤ) : powerCount z ≤ 1 := by
  unfold powerCount
  split <;> decide

private theorem miss (s : ℤ) (h : 4*s+6 ≠ 2) : powerCount (4*s+6) = 0 := by
  unfold powerCount
  split
  · rename_i hp
    generalize he : (4*s+6).toNat.log2 = e at hp
    cases e with
    | zero => simp at hp; omega
    | succ e =>
      cases e with
      | zero => norm_num at hp; omega
      | succ e =>
        rw [pow_succ, pow_succ] at hp
        have hpos : 0 < (2 : ℕ)^e := by positivity
        omega
  · rfl

private theorem three (s : ℤ) : score 3 s ≤ 2 := by
  by_cases h : s = -1
  · subst s; decide
  · norm_num [score, List.range_succ]
    rw [miss s (by omega)]
    have h₁ := one_bound (4*s+4)
    have h₂ := one_bound (4*s+8)
    omega

private theorem four (s : ℤ) : score 4 s ≤ 4 := by
  by_cases h : s = -1 ∨ s = -2
  · rcases h with rfl | rfl <;> decide
  · have h₀ := miss s (by omega)
    have h₁ := miss (s+1) (by omega)
    rw [show 4*(s+1)+6 = 4*s+10 by ring] at h₁
    norm_num [score, List.range_succ]
    rw [h₀, h₁]
    have ha := one_bound (4*s+4)
    have hb := one_bound (4*s+8)
    have hc := one_bound (4*s+12)
    omega

private theorem attained {n v : ℕ} {s : ℤ} (hs : score n s = v)
    (hu : ∀ u : ℤ, score n u ≤ v) : a n = v := by
  have hb : ∀ x ∈ Set.range (score n), x ≤ v := by
    rintro _ ⟨u, rfl⟩; exact hu u
  apply le_antisymm
  · exact csSup_le (Set.range_nonempty _) hb
  · exact le_csSup ⟨v, hb⟩ ⟨s, hs⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a357574.main) := by
  intro h
  have h₃ := h 3 1 (by decide) (Or.inr ⟨by decide, by decide, by decide⟩)
  have ha := attained (n := 3) (s := 0) (v := 2) (by decide) three
  have hb := attained (n := 4) (s := -1) (v := 4) (by decide) four
  change a 4 = a 3 + 1 at h₃
  omega
