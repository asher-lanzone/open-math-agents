import OMAReductions.R_oeis_a365938_R1_H2_R1

-- Credit: @asher-lanzone

open OMA.S_oeis_a365938 OMA.R_oeis_a365938_R1_H2_R1

private def baseRow : List ℕ :=
  (List.range 122).foldl
    (fun r _ => r.zipWith (fun a b => if a ≤ b then b - a else a - b) r.tail)
    ((List.range 1026).map (fun i => Nat.totient (i + 1)))

private def allowed (j v : ℕ) : Prop :=
  if j = 1 then v = 1 else v = 0 ∨ v = 2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem base_check :
    baseRow[1]? = some 1 ∧ (baseRow.drop 2).all (fun v => v == 0 || v == 2) = true := by
  decide +kernel

private theorem base_allowed (j : ℕ) (lo : 1 ≤ j) (hi : 122 + j ≤ 1025) :
    allowed j (G 122 j) := by
  have hj : baseRow[j]? = some (G 122 j) := fold_get? 1026 122 (by decide) j (by omega)
  by_cases h : j = 1
  · subst j
    simpa [allowed, base_check.1] using hj.symm
  · have entry : (baseRow.drop 2)[j-2]? = some (G 122 j) := by
      simpa [List.getElem?_drop, show 2 + (j - 2) = j by omega] using hj
    have mem := List.mem_of_getElem? entry
    simpa [allowed, h] using List.all_eq_true.mp base_check.2 _ mem

private theorem triangle (k : ℕ) (hk : 122 ≤ k) :
    ∀ j, 1 ≤ j → k + j ≤ 1025 → allowed j (G k j) := by
  induction k, hk using Nat.le_induction with
  | base => exact base_allowed
  | succ k hk ih =>
    intro j lo hi
    have a := ih j lo (by omega)
    have b := ih (j+1) (by omega) (by omega)
    have hb : j + 1 ≠ 1 := by omega
    simp only [allowed, if_neg hb] at b
    by_cases hj : j = 1
    · simp only [allowed, if_pos hj] at a ⊢
      rcases b with h | h <;> simp [G, a, h]
    · simp only [allowed, if_neg hj] at a ⊢
      rcases a with ha | ha <;> rcases b with h | h <;> simp [G, ha, h]

theorem OMA.solution : OMA.R_oeis_a365938_R1_H2_R1.H1 := by
  intro k hk bound
  simpa [allowed] using triangle k (by omega) 1 (by decide) (by omega)
