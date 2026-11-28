import OMAStatements.S_oeis_a357409

open OMA.S_oeis_a357409

private theorem base57 : a274089 57 = 31 := by decide +kernel
private theorem thresholds57 : thresholdCount 57 = 1 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem score32 : score 57 (-25) = 146 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem score33 : score 57 (-24) = 146 := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a357409.main) := by
  intro h
  have h57 := h 57 (by decide)
  rw [base57, thresholds57] at h57
  change isAnswer 57 32 at h57
  obtain ⟨⟨s, hs, hp⟩, hgreatest⟩ := h57
  unfold positives at hp
  have heq : s = -25 := by omega
  subst s
  have hnext : maximizes 57 (-24) := by
    intro u
    rw [score33, ← score32]
    exact hs u
  have hle := hgreatest (-24) hnext
  exact (by decide : ¬ (positives 57 (-24) ≤ 32)) hle
