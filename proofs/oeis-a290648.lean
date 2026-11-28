import OMAStatements.S_oeis_a290648

open OMA.S_oeis_a290648

private def a : Face := ⟨0, 0, false⟩
private def b : Face := ⟨0, -1, true⟩
private def c : Face := ⟨0, -1, false⟩
private def d : Face := ⟨-1, -1, true⟩
private def e : Face := ⟨-1, 0, false⟩

private def pent : Finset Face := insert e (insert d (insert c (insert b {a})))

private theorem pent_animal : Animal pent := by
  apply Animal.grow (g := d)
  · apply Animal.grow (g := c)
    · apply Animal.grow (g := b)
      · exact Animal.grow (g := a) (Animal.single a) (by decide) (by decide) (by decide)
      all_goals decide
    all_goals decide
  all_goals decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290648.main) := by
  intro h
  have hh := h 5
  change (_ ∧ _) at hh
  have bound := hh.2 pent pent_animal (by decide)
  exact (by decide +kernel : ¬ (2 * edgeMinimum 5 + 6 ≤ (layer pent).card)) bound
