import OMAStatements.S_oeis_a380971

open OMA.S_oeis_a380971

private theorem first_witness : b 10 = 5 ∧ b 2 + rowSum 1 2 = 4 := by decide +kernel

private theorem last_witness : triangle 3 1 = 14 ∧ signedSum 3 1 = 25 := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380971.main) := by
  rintro ⟨h, _, _⟩
  have bad : b 10 = b 2 + rowSum 1 2 := h 1 2
  obtain ⟨hl, hr⟩ := first_witness
  omega
