import OMAStatements.S_oeis_a335270

open OMA.S_oeis_a335270
open scoped Pointwise

private abbrev w : ℕ := 112731880267741

private lemma factors : w = 7 ^ 2 * 17 ^ 2 * 29 * 109 * 2518421 := by decide

private lemma mean :
    (29 : ℚ) * (∑ d ∈ (unitary w).erase w, (d : ℚ)⁻¹) = ((unitary w).erase w).card := by
  unfold OMA.S_oeis_a335270.unitary
  rw [show w.divisors = (7 ^ 2 * 17 ^ 2 * 29 * 109 * 2518421 : ℕ).divisors from congrArg Nat.divisors factors]
  simp only [Nat.divisors_mul, Nat.divisors_prime_pow (by norm_num : Nat.Prime 7),
    Nat.divisors_prime_pow (by norm_num : Nat.Prime 17),
    Nat.Prime.divisors (by norm_num : Nat.Prime 29),
    Nat.Prime.divisors (by norm_num : Nat.Prime 109),
    Nat.Prime.divisors (by norm_num : Nat.Prime 2518421)]
  decide +kernel

private lemma small_factor {p : ℕ} (hp : p.Prime) (h : p ∣ w) : p ≤ 2518421 := by
  rw [factors] at h
  simp only [pow_two, hp.dvd_mul, or_self] at h
  rcases h with (((h | h) | h) | h) | h <;> have := Nat.le_of_dvd (by decide) h <;> omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a335270.main) := by
  intro H
  obtain ⟨n, hp, hn⟩ := H w ⟨7, 17, by norm_num, by norm_num, by decide, by decide,
    by decide⟩ (by decide) ⟨29, mean⟩
  have hn0 : n ≠ 0 := by intro h; simp [h] at hn
  have hm : n ∈ OMA.S_oeis_a335270.unitary n := by
    simp [OMA.S_oeis_a335270.unitary, hn0, Nat.div_self (Nat.pos_of_ne_zero hn0)]
  have hs : n ≤ usigma n := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hm
  have hb := small_factor hp (hn ▸ dvd_mul_left _ _)
  have hn' : n ≤ 2518422 := by omega
  have := Nat.mul_le_mul hn' hb
  exact (by decide : ¬ w ≤ 2518422 * 2518421) (hn ▸ this)
