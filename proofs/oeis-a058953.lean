import OMAStatements.S_oeis_a058953

namespace A058953

def products : ℕ → ℕ → ℕ → List ℕ
  | 0, _, b => if 1 ≤ b then [1] else []
  | r+1, lo, b =>
    (List.range (b / lo ^ r + 1)).flatMap fun p =>
      if lo ≤ p ∧ p.Prime ∧ p ^ (r+1) ≤ b then
        (products r p (b / p)).map (p * ·)
      else []

private theorem complete (l : List ℕ) {lo b : ℕ} (hlo : 0 < lo)
    (hs : l.Pairwise (· ≤ ·)) (hp : ∀ p ∈ l, Nat.Prime p)
    (hl : ∀ p ∈ l, lo ≤ p) (hb : l.prod ≤ b) :
    l.prod ∈ products l.length lo b := by
  induction l generalizing lo b with
  | nil => simpa [products, hb] using hb
  | cons p t ih =>
    obtain ⟨ht, hsort⟩ := List.pairwise_cons.mp hs
    have hpl := hl p List.mem_cons_self
    have hpp := hp p List.mem_cons_self
    have hbd : p * t.prod ≤ b := hb
    have hmem : p < b / lo ^ t.length + 1 := by
      apply Nat.lt_succ_of_le
      apply (Nat.le_div_iff_mul_le (pow_pos hlo _)).mpr
      exact (Nat.mul_le_mul_left p (t.pow_card_le_prod lo
        (fun q hq => hl q (List.mem_cons_of_mem _ hq)))).trans hbd
    have hpow : p ^ (t.length+1) ≤ b := by
      rw [pow_succ']
      exact (Nat.mul_le_mul_left p (t.pow_card_le_prod p ht)).trans hbd
    simp only [List.length_cons, products, List.mem_flatMap, List.mem_range]
    refine ⟨p, hmem, ?_⟩
    rw [if_pos ⟨hpl, hpp, hpow⟩, List.mem_map]
    refine ⟨t.prod, ih hpp.pos hsort (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      ht ?_, rfl⟩
    exact (Nat.le_div_iff_mul_le hpp.pos).mpr (by simpa [Nat.mul_comm] using hbd)

private theorem sound {r lo b n : ℕ} (h : n ∈ products r lo b) :
    0 < n ∧ n ≤ b ∧ n.primeFactorsList.length = r := by
  induction r generalizing lo b n with
  | zero =>
    simp only [products] at h
    split at h
    · simp only [List.mem_singleton] at h
      subst n
      simp_all
    · simp at h
  | succ r ih =>
    simp only [products, List.mem_flatMap] at h
    obtain ⟨p, _, h⟩ := h
    split at h
    next hcond =>
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
      obtain ⟨hpos, hbound, hlen⟩ := ih ht
      obtain ⟨_, hprime, _⟩ := hcond
      refine ⟨Nat.mul_pos hprime.pos hpos, ?_, ?_⟩
      · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hprime.pos).mp hbound
      · rw [(Nat.perm_primeFactorsList_mul hprime.ne_zero hpos.ne').length_eq,
          Nat.primeFactorsList_prime hprime, List.length_append, hlen]
        simp [Nat.add_comm]
    next => simp at h

/-- A bounded-factor search computes the actual interval cardinality.
It never scans the interval of integers up to `b`. -/
theorem rank_by_products (b : ℕ) :
    OMA.S_oeis_a058953.rank b =
      (products b.primeFactorsList.length 2 b).toFinset.card := by
  unfold OMA.S_oeis_a058953.rank
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset]
  constructor
  · rintro ⟨⟨hn, hnb⟩, hlen⟩
    have hprod := Nat.prod_primeFactorsList (n := n) (by omega)
    have h := complete n.primeFactorsList (lo := 2) (b := b) (by decide)
      (Nat.primeFactorsList_sorted _).pairwise (fun _ => Nat.prime_of_mem_primeFactorsList)
      (fun _ hp => (Nat.prime_of_mem_primeFactorsList hp).two_le) (by rwa [hprod])
    simpa only [hprod, hlen] using h
  · intro h
    exact ⟨⟨(sound h).1, (sound h).2.1⟩, (sound h).2.2⟩

theorem omega_prime_twos {p : ℕ} (hp : p.Prime) (x : ℕ) :
    (p * 2 ^ x).primeFactorsList.length = x+1 := by
  rw [(Nat.perm_primeFactorsList_mul hp.ne_zero (by positivity)).length_eq,
    Nat.primeFactorsList_prime hp, Nat.prime_two.primeFactorsList_pow]
  simp

theorem tau_prime_twos {p : ℕ} (hp : p.Prime) (hodd : p.Coprime 2) (x : ℕ) :
    (p * 2 ^ x).divisors.card = 2 * (x+1) := by
  rw [(hodd.pow_right x).card_divisors_mul, Nat.divisors_prime_pow Nat.prime_two,
    hp.divisors]
  simp [hp.ne_one.symm]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem rank_41 : OMA.S_oeis_a058953.rank (41 * 2^24) = 49 := by
  rw [rank_by_products, omega_prime_twos (by decide : Nat.Prime 41)]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem rank_43 : OMA.S_oeis_a058953.rank (43 * 2^26) = 54 := by
  rw [rank_by_products, omega_prime_twos (by decide : Nat.Prime 43)]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem rank_47 : OMA.S_oeis_a058953.rank (47 * 2^30) = 61 := by
  rw [rank_by_products, omega_prime_twos (by decide : Nat.Prime 47)]
  decide

theorem opposite_direction :
    (43 * 2^26 : ℕ).divisors.card = OMA.S_oeis_a058953.rank (43 * 2^26) ∧
      ¬ ∃ a : ℕ, a ^ 3 ≡ 15 [MOD 43] := by
  constructor
  · rw [rank_43, tau_prime_twos (by decide : Nat.Prime 43) (by decide)]
  · rintro ⟨a, ha⟩
    have hf : ∀ x : Fin 43, ¬ x.val ^ 3 ≡ 15 [MOD 43] := by decide
    exact hf ⟨a % 43, Nat.mod_lt _ (by decide)⟩ ((Nat.mod_modEq _ _).pow 3 |>.trans ha)

theorem unlisted_witness :
    (47 * 2^30 : ℕ).divisors.card = OMA.S_oeis_a058953.rank (47 * 2^30) + 1 ∧
      ∃ a : ℕ, a ^ 3 ≡ 15 [MOD 47] := by
  constructor
  · rw [rank_47, tau_prime_twos (by decide : Nat.Prime 47) (by decide)]
  · exact ⟨11, by decide⟩

end A058953

open A058953

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a058953.main) := by
  intro h
  have hd := tau_prime_twos (by decide : Nat.Prime 41) (by decide) 24
  have hc := h 41 24 1 (by decide) (by decide) (by decide) (by rw [rank_41, hd])
  exact Nat.one_ne_zero (hc.mpr ⟨7, by decide⟩)
