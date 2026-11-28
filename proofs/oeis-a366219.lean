import OMAStatements.S_oeis_a366219

open OMA.S_oeis_a366219

namespace DivisorShift

private theorem coprime_small {a p : ℕ} (hp : p.Prime) (ha : 0 < a) (hlt : a < p) :
    a.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr (fun h => (not_le.mpr hlt) (Nat.le_of_dvd ha h))).symm

private theorem coprime_transfer {a b n : ℕ} (h : a ≡ b [MOD n]) (hb : b.Coprime n) :
    a.Coprime n := h.gcd_eq.trans hb

private theorem shift_of_dvd {m n t : ℕ} (hm : m ∣ n) (h : Shift n t) : Shift m t :=
  fun d hd => (h d (hd.trans hm)).of_dvd_right hm

private def LargeDivisors (n s : ℕ) : Prop := ∀ d : ℕ, d ∣ n → d = 1 ∨ s < d

private theorem large_mul_prime {n s p : ℕ} (hn : 0 < n) (h : LargeDivisors n s)
    (hp : p.Prime) (hsp : s < p) : LargeDivisors (n * p) s := by
  intro d hd
  obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rcases hp.eq_one_or_self_of_dvd b hb with e | e <;> subst b
  · simpa using h a ha
  · have : 0 < a := Nat.pos_of_dvd_of_pos ha hn
    exact Or.inr (hsp.trans_le (by nlinarith : p ≤ a * p))

private theorem prime_pair {n s t : ℕ} (hn : 0 < n) (ht : 0 < t) (hts : t < s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n*s+n+s < p ∧ n*p+s < q ∧
      p ≡ 1 [MOD n] ∧ q ≡ 1 [MOD n] ∧ q+t ≡ 0 [MOD p] := by
  obtain ⟨p,hp,hprime,hpn⟩ := Nat.forall_exists_prime_gt_and_modEq
    (n*s+n+s) hn.ne' (Nat.coprime_one_left n)
  have hnp := coprime_small hprime hn (by omega : n < p)
  let a := Nat.chineseRemainder hnp 1 (p-t)
  have han : (a : ℕ).Coprime n := coprime_transfer a.prop.1 (Nat.coprime_one_left n)
  have hap : (a : ℕ).Coprime p := coprime_transfer a.prop.2
    (coprime_small hprime (by omega) (by omega))
  obtain ⟨q,hq,hqprime,hqa⟩ := Nat.forall_exists_prime_gt_and_modEq
    (n*p+s) (Nat.mul_ne_zero hn.ne' hprime.ne_zero) (Nat.coprime_mul_iff_right.mpr ⟨han,hap⟩)
  refine ⟨p,q,hprime,hqprime,hp,hq,hpn,(hqa.of_dvd (dvd_mul_right n p)).trans a.prop.1, ?_⟩
  have h := ((hqa.of_dvd (dvd_mul_left p n)).trans a.prop.2).add_right t
  rw [Nat.sub_add_cancel (by omega : t ≤ p)] at h
  exact h.trans Nat.modulus_modEq_zero

private theorem extend {n s t : ℕ} (hn : 0 < n) (ht : 0 < t) (hts : t < s)
    (hs : Shift n s) (large : LargeDivisors n s) :
    ∃ m : ℕ, 0 < m ∧ n ∣ m ∧ Shift m s ∧ LargeDivisors m s ∧ ¬ Shift m t := by
  obtain ⟨p,q,hp,hq,hpbig,hqbig,hpn,hqn,hqt⟩ := prime_pair hn ht hts
  have hspos : 0 < s := by omega
  have hsp : s < p := by omega
  have hsq : s < q := by omega
  have hnp : 0 < n*p := Nat.mul_pos hn hp.pos
  have hpm : p ∣ n*p*q := (dvd_mul_left p n).trans (dvd_mul_right (n*p) q)
  refine ⟨n*p*q, Nat.mul_pos hnp hq.pos, (dvd_mul_right n p).trans (dvd_mul_right _ q), ?_,
    large_mul_prime hnp (large_mul_prime hn large hp hsp) hq hsq, ?_⟩
  · intro d hd
    obtain ⟨ab,c,hab,hc,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hab
    have ha_le := Nat.le_of_dvd hn ha
    have hb_cases := hp.eq_one_or_self_of_dvd b hb
    have hc_cases := hq.eq_one_or_self_of_dvd c hc
    have hbn : b ≡ 1 [MOD n] := hb_cases.elim (fun e => e ▸ Nat.ModEq.rfl) (fun e => e ▸ hpn)
    have hcn : c ≡ 1 [MOD n] := hc_cases.elim (fun e => e ▸ Nat.ModEq.rfl) (fun e => e ▸ hqn)
    apply Nat.coprime_mul_iff_right.mpr
    constructor
    · apply Nat.coprime_mul_iff_right.mpr
      constructor
      · apply coprime_transfer _ (hs a ha)
        simpa using ((hbn.mul_left a).mul hcn).add_right s
      · rcases hb_cases with e | e <;> subst b
        · simp only [mul_one]
          rcases hc_cases with e | e <;> subst c
          · simpa using coprime_small hp (by omega : 0 < a+s) (by omega : a+s < p)
          · apply Nat.Coprime.symm
            apply hp.coprime_iff_not_dvd.mpr
            intro hbad
            have hzero : a*q+s ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hbad
            have hother : a*q+a*t ≡ 0 [MOD p] := by simpa [Nat.mul_add] using hqt.mul_left a
            have heq := (Nat.ModEq.add_left_cancel' (a*q) (hzero.trans hother.symm)).eq_of_lt_of_lt
              hsp (by nlinarith [Nat.mul_le_mul ha_le hts.le] : a*t < p)
            rcases large a ha with rfl | hal
            · simp at heq; omega
            · nlinarith [Nat.mul_le_mul_left a ht]
        · have hz : a*p*c ≡ 0 [MOD p] :=
            Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_left p a).trans (dvd_mul_right _ c))
          exact coprime_transfer (by simpa using hz.add_right s) (coprime_small hp hspos hsp)
    · rcases hc_cases with e | e <;> subst c
      · have hab_le := Nat.le_of_dvd hnp hab
        simpa using coprime_small hq (by omega : 0 < a*b+s) (by omega : a*b+s < q)
      · exact coprime_transfer (by simp [Nat.ModEq]) (coprime_small hq hspos hsq)
  · intro h
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.modEq_zero_iff_dvd.mp hqt) hpm
      (h q (dvd_mul_left q _))

private theorem initial {s : ℕ} (hs : 0 < s) :
    ∃ n : ℕ, 0 < n ∧ Shift n s ∧ LargeDivisors n s ∧ ¬ Shift n 0 := by
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (s+2)
  refine ⟨p,hprime.pos,?_,?_,?_⟩
  · intro d hd
    rcases hprime.eq_one_or_self_of_dvd d hd with rfl | rfl
    · exact coprime_small hprime (by omega) (by omega)
    · apply coprime_transfer _ (coprime_small hprime hs (by omega))
      simp [Nat.ModEq]
  · intro d hd
    exact (hprime.eq_one_or_self_of_dvd d hd).imp_right (fun e => by omega)
  · intro h
    have := h p (dvd_refl p)
    simp [Nat.Coprime, hprime.ne_one] at this

private theorem block_prefix {s : ℕ} (hs : 0 < s) (k : ℕ) (hk : k < s) :
    ∃ n : ℕ, 0 < n ∧ Shift n s ∧ LargeDivisors n s ∧ ∀ t ≤ k, ¬ Shift n t := by
  induction k with
  | zero =>
    obtain ⟨n,hn,hnshift,large,bad⟩ := initial hs
    exact ⟨n,hn,hnshift,large,fun t ht => by simpa [show t = 0 by omega] using bad⟩
  | succ k ih =>
    obtain ⟨n,hn,hnshift,large,blocked⟩ := ih (by omega)
    obtain ⟨m,hm,hnm,hmshift,larger,bad⟩ := extend hn (Nat.succ_pos k) hk hnshift large
    refine ⟨m,hm,hmshift,larger,fun t ht h => ?_⟩
    rcases Nat.eq_or_lt_of_le ht with rfl | hlt
    · exact bad h
    · exact blocked t (by omega) (shift_of_dvd hnm h)

end DivisorShift

theorem OMA.solution : type_of% @OMA.S_oeis_a366219.main := by
  intro s hs
  obtain ⟨n,hn,hshift,_,blocked⟩ := DivisorShift.block_prefix hs (s-1) (by omega)
  refine ⟨n,hn,hshift,fun t ht => ?_⟩
  by_contra! hlt
  exact blocked t (by omega) ht
