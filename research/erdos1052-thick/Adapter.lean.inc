
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem h3Closure {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (hex : ∀ q ∈ ({17, 67, 113, 1621} : Finset ℕ), ¬ q ∣ n) (ha : 0 < padicValNat 2 n)
    (hlarge : ∀ q ∈ S, 2100 ≤ q)
    (h223S : 223 ∉ S) :
    ∃ P, Closure (padicValNat 2 n) S P := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ha
  obtain ⟨K, K', P, hP, hK, _, _, E, mem⟩ := setup7 h hS h2
  obtain ⟨child, root, uniqueParent, _⟩ := facts hP hK E
  have small : ∀ z, z < 128 → z ∉ S := fun z hz hzs => (hmin z hzs).not_gt hz
  have m5 := (mem 5).mpr ⟨by norm_num, by decide, h5, small 5 (by decide)⟩
  have m19 := (mem 19).mpr ⟨by norm_num, by decide, h19, small 19 (by decide)⟩
  have m223 := (mem 223).mpr ⟨by norm_num, by decide, h223, h223S⟩
  refine ⟨P, fun p hp hp2 hd hn => root p hp hp2 hn hd,
    fun p q hpp hq hq2 hd hn => child q hq hq2 hn p hpp hd, ?_, ?_⟩
  · intro p hpp hp
    refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
    · have := uniqueParent 3 (by norm_num) (by decide) (small 3 (by decide)) p hpp 5 m5 hd (by decide)
      omega
    · have := uniqueParent 5 (by norm_num) (by decide) (small 5 (by decide)) p hpp 19 m19 hd (by decide)
      omega
    · have := uniqueParent 7 (by norm_num) (by decide) (small 7 (by decide)) p hpp 223 m223 hd (by decide)
      omega
    · exact hex 17 (by decide) ((mem 17).mp (child 17 (by norm_num) (by decide)
        (small 17 (by decide)) p hpp hd)).2.2.1
  · intro q hq
    have hlt : q < 2100 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> decide
    exact ⟨fun hm => hlt.not_ge (hlarge q hm),
      fun hm => hex q (Finset.mem_insert_of_mem hq) ((mem q).mp hm).2.2.1⟩

theorem h3Strengthening {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (adm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (prod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨
      q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (ha : 48 ≤ padicValNat 2 n) (h128 : 128 ∣ padicValNat 2 n)
    (ht : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    (S.card ≤ 2 → 8192 ∣ padicValNat 2 n) ∧
    (padicValNat 2 n % 4096 = 2048 → 4 ≤ S.card) ∧
    (padicValNat 2 n % 8192 = 4096 → 6 ≤ S.card) := by
  have lb := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z (hz : z ∈ S) => And.intro ((hS z).mp hz).1 (adm z hz)) prod
  obtain ⟨P, cl⟩ := h3Closure h hS (fun z hz => (adm z hz).1) h5 h19 h223
    (fun q hq hd => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        have := small _ (by norm_num) hd (by decide) <;> omega)
    (by omega) lb (fun hz => by have := lb 223 hz; omega)
  exact ⟨fun hc => twoKernel cl ht hc h128, bound11 cl ht, bound12 cl ht⟩

#print axioms h3Strengthening

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.Erdos1052C17

theorem rootSize {a z : ℕ} (ha : 8192 ∣ a) (hp : z.Prime) (hz : z ≠ 2)
    (hd : z ∣ 2^a + 1) : 163841 ≤ z := by
  obtain ⟨m, hm⟩ := (show ∃ m, a = 8192 * m from ha)
  have ha : 8192 ∣ a := ⟨m, hm⟩
  have hd' : z ∣ (2^m) ^ (2^13) + 1 := by
    rw [← pow_mul, show (2:ℕ)^13 = 8192 by decide, mul_comm, ← hm]
    exact hd
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hz hd'
  rw [show (2:ℕ)^(13+1) = 16384 by decide] at hk
  by_contra! hb
  have hk' : k ≤ 9 := by omega
  subst z
  interval_cases k <;> norm_num at hp
  all_goals first
    | exact no_div (c := 8192) (t := 1) (by decide) (by decide) (by decide) ha hd
    | exact no_div (c := 8192) (t := 9) (by decide) (by decide) (by decide) ha hd

theorem twoKernelShape {a : ℕ} {S P : Finset ℕ} (h : Closure a S P)
    (ht : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hc : S.card = 2) (ha : 128 ∣ a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hr : ∃ p ∈ S, p ∣ 2^a + 1 ∧ p % 3 = 2) :
    ∃ z w, S = {z,w} ∧ z ∣ 2^a + 1 ∧ z % 3 = 2 ∧ 163841 ≤ z ∧
      w ≤ 29502 ∧ ¬ w ∣ 2^a + 1 := by
  have d := twoKernel h ht hc.le ha
  obtain ⟨z, hz, hzd, hz3⟩ := hr
  have hzbig := rootSize d (hS z hz).1 (hS z hz).2 hzd
  have he : (S.erase z).card = 1 := by simp [Finset.card_erase_of_mem hz, hc]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp he
  have hs : S = {z,w} := by rw [← hw, Finset.insert_erase hz]
  have hne : z ≠ w := by
    intro eq
    subst w
    have := Finset.notMem_erase z S
    simp [hw] at this
  rw [hs, Finset.prod_pair hne] at ht
  have hwb : w ≤ 29502 := by
    by_contra! hn
    have bz : (163841 : ℚ) ≤ z := by exact_mod_cast hzbig
    have bw : (29503 : ℚ) ≤ w := by exact_mod_cast hn
    have az := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 5) (by norm_num) bz
    have aw := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 5) (by norm_num) bw
    have b := mul_le_mul (add_le_add_left az 1) (add_le_add_left aw 1)
      (by positivity) (by positivity)
    linarith
  have hwm : w ∈ S := by simp [hs]
  exact ⟨z,w,hs,hzd,hz3,hzbig,hwb,fun hwd => by
    have := rootSize d (hS w hwm).1 (hS w hwm).2 hwd; omega⟩

#print axioms twoKernelShape

private theorem forcedRoot {a z : ℕ} {S P : Finset ℕ} (h : Closure a S P)
    (hp : z.Prime) (hz : 223 < z) (hd : z ∣ 2^a+1) (h3 : 3 ∣ z+1) : z ∈ S := by
  by_contra hn
  exact (h.notSimple _ (h.root _ hp (by omega) hd hn) hz).1 h3

private theorem notSimpleMissing {a p q : ℕ} {S P : Finset ℕ} (h : Closure a S P)
    (hq : q ∈ ({67,113,1621} : Finset ℕ)) (hp : q.Prime) (hne : q ≠ 2)
    (hd : q ∣ p+1) : p ∉ P := by
  intro hm
  exact (h.missing _ hq).2 (h.child _ _ hm hp hne hd (h.missing _ hq).1)

theorem twoKernelHigh {a : ℕ} {S P : Finset ℕ} (h : Closure a S P)
    (ht : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hc : S.card = 2) (ha : 128 ∣ a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hr : ∃ p ∈ S, p ∣ 2^a + 1 ∧ p % 3 = 2) : 262144 ∣ a := by
  have low := twoKernel h ht hc.le ha
  obtain ⟨z,w,hs,_,hz,_,hw,_⟩ := twoKernelShape h ht hc ha hS hr
  have ns : ∀ p : ℕ, p % 3 = 1 → 29502 < p → p ∉ S := by
    intro p hp1 hp2 hm
    rw [hs] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> omega
  have h13 : a % 16384 ≠ 8192 := by
    intro he
    have he' : a = 8192 * (2 * (a / (2*8192)) + 1) := by omega
    have mem1 := forcedRoot h prime_2710954639361 (by decide) (rootDvd he' (by decide)) (by decide)
    have mem2 := forcedRoot h prime_2663848877152141313 (by decide) (rootDvd he' (by decide)) (by decide)
    rw [hs] at mem1 mem2
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem1 mem2
    omega
  have h14 : a % 32768 ≠ 16384 := by
    intro he
    have he' : a = 16384 * (2 * (a / (2*16384)) + 1) := by omega
    have parent := h.root _ prime_116928085873074369829035993834596371340386703423373313 (by decide)
      (rootDvd he' (by decide +kernel)) (ns _ (by decide) (by decide))
    have child := h.child _ _ parent prime_78068824171447136188657471 (by decide) (by decide)
      (ns _ (by decide) (by decide))
    exact notSimpleMissing h (q := 1621) (by decide) (by norm_num) (by decide) (by decide) child
  have h15 : a % 65536 ≠ 32768 := by
    intro he
    have he' : a = 32768 * (2 * (a / (2*32768)) + 1) := by omega
    have parent := h.root _ prime_1214251009 (by decide)
      (rootDvd he' (by decide +kernel)) (ns _ (by decide) (by decide))
    exact (h.notSimple _ parent (by decide)).2.1 (by decide)
  have h16 : a % 131072 ≠ 65536 := by
    intro he
    have he' : a = 65536 * (2 * (a / (2*65536)) + 1) := by omega
    have parent := h.root _ prime_825753601 (by decide)
      (rootDvd he' (by decide +kernel)) (ns _ (by decide) (by decide))
    exact notSimpleMissing h (q := 113) (by decide) (by norm_num) (by decide) (by decide) parent
  have h17 : a % 262144 ≠ 131072 := by
    intro he
    have he' : a = 131072 * (2 * (a / (2*131072)) + 1) := by omega
    have parent := h.root _ prime_31065037602817 (by decide)
      (rootDvd he' (by decide +kernel)) (ns _ (by decide) (by decide))
    exact notSimpleMissing h (q := 67) (by decide) (by norm_num) (by decide) (by decide) parent
  omega

#print axioms twoKernelHigh

set_option exponentiation.threshold 3000000 in
theorem highRootSize {a z : ℕ} (ha : 262144 ∣ a) (hp : z.Prime) (hz : z ≠ 2)
    (hr : z % 3 = 2) (hd : z ∣ 2^a + 1) : 7340033 ≤ z := by
  obtain ⟨m, hm⟩ := (show ∃ m, a = 262144 * m from ha)
  have hd' : z ∣ (2^m) ^ (2^18) + 1 := by
    rw [← pow_mul, show (2:ℕ)^18 = 262144 by decide, mul_comm, ← hm]
    exact hd
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hz hd'
  rw [show (2:ℕ)^(18+1) = 524288 by decide] at hk
  by_contra! hb
  have hk' : k ≤ 13 := by omega
  subst z
  interval_cases k <;> first | (norm_num at hr; done) | norm_num at hp
  exact no_div (c := 262144) (t := 11) (by decide) (by decide)
    (by decide +kernel) ⟨m,hm⟩ hd

theorem h3TwoKernel {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (adm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (prod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨
      q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (ha : 48 ≤ padicValNat 2 n) (h128 : 128 ∣ padicValNat 2 n)
    (ht : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) (hc : S.card = 2)
    (hr : ∃ z ∈ S, z ∣ 2^padicValNat 2 n + 1 ∧ z % 3 = 2) :
    262144 ∣ padicValNat 2 n ∧ ∃ z w, S = {z,w} ∧ z ∣ 2^padicValNat 2 n + 1 ∧
      z % 3 = 2 ∧ 7340033 ≤ z ∧ w ≤ 25085 ∧ ¬ w ∣ 2^padicValNat 2 n + 1 := by
  have lb := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z (hz : z ∈ S) => And.intro ((hS z).mp hz).1 (adm z hz)) prod
  obtain ⟨P, cl⟩ := h3Closure hn hS (fun z hz => (adm z hz).1) h5 h19 h223
    (fun q hq hd => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        have := small _ (by norm_num) hd (by decide) <;> omega)
    (by omega) lb (fun hz => by have := lb 223 hz; omega)
  have spr : ∀ z ∈ S, z.Prime ∧ z ≠ 2 := fun z hz => ⟨((hS z).mp hz).1, ((hS z).mp hz).2.1⟩
  have hhigh := twoKernelHigh cl ht hc h128 spr hr
  obtain ⟨z,w,hs,hzd,hz3,hzbig,hw,hwn⟩ := twoKernelShape cl ht hc h128 spr hr
  have hzm : z ∈ S := by simp [hs]
  have hznew := highRootSize hhigh (spr z hzm).1 (spr z hzm).2 hz3 hzd
  refine ⟨hhigh,z,w,hs,hzd,hz3,hznew,?_,hwn⟩
  rw [hs, Finset.prod_pair (by omega : z ≠ w)] at ht
  by_contra! hn
  have bz : (7340033 : ℚ) ≤ z := by exact_mod_cast hznew
  have bw : (25086 : ℚ) ≤ w := by exact_mod_cast hn
  have az := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 5) (by norm_num) bz
  have aw := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 5) (by norm_num) bw
  have b := mul_le_mul (add_le_add_left az 1) (add_le_add_left aw 1)
    (by positivity) (by positivity)
  linarith

#print axioms h3TwoKernel
