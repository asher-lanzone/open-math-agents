import OMAStatements.S_oeis_a320568

open Finset Filter OMA.S_oeis_a320568
open scoped BigOperators Topology ArithmeticFunction.sigma
namespace A320568

noncomputable def pulse (d j : ℕ) : ℝ := if d ∣ j then (-1 : ℝ)^j else 0
noncomputable def mean (d : ℕ) : ℝ := if Even d then (d : ℝ)⁻¹ else 0
noncomputable def mass (n j : ℕ) : ℝ := (n.choose j : ℝ) / 2^n
noncomputable def ratio (n : ℕ) : ℝ := (-1 : ℝ)^(n+1) * a (n+1) / ((n+1 : ℝ) * 2^n)

theorem sigma_recip (k : ℕ) : (σ 1 k : ℕ) = (k : ℝ) * ∑ d ∈ k.divisors, (d : ℝ)⁻¹ := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum, ← Nat.sum_div_divisors k (fun i => (i : ℝ)), mul_sum]
  apply sum_congr rfl
  intro d hd
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'), div_eq_mul_inv]

theorem sign_cancel {k n : ℕ} (h : k ≤ n) : (-1 : ℝ)^n * (-1)^(n-k) = (-1)^k := by
  conv_lhs => lhs; rw [← Nat.sub_add_cancel h, pow_add]
  calc _ = ((-1 : ℝ)*(-1))^(n-k) * (-1)^k := by rw [mul_pow]; ring
       _ = _ := by norm_num

theorem ratio_eq (n : ℕ) : ratio n = ∑ d ∈ Icc 1 (n+1), (d : ℝ)⁻¹ *
    ∑ j ∈ range (n+1), mass n j * pulse d (j+1) := by
  unfold ratio a
  rw [mul_sum, Finset.sum_div]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hjn : j+1 ≤ n+1 := by have := mem_range.mp hj; omega
  have hw : (n+1 : ℝ) * (n.choose j : ℝ) = ((n+1).choose (j+1) : ℝ) * (j+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n j
  rw [sigma_recip]
  calc _ = ∑ d ∈ (j+1).divisors, (d : ℝ)⁻¹ * (mass n j * (-1 : ℝ)^(j+1)) := by
             rw [← sum_mul]; unfold mass
             push_cast
             have hs := sign_cancel hjn
             field_simp
             simp only [Nat.add_sub_add_right] at hs
             simp only [one_div]
             linear_combination (∑ d ∈ (j+1).divisors, (d : ℝ)⁻¹) *
               (((n+1).choose (j+1) : ℝ) * (j+1) * hs + (-1 : ℝ)^(j+1) * (-hw))
       _ = _ := by
             symm
             have h : (j+1).divisors = (Icc 1 (n+1)).filter (· ∣ j+1) := by
               ext d
               simp only [Nat.mem_divisors, Nat.succ_ne_zero, ne_eq, not_false_eq_true, and_true,
                 mem_filter, mem_Icc]
               exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hjn⟩, h⟩, And.right⟩
             rw [h, sum_filter]
             apply sum_congr rfl
             intro d _
             by_cases hd : d ∣ j+1 <;> simp [pulse, hd]

private noncomputable def count (d j : ℕ) : ℝ :=
  if Even d then ↑(j / d) else ((-1 : ℝ)^(j / d) - 1)/2

private theorem count_step {d : ℕ} (_hd : 0 < d) (j : ℕ) :
    count d (j+1) - count d j = pulse d (j+1) := by
  by_cases h : d ∣ j+1
  · have he : (-1 : ℝ)^(j+1) = ((-1 : ℝ)^d)^((j+1)/d) := by
      rw [← pow_mul, Nat.mul_div_cancel' h]
    have hq := Nat.succ_div_of_dvd h
    by_cases e : Even d
    · simp [count, pulse, h, he, hq, e, e.neg_one_pow]
    · have ho : Odd d := Nat.not_even_iff_odd.mp e
      simp only [count, pulse, h, if_true, e, if_false, he, ho.neg_one_pow, hq, pow_succ]
      ring
  · simp [count, pulse, h, Nat.succ_div_of_not_dvd h]

private theorem count_centered_le {d : ℕ} (hd : 0 < d) (j : ℕ) :
    |count d j - j * mean d| ≤ 1 := by
  by_cases e : Even d
  · simp only [count, mean, e, if_true]
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have h1 : (d : ℝ) * (j / d : ℕ) ≤ j := by exact_mod_cast Nat.mul_div_le j d
    have h2 : (j : ℝ) < d * ((j/d : ℕ) + 1 : ℝ) := by
      exact_mod_cast (show j < d * (j/d + 1) by have := Nat.mod_add_div j d; have := Nat.mod_lt j hd; nlinarith)
    rw [← div_eq_mul_inv, abs_le]
    constructor
    · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hd']; nlinarith
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hd']; nlinarith
  · rcases neg_one_pow_eq_or ℝ (j/d) with h|h <;> norm_num [count, mean, e, h]

private theorem prefix_error {d : ℕ} (hd : 0 < d) (t : ℕ) :
    |∑ j ∈ range t, (pulse d (j+1) - mean d)| ≤ 1 := by
  simp_rw [← count_step hd]
  rw [sum_sub_distrib, sum_range_sub]
  simpa [count] using count_centered_le hd t

private theorem mass_asc {n j : ℕ} (h : j < n/2) : mass n j ≤ mass n (j+1) := by
  unfold mass
  gcongr
  exact Nat.choose_le_succ_of_lt_half_left h

private theorem mass_desc {n j : ℕ} (h : n/2 ≤ j) : mass n (j+1) ≤ mass n j := by
  have he := Nat.choose_succ_right_eq n j
  have hle : n-j ≤ j+1 := by omega
  have := (le_of_eq he).trans (Nat.mul_le_mul_left (n.choose j) hle)
  have hch := Nat.le_of_mul_le_mul_right this (Nat.succ_pos j)
  unfold mass
  gcongr

private theorem mass_variation (n t : ℕ) :
    (∑ j ∈ range t, |mass n (j+1) - mass n j|) =
      (if t ≤ n/2 then mass n t else 2 * mass n (n/2) - mass n t) - mass n 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih]
    by_cases h : t < n/2
    · rw [if_pos h.le, if_pos (show t+1 ≤ n/2 by omega), abs_of_nonneg (sub_nonneg.mpr (mass_asc h))]; ring
    · rw [if_neg (show ¬t+1 ≤ n/2 by omega), abs_of_nonpos (sub_nonpos.mpr (mass_desc (by omega)))]
      split_ifs with h'
      · have eq : t = n/2 := by omega
        rw [eq]; ring
      · ring

private theorem mass_nonneg (n j : ℕ) : 0 ≤ mass n j := by unfold mass; positivity
private theorem mass_sum (n : ℕ) : ∑ j ∈ range (n+1), mass n j = 1 := by
  simp [mass, ← sum_div, ← Nat.cast_sum, Nat.sum_range_choose]

theorem pulse_bound (n : ℕ) {d : ℕ} (hd : 0 < d) :
    |(∑ j ∈ range (n+1), mass n j * pulse d (j+1)) - mean d| ≤ 2 * mass n (n/2) := by
  let g (j : ℕ) := pulse d (j+1) - mean d
  let G (t : ℕ) := ∑ j ∈ range t, g j
  have hG (t : ℕ) : |G t| ≤ 1 := prefix_error hd t
  have hh : (∑ j ∈ range (n+1), mass n j * pulse d (j+1)) - mean d =
      ∑ j ∈ range (n+1), mass n j * g j := by
    simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, mass_sum, one_mul]
  rw [hh]
  have abel := Finset.sum_range_by_parts (mass n) g (n+1)
  change (∑ i ∈ range (n+1), mass n i * g i) = _ at abel
  simp only [Nat.add_one_sub_one, smul_eq_mul] at abel
  rw [abel]
  calc _ ≤ |mass n n * G (n+1)| + |∑ i ∈ range n, (mass n (i+1) - mass n i) * G (i+1)| := abs_sub _ _
       _ ≤ mass n n + ∑ i ∈ range n, |mass n (i+1) - mass n i| := by
         gcongr
         · rw [abs_mul, abs_of_nonneg (mass_nonneg _ _)]; exact mul_le_of_le_one_right (mass_nonneg _ _) (hG _)
         · refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
           intro i _
           rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hG _)
       _ ≤ _ := by
         rw [mass_variation]
         split_ifs with h
         · have he : n = n/2 := by omega
           linarith [mass_nonneg n 0, show mass n n = mass n (n/2) by conv_lhs => arg 2; rw [he]]
         · linarith [mass_nonneg n 0]
private noncomputable def cm (m : ℕ) : ℝ := (m.centralBinom : ℝ) / 4^m

private theorem cm_step (m : ℕ) : cm (m+1) = cm m * (2*m+1) / (2*(m+1)) := by
  have h : ((m : ℝ)+1) * ((m+1).centralBinom : ℝ) = 2*(2*m+1)*(m.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  unfold cm
  rw [pow_succ]; field_simp; linarith

private theorem cm_sq (m : ℕ) : (m+1 : ℝ) * (cm m)^2 ≤ 1 := by
  induction m with
  | zero => norm_num [cm, Nat.centralBinom]
  | succ m ih =>
    rw [cm_step, div_pow]; push_cast
    rw [← mul_div_assoc, div_le_one₀ (by positivity)]
    have h : ((m : ℝ)+1+1) * (2*m+1)^2 ≤ (m+1)*(2*(m+1))^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    calc _ = (cm m)^2 * (((m : ℝ)+1+1) * (2*m+1)^2) := by ring
         _ ≤ (cm m)^2 * ((m+1)*(2*(m+1))^2) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
         _ = ((m+1)*(cm m)^2)*(2*(m+1))^2 := by ring
         _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) ih

private theorem peak_le_cm (n : ℕ) : mass n (n/2) ≤ cm (n/2) := by
  let m := n/2
  change mass n m ≤ cm m
  have h0 : n = 2*m ∨ n = 2*m+1 := by dsimp [m]; omega
  rcases h0 with h|h
  · rw [h]; simp [mass, cm, Nat.centralBinom, pow_mul] <;> norm_num
  · have hm := Nat.choose_le_middle (m+1) (2*m)
    simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hm
    have hodd : (2*m+1).choose m ≤ 2 * m.centralBinom := by
      rw [← Nat.choose_symm_half, Nat.choose_succ_succ]; unfold Nat.centralBinom
      change (2*m).choose m + (2*m).choose (m+1) ≤ 2*(2*m).choose m
      omega
    rw [h]; unfold mass cm; rw [pow_succ, pow_mul]; norm_num
    have hodd' : (((2*m+1).choose m : ℕ) : ℝ) ≤ 2*(m.centralBinom : ℝ) := by exact_mod_cast hodd
    field_simp; linarith

theorem peak_bound (n : ℕ) : mass n (n/2) ≤ 2 / Real.sqrt (n+1) := by
  have hcm := cm_sq (n/2)
  have hmn : ((n : ℝ)+1) ≤ 2*((n/2 : ℕ)+1 : ℝ) := by exact_mod_cast (show n+1 ≤ 2*(n/2+1) by omega)
  have hs := Real.sq_sqrt (show 0 ≤ (n : ℝ)+1 by positivity)
  refine (peak_le_cm n).trans ((le_div_iff₀ (by positivity)).mpr ?_)
  have h := mul_le_mul_of_nonneg_right hmn (sq_nonneg (cm (n/2)))
  nlinarith [sq_nonneg (cm (n/2) * Real.sqrt (n+1) - 2),
    show (cm (n/2) * Real.sqrt (n+1))^2 ≤ 2 by rw [mul_pow, hs]; linarith]
private noncomputable def term (d : ℕ) : ℝ := (d : ℝ)⁻¹ * mean d
private noncomputable def center (n : ℕ) : ℝ := ∑ d ∈ Icc 1 (n+1), term d

theorem finite_error (n : ℕ) : |ratio n - center n| ≤ 2 * mass n (n/2) * (harmonic (n+1) : ℝ) := by
  rw [ratio_eq, center, ← sum_sub_distrib]
  calc _ ≤ ∑ d ∈ Icc 1 (n+1), |(d : ℝ)⁻¹ * (∑ j ∈ range (n+1), mass n j * pulse d (j+1)) - term d| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ d ∈ Icc 1 (n+1), (d : ℝ)⁻¹ * (2 * mass n (n/2)) := by
         apply sum_le_sum
         intro d hd
         unfold term
         rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ)⁻¹)]
         exact mul_le_mul_of_nonneg_left (pulse_bound n (mem_Icc.mp hd).1) (by positivity)
       _ = _ := by rw [← sum_mul, harmonic_eq_sum_Icc]; push_cast; ring

private theorem center_limit : Tendsto center atTop (𝓝 (Real.pi^2 / 24)) := by
  have h : HasSum (fun k : ℕ => term (2*k)) (Real.pi^2 / 24) := by
    convert! hasSum_zeta_two.div_const 4 using 1
    · ext k
      simp [term, mean, mul_inv_rev, div_eq_mul_inv]; ring
    · ring
  have hs : HasSum term (Real.pi^2 / 24) := by
    exact ((mul_right_injective₀ (two_ne_zero' ℕ)).hasSum_iff (fun j hj => by
      have hn : ¬Even j := by simpa [range_two_mul] using hj
      simp [term, mean, hn])).mp h
  apply (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)).congr
  intro n
  change (∑ d ∈ range (n+2), term d) = _
  have hfin : Icc 1 (n+1) = (range (n+2)).erase 0 := by
    ext d; simp only [mem_Icc, mem_erase, mem_range]; omega
  have hsum := sum_erase_add (range (n+2)) term (show 0 ∈ range (n+2) by simp)
  simpa [center, hfin, term, mean] using hsum.symm

private theorem error_limit : Tendsto (fun n => ratio n - center n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have ht : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := by
    simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hinv := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ht)
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).tendsto_div_nhds_zero.comp ht
  have he : Tendsto (fun n : ℕ => 4 * ((1 + Real.log (n+1)) / Real.sqrt (n+1))) atTop (𝓝 0) := by
    convert! (hinv.add hlog).const_mul 4 using 1
    · ext n; simp [Function.comp_def, Real.sqrt_eq_rpow, add_div, one_div]
    · norm_num
  apply squeeze_zero' (.of_forall fun _ => abs_nonneg _) _ he
  apply Eventually.of_forall
  intro n
  refine (finite_error n).trans ?_
  have hh := harmonic_le_one_add_log (n+1)
  push_cast at hh
  have hn : (0 : ℝ) ≤ harmonic (n+1) := by exact_mod_cast (harmonic_pos (Nat.succ_ne_zero n)).le
  calc _ ≤ 2 * (2 / Real.sqrt (n+1)) * (harmonic (n+1) : ℝ) := by gcongr; exact peak_bound _
       _ ≤ 2 * (2 / Real.sqrt (n+1)) * (1 + Real.log (n+1)) := by gcongr
       _ = _ := by ring

theorem ratio_limit : Tendsto ratio atTop (𝓝 (Real.pi^2/24)) := by
  simpa only [sub_add_cancel, zero_add] using error_limit.add center_limit

theorem normalized_limit : Tendsto (fun n : ℕ => a n / ((-1 : ℝ)^n * n * 2^n)) atTop (𝓝 (Real.pi^2/48)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  convert! ratio_limit.div_const 2 using 1
  · ext n
    simp only [ratio, Nat.cast_add, Nat.cast_one, pow_succ]
    have h := neg_one_pow_eq_or ℝ n
    rcases h with h|h <;> rw [h] <;> field_simp
  · ring

end A320568

theorem OMA.solution : type_of% @OMA.S_oeis_a320568.main := by
  have hc : Real.pi^2 / 48 ≠ 0 := by positivity
  convert! A320568.normalized_limit.div_const (Real.pi^2/48) using 1
  · ext n
    rw [div_div]; congr 1; ring
  · rw [div_self hc]
