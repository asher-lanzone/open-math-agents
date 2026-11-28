import OMAStatements.S_oeis_a261781

/-! The recurrence-order argument was published in the Conjecture Ledger (November 21, 2026). The unrestricted column asymptotics and inclusion-exclusion are due to Munarini, Poneti and Rinaldi, Matrix Compositions (2009), Propositions 12, 13, 22 and 24. -/

namespace A261781

open Polynomial Finset
open scoped BigOperators

noncomputable section

abbrev P := Polynomial ℂ
abbrev S := PowerSeries ℂ

def words (j : ℕ) : S := (PowerSeries.invOneSubPow ℂ j).val

theorem word_count (j n : ℕ) :
    PowerSeries.coeff n (words (j+1)) = (Nat.choose (j+n) j : ℂ) := by
  simp [words, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]

lemma words_const (j : ℕ) : PowerSeries.constantCoeff (words j) = 1 := by
  cases j with
  | zero => simp [words, PowerSeries.invOneSubPow_zero]
  | succ j => rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, word_count]; simp

def allCompositions (j : ℕ) : S := (2 - words j)⁻¹

lemma all_mul (j : ℕ) : (2 - words j) * allCompositions j = 1 := by
  apply PowerSeries.mul_inv_cancel
  norm_num [words_const, map_ofNat]

theorem first_part (j : ℕ) :
    allCompositions j = 1 + (words j - 1) * allCompositions j := by
  linear_combination all_mul j

theorem empty_alphabet : allCompositions 0 = 1 := by
  simpa [words, PowerSeries.invOneSubPow_zero] using first_part 0

theorem empty_composition (j : ℕ) : PowerSeries.coeff 0 (allCompositions j) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (all_mul j)
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  norm_num [words_const, map_ofNat] at h
  exact h

theorem count_recurrence (j n : ℕ) :
    PowerSeries.coeff (n+1) (allCompositions (j+1)) =
      ∑ i ∈ range (n+1), (Nat.choose (j+(i+1)) j : ℂ) *
        PowerSeries.coeff (n-i) (allCompositions (j+1)) := by
  nth_rw 1 [first_part]
  rw [map_add, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i l => PowerSeries.coeff i _ * PowerSeries.coeff l _) (n+1), sum_range_succ']
  simp [word_count, PowerSeries.coeff_one, words_const]

def weight (k j : ℕ) : ℂ := (-1) ^ (k-j) * Nat.choose k j

def column (k : ℕ) : S :=
  ∑ j ∈ range (k+1), PowerSeries.C (weight k j) * allCompositions j

def T (n k : ℕ) : ℂ := PowerSeries.coeff n (column k)

theorem inclusion_exclusion (n k : ℕ) : T n k =
    ∑ j ∈ range (k+1), (-1 : ℂ)^(k-j) * Nat.choose k j *
      PowerSeries.coeff n (allCompositions j) := by
  simp only [T, column, map_sum, PowerSeries.coeff_C_mul, weight]

theorem agrees_with_oeis (A : ℕ → ℕ → ℂ)
    (hinit : ∀ j, A 0 j = 1) (hempty : ∀ n, A (n+1) 0 = 0)
    (hstep : ∀ n j, A (n+1) (j+1) = ∑ i ∈ range (n+1),
      (Nat.choose (j+(i+1)) j : ℂ) * A (n-i) (j+1)) (n k : ℕ) :
    T n k = ∑ j ∈ range (k+1), (-1 : ℂ)^(k-j) * Nat.choose k j * A n j := by
  have counts (m j : ℕ) : PowerSeries.coeff m (allCompositions j) = A m j := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      cases m with
      | zero => rw [empty_composition, hinit]
      | succ m =>
        cases j with
        | zero => simp [empty_alphabet, hempty, PowerSeries.coeff_one]
        | succ j =>
          rw [count_recurrence, hstep]
          exact sum_congr rfl fun i _ => by rw [ih (m-i) (by omega)]
  simp only [inclusion_exclusion, counts]

private def U (j : ℕ) : P := (1-X)^j
private def D (j : ℕ) : P := C 2 * U j - C 1
private def Q (k : ℕ) : P := ∏ j ∈ range (k+1), D j
private def rest (k j : ℕ) : P := ∏ l ∈ (range (k+1)).erase j, D l
private def N (k : ℕ) : P :=
  ∑ j ∈ range (k+1), C (weight k j) * U j * rest k j

private lemma splitQ {j k : ℕ} (hj : j ∈ range (k+1)) :
    D j * rest k j = Q k := by
  exact Finset.mul_prod_erase _ _ hj

private lemma DU (j : ℕ) : (D j : S) * allCompositions j = (U j : S) := by
  have wh : words j * (U j : S) = 1 := by
    rw [show (U j : S) = (PowerSeries.invOneSubPow ℂ j).inv by
      rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow]; simp [U]]
    exact (PowerSeries.invOneSubPow ℂ j).val_inv
  have h := congrArg (fun z : S => (U j : S) * z) (all_mul j)
  have castD : (D j : S) = 2 * (U j : S) - 1 := by
    rw [D, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_C,
      map_ofNat, map_one]
  rw [castD]
  linear_combination h + allCompositions j * wh

private lemma Qcolumn (k : ℕ) : (Q k : S) * column k = (N k : S) := by
  unfold column N
  rw [Finset.mul_sum]
  change _ = Polynomial.coeToPowerSeries.ringHom (∑ j ∈ range (k+1), _)
  rw [map_sum]
  apply sum_congr rfl
  intro j hj
  rw [← splitQ hj]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C]
  linear_combination PowerSeries.C (weight k j) * (rest k j : S) * DU j

private lemma root_power {a : ℂ} {j : ℕ} (h : (D j).eval a = 0) :
    (1-a)^j = (2 : ℂ)⁻¹ := by
  simp [D, U] at h
  linear_combination h / 2

private lemma unique_index {a : ℂ} {i j : ℕ} (hi : (D i).eval a = 0)
    (hj : (D j).eval a = 0) : i = j := by
  have h : ((2 : ℂ)⁻¹)^i = ((2 : ℂ)⁻¹)^j := by
    calc
      _ = ((1-a)^j)^i := by rw [root_power hj]
      _ = ((1-a)^i)^j := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = _ := by rw [root_power hi]
  have h' : (2 : ℝ)^i = 2^j := by
    simp only [inv_pow, inv_inj] at h
    exact_mod_cast congrArg Complex.re h
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective h'

private lemma reduced (k : ℕ) : IsCoprime (Q k) (N k) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro a
  simp only [aeval_def, eval₂_id, Algebra.algebraMap_self]
  by_cases h : (Q k).eval a = 0
  · right
    simp only [Q, eval_prod, Finset.prod_eq_zero_iff] at h
    obtain ⟨j,hj,hroot⟩ := h
    have other : ∀ l ∈ (range (k+1)).erase j, (D l).eval a ≠ 0 := by
      intro l hl he
      exact (mem_erase.mp hl).1 (unique_index he hroot)
    simp only [N, eval_finsetSum, eval_mul, eval_C]
    rw [sum_eq_single_of_mem j hj]
    · apply mul_ne_zero
      · apply mul_ne_zero
        · apply mul_ne_zero (pow_ne_zero _ (by norm_num))
          exact_mod_cast (Nat.choose_pos (by simpa using hj : j ≤ k)).ne'
        · simp [U, root_power hroot]
      · simpa only [rest, eval_prod, Finset.prod_ne_zero_iff] using other
    · intro l hl hlj
      have hz : (rest k l).eval a = 0 := by
        simp only [rest, eval_prod, Finset.prod_eq_zero_iff]
        exact ⟨j, mem_erase.mpr ⟨hlj.symm, hj⟩,hroot⟩
      rw [hz, mul_zero]
  · exact Or.inl h

private lemma evalD (j : ℕ) : (D j).eval 0 = 1 := by norm_num [D,U]

private lemma constantQ (k : ℕ) : (Q k).coeff 0 = 1 := by
  simp [coeff_zero_eq_eval_zero,Q,eval_prod,evalD]

private lemma degreeU (j : ℕ) : (U j).natDegree = j := by
  have h : ((1-X : P)).natDegree = 1 := by
    rw [natDegree_sub]
    simpa only [← C_1] using (natDegree_X_sub_C (1:ℂ))
  rw [U, natDegree_pow, h, mul_one]

private lemma degreeD (j : ℕ) : (D j).natDegree = j := by
  rw [D, natDegree_sub_C, natDegree_C_mul (by norm_num), degreeU]

private lemma degreeQ (k : ℕ) : (Q k).natDegree = k*(k+1)/2 := by
  have h (j : ℕ) : D j ≠ 0 := by
    intro he
    simpa [he] using evalD j
  simp [Q, Polynomial.natDegree_prod _ _ (fun j _ => h j), degreeD, sum_range_id, Nat.mul_comm]

private lemma degreeN (k : ℕ) : (N k).natDegree ≤ (Q k).natDegree := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  have hq : Q k ≠ 0 := by
    intro h
    simpa [h] using constantQ k
  have hprod : D j * rest k j ≠ 0 := by rwa [splitQ hj]
  rw [← splitQ hj, Polynomial.natDegree_mul (left_ne_zero_of_mul hprod)
    (right_ne_zero_of_mul hprod), degreeD]
  exact Polynomial.natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans (degreeU j).le) le_rfl

def HasOrder (k r : ℕ) : Prop :=
  ∃ q : P, q.coeff 0 = 1 ∧ q.natDegree = r ∧
    ∃ cutoff : ℕ, ∀ n ≥ cutoff,
      ∑ i ∈ range (r+1), q.coeff i * T (n-i) k = 0

private lemma convolution {q : P} (k n : ℕ) (hn : q.natDegree ≤ n) :
    PowerSeries.coeff n ((q : S) * column k) =
      ∑ i ∈ range (q.natDegree+1), q.coeff i * T (n-i) k := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i l => PowerSeries.coeff i _ * PowerSeries.coeff l _) n]
  simp only [Polynomial.coeff_coe, T]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i hi h
  rw [coeff_eq_zero_of_natDegree_lt (by simp at h; omega), zero_mul]

def integerDenominator (k : ℕ) : Polynomial ℤ :=
  ∏ j ∈ range (k+1), (C 2 * (1-X)^j - C 1)

private lemma map_integerDenominator (k : ℕ) :
    (integerDenominator k).map (Int.castRingHom ℂ) = Q k := by
  simp [integerDenominator, Polynomial.map_prod, Q, D, U, map_ofNat]

theorem integer_recurrence (k : ℕ) (hk : 0 < k) :
    (integerDenominator k).coeff 0 = 1 ∧
    (integerDenominator k).natDegree = k*(k+1)/2 ∧
    ∀ n ≥ k + k*(k+1)/2,
      ∑ i ∈ range (k*(k+1)/2+1), ((integerDenominator k).coeff i : ℂ) * T (n-i) k = 0 := by
  have coeff (i : ℕ) : ((integerDenominator k).coeff i : ℂ) = (Q k).coeff i := by
    rw [← map_integerDenominator, Polynomial.coeff_map]; rfl
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (coeff 0).trans (constantQ k)
  · rw [← degreeQ, ← map_integerDenominator, Polynomial.natDegree_map_eq_of_injective]
    exact Int.cast_injective
  · intro n hn
    simp_rw [coeff, ← degreeQ]
    rw [← convolution k n (by rw [degreeQ]; omega), Qcolumn, Polynomial.coeff_coe]
    have hN := degreeN k
    rw [degreeQ] at hN
    exact coeff_eq_zero_of_natDegree_lt (by omega)

private lemma clears_of_order {k r : ℕ} (h : HasOrder k r) :
    ∃ q p : P, q.coeff 0 = 1 ∧ q.natDegree = r ∧ (q : S) * column k = (p : S) := by
  obtain ⟨q,hq,rfl,m,hm⟩ := h
  refine ⟨q,PowerSeries.trunc (max m q.natDegree) ((q : S) * column k),hq,rfl,?_⟩
  apply PowerSeries.ext
  intro n
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with hn
  · rfl
  · rw [convolution k n (by omega)]
    exact hm n (by omega)

theorem minimal_recurrence_order (k : ℕ) (_hk : 0 < k) :
    IsLeast {r : ℕ | HasOrder k r} (k*(k+1)/2) := by
  constructor
  · refine ⟨Q k,constantQ k,degreeQ k, max (Q k).natDegree ((N k).natDegree+1),?_⟩
    intro n hn
    rw [← degreeQ k, ← convolution k n (by omega), Qcolumn, Polynomial.coeff_coe]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · intro r hr
    obtain ⟨q,p,hq,hrq,hp⟩ := clears_of_order hr
    have cross : q * N k = Q k * p := by
      apply Polynomial.coe_injective ℂ
      simp only [Polynomial.coe_mul]
      rw [← Qcolumn, ← hp]
      ring
    have hd : Q k ∣ q := (reduced k).dvd_of_dvd_mul_right ⟨p,cross⟩
    have ne : q ≠ 0 := by
      intro he
      simp [he] at hq
    simpa only [degreeQ,hrq] using Polynomial.natDegree_le_of_dvd hd ne


end
end A261781

open Filter Topology

namespace A261781.Growth
noncomputable section

def q (k : ℕ) : ℝ := Real.exp (-(Real.log 2 / k))
def d (k : ℕ) : ℝ := 1 / (1 - q k)
def c (k : ℕ) : ℝ := (d k - 1) / (2 * k)

private def E (x : ℝ) := (1 - Real.exp (-x)) / x

private lemma E_zero : Tendsto E (𝓝[>] 0) (𝓝 1) := by
  have h : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp.const_sub 1)
  unfold E
  simpa [div_eq_inv_mul] using h.tendsto_slope_zero_right

theorem difference_limit :
    Tendsto (fun k => d (k+1) - d k) atTop (𝓝 (1 / Real.log 2)) := by
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let u (k : ℕ) := L / k
  let v (k : ℕ) := u (k+1)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat L
  have hv : Tendsto v atTop (𝓝 0) := hu.comp (tendsto_add_atTop_nat 1)
  have pos : ∀ᶠ k in atTop, 0 < v k ∧ v k < u k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    dsimp [v,u]
    push_cast
    exact ⟨by positivity, div_lt_div_of_pos_left hL hk' (by linarith)⟩
  have e₁ := E_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hu, pos.mono fun _ h => h.1.trans h.2⟩)
  have e₂ := E_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hv, pos.mono fun _ h => h.1⟩)
  have ew : Tendsto (fun k => u k - v k) atTop (𝓝[>] 0) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using hu.sub hv, pos.mono fun _ h => sub_pos.mpr h.2⟩
  have hExp : Tendsto (fun k => Real.exp (-v k)) atTop (𝓝 1) := by simpa using hv.neg.rexp
  have lim := ((hExp.mul (E_zero.comp ew)).div (e₁.mul e₂) (by norm_num)).div_const L
  apply (show Tendsto _ _ (𝓝 (1 / L)) from by simpa using lim).congr'
  filter_upwards [pos, eventually_ge_atTop 1] with k h hk
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have huv : (u k - v k) * L = u k * v k := by
    dsimp [u,v]; push_cast; field_simp; ring
  have hsub : Real.exp (-v k) * Real.exp (-(u k - v k)) = Real.exp (-u k) := by
    rw [← Real.exp_add]; congr 1; ring
  have hn (t : ℝ) (ht : 0 < t) : 1 - Real.exp (-t) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith)).ne'
  change Real.exp (-v k) * E (u k - v k) / (E (u k) * E (v k)) / L =
    1 / (1 - Real.exp (-v k)) - 1 / (1 - Real.exp (-u k))
  unfold E
  field_simp [hn _ h.1, hn _ (h.1.trans h.2), hL.ne', (sub_pos.mpr h.2).ne',
    h.1.ne', (h.1.trans h.2).ne']
  linear_combination (u k * v k) * -hsub + (Real.exp (-u k) - Real.exp (-v k)) * huv


end
end A261781.Growth

namespace A261781.Growth
open Finset Filter Topology PowerSeries
noncomputable section

def zeta (k : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)
def a (k s : ℕ) : ℂ := q k * zeta k ^ s
private def Y : S := 1 - X

lemma q_pos (k : ℕ) : 0 < q k := Real.exp_pos _

lemma q_lt_one {k : ℕ} (hk : 0 < k) : q k < 1 := by
  apply Real.exp_lt_one_iff.mpr
  have := Real.log_pos (by norm_num : 1 < (2:ℝ))
  exact neg_lt_zero.mpr (div_pos this (by exact_mod_cast hk))

private lemma q_pow {k : ℕ} (hk : 0 < k) : q k ^ k = (2:ℝ)⁻¹ := by
  rw [q, ← Real.exp_nat_mul]
  rw [show (k : ℝ) * -(Real.log 2 / k) = -Real.log 2 by field_simp, Real.exp_neg,
    Real.exp_log (by norm_num)]

private lemma a_norm {k : ℕ} (hk : 0 < k) (s : ℕ) : ‖a k s‖ = q k := by
  simp [a, norm_pow, (Complex.isPrimitiveRoot_exp k hk.ne').norm'_eq_one hk.ne',
    zeta, Real.norm_eq_abs, abs_of_pos (q_pos k)]

private lemma a_ne {k : ℕ} (hk : 0 < k) (s : ℕ) : 1 - a k s ≠ 0 := by
  intro h
  have hn := a_norm hk s
  rw [← sub_eq_zero.mp h, norm_one] at hn
  exact (q_lt_one hk).ne hn.symm

private lemma moment {k : ℕ} (hk : 0 < k) (i : ℕ) (hi : i ≤ k) (hip : 0 < i) :
    ∑ s ∈ range k, a k s ^ i = if i = k then (k : ℂ) / 2 else 0 := by
  have hz : IsPrimitiveRoot (zeta k) k := Complex.isPrimitiveRoot_exp k hk.ne'
  have turn (s : ℕ) : (zeta k ^ s)^i = (zeta k^i)^s := by rw [← pow_mul, mul_comm, pow_mul]
  simp only [a, mul_pow, turn, ← mul_sum]
  split_ifs with he
  · subst i
    rw [hz.pow_eq_one, ← Complex.ofReal_pow, q_pow hk]
    simp; ring
  · have hni : zeta k ^ i ≠ 1 := by
      exact fun h => (Nat.not_dvd_of_pos_of_lt hip (lt_of_le_of_ne hi he)) ((hz.pow_eq_one_iff_dvd i).mp h)
    have h := geom_sum_mul (zeta k ^ i) k
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow, sub_self] at h
    rw [(mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hni), mul_zero]

private def kernel (b : ℂ) : S := PowerSeries.mk (fun n => (1 - b)⁻¹ ^ (n+1))

private lemma kernel_mul {b : ℂ} (hb : 1 - b ≠ 0) : (Y - C b) * kernel b = 1 := by
  have e : Y - C b = C (1-b) - X := by simp [Y]; ring
  rw [e, sub_mul]
  ext n
  cases n with
  | zero => simp [kernel, hb]
  | succ n =>
    rw [map_sub, coeff_C_mul]
    simp only [coeff_succ_X_mul, kernel, coeff_mk, coeff_one,
      Nat.succ_ne_zero, if_false]
    rw [pow_succ _ (n+1)]
    field_simp; ring

private lemma kernel_power {k : ℕ} (hk : 0 < k) (s : ℕ) :
    (Y^k - C (2 : ℂ)⁻¹) * (C (a k s) * kernel (a k s)) =
    ∑ i ∈ range k, Y^i * C ((a k s)^(k-i)) := by
  let b := a k s
  have hz : IsPrimitiveRoot (zeta k) k := Complex.isPrimitiveRoot_exp k hk.ne'
  have hb : b^k = (2:ℂ)⁻¹ := by
    dsimp [b,a]
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow, mul_one,
      ← Complex.ofReal_pow, q_pow hk]; norm_num
  rw [← hb, map_pow, ← geom_sum₂_mul, mul_assoc,
    show (Y-C b)*(C b * kernel b) = C b by linear_combination C b * kernel_mul (a_ne hk s),
    sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [show k-i = k-1-i+1 by simp at hi; omega, pow_succ, map_mul, map_pow]; ring

private lemma cleared {k : ℕ} (hk : 0 < k) :
    (Y^k - C (2:ℂ)⁻¹) * (∑ s ∈ range k, C (a k s) * kernel (a k s)) =
    C ((k : ℂ) / 2) := by
  rw [mul_sum]
  simp_rw [kernel_power hk]
  rw [sum_comm]
  simp_rw [← mul_sum, ← map_sum]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hk)]
  · rw [Nat.sub_zero, moment hk k le_rfl hk, if_pos rfl, pow_zero, one_mul]
  · intro i hi hne
    have hil := mem_range.mp hi
    rw [moment hk _ (by omega) (by omega), if_neg (by omega), map_zero, mul_zero]

private lemma unrestricted (k : ℕ) : (2 * Y^k - 1) * allCompositions k = Y^k := by
  have hw : words k * Y^k = 1 := by
    rw [show Y^k = (invOneSubPow ℂ k).inv by rw [invOneSubPow_inv_eq_one_sub_pow]; rfl]
    exact (invOneSubPow ℂ k).val_inv
  linear_combination Y^k * all_mul k + allCompositions k * hw

private lemma binet_series {k : ℕ} (hk : 0 < k) :
    C (2 * (k : ℂ)) * allCompositions k =
      C (k : ℂ) + ∑ s ∈ range k, C (a k s) * kernel (a k s) := by
  let H : S := Y^k - C (2:ℂ)⁻¹
  have hH : H ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    norm_num [H,Y, map_ofNat] at this
  apply mul_left_cancel₀ hH
  dsimp [H]
  rw [mul_add, cleared hk, map_mul, map_ofNat]
  have htwo : (2 : S) * C (2:ℂ)⁻¹ = 1 := by
    rw [← map_ofNat (C (R := ℂ)), ← map_mul]; norm_num
  have hhalf : C ((k : ℂ) / 2) = C (k : ℂ) * C (2:ℂ)⁻¹ := by rw [div_eq_mul_inv,map_mul]
  rw [hhalf]
  linear_combination C (k : ℂ) * unrestricted k - C (k : ℂ) * allCompositions k * htwo

theorem unrestricted_binet {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    coeff n (allCompositions k) =
    (∑ s ∈ range k, a k s * (1-a k s)⁻¹ ^ (n+1)) / (2 * k) := by
  apply (eq_div_iff (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hk.ne'))).mpr
  have h := congrArg (coeff n) (binet_series hk)
  rw [coeff_C_mul, map_add, coeff_C] at h
  rw [mul_comm]
  simpa only [hn.ne', if_false, zero_add, map_sum, coeff_C_mul, kernel, coeff_mk,
    ite_false, Nat.cast_ofNat] using h

private lemma pole_gap {k s : ℕ} (hk : 0 < k) (hs : s < k) (hs' : s ≠ 0) :
    1 - q k < ‖1 - a k s‖ := by
  let z := zeta k ^ s
  have hz : IsPrimitiveRoot (zeta k) k := Complex.isPrimitiveRoot_exp k hk.ne'
  have hzN : ‖z‖ = 1 := by simp [z, norm_pow, hz.norm'_eq_one hk.ne']
  have hne : z ≠ 1 := fun h => (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hs') hs)
    ((hz.pow_eq_one_iff_dvd s).mp h)
  have hre : z.re < 1 := by
    refine lt_of_le_of_ne (hzN ▸ Complex.re_le_norm z) fun h => hne ?_
    apply Complex.ext
    · simpa using h
    · have := Complex.sq_norm_sub_sq_re z
      rw [hzN,h] at this
      simp; nlinarith
  calc
    1 - q k < 1 - q k * z.re := by nlinarith [mul_pos (q_pos k) (sub_pos.mpr hre)]
    _ = (1 - a k s).re := by simp [a, z, Complex.mul_re]
    _ ≤ _ := Complex.re_le_norm _

private lemma unrestricted_limit {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n => coeff n (allCompositions k) * ((1-q k : ℝ) : ℂ)^n) atTop (𝓝 (c k : ℂ)) := by
  let r : ℂ := ((1-q k : ℝ) : ℂ)
  let term (s n : ℕ) := (a k s / (1-a k s)) * (r / (1-a k s))^n
  let target (s : ℕ) : ℂ := if s = 0 then (q k : ℂ) / r else 0
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr (q_lt_one hk)).ne'
  have lim (s : ℕ) (hs : s ∈ range k) : Tendsto (term s) atTop (𝓝 (target s)) := by
    by_cases h : s = 0
    · subst s
      simp [term,target,a,r, show (1:ℂ) - q k ≠ 0 by simpa [r] using hr]
    · have hgap := pole_gap hk (mem_range.mp hs) h
      have hratio : ‖r/(1-a k s)‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.mpr (a_ne hk s))]
        simpa only [r, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (q_lt_one hk))] using hgap
      simpa [term,target,h] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hratio).const_mul (a k s / (1-a k s))
  have sumlim := (tendsto_finsetSum (range k) lim).div_const (2 * (k:ℂ))
  have val : (∑ s ∈ range k, target s) / (2 * (k:ℂ)) = c k := by
    simp [target, mem_range.mpr hk,c,d,r]
    have hr' : (1:ℂ) - q k ≠ 0 := by simpa [r] using hr
    field_simp [hr', Nat.cast_ne_zero.mpr hk.ne']; ring
  rw [val] at sumlim
  apply sumlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [unrestricted_binet hk (by omega : 0 < n), div_mul_eq_mul_div, sum_mul]
  congr 1
  apply sum_congr rfl fun s _ => ?_
  simp only [term, pow_succ _ n, r, div_eq_mul_inv, inv_pow]; ring

private lemma q_strict {j k : ℕ} (hj : 0 < j) (hjk : j < k) : q j < q k := by
  apply Real.exp_lt_exp.mpr
  exact neg_lt_neg (div_lt_div_of_pos_left (Real.log_pos (by norm_num))
    (by exact_mod_cast hj) (by exact_mod_cast hjk))

theorem column_limit {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n => T n k / (d k : ℂ)^n) atTop (𝓝 (c k : ℂ)) := by
  let r (j : ℕ) : ℂ := ((1-q j : ℝ) : ℂ)
  let target (j : ℕ) : ℂ := if j = k then c k else 0
  have lim (j : ℕ) (hj : j ∈ range (k+1)) :
      Tendsto (fun n => weight k j * (coeff n (allCompositions j) * r k ^ n)) atTop
      (𝓝 (target j)) := by
    by_cases he : j = k
    · subst j
      simpa [weight, target, r] using unrestricted_limit hk
    · have hjk : j < k := by simp at hj; omega
      cases j with
      | zero =>
        simp only [target, he, if_false]
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop 1] with n hn
        simp [empty_alphabet, coeff_one, show n ≠ 0 by omega]
      | succ j =>
        have hp : 0 < j+1 := by omega
        have hR : ‖r k / r (j+1)‖ < 1 := by
          rw [norm_div]
          simp only [r, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (sub_pos.mpr (q_lt_one hk)), abs_of_pos (sub_pos.mpr (q_lt_one hp))]
          exact (div_lt_one (sub_pos.mpr (q_lt_one hp))).mpr (sub_lt_sub_left (q_strict hp hjk) _)
        have h := ((unrestricted_limit hp).mul
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hR)).const_mul (weight k (j+1))
        simp only [mul_zero] at h
        simp only [target, he, if_false]
        apply h.congr fun n => ?_
        have hr : r (j+1) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr (q_lt_one hp)).ne'
        change _ * (_ * r (j+1)^n * (r k/r (j+1))^n) = _
        rw [div_pow]; field_simp
  have h := tendsto_finsetSum (range (k+1)) lim
  simp [target] at h
  apply h.congr fun n => ?_
  rw [inclusion_exclusion, Finset.sum_div]
  apply sum_congr rfl fun j _ => ?_
  simp [r, d, weight, div_eq_mul_inv, mul_assoc]

theorem growth_conjecture :
    (∀ k > 0, 1 < d k ∧ 0 < c k ∧
      Tendsto (fun n => T n k / ((c k : ℂ) * (d k : ℂ)^n)) atTop (𝓝 1)) ∧
    Tendsto (fun k => d (k+1) - d k) atTop (𝓝 (1 / Real.log 2)) := by
  refine ⟨?_, difference_limit⟩
  intro k hk
  have hd : 1 < d k := by
    apply (lt_div_iff₀ (sub_pos.mpr (q_lt_one hk))).mpr
    linarith [q_pos k]
  have hc : 0 < c k := div_pos (sub_pos.mpr hd) (by positivity)
  refine ⟨hd, hc, ?_⟩
  have h := (column_limit hk).div_const (c k : ℂ)
  rw [div_self (Complex.ofReal_ne_zero.mpr hc.ne')] at h
  exact h.congr fun n => by rw [div_div, mul_comm]


end
end A261781.Growth

theorem OMA.solution : type_of% @OMA.S_oeis_a261781.main := by
  intro A ⟨hi, he, hs⟩
  have hcol (k : ℕ) : OMA.S_oeis_a261781.columnTerm A k = fun n => A261781.T n k := by
    funext n
    exact (A261781.agrees_with_oeis A hi he hs n k).symm
  simp_rw [hcol]
  exact ⟨A261781.minimal_recurrence_order, A261781.Growth.c, A261781.Growth.d,
    A261781.Growth.growth_conjecture⟩
