import OMAStatements.S_oeis_a356459

open Finset Filter Topology

namespace OMA.S_oeis_a356459

private theorem regroup {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ k ∈ Icc 1 n, ∑ d ∈ k.divisors, f (k / d) d =
    ∑ m ∈ Icc 1 n, ∑ d ∈ Icc 1 (n / m), f m d := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ ↦ ⟨p.1 / p.2, p.2⟩)
    (fun p _ ↦ ⟨p.1 * p.2, p.2⟩) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨k,d⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hk, hkn⟩, hd, hk0⟩ := h
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hk
    have hm : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hd) hd0
    exact ⟨⟨hm, (Nat.div_le_self ..).trans hkn⟩, hd0,
      (Nat.le_div_iff_mul_le hm).2 (by simpa [Nat.mul_comm d, Nat.div_mul_cancel hd] using hkn)⟩
  · rintro ⟨m,d⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hm, -⟩, hd, hdn⟩ := h
    have hmd := Nat.mul_pos hm hd
    exact ⟨⟨hmd, by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hm).1 hdn⟩,
      dvd_mul_left .., hmd.ne'⟩
  · rintro ⟨k,d⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at h
    simp [Nat.div_mul_cancel h.2.1]
  · rintro ⟨m,d⟩ h
    simp only [mem_sigma, mem_Icc] at h
    simp [Nat.mul_div_cancel _ (show 0 < d from h.2.1)]

private theorem tri (q : ℕ) : ∑ d ∈ Icc 1 q, (d : ℝ) = q * (q + 1) / 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ q + 1), ih]
    push_cast
    ring

noncomputable section

private def t (n m : ℕ) : ℝ :=
  (n / m : ℕ) * ((n / m : ℕ) + 1 : ℝ) / 2 / m.factorial

private theorem vanishes {n m : ℕ} (hm : m ∉ Icc 1 n) : t n m = 0 := by
  simp only [mem_Icc, not_and_or, not_le] at hm
  rcases hm with h | h
  · obtain rfl : m = 0 := by omega
    simp [t]
  · simp [t, Nat.div_eq_of_lt h]

theorem exact_sum (n : ℕ) : (a n : ℝ) / n.factorial = ∑' m, t n m := by
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [tsum_eq_sum (s := Icc 1 n) (fun _ hm ↦ vanishes hm)]
  rw [a, Nat.cast_sum, Finset.sum_div]
  calc
    _ = ∑ k ∈ Icc 1 n, ∑ d ∈ k.divisors, (d : ℝ) / (k / d).factorial := by
      refine sum_congr rfl fun k hk ↦ ?_
      rw [Nat.cast_sum, Finset.sum_div]
      refine sum_congr rfl fun d hd ↦ ?_
      rw [Nat.cast_mul, Nat.cast_div (Nat.factorial_dvd_factorial
        ((Nat.div_le_self ..).trans (mem_Icc.1 hk).2)) (by positivity)]
      field_simp
    _ = _ := by
      rw [regroup n (fun m d ↦ (d : ℝ) / m.factorial)]
      exact sum_congr rfl fun m _ ↦ by rw [← Finset.sum_div, tri]; rfl

private def c (m : ℕ) : ℝ := (1 / (m : ℝ)) ^ 2 / 2 / m.factorial
private def b (m : ℕ) : ℝ := (1 / (m : ℝ)) / 2 / m.factorial
def C : ℝ := ∑' m, c m
def D : ℝ := ∑' m, b m

private theorem inv_bounds (m : ℕ) : 0 ≤ 1 / (m : ℝ) ∧ 1 / (m : ℝ) ≤ 1 := by
  cases m with
  | zero => norm_num
  | succ m => exact ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast Nat.le_add_left 1 m)⟩

private theorem series : Summable c ∧ Summable b := by
  have h : Summable (fun m : ℕ ↦ 1 / (m.factorial : ℝ)) := by
    simpa using Real.summable_pow_div_factorial 1
  constructor
  · apply Summable.of_nonneg_of_le (fun m ↦ by dsimp [c]; positivity) _ h
    intro m
    obtain ⟨h0,h1⟩ := inv_bounds m
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]) (by positivity)
  · apply Summable.of_nonneg_of_le (fun m ↦ by dsimp [b]; positivity) _ h
    intro m
    exact div_le_div_of_nonneg_right (by linarith [(inv_bounds m).2]) (by positivity)

private theorem bound_term (n m : ℕ) :
    |t n m - (n : ℝ)^2 * c m| ≤ n * b m := by
  by_cases hm : m = 0
  · simp [hm, t, c, b]
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  let x : ℝ := n / (m : ℝ)
  let q : ℝ := (n / m : ℕ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have h1 : q ≤ x := (le_div_iff₀ hm').2 (by dsimp [q]; exact_mod_cast Nat.div_mul_le_self n m)
  have h2 : x ≤ q+1 := (div_le_iff₀ hm').2 (by
    dsimp [q]; exact_mod_cast (Nat.lt_mul_div_succ n (Nat.pos_of_ne_zero hm)).le.trans_eq (Nat.mul_comm ..))
  have hsq : |q*(q+1) - x^2| ≤ x := by
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr h2) (add_nonneg hx hq)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (add_nonneg hx hq)]
  have he : t n m - (n:ℝ)^2 * c m = (q*(q+1)-x^2)/2/m.factorial := by
    simp only [t, c, q, x, div_eq_mul_inv]; ring
  rw [he, abs_div, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ m.factorial)]
  calc
    _ ≤ x / 2 / m.factorial := by gcongr
    _ = _ := by dsimp [x,b]; ring

theorem error_bound (n : ℕ) : |(a n : ℝ) / n.factorial - (n : ℝ)^2 * C| ≤ n * D := by
  have ht : Summable (t n) := summable_of_ne_finset_zero (s := Icc 1 n) (fun _ hm ↦ vanishes hm)
  have he := ht.sub (series.1.mul_left ((n : ℝ)^2))
  rw [exact_sum, C, D, ← tsum_mul_left, ← tsum_mul_left, ← ht.tsum_sub (series.1.mul_left _)]
  calc
    _ ≤ _ := Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm he.norm
    _ ≤ _ := he.norm.tsum_le_tsum (bound_term n) (series.2.mul_left _)

theorem asymptotic : Tendsto (fun n : ℕ ↦ (a n : ℝ) / (n.factorial * (n : ℝ)^2))
    atTop (𝓝 C) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    _ (tendsto_const_div_atTop_nhds_zero_nat D)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, show (a n : ℝ) / (n.factorial * (n:ℝ)^2) - C =
    ((a n : ℝ) / n.factorial - (n:ℝ)^2*C) / (n:ℝ)^2 by field_simp,
    abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
  exact (div_le_div_of_nonneg_right (error_bound n) (sq_nonneg _)).trans_eq (by field_simp)

theorem decimal : 0.573249 < C ∧ C < 0.573250 := by
  let s : ℝ := ∑ m ∈ range 11, c m
  have hs : 0.5732495 < s ∧ s < 0.57324954 := by
    norm_num [s, c, Finset.sum_range_succ, Nat.factorial]
  have hf (k : ℕ) : 2^k * (11:ℕ).factorial ≤ (k+11).factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show k+1+11 = (k+11)+1 by omega, Nat.factorial_succ, pow_succ]
      calc
        _ = 2 * (2^k * (11:ℕ).factorial) := by ring
        _ ≤ _ := Nat.mul_le_mul (by omega) ih
  have hb (k : ℕ) : c (k+11) ≤ (1 / 2 : ℝ)^k / (11 : ℕ).factorial := by
    have h := (inv_bounds (k+11)).2
    have h0 := (inv_bounds (k+11)).1
    have h1 : c (k+11) ≤ 1 / ((k+11).factorial : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith [mul_nonneg h0 (sub_nonneg.2 h)]) (by positivity)
    apply h1.trans
    rw [one_div_pow]
    change 1 / ((k+11).factorial : ℝ) ≤ 1 / (2 : ℝ)^k / (11 : ℕ).factorial
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hf k)
  have hg := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)
  have htail := ((summable_nat_add_iff 11).2 series.1).tsum_le_tsum hb (hg.div_const _)
  rw [tsum_div_const, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htail
  have hpos : 0 ≤ ∑' k, c (k+11) := tsum_nonneg fun k ↦ by dsimp [c]; positivity
  have heq : s + (∑' k, c (k+11)) = C := series.1.sum_add_tsum_nat_add 11
  norm_num [Nat.factorial] at htail
  constructor <;> linarith [hs.1, hs.2]

private def u (n m : ℕ) : ℝ := (n % m : ℕ) / (m : ℝ)
private def slope (n m : ℕ) : ℝ := (1 - 2 * u n m) * b m
private def corr (n m : ℕ) : ℝ := u n m * (1 - u n m) / 2 / m.factorial
def B (n : ℕ) : ℝ := ∑' m, slope n m
def H (n : ℕ) : ℝ := ∑' m, corr n m

private theorem frac_bounds (n m : ℕ) : 0 ≤ u n m ∧ u n m ≤ 1 := by
  cases m with
  | zero => simp [u]
  | succ m =>
    refine ⟨by dsimp [u]; positivity, (div_le_one (by positivity)).2 ?_⟩
    exact_mod_cast (Nat.mod_lt n (Nat.succ_pos m)).le

private theorem slope_bound (n m : ℕ) : |slope n m| ≤ b m := by
  obtain ⟨h0, h1⟩ := frac_bounds n m
  have hb : 0 ≤ b m := by dsimp [b]; positivity
  rw [slope, abs_mul, abs_of_nonneg hb]
  simpa using mul_le_mul_of_nonneg_right (show |1-2*u n m| ≤ 1 by rw [abs_le]; constructor <;> linarith) hb

theorem profile_residues (n : ℕ) : D - B n =
    ∑' k : ℕ, ((n % (k+1) : ℕ) : ℝ) / ((k+1 : ℝ)^2 * (k+1).factorial) := by
  have hs : Summable (slope n) := series.2.of_norm_bounded (slope_bound n)
  rw [D,B, ← series.2.tsum_sub hs, (series.2.sub hs).tsum_eq_zero_add]
  simp only [slope, b, Nat.cast_zero, div_zero, zero_div, mul_zero, sub_self, zero_add]
  apply tsum_congr
  intro k
  simp only [u, Nat.cast_succ]
  field_simp
  ring

private theorem corr_bounds (n m : ℕ) : 0 ≤ corr n m ∧ corr n m ≤ (1 / (m.factorial : ℝ)) / 8 := by
  obtain ⟨h0, h1⟩ := frac_bounds n m
  have hr : 0 ≤ 1-u n m := sub_nonneg.2 h1
  refine ⟨by dsimp [corr]; positivity, ?_⟩
  calc
    _ ≤ (1/8 : ℝ) / m.factorial := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (u n m - 1/2)]) (by positivity)
    _ = _ := by ring

private theorem corr_sum (n : ℕ) : Summable (corr n) := by
  have h : Summable (fun m : ℕ ↦ 1 / (m.factorial : ℝ)) := by simpa using Real.summable_pow_div_factorial 1
  exact Summable.of_nonneg_of_le (fun m ↦ (corr_bounds n m).1) (fun m ↦ (corr_bounds n m).2) (h.div_const 8)

theorem expansion (n : ℕ) : (a n : ℝ) / n.factorial = n^2*C + n*B n - H n := by
  have hs : Summable (slope n) := series.2.of_norm_bounded (slope_bound n)
  rw [exact_sum, C, B, H, ← tsum_mul_left, ← tsum_mul_left,
    ← (series.1.mul_left _).tsum_add (hs.mul_left _),
    ← ((series.1.mul_left _).add (hs.mul_left _)).tsum_sub (corr_sum n)]
  apply tsum_congr
  intro m
  by_cases hm : m = 0
  · simp [hm,t,c,slope,b,corr,u]
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  have hq : ((n/m : ℕ) : ℝ) = n / (m : ℝ) - u n m := by
    rw [u, ← sub_div, eq_div_iff hm']
    have h : (m : ℝ) * ((n / m : ℕ) : ℝ) + (n % m : ℕ) = n := by exact_mod_cast Nat.div_add_mod n m
    linarith [mul_comm (m : ℝ) (n/m : ℕ)]
  simp only [t, hq, slope, b, c, corr, div_eq_mul_inv]
  ring

theorem correction_bound (n : ℕ) : 0 ≤ H n ∧ H n ≤ Real.exp 1 / 8 := by
  have h : Summable (fun m : ℕ ↦ 1 / (m.factorial : ℝ)) := by simpa using Real.summable_pow_div_factorial 1
  refine ⟨tsum_nonneg fun m ↦ (corr_bounds n m).1, ?_⟩
  calc
    H n ≤ ∑' m : ℕ, 1 / (m.factorial : ℝ) / 8 := (corr_sum n).tsum_le_tsum (fun m ↦ (corr_bounds n m).2) (h.div_const 8)
    _ = _ := by rw [tsum_div_const, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; simp

private theorem min_slope (n m : ℕ) : 2*c m - b m ≤ slope n m := by
  cases m with
  | zero => simp [c,b,slope]
  | succ m =>
    have h : ((n % (m+1) : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos m))
    simp only [slope, b, c, u]
    push_cast
    field_simp
    nlinarith

theorem slope_range (n : ℕ) : 2*C-D ≤ B n ∧ B n ≤ D := by
  have hs : Summable (slope n) := series.2.of_norm_bounded (slope_bound n)
  refine ⟨?_, hs.tsum_le_tsum (fun m ↦ (abs_le.1 (slope_bound n m)).2) series.2⟩
  rw [C,D,B,← tsum_mul_left,← (series.1.mul_left _).tsum_sub series.2]
  exact ((series.1.mul_left _).sub series.2).tsum_le_tsum (min_slope n) hs

theorem upper_profile : Tendsto (fun j : ℕ ↦ B j.factorial) atTop (𝓝 D) := by
  apply tendsto_tsum_of_dominated_convergence series.2 _ (Eventually.of_forall fun j m ↦ slope_bound j.factorial m)
  intro m
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop m] with j hj
  cases m with
  | zero => simp [slope,b]
  | succ m =>
    have hz := Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial (Nat.succ_pos m) hj)
    simp [slope,u,hz]

theorem lower_profile : Tendsto (fun j : ℕ ↦ B (j.factorial - 1)) atTop (𝓝 (2*C-D)) := by
  rw [C,D,← tsum_mul_left,← (series.1.mul_left _).tsum_sub series.2]
  apply tendsto_tsum_of_dominated_convergence series.2 _
    (Eventually.of_forall fun j m ↦ slope_bound (j.factorial - 1) m)
  intro m
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop m] with j hj
  cases m with
  | zero => simp [slope,b,c]
  | succ m =>
    have hz := Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial (Nat.succ_pos m) hj)
    have hp := Nat.factorial_pos j
    have he : (j.factorial - 1) % (m+1) = m := Nat.succ_mod_succ_eq_zero_iff.mp
      (by simpa [Nat.sub_add_cancel hp] using hz)
    simp only [slope,b,c,u,he]
    push_cast
    field_simp
    ring

def R (n : ℕ) : ℝ := ((a n : ℝ) / n.factorial - n^2*C) / n

theorem error_tracks_profile :
    Tendsto (fun n : ℕ ↦ R n - B n) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ ↦ H n / n) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ div_nonneg (correction_bound n).1 (by positivity))
      (fun n ↦ div_le_div_of_nonneg_right (correction_bound n).2 (by positivity))
      (tendsto_const_div_atTop_nhds_zero_nat _)
  apply (show Tendsto (fun n : ℕ ↦ -(H n / n)) atTop (𝓝 0) by simpa using hh.neg).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [R, expansion]
  field_simp
  ring

theorem extrema :
    Tendsto (fun j : ℕ ↦ R j.factorial) atTop (𝓝 D) ∧
    Tendsto (fun j : ℕ ↦ R (j.factorial-1)) atTop (𝓝 (2*C-D)) := by
  constructor
  · have he := error_tracks_profile.comp factorial_tendsto_atTop
    simpa [Function.comp_def] using he.add upper_profile
  · have htop : Tendsto (fun j : ℕ ↦ j.factorial-1) atTop atTop := by
      rw [tendsto_atTop]
      intro k
      filter_upwards [eventually_ge_atTop (k+1)] with j hj
      have h := Nat.self_le_factorial j
      omega
    have he := error_tracks_profile.comp htop
    simpa [Function.comp_def] using he.add lower_profile

end
end OMA.S_oeis_a356459


open Finset

namespace OMA.S_oeis_a356459

noncomputable section

private def w (k : ℕ) : ℝ := 1 / ((k+1 : ℝ)^2 * (k+1).factorial)

private theorem w_pos (k : ℕ) : 0 < w k := by dsimp [w]; positivity

private theorem w_sum : Summable w := by
  have h : Summable (fun k : ℕ ↦ 1 / (k.factorial : ℝ)) := by simpa using Real.summable_pow_div_factorial 1
  apply Summable.of_nonneg_of_le (fun k ↦ (w_pos k).le) _ ((summable_nat_add_iff 1).2 h)
  intro k
  apply one_div_le_one_div_of_le (by positivity)
  have hk : (1:ℝ) ≤ (k+1 : ℝ)^2 := by nlinarith [sq_nonneg (k:ℝ), Nat.cast_nonneg (α := ℝ) k]
  simpa using mul_le_mul_of_nonneg_right hk (show (0:ℝ) ≤ (k+1).factorial by positivity)

private theorem gap (k : ℕ) : (k+1 : ℝ) * w (k+1) < w k - w (k+1) := by
  simp only [w, Nat.factorial_succ (k+1), Nat.cast_mul, Nat.cast_succ]
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

abbrev Digits := (k : ℕ) → Fin (k+1)

private def term (r : Digits) (k : ℕ) : ℝ := (r k).val * w k

private theorem one_step (r : Digits) (k : ℕ) : term r (k+1) < w k - w (k+1) := by
  apply lt_of_le_of_lt _ (gap k)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (r (k+1)).isLt) (w_pos _).le

private theorem digit_sum (r : Digits) : Summable (term r) := by
  apply (summable_nat_add_iff 1).1
  exact Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (w_pos _).le)
    (fun k ↦ (one_step r k).le) (w_sum.sub ((summable_nat_add_iff 1).2 w_sum))

private theorem tail_lt (r : Digits) (k : ℕ) :
    ∑' i, term r (i + (k+1)) < w k := by
  let f := fun i ↦ w (i+k)
  have h : Summable f := (summable_nat_add_iff k).2 w_sum
  have h' := (summable_nat_add_iff 1).2 h
  have he : (∑' i, (f i - f (i+1))) = w k := by
    rw [h.tsum_sub h', h.tsum_eq_zero_add]
    simp [f]
  rw [← he]
  have ht (i : ℕ) : term r (i+(k+1)) < f i - f (i+1) := by simpa [f, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using one_step r (i+k)
  exact Summable.tsum_lt_tsum (fun i ↦ (ht i).le) (ht 0)
    ((summable_nat_add_iff (k+1)).2 (digit_sum r)) (h.sub h')

def residueCode (r : Digits) : ℝ := ∑' k, term r k

theorem residueCode_eq (r : Digits) :
    residueCode r = ∑' k : ℕ, (r k).val / ((k+1 : ℝ)^2 * (k+1).factorial) := by
  unfold residueCode
  apply tsum_congr
  intro k
  simp [term,w,div_eq_mul_inv]

private theorem first_diff {r s : Digits} {k : ℕ}
    (hp : ∀ i < k, r i = s i) (hd : r k < s k) : residueCode r < residueCode s := by
  have hpre : ∑ i ∈ range k, term r i = ∑ i ∈ range k, term s i :=
    sum_congr rfl fun i hi ↦ by simp [term, hp i (mem_range.1 hi)]
  have sep : term r k + w k ≤ term s k := by
    have h : ((r k).val : ℝ) + 1 ≤ (s k).val := by exact_mod_cast (show (r k).val+1 ≤ (s k).val from hd)
    simpa [term, add_mul] using mul_le_mul_of_nonneg_right h (w_pos k).le
  have hpos : 0 ≤ ∑' i, term s (i+(k+1)) :=
    tsum_nonneg fun i ↦ mul_nonneg (Nat.cast_nonneg _) (w_pos _).le
  rw [residueCode, residueCode, ← (digit_sum r).sum_add_tsum_nat_add (k+1),
    ← (digit_sum s).sum_add_tsum_nat_add (k+1), sum_range_succ, sum_range_succ, hpre]
  linarith [tail_lt r k]

theorem residueCode_injective : Function.Injective residueCode := by
  classical
  intro r s he
  by_contra hn
  have hd : ∃ k, r k ≠ s k := by
    by_contra! h
    exact hn (funext h)
  let k := Nat.find hd
  have hne : r k ≠ s k := Nat.find_spec hd
  have hp (i : ℕ) (hi : i < k) : r i = s i := by simpa using Nat.find_min hd hi
  rcases lt_or_gt_of_ne hne with h | h
  · exact (first_diff hp h).ne he
  · exact (first_diff (fun i hi ↦ (hp i hi).symm) h).ne he.symm

end
end OMA.S_oeis_a356459

namespace OMA.S_oeis_a356459

def modDigits (n : ℕ) : Digits := fun k ↦ ⟨n % (k+1), Nat.mod_lt _ (Nat.succ_pos k)⟩

theorem code_of_profile (n : ℕ) : D - B n = residueCode (modDigits n) := by
  rw [profile_residues, residueCode_eq]
  rfl

theorem B_injective : Function.Injective B := by
  intro m n h
  have he : residueCode (modDigits m) = residueCode (modDigits n) := by
    rw [← code_of_profile, ← code_of_profile, h]
  have hd := congrFun (residueCode_injective he) (m+n)
  have hv := congrArg Fin.val hd
  simpa [modDigits, Nat.mod_eq_of_lt (show m < m+n+1 by omega),
    Nat.mod_eq_of_lt (show n < m+n+1 by omega)] using hv


end OMA.S_oeis_a356459

theorem OMA.solution : type_of% @OMA.S_oeis_a356459.main := by
  exact ⟨OMA.S_oeis_a356459.C, ⟨by linarith [OMA.S_oeis_a356459.decimal.1], by linarith [OMA.S_oeis_a356459.decimal.2]⟩, OMA.S_oeis_a356459.asymptotic⟩
