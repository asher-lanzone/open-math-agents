import OMAReductions.R_oeis_a076868_R1_H3_R1

/-!
Proof of `OMA.R_oeis_a076868_R1_H3_R1.H2`:
1. Existence of a 24-point spherical 7-design on S^2 via McLaren's chiral octahedral orbit
   of `(sqrt u, sqrt v, sqrt w)` where `u, v, w` are the three positive roots of
   `105 t^3 - 105 t^2 + 21 t - 1 = 0`.
2. Lower bound `22 ≤ X.card` for every spherical 7-design `X` on S^2:
   - `20 ≤ X.card` from the degree-7 kernel `g(t) = (1 + t) (35 t^3 - 15 t)^2 / 2`.
   - `X.card ≠ 20` from the degree-2 moment `sum d(x, y)^2 = 20 / 3` mod 3.
   - `X.card ≠ 21` via the rank-20 Hermitian spinor projection `K` (`K^2 = K`),
     giving `g(d(x, y)) = 1` for all `y ≠ x`, refuted by an explicit degree-6 polynomial
     and Bernstein positivity certificates.
-/

open OMA.S_oeis_a076868 MeasureTheory MvPolynomial Finset
open scoped BigOperators Pointwise

noncomputable section

namespace OMA.Proof_oeis_a076868_R1_H3_R1_H2

private abbrev V := EuclideanSpace ℝ (Fin 3)
private abbrev P := MvPolynomial (Fin 3) ℝ
private abbrev coord (i : Fin 3) (x : S2) : ℝ := (x : V) i

private def dot (x y : S2) : ℝ :=
  coord 0 x * coord 0 y + coord 1 x * coord 1 y + coord 2 x * coord 2 y

private lemma unitSq (x : S2) :
    coord 0 x ^ 2 + coord 1 x ^ 2 + coord 2 x ^ 2 = 1 := by
  simpa [Fin.sum_univ_succ, add_assoc, coord] using
    (EuclideanSpace.real_norm_sq_eq (x : V)).symm

private lemma dot_comm (x y : S2) : dot x y = dot y x := by
  unfold dot; ring

private lemma dot_self (x : S2) : dot x x = 1 := by
  unfold dot
  have h := unitSq x
  linarith

private lemma dot_ge_neg_one (x y : S2) : -1 ≤ dot x y := by
  have hx := unitSq x
  have hy := unitSq y
  have h0 : 0 ≤ (coord 0 x + coord 0 y) ^ 2 + (coord 1 x + coord 1 y) ^ 2 +
      (coord 2 x + coord 2 y) ^ 2 := by positivity
  unfold dot
  linarith

private lemma dot_le_one (x y : S2) : dot x y ≤ 1 := by
  have hx := unitSq x
  have hy := unitSq y
  have h0 : 0 ≤ (coord 0 x - coord 0 y) ^ 2 + (coord 1 x - coord 1 y) ^ 2 +
      (coord 2 x - coord 2 y) ^ 2 := by positivity
  unfold dot
  linarith

private lemma dot_eq_inner (x y : S2) : dot x y = @inner ℝ V _ (x : V) (y : V) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dot, coord, dotProduct, Fin.sum_univ_three, mul_comm, add_assoc]

-- ============================================================
-- Section 1: Sphere measure symmetries and moments up to deg 7
-- ============================================================

private def act (e : V ≃ₗᵢ[ℝ] V) (x : S2) : S2 := ⟨e x, by simp⟩

private lemma invM (e : V ≃ₗᵢ[ℝ] V) : Measure.map (act e) σ = σ := by
  have hm : Measurable (act e) :=
    (show Continuous (act e) from (e.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  ext s hs
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  let cone := fun t : Set S2 => Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → V) '' t)
  have eq : cone (act e ⁻¹' s) = e ⁻¹' cone s := by
    ext v
    constructor
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨act e x, hx, rfl⟩, (map_smul e r (x : V)).symm⟩
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, hv⟩
      refine ⟨r, hr, _, ⟨act e.symm x, ?_, rfl⟩, ?_⟩
      · change act e (act e.symm x) ∈ s
        simpa [act] using hx
      · apply e.injective
        change r • (x : V) = e v at hv
        simpa [act] using hv
  change (volume : Measure V) (cone _) = volume (cone s)
  rw [eq]
  exact e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding _

private def avg (f : S2 → ℝ) : ℝ := (σ Set.univ).toReal⁻¹ * ∫ x, f x ∂σ

private lemma symmAvg (f : S2 → ℝ) (hf : Continuous f) (e : V ≃ₗᵢ[ℝ] V) :
    avg (fun x => f (act e x)) = avg f := by
  have hm : Measurable (act e) :=
    (show Continuous (act e) from (e.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  unfold avg
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, invM]

private lemma intC {f : S2 → ℝ} (hf : Continuous f) : Integrable f σ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma avgConst (r : ℝ) : avg (fun _ => r) = r := by
  have hm : (σ Set.univ).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨(Measure.measure_univ_pos.mpr (Measure.toSphere_ne_zero _)).ne',
      measure_ne_top _ _⟩
  unfold avg
  rw [integral_const, smul_eq_mul, Measure.real, inv_mul_cancel_left₀ hm]

private lemma avg_add {f g : S2 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x + g x) = avg f + avg g := by
  unfold avg
  rw [integral_add (intC hf) (intC hg), mul_add]

private lemma avg_const_mul (c : ℝ) {f : S2 → ℝ} :
    avg (fun x => c * f x) = c * avg f := by
  unfold avg
  rw [integral_const_mul]
  ring

private lemma avg_neg {f : S2 → ℝ} :
    avg (fun x => -f x) = -avg f := by
  unfold avg
  rw [integral_neg]
  ring

private def flipAxis (i : Fin 3) : V ≃ₗᵢ[ℝ] V where
  toFun x := WithLp.toLp 2 (fun j => if j = i then -x j else x j)
  invFun x := WithLp.toLp 2 (fun j => if j = i then -x j else x j)
  left_inv x := by ext j; by_cases h : j = i <;> simp [h]
  right_inv x := by ext j; by_cases h : j = i <;> simp [h]
  map_add' x y := by ext j; by_cases h : j = i <;> simp [h, add_comm]
  map_smul' r x := by ext j; by_cases h : j = i <;> simp [h]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i <;> simp [h]

private def perm (p : Equiv.Perm (Fin 3)) : V ≃ₗᵢ[ℝ] V where
  toFun x := WithLp.toLp 2 (fun j => x (p j))
  invFun x := WithLp.toLp 2 (fun j => x (p.symm j))
  left_inv x := by ext j; simp
  right_inv x := by ext j; simp
  map_add' x y := by ext j; simp
  map_smul' r x := by ext j; simp
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Equiv.sum_comp p (fun j => x j ^ 2)

private def rot45 : V ≃ₗᵢ[ℝ] V where
  toFun x := WithLp.toLp 2
    ![(x 0 + x 1) / Real.sqrt 2, (x 0 - x 1) / Real.sqrt 2, x 2]
  invFun x := WithLp.toLp 2
    ![(x 0 + x 1) / Real.sqrt 2, (x 0 - x 1) / Real.sqrt 2, x 2]
  left_inv x := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsnz : Real.sqrt 2 ≠ 0 := by positivity
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hsnz]; rw [hs]; ring
    · simp only [Fin.mk_one, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hsnz]; rw [hs]; ring
    · simp [Matrix.cons_val_two]
  right_inv x := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsnz : Real.sqrt 2 ≠ 0 := by positivity
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hsnz]; rw [hs]; ring
    · simp only [Fin.mk_one, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hsnz]; rw [hs]; ring
    · simp [Matrix.cons_val_two]
  map_add' x y := by
    ext j; fin_cases j <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  map_smul' r x := by
    ext j; fin_cases j <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  norm_map' x := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsnz : Real.sqrt 2 ≠ 0 := by positivity
    change ‖WithLp.toLp 2 ![(x 0 + x 1) / Real.sqrt 2, (x 0 - x 1) / Real.sqrt 2, x 2]‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_three, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hsnz]
    rw [hs]
    ring

private def negEquiv : V ≃ₗᵢ[ℝ] V where
  toFun x := -x
  invFun x := -x
  left_inv x := neg_neg x
  right_inv x := neg_neg x
  map_add' x y := neg_add x y
  map_smul' r x := (smul_neg r x).symm
  norm_map' x := norm_neg x

private abbrev mon (a b c : ℕ) (x : S2) : ℝ := coord 0 x ^ a * coord 1 x ^ b * coord 2 x ^ c

private lemma cont_mon (a b c : ℕ) : Continuous (mon a b c) := by
  unfold mon coord
  fun_prop

private lemma zeroAvg_flip (a b c : ℕ) (i : Fin 3)
    (h : ∀ x, mon a b c (act (flipAxis i) x) = -mon a b c x) :
    avg (mon a b c) = 0 := by
  have he := symmAvg (mon a b c) (cont_mon a b c) (flipAxis i)
  simp_rw [h] at he
  rw [avg_neg] at he
  linarith

private lemma avg_odd_zero (a b c : ℕ) (h : Odd a ∨ Odd b ∨ Odd c) :
    avg (mon a b c) = 0 := by
  rcases h with ha | hb | hc
  · exact zeroAvg_flip a b c 0 (fun x => by simp [mon, coord, act, flipAxis, ha.neg_pow])
  · exact zeroAvg_flip a b c 1 (fun x => by simp [mon, coord, act, flipAxis, hb.neg_pow])
  · exact zeroAvg_flip a b c 2 (fun x => by simp [mon, coord, act, flipAxis, hc.neg_pow])

private lemma avg_perm_01 (a b c : ℕ) : avg (mon a b c) = avg (mon b a c) := by
  have h := symmAvg (mon b a c) (cont_mon b a c) (perm (Equiv.swap 0 1))
  convert h using 2
  ext x
  simp only [mon, coord, act, perm, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
  ring

private lemma avg_perm_12 (a b c : ℕ) : avg (mon a b c) = avg (mon a c b) := by
  have h := symmAvg (mon a c b) (cont_mon a c b) (perm (Equiv.swap 1 2))
  convert h using 2
  ext x
  simp only [mon, coord, act, perm, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)]
  ring

private lemma avg_perm_02 (a b c : ℕ) : avg (mon a b c) = avg (mon c b a) := by
  have h := symmAvg (mon c b a) (cont_mon c b a) (perm (Equiv.swap 0 2))
  convert h using 2
  ext x
  simp only [mon, coord, act, perm, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)]
  ring

private lemma avg_mon_200 : avg (mon 2 0 0) = 1 / 3 := by
  have h1 : (fun _ : S2 => (1 : ℝ)) = fun x => mon 2 0 0 x + mon 0 2 0 x + mon 0 0 2 x := by
    ext x; simpa [mon] using (unitSq x).symm
  have hsum : avg (fun _ => 1) = avg (mon 2 0 0) + avg (mon 0 2 0) + avg (mon 0 0 2) := by
    rw [h1,
      avg_add (f := fun x => mon 2 0 0 x + mon 0 2 0 x) (g := mon 0 0 2) (by fun_prop) (by fun_prop),
      avg_add (f := mon 2 0 0) (g := mon 0 2 0) (by fun_prop) (by fun_prop)]
  rw [avgConst] at hsum
  have p1 := avg_perm_01 2 0 0
  have p2 := avg_perm_02 2 0 0
  linarith

private lemma avg_mon_400_220 : avg (mon 4 0 0) = 1 / 5 ∧ avg (mon 2 2 0) = 1 / 15 := by
  have h1 : (fun _ : S2 => (1 : ℝ)) = fun x =>
      (mon 4 0 0 x + mon 0 4 0 x + mon 0 0 4 x) +
      (2 * mon 2 2 0 x + 2 * mon 2 0 2 x + 2 * mon 0 2 2 x) := by
    ext x
    have hu := unitSq x
    have hsq : (coord 0 x ^ 2 + coord 1 x ^ 2 + coord 2 x ^ 2) ^ 2 = 1 := by rw [hu]; norm_num
    simp only [mon, pow_zero, mul_one, one_mul]
    linarith
  have hsum : (1 : ℝ) = avg (mon 4 0 0) + avg (mon 0 4 0) + avg (mon 0 0 4) +
      (2 * avg (mon 2 2 0) + 2 * avg (mon 2 0 2) + 2 * avg (mon 0 2 2)) := by
    have hc := avgConst 1
    rw [h1] at hc
    rw [avg_add (f := fun x => mon 4 0 0 x + mon 0 4 0 x + mon 0 0 4 x)
        (g := fun x => 2 * mon 2 2 0 x + 2 * mon 2 0 2 x + 2 * mon 0 2 2 x)
        (by fun_prop) (by fun_prop),
      avg_add (f := fun x => mon 4 0 0 x + mon 0 4 0 x) (g := mon 0 0 4) (by fun_prop) (by fun_prop),
      avg_add (f := mon 4 0 0) (g := mon 0 4 0) (by fun_prop) (by fun_prop),
      avg_add (f := fun x => 2 * mon 2 2 0 x + 2 * mon 2 0 2 x) (g := fun x => 2 * mon 0 2 2 x)
        (by fun_prop) (by fun_prop),
      avg_add (f := fun x => 2 * mon 2 2 0 x) (g := fun x => 2 * mon 2 0 2 x)
        (by fun_prop) (by fun_prop),
      avg_const_mul, avg_const_mul, avg_const_mul] at hc
    exact hc.symm
  have hrot := symmAvg (mon 4 0 0) (cont_mon 4 0 0) rot45
  have hrot_eq : (fun x => mon 4 0 0 (act rot45 x)) = fun x =>
      (1 / 4 : ℝ) * mon 4 0 0 x + 1 * mon 3 1 0 x + (6 / 4 : ℝ) * mon 2 2 0 x +
      1 * mon 1 3 0 x + (1 / 4 : ℝ) * mon 0 4 0 x := by
    ext x
    have hs : Real.sqrt 2 ^ 4 = 4 := by
      rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
      norm_num
    simp only [mon, coord, act, rot45, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      pow_zero, mul_one, one_mul]
    rw [div_pow, hs]
    ring
  rw [hrot_eq,
    avg_add (f := fun x => (1 / 4 : ℝ) * mon 4 0 0 x + 1 * mon 3 1 0 x +
        (6 / 4 : ℝ) * mon 2 2 0 x + 1 * mon 1 3 0 x)
      (g := fun x => (1 / 4 : ℝ) * mon 0 4 0 x) (by fun_prop) (by fun_prop),
    avg_add (f := fun x => (1 / 4 : ℝ) * mon 4 0 0 x + 1 * mon 3 1 0 x +
        (6 / 4 : ℝ) * mon 2 2 0 x)
      (g := fun x => 1 * mon 1 3 0 x) (by fun_prop) (by fun_prop),
    avg_add (f := fun x => (1 / 4 : ℝ) * mon 4 0 0 x + 1 * mon 3 1 0 x)
      (g := fun x => (6 / 4 : ℝ) * mon 2 2 0 x) (by fun_prop) (by fun_prop),
    avg_add (f := fun x => (1 / 4 : ℝ) * mon 4 0 0 x)
      (g := fun x => 1 * mon 3 1 0 x) (by fun_prop) (by fun_prop),
    avg_const_mul, avg_const_mul, avg_const_mul, avg_const_mul, avg_const_mul] at hrot
  have hz31 : avg (mon 3 1 0) = 0 := avg_odd_zero 3 1 0 (Or.inl (by decide))
  have hz13 : avg (mon 1 3 0) = 0 := avg_odd_zero 1 3 0 (Or.inl (by decide))
  have p40 : avg (mon 4 0 0) = avg (mon 0 4 0) := avg_perm_01 4 0 0
  have p42 : avg (mon 4 0 0) = avg (mon 0 0 4) := avg_perm_02 4 0 0
  have p22a : avg (mon 2 2 0) = avg (mon 2 0 2) := avg_perm_12 2 2 0
  have p22b : avg (mon 2 2 0) = avg (mon 0 2 2) := avg_perm_02 2 2 0
  constructor <;> linarith

private lemma avg_mon_600_420_222 :
    avg (mon 6 0 0) = 1 / 7 ∧ avg (mon 4 2 0) = 1 / 35 ∧ avg (mon 2 2 2) = 1 / 105 := by
  have h1 : (fun _ : S2 => (1 : ℝ)) = fun x =>
      ((mon 6 0 0 x + mon 0 6 0 x + mon 0 0 6 x) +
       (3 * mon 4 2 0 x + 3 * mon 4 0 2 x + 3 * mon 2 4 0 x)) +
      ((3 * mon 0 4 2 x + 3 * mon 2 0 4 x + 3 * mon 0 2 4 x) + 6 * mon 2 2 2 x) := by
    ext x
    have hu := unitSq x
    have hcb : (coord 0 x ^ 2 + coord 1 x ^ 2 + coord 2 x ^ 2) ^ 3 = 1 := by rw [hu]; norm_num
    simp only [mon, pow_zero, mul_one, one_mul]
    linarith
  have hsum : (1 : ℝ) =
      ((avg (mon 6 0 0) + avg (mon 0 6 0) + avg (mon 0 0 6)) +
       (3 * avg (mon 4 2 0) + 3 * avg (mon 4 0 2) + 3 * avg (mon 2 4 0))) +
      ((3 * avg (mon 0 4 2) + 3 * avg (mon 2 0 4) + 3 * avg (mon 0 2 4)) +
       6 * avg (mon 2 2 2)) := by
    have hc := avgConst 1
    rw [h1] at hc
    rw [avg_add (f := fun x => (mon 6 0 0 x + mon 0 6 0 x + mon 0 0 6 x) +
          (3 * mon 4 2 0 x + 3 * mon 4 0 2 x + 3 * mon 2 4 0 x))
        (g := fun x => (3 * mon 0 4 2 x + 3 * mon 2 0 4 x + 3 * mon 0 2 4 x) + 6 * mon 2 2 2 x)
        (by fun_prop) (by fun_prop),
      avg_add (f := fun x => mon 6 0 0 x + mon 0 6 0 x + mon 0 0 6 x)
        (g := fun x => 3 * mon 4 2 0 x + 3 * mon 4 0 2 x + 3 * mon 2 4 0 x)
        (by fun_prop) (by fun_prop),
      avg_add (f := fun x => mon 6 0 0 x + mon 0 6 0 x) (g := mon 0 0 6) (by fun_prop) (by fun_prop),
      avg_add (f := mon 6 0 0) (g := mon 0 6 0) (by fun_prop) (by fun_prop),
      avg_add (f := fun x => 3 * mon 4 2 0 x + 3 * mon 4 0 2 x) (g := fun x => 3 * mon 2 4 0 x)
        (by fun_prop) (by fun_prop),
      avg_add (f := fun x => 3 * mon 4 2 0 x) (g := fun x => 3 * mon 4 0 2 x)
        (by fun_prop) (by fun_prop),
      avg_add (f := fun x => 3 * mon 0 4 2 x + 3 * mon 2 0 4 x + 3 * mon 0 2 4 x)
        (g := fun x => 6 * mon 2 2 2 x) (by fun_prop) (by fun_prop),
      avg_add (f := fun x => 3 * mon 0 4 2 x + 3 * mon 2 0 4 x) (g := fun x => 3 * mon 0 2 4 x)
        (by fun_prop) (by fun_prop),
      avg_add (f := fun x => 3 * mon 0 4 2 x) (g := fun x => 3 * mon 2 0 4 x)
        (by fun_prop) (by fun_prop)] at hc
    simp only [avg_const_mul] at hc
    exact hc.symm
  have hrot1 := symmAvg (mon 4 0 2) (cont_mon 4 0 2) rot45
  have hrot1_eq : (fun x => mon 4 0 2 (act rot45 x)) = fun x =>
      (1 / 4 : ℝ) * mon 4 0 2 x + 1 * mon 3 1 2 x + (6 / 4 : ℝ) * mon 2 2 2 x +
      1 * mon 1 3 2 x + (1 / 4 : ℝ) * mon 0 4 2 x := by
    ext x
    have hs : Real.sqrt 2 ^ 4 = 4 := by
      rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
      norm_num
    simp only [mon, coord, act, rot45, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      pow_zero, mul_one, one_mul]
    rw [div_pow, hs]
    ring
  rw [hrot1_eq,
    avg_add (f := fun x => (1 / 4 : ℝ) * mon 4 0 2 x + 1 * mon 3 1 2 x +
        (6 / 4 : ℝ) * mon 2 2 2 x + 1 * mon 1 3 2 x)
      (g := fun x => (1 / 4 : ℝ) * mon 0 4 2 x) (by fun_prop) (by fun_prop),
    avg_add (f := fun x => (1 / 4 : ℝ) * mon 4 0 2 x + 1 * mon 3 1 2 x +
        (6 / 4 : ℝ) * mon 2 2 2 x)
      (g := fun x => 1 * mon 1 3 2 x) (by fun_prop) (by fun_prop),
    avg_add (f := fun x => (1 / 4 : ℝ) * mon 4 0 2 x + 1 * mon 3 1 2 x)
      (g := fun x => (6 / 4 : ℝ) * mon 2 2 2 x) (by fun_prop) (by fun_prop),
    avg_add (f := fun x => (1 / 4 : ℝ) * mon 4 0 2 x)
      (g := fun x => 1 * mon 3 1 2 x) (by fun_prop) (by fun_prop)] at hrot1
  simp only [avg_const_mul] at hrot1
  have hrot2 := symmAvg (mon 6 0 0) (cont_mon 6 0 0) rot45
  have hrot2_eq : (fun x => mon 6 0 0 (act rot45 x)) = fun x =>
      ((1 / 8 : ℝ) * mon 6 0 0 x + (6 / 8 : ℝ) * mon 5 1 0 x + (15 / 8 : ℝ) * mon 4 2 0 x +
       (20 / 8 : ℝ) * mon 3 3 0 x) +
      ((15 / 8 : ℝ) * mon 2 4 0 x + (6 / 8 : ℝ) * mon 1 5 0 x + (1 / 8 : ℝ) * mon 0 6 0 x) := by
    ext x
    have hs : Real.sqrt 2 ^ 6 = 8 := by
      rw [show Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 by ring, Real.sq_sqrt (by norm_num)]
      norm_num
    simp only [mon, coord, act, rot45, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      pow_zero, mul_one, one_mul]
    rw [div_pow, hs]
    ring
  rw [hrot2_eq,
    avg_add (f := fun x => (1 / 8 : ℝ) * mon 6 0 0 x + (6 / 8 : ℝ) * mon 5 1 0 x +
        (15 / 8 : ℝ) * mon 4 2 0 x + (20 / 8 : ℝ) * mon 3 3 0 x)
      (g := fun x => (15 / 8 : ℝ) * mon 2 4 0 x + (6 / 8 : ℝ) * mon 1 5 0 x +
        (1 / 8 : ℝ) * mon 0 6 0 x) (by fun_prop) (by fun_prop),
    avg_add (f := fun x => (1 / 8 : ℝ) * mon 6 0 0 x + (6 / 8 : ℝ) * mon 5 1 0 x +
        (15 / 8 : ℝ) * mon 4 2 0 x)
      (g := fun x => (20 / 8 : ℝ) * mon 3 3 0 x) (by fun_prop) (by fun_prop),
    avg_add (f := fun x => (1 / 8 : ℝ) * mon 6 0 0 x + (6 / 8 : ℝ) * mon 5 1 0 x)
      (g := fun x => (15 / 8 : ℝ) * mon 4 2 0 x) (by fun_prop) (by fun_prop),
    avg_add (f := fun x => (1 / 8 : ℝ) * mon 6 0 0 x)
      (g := fun x => (6 / 8 : ℝ) * mon 5 1 0 x) (by fun_prop) (by fun_prop),
    avg_add (f := fun x => (15 / 8 : ℝ) * mon 2 4 0 x + (6 / 8 : ℝ) * mon 1 5 0 x)
      (g := fun x => (1 / 8 : ℝ) * mon 0 6 0 x) (by fun_prop) (by fun_prop),
    avg_add (f := fun x => (15 / 8 : ℝ) * mon 2 4 0 x)
      (g := fun x => (6 / 8 : ℝ) * mon 1 5 0 x) (by fun_prop) (by fun_prop)] at hrot2
  simp only [avg_const_mul] at hrot2
  have hz312 : avg (mon 3 1 2) = 0 := avg_odd_zero 3 1 2 (Or.inl (by decide))
  have hz132 : avg (mon 1 3 2) = 0 := avg_odd_zero 1 3 2 (Or.inl (by decide))
  have hz510 : avg (mon 5 1 0) = 0 := avg_odd_zero 5 1 0 (Or.inl (by decide))
  have hz330 : avg (mon 3 3 0) = 0 := avg_odd_zero 3 3 0 (Or.inl (by decide))
  have hz150 : avg (mon 1 5 0) = 0 := avg_odd_zero 1 5 0 (Or.inl (by decide))
  have p60 : avg (mon 6 0 0) = avg (mon 0 6 0) := avg_perm_01 6 0 0
  have p62 : avg (mon 6 0 0) = avg (mon 0 0 6) := avg_perm_02 6 0 0
  have p42_1 : avg (mon 4 2 0) = avg (mon 4 0 2) := avg_perm_12 4 2 0
  have p42_2 : avg (mon 4 2 0) = avg (mon 2 4 0) := avg_perm_01 4 2 0
  have p42_3 : avg (mon 4 0 2) = avg (mon 0 4 2) := avg_perm_01 4 0 2
  have p42_4 : avg (mon 4 0 2) = avg (mon 2 0 4) := avg_perm_02 4 0 2
  have p42_5 : avg (mon 0 4 2) = avg (mon 0 2 4) := avg_perm_12 0 4 2
  refine ⟨?_, ?_, ?_⟩ <;> linarith

private def moment7 (a b c : ℕ) : ℝ :=
  if a % 2 = 1 ∨ b % 2 = 1 ∨ c % 2 = 1 then 0
  else if a + b + c = 0 then 1
  else if a + b + c = 2 then 1 / 3
  else if a + b + c = 4 then
    if a = 4 ∨ b = 4 ∨ c = 4 then 1 / 5 else 1 / 15
  else if a + b + c = 6 then
    if a = 6 ∨ b = 6 ∨ c = 6 then 1 / 7
    else if a = 2 ∧ b = 2 ∧ c = 2 then 1 / 105
    else 1 / 35
  else 0

private lemma mom7 (a b c : ℕ) (h : a + b + c ≤ 7) : avg (mon a b c) = moment7 a b c := by
  by_cases ho : a % 2 = 1 ∨ b % 2 = 1 ∨ c % 2 = 1
  · have hodd : Odd a ∨ Odd b ∨ Odd c := by
      rcases ho with h1 | h1 | h1
      · exact Or.inl (Nat.odd_iff.mpr h1)
      · exact Or.inr (Or.inl (Nat.odd_iff.mpr h1))
      · exact Or.inr (Or.inr (Nat.odd_iff.mpr h1))
    rw [avg_odd_zero a b c hodd, moment7, if_pos ho]
  · rw [moment7, if_neg ho]
    push_neg at ho
    have ha : a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6 := by omega
    have hb : b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6 := by omega
    have hc : c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 := by omega
    have m000 : avg (mon 0 0 0) = 1 := by
      have : mon 0 0 0 = fun _ => 1 := by ext x; simp [mon]
      rw [this]; exact avgConst 1
    have m200 : avg (mon 2 0 0) = 1 / 3 := avg_mon_200
    have m020 : avg (mon 0 2 0) = 1 / 3 := by rw [← avg_perm_01, m200]
    have m002 : avg (mon 0 0 2) = 1 / 3 := by rw [← avg_perm_02, m200]
    have h4 := avg_mon_400_220
    have m400 : avg (mon 4 0 0) = 1 / 5 := h4.1
    have m040 : avg (mon 0 4 0) = 1 / 5 := by rw [← avg_perm_01, m400]
    have m004 : avg (mon 0 0 4) = 1 / 5 := by rw [← avg_perm_02, m400]
    have m220 : avg (mon 2 2 0) = 1 / 15 := h4.2
    have m202 : avg (mon 2 0 2) = 1 / 15 := by rw [← avg_perm_12, m220]
    have m022 : avg (mon 0 2 2) = 1 / 15 := by rw [← avg_perm_02, m220]
    have h6 := avg_mon_600_420_222
    have m600 : avg (mon 6 0 0) = 1 / 7 := h6.1
    have m060 : avg (mon 0 6 0) = 1 / 7 := by rw [← avg_perm_01, m600]
    have m006 : avg (mon 0 0 6) = 1 / 7 := by rw [← avg_perm_02, m600]
    have m420 : avg (mon 4 2 0) = 1 / 35 := h6.2.1
    have m402 : avg (mon 4 0 2) = 1 / 35 := by rw [← avg_perm_12, m420]
    have m240 : avg (mon 2 4 0) = 1 / 35 := by rw [← avg_perm_01, m420]
    have m042 : avg (mon 0 4 2) = 1 / 35 := by rw [← avg_perm_01, m402]
    have m204 : avg (mon 2 0 4) = 1 / 35 := by rw [← avg_perm_02, m402]
    have m024 : avg (mon 0 2 4) = 1 / 35 := by rw [← avg_perm_12, m042]
    have m222 : avg (mon 2 2 2) = 1 / 105 := h6.2.2
    rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl
    all_goals try omega
    all_goals norm_num [m000, m200, m020, m002, m400, m040, m004, m220, m202, m022,
      m600, m060, m006, m420, m402, m240, m042, m204, m024, m222]

private lemma designOf7 (D : Finset S2)
    (h : ∀ a b c : ℕ, a + b + c ≤ 7 →
      (D.card : ℝ)⁻¹ * ∑ x ∈ D, mon a b c x = moment7 a b c) : IsDesign 7 D := by
  intro f hf
  have he (d : Fin 3 →₀ ℕ) (r : ℝ) (x : S2) :
      ev (monomial d r) x = r * mon (d 0) (d 1) (d 2) x := by
    rw [ev, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [Fin.prod_univ_succ, mon, coord, mul_assoc]
  rw [f.as_sum]
  simp only [ev, map_sum]
  rw [Finset.sum_comm, integral_finsetSum]
  · rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd' := (le_totalDegree hd).trans hf
    rw [Finsupp.sum_fintype _ _ (by simp)] at hd'
    simp [Fin.sum_univ_succ, ← add_assoc] at hd'
    change _ * ∑ x ∈ D, ev (monomial d (f.coeff d)) x =
      _ * ∫ x, ev (monomial d (f.coeff d)) x ∂σ
    simp_rw [he]
    rw [← Finset.mul_sum, integral_const_mul, mul_left_comm, h _ _ _ hd', ← mom7 _ _ _ hd']
    unfold avg
    ring
  · intro d _
    apply intC
    exact (MvPolynomial.continuous_eval _).comp
      (show Continuous (fun x : S2 => fun i => (x : V) i) by fun_prop)

-- ============================================================
-- Section 2: Part 1 - McLaren's 24-point spherical 7-design
-- ============================================================

private def pt (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : S2 :=
  ⟨WithLp.toLp 2 ![a, b, c], by
    rw [Metric.mem_sphere, dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, ← add_assoc] using h⟩

private lemma exists_mclaren_roots :
    ∃ u v w : ℝ, 0 < u ∧ u < v ∧ v < w ∧
      u + v + w = 1 ∧ u * v + v * w + w * u = 1 / 5 ∧ u * v * w = 1 / 105 := by
  let f : ℝ → ℝ := fun t => 105 * t ^ 3 - 105 * t ^ 2 + 21 * t - 1
  have hf : Continuous f := by fun_prop
  have hu_ex : ∃ u ∈ Set.Icc (0 : ℝ) (1 / 10), f u = 0 :=
    intermediate_value_Icc (by norm_num) hf.continuousOn ⟨by norm_num [f], by norm_num [f]⟩
  have hv_ex : ∃ v ∈ Set.Icc (1 / 10 : ℝ) (1 / 3), f v = 0 :=
    intermediate_value_Icc' (by norm_num) hf.continuousOn ⟨by norm_num [f], by norm_num [f]⟩
  have hw_ex : ∃ w ∈ Set.Icc (1 / 3 : ℝ) 1, f w = 0 :=
    intermediate_value_Icc (by norm_num) hf.continuousOn ⟨by norm_num [f], by norm_num [f]⟩
  obtain ⟨u, ⟨hu0, hu1⟩, hfu⟩ := hu_ex
  obtain ⟨v, ⟨hv0, hv1⟩, hfv⟩ := hv_ex
  obtain ⟨w, ⟨hw0, hw1⟩, hfw⟩ := hw_ex
  have hne0 : u ≠ 0 := by intro h; subst h; norm_num [f] at hfu
  have hne1 : u ≠ 1 / 10 := by intro h; subst h; norm_num [f] at hfu
  have hne3 : v ≠ 1 / 3 := by intro h; subst h; norm_num [f] at hfv
  have huv : u < v := by
    have : u < 1 / 10 := lt_of_le_of_ne hu1 hne1
    linarith
  have hvw : v < w := by
    have : v < 1 / 3 := lt_of_le_of_ne hv1 hne3
    linarith
  have hu_pos : 0 < u := lt_of_le_of_ne hu0 hne0.symm
  have hvu_ne : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
  have hwu_ne : w - u ≠ 0 := sub_ne_zero.mpr (huv.trans hvw).ne'
  have hwv_ne : w - v ≠ 0 := sub_ne_zero.mpr hvw.ne'
  have eq1 : 105 * (v ^ 2 + v * u + u ^ 2) - 105 * (v + u) + 21 = 0 := by
    apply mul_left_cancel₀ hvu_ne
    have : (v - u) * (105 * (v ^ 2 + v * u + u ^ 2) - 105 * (v + u) + 21) = f v - f u := by
      dsimp [f]; ring
    rw [this, hfv, hfu]; ring
  have eq2 : 105 * (w ^ 2 + w * u + u ^ 2) - 105 * (w + u) + 21 = 0 := by
    apply mul_left_cancel₀ hwu_ne
    have : (w - u) * (105 * (w ^ 2 + w * u + u ^ 2) - 105 * (w + u) + 21) = f w - f u := by
      dsimp [f]; ring
    rw [this, hfw, hfu]; ring
  have hsum : u + v + w = 1 := by
    have hdiff : (w - v) * (105 * (u + v + w - 1)) = 0 := by
      have : (w - v) * (105 * (u + v + w - 1)) =
        (105 * (w ^ 2 + w * u + u ^ 2) - 105 * (w + u) + 21) -
        (105 * (v ^ 2 + v * u + u ^ 2) - 105 * (v + u) + 21) := by ring
      rw [this, eq1, eq2]; ring
    have h0 := (mul_eq_zero.mp hdiff).resolve_left hwv_ne
    linarith
  have hpair : u * v + v * w + w * u = 1 / 5 := by
    have hid : 105 * (u * v + v * w + w * u - 1 / 5) =
        105 * (u + v) * (u + v + w - 1) -
        (105 * (v ^ 2 + v * u + u ^ 2) - 105 * (v + u) + 21) := by ring
    rw [hsum, eq1] at hid
    linarith
  have hprod : u * v * w = 1 / 105 := by
    have hid2 : 105 * (u * v * w) - 1 =
        f u - 105 * u ^ 2 * (u + v + w - 1) + 105 * u * (u * v + v * w + w * u - 1 / 5) := by
      dsimp [f]; ring
    rw [hfu, hsum, hpair] at hid2
    linarith
  exact ⟨u, v, w, hu_pos, huv, hvw, hsum, hpair, hprod⟩

private def mcLarenVec (a b c : ℝ) (i : Fin 24) : ℝ × ℝ × ℝ :=
  match i.val with
  | 0  => ( a,  b,  c)
  | 1  => ( a, -b, -c)
  | 2  => (-a,  b, -c)
  | 3  => (-a, -b,  c)
  | 4  => ( b,  c,  a)
  | 5  => ( b, -c, -a)
  | 6  => (-b,  c, -a)
  | 7  => (-b, -c,  a)
  | 8  => ( c,  a,  b)
  | 9  => ( c, -a, -b)
  | 10 => (-c,  a, -b)
  | 11 => (-c, -a,  b)
  | 12 => (-a,  c,  b)
  | 13 => ( a, -c,  b)
  | 14 => ( a,  c, -b)
  | 15 => (-a, -c, -b)
  | 16 => (-c,  b,  a)
  | 17 => ( c, -b,  a)
  | 18 => ( c,  b, -a)
  | 19 => (-c, -b, -a)
  | 20 => (-b,  a,  c)
  | 21 => ( b, -a,  c)
  | 22 => ( b,  a, -c)
  | _  => (-b, -a, -c)

private lemma mcLarenVec_norm {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) (i : Fin 24) :
    (mcLarenVec a b c i).1 ^ 2 + (mcLarenVec a b c i).2.1 ^ 2 +
      (mcLarenVec a b c i).2.2 ^ 2 = 1 := by
  fin_cases i <;> simp [mcLarenVec] <;> linarith

private def mcLarenPt (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) (i : Fin 24) : S2 :=
  pt (mcLarenVec a b c i).1 (mcLarenVec a b c i).2.1 (mcLarenVec a b c i).2.2
    (mcLarenVec_norm h i)

set_option maxHeartbeats 2500000 in
private lemma mcLarenPt_injective {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : Function.Injective (mcLarenPt a b c h) := by
  intro i j hij
  have h1 : (mcLarenVec a b c i).1 = (mcLarenVec a b c j).1 := congrArg (coord 0) hij
  have h2 : (mcLarenVec a b c i).2.1 = (mcLarenVec a b c j).2.1 := congrArg (coord 1) hij
  have h3 : (mcLarenVec a b c i).2.2 = (mcLarenVec a b c j).2.2 := congrArg (coord 2) hij
  fin_cases i <;> fin_cases j <;> simp [mcLarenVec] at h1 h2 h3 ⊢ <;> linarith

private lemma sign_even_block (x y z : ℝ) (p q r : ℕ) :
    x ^ p * y ^ q * z ^ r + x ^ p * (-y) ^ q * (-z) ^ r +
    (-x) ^ p * y ^ q * (-z) ^ r + (-x) ^ p * (-y) ^ q * z ^ r =
    x ^ p * y ^ q * z ^ r * (1 + (-1 : ℝ) ^ (q + r) + (-1 : ℝ) ^ (p + r) + (-1 : ℝ) ^ (p + q)) := by
  have hx : (-x) ^ p = (-1 : ℝ) ^ p * x ^ p := by rw [neg_eq_neg_one_mul, mul_pow]
  have hy : (-y) ^ q = (-1 : ℝ) ^ q * y ^ q := by rw [neg_eq_neg_one_mul, mul_pow]
  have hz : (-z) ^ r = (-1 : ℝ) ^ r * z ^ r := by rw [neg_eq_neg_one_mul, mul_pow]
  rw [hx, hy, hz, pow_add, pow_add, pow_add]
  ring

private lemma sign_odd_block (x y z : ℝ) (p q r : ℕ) :
    (-x) ^ p * y ^ q * z ^ r + x ^ p * (-y) ^ q * z ^ r +
    x ^ p * y ^ q * (-z) ^ r + (-x) ^ p * (-y) ^ q * (-z) ^ r =
    x ^ p * y ^ q * z ^ r * ((-1 : ℝ) ^ p + (-1 : ℝ) ^ q + (-1 : ℝ) ^ r + (-1 : ℝ) ^ (p + q + r)) := by
  have hx : (-x) ^ p = (-1 : ℝ) ^ p * x ^ p := by rw [neg_eq_neg_one_mul, mul_pow]
  have hy : (-y) ^ q = (-1 : ℝ) ^ q * y ^ q := by rw [neg_eq_neg_one_mul, mul_pow]
  have hz : (-z) ^ r = (-1 : ℝ) ^ r * z ^ r := by rw [neg_eq_neg_one_mul, mul_pow]
  rw [hx, hy, hz, pow_add, pow_add]
  ring

private lemma fin24_sum (f : Fin 24 → ℝ) :
    ∑ i : Fin 24, f i =
    (f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩) +
    (f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩) +
    (f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩) +
    (f ⟨12, by decide⟩ + f ⟨13, by decide⟩ + f ⟨14, by decide⟩ + f ⟨15, by decide⟩) +
    (f ⟨16, by decide⟩ + f ⟨17, by decide⟩ + f ⟨18, by decide⟩ + f ⟨19, by decide⟩) +
    (f ⟨20, by decide⟩ + f ⟨21, by decide⟩ + f ⟨22, by decide⟩ + f ⟨23, by decide⟩) := by
  have hu : (Finset.univ : Finset (Fin 24)) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
       ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩,
       ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩,
       ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩,
       ⟨20, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩} := by
    decide
  rw [hu]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.mk.injEq, Nat.reduceEqDiff, or_self, not_false_eq_true]
  ring

private lemma mcLaren_sum_mon {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) (p q r : ℕ) :
    ∑ i : Fin 24, mon p q r (mcLarenPt a b c h i) =
    (a ^ p * b ^ q * c ^ r + b ^ p * c ^ q * a ^ r + c ^ p * a ^ q * b ^ r) *
      (1 + (-1 : ℝ) ^ (q + r) + (-1 : ℝ) ^ (p + r) + (-1 : ℝ) ^ (p + q)) +
    (a ^ p * c ^ q * b ^ r + c ^ p * b ^ q * a ^ r + b ^ p * a ^ q * c ^ r) *
      ((-1 : ℝ) ^ p + (-1 : ℝ) ^ q + (-1 : ℝ) ^ r + (-1 : ℝ) ^ (p + q + r)) := by
  rw [fin24_sum]
  simp only [mon, mcLarenPt, mcLarenVec, coord, pt, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [sign_even_block a b c p q r, sign_even_block b c a p q r, sign_even_block c a b p q r,
    sign_odd_block a c b p q r, sign_odd_block c b a p q r, sign_odd_block b a c p q r]
  ring

private lemma exists_design_24 : ∃ X : Finset S2, X.card = 24 ∧ IsDesign 7 X := by
  classical
  obtain ⟨u, v, w, hu, huv, hvw, h1, h2, h3⟩ := exists_mclaren_roots
  let a := Real.sqrt u
  let b := Real.sqrt v
  let c := Real.sqrt w
  have ha2 : a ^ 2 = u := Real.sq_sqrt hu.le
  have hb2 : b ^ 2 = v := Real.sq_sqrt (hu.trans huv).le
  have hc2 : c ^ 2 = w := Real.sq_sqrt ((hu.trans huv).trans hvw).le
  have hnorm : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by linarith
  have ha : 0 < a := Real.sqrt_pos.mpr hu
  have hab : a < b := Real.sqrt_lt_sqrt hu.le huv
  have hbc : b < c := Real.sqrt_lt_sqrt (hu.trans huv).le hvw
  let X : Finset S2 := Finset.univ.image (mcLarenPt a b c hnorm)
  have hinj := mcLarenPt_injective ha hab hbc hnorm
  have hcard : X.card = 24 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨X, hcard, designOf7 X ?_⟩
  intro p q r hpqr
  rw [hcard, Finset.sum_image (fun i _ j _ hij => hinj hij), mcLaren_sum_mon]
  by_cases ho : p % 2 = 1 ∨ q % 2 = 1 ∨ r % 2 = 1
  · rw [moment7, if_pos ho]
    by_cases hall : p % 2 = 1 ∧ q % 2 = 1 ∧ r % 2 = 1
    · have hp1 : (-1 : ℝ) ^ p = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hall.1)
      have hq1 : (-1 : ℝ) ^ q = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hall.2.1)
      have hr1 : (-1 : ℝ) ^ r = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hall.2.2)
      have hqr : (-1 : ℝ) ^ (q + r) = 1 := Even.neg_one_pow (Nat.even_iff.mpr (by omega))
      have hpr : (-1 : ℝ) ^ (p + r) = 1 := Even.neg_one_pow (Nat.even_iff.mpr (by omega))
      have hpq : (-1 : ℝ) ^ (p + q) = 1 := Even.neg_one_pow (Nat.even_iff.mpr (by omega))
      have hpqr1 : (-1 : ℝ) ^ (p + q + r) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
      rw [hp1, hq1, hr1, hqr, hpr, hpq, hpqr1]
      have heq : p = q ∨ q = r ∨ p = r := by omega
      rcases heq with rfl | rfl | rfl <;> ring
    · have hpow (n : ℕ) : (-1 : ℝ) ^ n = if n % 2 = 1 then -1 else 1 := by
        split_ifs with hn
        · exact Odd.neg_one_pow (Nat.odd_iff.mpr hn)
        · exact Even.neg_one_pow (Nat.even_iff.mpr (by omega))
      rw [pow_add, pow_add, pow_add, pow_add, pow_add, hpow p, hpow q, hpow r]
      have hcase : (p % 2 = 1 ∧ q % 2 = 0 ∧ r % 2 = 0) ∨
          (p % 2 = 0 ∧ q % 2 = 1 ∧ r % 2 = 0) ∨
          (p % 2 = 0 ∧ q % 2 = 0 ∧ r % 2 = 1) ∨
          (p % 2 = 1 ∧ q % 2 = 1 ∧ r % 2 = 0) ∨
          (p % 2 = 1 ∧ q % 2 = 0 ∧ r % 2 = 1) ∨
          (p % 2 = 0 ∧ q % 2 = 1 ∧ r % 2 = 1) := by omega
      rcases hcase with ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩ |
        ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩ <;>
        rw [hp, hq, hr] <;> norm_num
  · rw [moment7, if_neg ho]
    push_neg at ho
    have hp : p = 0 ∨ p = 2 ∨ p = 4 ∨ p = 6 := by omega
    have hq : q = 0 ∨ q = 2 ∨ q = 4 ∨ q = 6 := by omega
    have hr : r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6 := by omega
    have hsq : u ^ 2 + v ^ 2 + w ^ 2 = 3 / 5 := by
      have hid : u ^ 2 + v ^ 2 + w ^ 2 = (u + v + w) ^ 2 - 2 * (u * v + v * w + w * u) := by ring
      rw [h1, h2] at hid; linarith
    have hcb : u ^ 3 + v ^ 3 + w ^ 3 = 3 / 7 := by
      have hid : u ^ 3 + v ^ 3 + w ^ 3 =
          (u + v + w) * (u ^ 2 + v ^ 2 + w ^ 2 - (u * v + v * w + w * u)) + 3 * (u * v * w) := by
        ring
      rw [h1, h2, h3, hsq] at hid; linarith
    have h42 : u ^ 2 * v + u * v ^ 2 + v ^ 2 * w + v * w ^ 2 + w ^ 2 * u + w * u ^ 2 = 6 / 35 := by
      have hid : u ^ 2 * v + u * v ^ 2 + v ^ 2 * w + v * w ^ 2 + w ^ 2 * u + w * u ^ 2 =
          (u + v + w) * (u * v + v * w + w * u) - 3 * (u * v * w) := by ring
      rw [h1, h2, h3] at hid; linarith
    have ha4 : a ^ 4 = u ^ 2 := by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha2]
    have hb4 : b ^ 4 = v ^ 2 := by rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, hb2]
    have hc4 : c ^ 4 = w ^ 2 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]
    have ha6 : a ^ 6 = u ^ 3 := by rw [show a ^ 6 = (a ^ 2) ^ 3 by ring, ha2]
    have hb6 : b ^ 6 = v ^ 3 := by rw [show b ^ 6 = (b ^ 2) ^ 3 by ring, hb2]
    have hc6 : c ^ 6 = w ^ 3 := by rw [show c ^ 6 = (c ^ 2) ^ 3 by ring, hc2]
    rcases hp with rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl | rfl
    all_goals try omega
    all_goals
      simp only [ha2, hb2, hc2, ha4, hb4, hc4, ha6, hb6, hc6]
      norm_num
      try linarith

-- ============================================================
-- Section 3: Householder & rotation to compute dot-product moments
-- ============================================================

private def householder (x : S2) : V ≃ₗᵢ[ℝ] V :=
  if hx : (x : V) = WithLp.toLp 2 ![1, 0, 0] then LinearIsometryEquiv.refl ℝ V
  else
    let e0 : V := WithLp.toLp 2 ![1, 0, 0]
    let v : V := (x : V) - e0
    let nv : ℝ := ‖v‖ ^ 2
    have hnv_pos : 0 < nv := by
      have hv0 : v ≠ 0 := sub_ne_zero.mpr hx
      exact sq_pos_of_pos (norm_pos_iff.mpr hv0)
    have hnv_ne : nv ≠ 0 := hnv_pos.ne'
    let T : V →ₗ[ℝ] V :=
      { toFun := fun w => w - ((2 * @inner ℝ V _ w v) / nv) • v
        map_add' := fun w1 w2 => by
          rw [inner_add_left]
          have : (2 * (@inner ℝ V _ w1 v + @inner ℝ V _ w2 v)) / nv =
              (2 * @inner ℝ V _ w1 v) / nv + (2 * @inner ℝ V _ w2 v) / nv := by ring
          rw [this, add_smul]
          abel
        map_smul' := fun r w => by
          rw [inner_smul_left]
          simp only [conj_trivial, RingHom.id_apply, smul_sub, smul_smul]
          congr 2
          ring }
    have hinv : ∀ w, T (T w) = w := fun w => by
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      have h1 : (2 * (@inner ℝ V _ w v - 2 * @inner ℝ V _ w v / nv * nv)) / nv =
          -(2 * @inner ℝ V _ w v / nv) := by
        field_simp [hnv_ne]; ring
      rw [h1, neg_smul, sub_neg_eq_add, sub_add_cancel]
    { toLinearEquiv := LinearEquiv.ofLinearMap T T (LinearMap.ext hinv) (LinearMap.ext hinv)
      norm_map' := fun w => by
        change ‖T w‖ = ‖w‖
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right]
        have : 2 * ((2 * @inner ℝ V _ w v / nv) * @inner ℝ V _ w v) =
            (2 * @inner ℝ V _ w v / nv) ^ 2 * nv := by
          field_simp [hnv_ne]
        linarith }

private lemma householder_e0 (x : S2) :
    householder x (WithLp.toLp 2 ![1, 0, 0]) = (x : V) := by
  unfold householder
  split_ifs with hx
  · exact hx.symm
  · set e0 : V := WithLp.toLp 2 ![1, 0, 0]
    set v : V := (x : V) - e0
    have he0_norm : ‖e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [e0, Fin.sum_univ_three]
    have hx_norm : ‖(x : V)‖ ^ 2 = 1 := by
      have : ‖(x : V)‖ = 1 := by simp [Metric.mem_sphere, dist_zero_right]
      rw [this]; norm_num
    have hv_ne : ‖v‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))).ne'
    have hdot : 2 * @inner ℝ V _ e0 v = -‖v‖ ^ 2 := by
      have h1 : ‖v‖ ^ 2 = ‖(x : V)‖ ^ 2 - 2 * @inner ℝ V _ (x : V) e0 + ‖e0‖ ^ 2 :=
        norm_sub_sq_real (x : V) e0
      have h2 : @inner ℝ V _ e0 v = @inner ℝ V _ e0 (x : V) - ‖e0‖ ^ 2 := by
        rw [show v = (x : V) - e0 from rfl, inner_sub_right, real_inner_self_eq_norm_sq]
      rw [real_inner_comm (x : V) e0] at h2
      linarith
    change e0 - ((2 * @inner ℝ V _ e0 v) / ‖v‖ ^ 2) • v = (x : V)
    rw [hdot, neg_div, div_self hv_ne, neg_one_smul, sub_neg_eq_add]
    exact add_sub_cancel e0 (x : V)

private lemma coord_zero_householder (x z : S2) :
    dot x (act (householder x) z) = coord 0 z := by
  rw [dot_eq_inner]
  change @inner ℝ V _ (x : V) (householder x (z : V)) = coord 0 z
  rw [← householder_e0 x, (householder x).inner_map_map]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [coord, dotProduct, Fin.sum_univ_three]

private def rot12 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : V ≃ₗᵢ[ℝ] V where
  toFun x := WithLp.toLp 2 ![x 0, c * x 1 - s * x 2, s * x 1 + c * x 2]
  invFun x := WithLp.toLp 2 ![x 0, c * x 1 + s * x 2, -s * x 1 + c * x 2]
  left_inv x := by
    ext j; fin_cases j
    · simp
    · simp only [Fin.mk_one, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have : c * (c * x 1 - s * x 2) + s * (s * x 1 + c * x 2) = (c ^ 2 + s ^ 2) * x 1 := by ring
      rw [this, hcs]; ring
    · simp only [Fin.reduceFinMk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have : -s * (c * x 1 - s * x 2) + c * (s * x 1 + c * x 2) = (c ^ 2 + s ^ 2) * x 2 := by ring
      rw [this, hcs]; ring
  right_inv x := by
    ext j; fin_cases j
    · simp
    · simp only [Fin.mk_one, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have : c * (c * x 1 + s * x 2) - s * (-s * x 1 + c * x 2) = (c ^ 2 + s ^ 2) * x 1 := by ring
      rw [this, hcs]; ring
    · simp only [Fin.reduceFinMk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have : s * (c * x 1 + s * x 2) + c * (-s * x 1 + c * x 2) = (c ^ 2 + s ^ 2) * x 2 := by ring
      rw [this, hcs]; ring
  map_add' x y := by
    ext j; fin_cases j <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  map_smul' r x := by
    ext j; fin_cases j <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  norm_map' x := by
    change ‖WithLp.toLp 2 ![x 0, c * x 1 - s * x 2, s * x 1 + c * x 2]‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_three, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have : x 0 ^ 2 + (c * x 1 - s * x 2) ^ 2 + (s * x 1 + c * x 2) ^ 2 =
        x 0 ^ 2 + (c ^ 2 + s ^ 2) * (x 1 ^ 2 + x 2 ^ 2) := by ring
    rw [this, hcs]; ring

private lemma exists_rotPair (x y : S2) :
    ∃ (e : V ≃ₗᵢ[ℝ] V) (s : ℝ),
      dot x y ^ 2 + s ^ 2 = 1 ∧
      (∀ z : S2, dot x (act e z) = coord 0 z) ∧
      (∀ z : S2, dot y (act e z) = dot x y * coord 0 z + s * coord 1 z) := by
  let H := householder x
  let y' : S2 := act H.symm y
  have hy'0 : coord 0 y' = dot x y := by
    have h := coord_zero_householder x y'
    have hact : act H y' = y := by
      ext i; simp [act, y', H]
    rw [hact] at h
    exact h.symm
  let r : ℝ := Real.sqrt (coord 1 y' ^ 2 + coord 2 y' ^ 2)
  have hr2 : r ^ 2 = coord 1 y' ^ 2 + coord 2 y' ^ 2 := Real.sq_sqrt (by positivity)
  have htr : dot x y ^ 2 + r ^ 2 = 1 := by
    have hu := unitSq y'
    rw [hy'0] at hu
    linarith
  by_cases hr0 : r = 0
  · refine ⟨H, 0, by rw [hr0] at htr; exact htr, coord_zero_householder x, fun z => ?_⟩
    have hy12 : coord 1 y' = 0 ∧ coord 2 y' = 0 := by
      have : coord 1 y' ^ 2 + coord 2 y' ^ 2 = 0 := by rw [← hr2, hr0]; norm_num
      constructor <;> nlinarith
    rw [dot_eq_inner]
    change @inner ℝ V _ (y : V) (H (z : V)) = _
    have hy_eq : (y : V) = H (y' : V) := by simp [y', act, H]
    rw [hy_eq, H.inner_map_map, ← dot_eq_inner]
    simp [dot, hy'0, hy12.1, hy12.2]
  · let c := coord 1 y' / r
    let s := coord 2 y' / r
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp [c, s]; field_simp [hr0]; linarith
    let R := rot12 c s hcs
    let e := R.trans H
    refine ⟨e, r, htr, fun z => ?_, fun z => ?_⟩
    · have h1 := coord_zero_householder x (act R z)
      simpa [e, act, R, rot12, coord] using h1
    · rw [dot_eq_inner]
      change @inner ℝ V _ (y : V) (H (R (z : V))) = _
      have hy_eq : (y : V) = H (y' : V) := by simp [y', act, H]
      rw [hy_eq, H.inner_map_map]
      change @inner ℝ V _ (y' : V) ((act R z : S2) : V) = _
      rw [← dot_eq_inner]
      have hc1 : coord 1 y' = c * r := by dsimp [c]; field_simp [hr0]
      have hs1 : coord 2 y' = s * r := by dsimp [s]; field_simp [hr0]
      change coord 0 y' * coord 0 (act R z) + coord 1 y' * coord 1 (act R z) +
          coord 2 y' * coord 2 (act R z) = _
      rw [hy'0, hc1, hs1]
      simp only [act, R, rot12, coord, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have : dot x y * (z : V).ofLp 0 + c * r * (c * (z : V).ofLp 1 - s * (z : V).ofLp 2) +
          s * r * (s * (z : V).ofLp 1 + c * (z : V).ofLp 2) =
          dot x y * (z : V).ofLp 0 + (c ^ 2 + s ^ 2) * r * (z : V).ofLp 1 := by ring
      rw [this, hcs]; ring

private lemma avg_dot_pow (x : S2) (k : ℕ) (hk : k ≤ 7) :
    avg (fun z => dot x z ^ k) = if k % 2 = 1 then 0 else 1 / ((k : ℝ) + 1) := by
  have h := symmAvg (fun z => dot x z ^ k) (by unfold dot coord; fun_prop) (householder x)
  rw [← h]
  simp_rw [coord_zero_householder]
  have hm : (fun z : S2 => coord 0 z ^ k) = mon k 0 0 := by
    ext z; simp [mon]
  rw [hm, mom7 k 0 0 (by omega)]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [moment7]

private def dotP (x : S2) : P :=
  C (coord 0 x) * X 0 + C (coord 1 x) * X 1 + C (coord 2 x) * X 2

private lemma dotP_deg (x : S2) : (dotP x).totalDegree ≤ 1 := by
  unfold dotP
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_ <;>
    exact (totalDegree_mul _ _).trans (by simp)

private lemma design_dot_pow {D : Finset S2} (hD : IsDesign 7 D) (x : S2) (k : ℕ) (hk : k ≤ 7) :
    (D.card : ℝ)⁻¹ * ∑ y ∈ D, dot x y ^ k = if k % 2 = 1 then 0 else 1 / ((k : ℝ) + 1) := by
  have hdeg : (dotP x ^ k).totalDegree ≤ 7 := by
    calc (dotP x ^ k).totalDegree ≤ k * (dotP x).totalDegree := totalDegree_pow _ _
      _ ≤ k * 1 := Nat.mul_le_mul_left k (dotP_deg x)
      _ ≤ 7 := by omega
  have hd := hD (dotP x ^ k) hdeg
  have hev : ∀ y, ev (dotP x ^ k) y = dot x y ^ k := fun y => by
    simp [ev, dotP, dot, coord]
  simp_rw [hev] at hd
  rw [hd]
  exact avg_dot_pow x k hk

-- ============================================================
-- Section 4: Lower bound N ≥ 20 and N ≠ 20
-- ============================================================

private def R (t : ℝ) : ℝ := 35 * t ^ 3 - 15 * t
private def g (t : ℝ) : ℝ := R t ^ 2 * (1 + t) / 2

private lemma g_nonneg {t : ℝ} (ht : -1 ≤ t) : 0 ≤ g t := by
  unfold g
  have : 0 ≤ 1 + t := by linarith
  positivity

private lemma g_one : g 1 = 400 := by
  unfold g R; norm_num

private lemma design_nonempty {D : Finset S2} (hD : IsDesign 7 D) : D.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have h0 := hD 1 (by simp)
  rw [hemp] at h0
  simp only [Finset.card_empty, Nat.cast_zero, inv_zero, Finset.sum_empty, mul_zero] at h0
  have hav : (σ Set.univ).toReal⁻¹ * ∫ x, ev 1 x ∂σ = 1 := by
    have : (fun x : S2 => ev 1 x) = fun _ => 1 := by ext x; simp [ev]
    rw [this]; exact avgConst 1
  linarith

private lemma g_sum_erase {D : Finset S2} (hD : IsDesign 7 D) {x : S2} (hx : x ∈ D) :
    ∑ y ∈ D.erase x, g (dot x y) = 20 * ((D.card : ℝ) - 20) := by
  have hne : (D.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨x, hx⟩).ne'
  have hm : ∀ (k : ℕ), k ≤ 7 → ∑ y ∈ D, dot x y ^ k =
      (D.card : ℝ) * (if k % 2 = 1 then 0 else 1 / ((k : ℝ) + 1)) := fun k hk => by
    have h := design_dot_pow hD x k hk
    exact (inv_mul_eq_iff_eq_mul₀ hne).mp h
  have hsum_all : ∑ y ∈ D, g (dot x y) = 20 * (D.card : ℝ) := by
    have hexp : ∀ y : S2, g (dot x y) =
        (1225 / 2 : ℝ) * dot x y ^ 7 + (1225 / 2 : ℝ) * dot x y ^ 6 +
        (-525 : ℝ) * dot x y ^ 5 + (-525 : ℝ) * dot x y ^ 4 +
        (225 / 2 : ℝ) * dot x y ^ 3 + (225 / 2 : ℝ) * dot x y ^ 2 := fun y => by
      unfold g R; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hm 7 (by decide), hm 6 (by decide), hm 5 (by decide),
      hm 4 (by decide), hm 3 (by decide), hm 2 (by decide)]
    norm_num
    ring
  have hsplit := Finset.add_sum_erase D (fun y => g (dot x y)) hx
  rw [dot_self, g_one] at hsplit
  linarith

private lemma card_ge_20 {D : Finset S2} (hD : IsDesign 7 D) : 20 ≤ D.card := by
  obtain ⟨x, hx⟩ := design_nonempty hD
  have hs := g_sum_erase hD hx
  have hnn : 0 ≤ ∑ y ∈ D.erase x, g (dot x y) :=
    Finset.sum_nonneg fun y _ => g_nonneg (dot_ge_neg_one x y)
  have h20 : (20 : ℝ) ≤ (D.card : ℝ) := by linarith
  exact_mod_cast h20

private lemma card_ne_20 {D : Finset S2} (hD : IsDesign 7 D) : D.card ≠ 20 := by
  intro hcard
  obtain ⟨x, hx⟩ := design_nonempty hD
  have hs := g_sum_erase hD hx
  rw [hcard] at hs
  norm_num at hs
  have hzero : ∀ y ∈ D.erase x, g (dot x y) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => g_nonneg (dot_ge_neg_one x y))).mp hs
  let S1 := (D.erase x).filter (fun y => dot x y ^ 2 = 1)
  let S2f := (D.erase x).filter (fun y => dot x y ^ 2 = 3 / 7)
  have hsum2 : ∑ y ∈ D.erase x, dot x y ^ 2 = (S1.card : ℝ) + (3 / 7 : ℝ) * (S2f.card : ℝ) := by
    have hpart : ∀ y ∈ D.erase x, dot x y ^ 2 =
        (if dot x y ^ 2 = 1 then (1 : ℝ) else 0) +
        (if dot x y ^ 2 = 3 / 7 then (3 / 7 : ℝ) else 0) := by
      intro y hy
      have hgy := hzero y hy
      unfold g R at hgy
      have hfac : (1 + dot x y = 0) ∨ (dot x y = 0) ∨ (7 * dot x y ^ 2 = 3) := by
        have h1 : (35 * dot x y ^ 3 - 15 * dot x y) ^ 2 * (1 + dot x y) = 0 := by linarith
        rcases mul_eq_zero.mp h1 with hR | h1p
        · have hR0 : 5 * dot x y * (7 * dot x y ^ 2 - 3) = 0 := by
            have := sq_eq_zero_iff.mp hR; linarith
          rcases mul_eq_zero.mp hR0 with h5 | h7
          · exact Or.inr (Or.inl (by linarith))
          · exact Or.inr (Or.inr (by linarith))
        · exact Or.inl h1p
      rcases hfac with hm1 | hz | h37
      · have hd1 : dot x y ^ 2 = 1 := by
          have : dot x y = -1 := by linarith
          rw [this]; norm_num
        rw [hd1]; norm_num
      · rw [hz]; norm_num
      · have hd37 : dot x y ^ 2 = 3 / 7 := by linarith
        rw [hd37]; norm_num
    rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    dsimp [S1, S2f]
    ring
  have hdeg2 := design_dot_pow hD x 2 (by decide)
  rw [hcard] at hdeg2
  norm_num at hdeg2
  have hsplit := Finset.add_sum_erase D (fun y => dot x y ^ 2) hx
  rw [dot_self] at hsplit
  have htot : (S1.card : ℝ) + (3 / 7 : ℝ) * (S2f.card : ℝ) + 1 = 20 / 3 := by linarith
  have hint : 21 * S1.card + 9 * S2f.card + 21 = 140 := by
    have hr : ((21 * S1.card + 9 * S2f.card + 21 : ℕ) : ℝ) = (140 : ℝ) := by
      push_cast; linarith
    exact_mod_cast hr
  omega

-- ============================================================
-- Section 5: Spinor lift and rank-20 Hermitian projection K^2 = K
-- ============================================================

private def spinor (x : S2) : ℂ × ℂ :=
  if coord 2 x = -1 then (0, 1)
  else
    let s : ℝ := Real.sqrt ((1 + coord 2 x) / 2)
    ((s : ℂ), (⟨coord 0 x, coord 1 x⟩ : ℂ) / (2 * (s : ℂ)))

private lemma spinor_outer (x : S2) :
    (spinor x).1 * star (spinor x).1 = (((1 + coord 2 x) / 2 : ℝ) : ℂ) ∧
    (spinor x).2 * star (spinor x).2 = (((1 - coord 2 x) / 2 : ℝ) : ℂ) ∧
    (spinor x).1 * star (spinor x).2 = ⟨coord 0 x / 2, -coord 1 x / 2⟩ ∧
    (spinor x).2 * star (spinor x).1 = ⟨coord 0 x / 2, coord 1 x / 2⟩ := by
  have hu := unitSq x
  have hge : -1 ≤ coord 2 x := by nlinarith
  unfold spinor
  split_ifs with hz
  · have hx0 : coord 0 x = 0 := by nlinarith
    have hx1 : coord 1 x = 0 := by nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Complex.ext <;> simp [hz, hx0, hx1]
  · have hpos : 0 < (1 + coord 2 x) / 2 := by
      have : -1 < coord 2 x := lt_of_le_of_ne hge (Ne.symm hz)
      linarith
    set s : ℝ := Real.sqrt ((1 + coord 2 x) / 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hs2 : s ^ 2 = (1 + coord 2 x) / 2 := Real.sq_sqrt hpos.le
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
      nlinarith
    · dsimp only
      rw [Complex.star_def, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_ofNat]
      have hnum : (⟨coord 0 x, coord 1 x⟩ : ℂ) * (starRingEnd ℂ ⟨coord 0 x, coord 1 x⟩) =
          (((coord 0 x ^ 2 + coord 1 x ^ 2 : ℝ) : ℂ)) := by
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
          ring
        · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
          ring
      rw [div_mul_div_comm, hnum]
      have hden : (2 * (s : ℂ) * (2 * (s : ℂ))) = (((4 * s ^ 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [hden, ← Complex.ofReal_div]
      congr 1
      have h4s : 4 * s ^ 2 ≠ 0 := by positivity
      field_simp [h4s]
      nlinarith
    · dsimp only
      rw [Complex.star_def, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_ofNat]
      have : (s : ℂ) * ((starRingEnd ℂ ⟨coord 0 x, coord 1 x⟩) / (2 * (s : ℂ))) =
          (starRingEnd ℂ ⟨coord 0 x, coord 1 x⟩) / 2 := by
        field_simp [hs_ne]
      rw [this]
      apply Complex.ext <;> simp <;> ring
    · dsimp only
      rw [Complex.star_def, Complex.conj_ofReal]
      have : (⟨coord 0 x, coord 1 x⟩ : ℂ) / (2 * (s : ℂ)) * (s : ℂ) =
          (⟨coord 0 x, coord 1 x⟩ : ℂ) / 2 := by
        field_simp [hs_ne]
      rw [this]
      apply Complex.ext <;> simp

private def sdot (x y : S2) : ℂ :=
  star (spinor x).1 * (spinor y).1 + star (spinor x).2 * (spinor y).2

private lemma sdot_self (x : S2) : sdot x x = 1 := by
  have ⟨h00, h11, _, _⟩ := spinor_outer x
  unfold sdot
  rw [mul_comm (star (spinor x).1), mul_comm (star (spinor x).2), h00, h11]
  push_cast
  ring

private lemma star_sdot (x y : S2) : star (sdot x y) = sdot y x := by
  unfold sdot
  simp [mul_comm]

private lemma sdot_mul_sdot (x z y : S2) :
    sdot x z * sdot z y =
    (1 / 2 : ℂ) * sdot x y +
    ((1 / 2 : ℂ) * (star (spinor x).1 * (spinor y).2 + star (spinor x).2 * (spinor y).1)) *
      (coord 0 z : ℂ) +
    ((1 / 2 : ℂ) * (-Complex.I * (star (spinor x).1 * (spinor y).2) +
      Complex.I * (star (spinor x).2 * (spinor y).1))) * (coord 1 z : ℂ) +
    ((1 / 2 : ℂ) * (star (spinor x).1 * (spinor y).1 - star (spinor x).2 * (spinor y).2)) *
      (coord 2 z : ℂ) := by
  have ⟨h00, h11, h01, h10⟩ := spinor_outer z
  have h01' : (spinor z).1 * star (spinor z).2 =
      (1 / 2 : ℂ) * (coord 0 z : ℂ) - (1 / 2 : ℂ) * Complex.I * (coord 1 z : ℂ) := by
    rw [h01]; apply Complex.ext <;> simp <;> ring
  have h10' : (spinor z).2 * star (spinor z).1 =
      (1 / 2 : ℂ) * (coord 0 z : ℂ) + (1 / 2 : ℂ) * Complex.I * (coord 1 z : ℂ) := by
    rw [h10]; apply Complex.ext <;> simp <;> ring
  have hexp : sdot x z * sdot z y =
      star (spinor x).1 * (spinor y).1 * ((spinor z).1 * star (spinor z).1) +
      star (spinor x).2 * (spinor y).2 * ((spinor z).2 * star (spinor z).2) +
      star (spinor x).1 * (spinor y).2 * ((spinor z).1 * star (spinor z).2) +
      star (spinor x).2 * (spinor y).1 * ((spinor z).2 * star (spinor z).1) := by
    unfold sdot; ring
  rw [hexp, h00, h11, h01', h10']
  unfold sdot
  push_cast
  ring

private lemma sdot_norm_sq (x y : S2) :
    sdot x y * sdot y x = (((1 + dot x y) / 2 : ℝ) : ℂ) := by
  have h := sdot_mul_sdot x y x
  rw [sdot_self] at h
  have ⟨h00, h11, h01, h10⟩ := spinor_outer x
  have h01' : star (spinor x).1 * (spinor x).2 = ⟨coord 0 x / 2, coord 1 x / 2⟩ := by
    rw [mul_comm]; exact h10
  have h10' : star (spinor x).2 * (spinor x).1 = ⟨coord 0 x / 2, -coord 1 x / 2⟩ := by
    rw [mul_comm]; exact h01
  rw [mul_comm (star (spinor x).1) (spinor x).1, mul_comm (star (spinor x).2) (spinor x).2,
    h00, h11, h01', h10'] at h
  rw [h]
  apply Complex.ext
  · simp [dot]; ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.sub_re,
      Complex.add_re, Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
      Complex.one_im, Complex.one_re, Complex.neg_im, Complex.neg_re,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring

private lemma avg_R_mul_R (x y : S2) :
    avg (fun z => R (dot x z) * R (dot y z)) = 2 * R (dot x y) := by
  obtain ⟨e, s, _, hex, hey⟩ := exists_rotPair x y
  have hsym := symmAvg (fun z => R (dot x z) * R (dot y z))
    (by unfold R dot coord; fun_prop) e
  rw [← hsym]
  simp_rw [hex, hey]
  set t := dot x y
  have hexp : (fun z : S2 => R (coord 0 z) * R (t * coord 0 z + s * coord 1 z)) = fun z =>
      ((1225 * t ^ 3) * mon 6 0 0 z + (3675 * t ^ 2 * s) * mon 5 1 0 z +
       (3675 * t * s ^ 2) * mon 4 2 0 z + (1225 * s ^ 3) * mon 3 3 0 z) +
      ((-525 * t - 525 * t ^ 3) * mon 4 0 0 z + (-525 * s - 1575 * t ^ 2 * s) * mon 3 1 0 z +
       (-1575 * t * s ^ 2) * mon 2 2 0 z + (-525 * s ^ 3) * mon 1 3 0 z) +
      ((225 * t) * mon 2 0 0 z + (225 * s) * mon 1 1 0 z) := by
    ext z; simp only [R, mon, pow_zero, mul_one]; ring
  rw [hexp,
    avg_add (f := fun z => ((1225 * t ^ 3) * mon 6 0 0 z + (3675 * t ^ 2 * s) * mon 5 1 0 z +
          (3675 * t * s ^ 2) * mon 4 2 0 z + (1225 * s ^ 3) * mon 3 3 0 z) +
        ((-525 * t - 525 * t ^ 3) * mon 4 0 0 z + (-525 * s - 1575 * t ^ 2 * s) * mon 3 1 0 z +
          (-1575 * t * s ^ 2) * mon 2 2 0 z + (-525 * s ^ 3) * mon 1 3 0 z))
      (g := fun z => (225 * t) * mon 2 0 0 z + (225 * s) * mon 1 1 0 z) (by fun_prop) (by fun_prop),
    avg_add (f := fun z => (1225 * t ^ 3) * mon 6 0 0 z + (3675 * t ^ 2 * s) * mon 5 1 0 z +
          (3675 * t * s ^ 2) * mon 4 2 0 z + (1225 * s ^ 3) * mon 3 3 0 z)
      (g := fun z => (-525 * t - 525 * t ^ 3) * mon 4 0 0 z +
          (-525 * s - 1575 * t ^ 2 * s) * mon 3 1 0 z +
          (-1575 * t * s ^ 2) * mon 2 2 0 z + (-525 * s ^ 3) * mon 1 3 0 z)
      (by fun_prop) (by fun_prop),
    avg_add (f := fun z => (1225 * t ^ 3) * mon 6 0 0 z + (3675 * t ^ 2 * s) * mon 5 1 0 z +
          (3675 * t * s ^ 2) * mon 4 2 0 z)
      (g := fun z => (1225 * s ^ 3) * mon 3 3 0 z) (by fun_prop) (by fun_prop),
    avg_add (f := fun z => (1225 * t ^ 3) * mon 6 0 0 z + (3675 * t ^ 2 * s) * mon 5 1 0 z)
      (g := fun z => (3675 * t * s ^ 2) * mon 4 2 0 z) (by fun_prop) (by fun_prop),
    avg_add (f := fun z => (1225 * t ^ 3) * mon 6 0 0 z)
      (g := fun z => (3675 * t ^ 2 * s) * mon 5 1 0 z) (by fun_prop) (by fun_prop),
    avg_add (f := fun z => (-525 * t - 525 * t ^ 3) * mon 4 0 0 z +
          (-525 * s - 1575 * t ^ 2 * s) * mon 3 1 0 z + (-1575 * t * s ^ 2) * mon 2 2 0 z)
      (g := fun z => (-525 * s ^ 3) * mon 1 3 0 z) (by fun_prop) (by fun_prop),
    avg_add (f := fun z => (-525 * t - 525 * t ^ 3) * mon 4 0 0 z +
          (-525 * s - 1575 * t ^ 2 * s) * mon 3 1 0 z)
      (g := fun z => (-1575 * t * s ^ 2) * mon 2 2 0 z) (by fun_prop) (by fun_prop),
    avg_add (f := fun z => (-525 * t - 525 * t ^ 3) * mon 4 0 0 z)
      (g := fun z => (-525 * s - 1575 * t ^ 2 * s) * mon 3 1 0 z) (by fun_prop) (by fun_prop),
    avg_add (f := fun z => (225 * t) * mon 2 0 0 z)
      (g := fun z => (225 * s) * mon 1 1 0 z) (by fun_prop) (by fun_prop)]
  simp only [avg_const_mul]
  rw [mom7 6 0 0 (by decide), mom7 5 1 0 (by decide), mom7 4 2 0 (by decide),
    mom7 3 3 0 (by decide), mom7 4 0 0 (by decide), mom7 3 1 0 (by decide),
    mom7 2 2 0 (by decide), mom7 1 3 0 (by decide), mom7 2 0 0 (by decide),
    mom7 1 1 0 (by decide)]
  norm_num [moment7, R]
  ring

private lemma avg_R_mul_R_coord (x y : S2) (k : Fin 3) :
    avg (fun z => R (dot x z) * R (dot y z) * coord k z) = 0 := by
  have h := symmAvg (fun z => R (dot x z) * R (dot y z) * coord k z)
    (by unfold R dot coord; fun_prop) negEquiv
  have hodd : (fun z => R (dot x (act negEquiv z)) * R (dot y (act negEquiv z)) *
      coord k (act negEquiv z)) = fun z => -(R (dot x z) * R (dot y z) * coord k z) := by
    ext z
    have hx : dot x (act negEquiv z) = -dot x z := by
      simp [dot, coord, act, negEquiv]; ring
    have hy : dot y (act negEquiv z) = -dot y z := by
      simp [dot, coord, act, negEquiv]; ring
    have hk : coord k (act negEquiv z) = -coord k z := by
      simp [coord, act, negEquiv]
    rw [hx, hy, hk]
    unfold R; ring
  rw [hodd, avg_neg] at h
  linarith

private lemma design_R_mul_R {D : Finset S2} (hD : IsDesign 7 D) (x y : S2) :
    ∑ z ∈ D, R (dot x z) * R (dot y z) = (D.card : ℝ) * (2 * R (dot x y)) := by
  have hne : (D.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (design_nonempty hD)).ne'
  let RP (u : S2) : P := C (35 : ℝ) * dotP u ^ 3 - C (15 : ℝ) * dotP u
  have hRP_deg (u : S2) : (RP u).totalDegree ≤ 3 := by
    unfold RP
    apply (totalDegree_sub _ _).trans
    refine max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_)
    · calc (C (35 : ℝ) : P).totalDegree + (dotP u ^ 3).totalDegree
          ≤ 0 + 3 * (dotP u).totalDegree := add_le_add (by simp) (totalDegree_pow _ _)
        _ ≤ 0 + 3 * 1 := add_le_add le_rfl (Nat.mul_le_mul_left 3 (dotP_deg u))
        _ = 3 := by norm_num
    · calc (C (15 : ℝ) : P).totalDegree + (dotP u).totalDegree
          ≤ 0 + 1 := add_le_add (by simp) (dotP_deg u)
        _ ≤ 3 := by norm_num
  have hdeg : (RP x * RP y).totalDegree ≤ 7 := by
    calc (RP x * RP y).totalDegree ≤ (RP x).totalDegree + (RP y).totalDegree := totalDegree_mul _ _
      _ ≤ 3 + 3 := add_le_add (hRP_deg x) (hRP_deg y)
      _ ≤ 7 := by norm_num
  have hd := hD (RP x * RP y) hdeg
  have hev : ∀ z, ev (RP x * RP y) z = R (dot x z) * R (dot y z) := fun z => by
    simp [ev, RP, R, dotP, dot, coord]
  simp_rw [hev] at hd
  have havg : (D.card : ℝ)⁻¹ * ∑ z ∈ D, R (dot x z) * R (dot y z) = 2 * R (dot x y) := by
    rw [hd]; exact avg_R_mul_R x y
  exact (inv_mul_eq_iff_eq_mul₀ hne).mp havg

private lemma design_R_mul_R_coord {D : Finset S2} (hD : IsDesign 7 D) (x y : S2) (k : Fin 3) :
    ∑ z ∈ D, R (dot x z) * R (dot y z) * coord k z = 0 := by
  have hne : (D.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (design_nonempty hD)).ne'
  let RP (u : S2) : P := C (35 : ℝ) * dotP u ^ 3 - C (15 : ℝ) * dotP u
  have hRP_deg (u : S2) : (RP u).totalDegree ≤ 3 := by
    unfold RP
    apply (totalDegree_sub _ _).trans
    refine max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_)
    · calc (C (35 : ℝ) : P).totalDegree + (dotP u ^ 3).totalDegree
          ≤ 0 + 3 * (dotP u).totalDegree := add_le_add (by simp) (totalDegree_pow _ _)
        _ ≤ 0 + 3 * 1 := add_le_add le_rfl (Nat.mul_le_mul_left 3 (dotP_deg u))
        _ = 3 := by norm_num
    · calc (C (15 : ℝ) : P).totalDegree + (dotP u).totalDegree
          ≤ 0 + 1 := add_le_add (by simp) (dotP_deg u)
        _ ≤ 3 := by norm_num
  have hdeg : (RP x * RP y * X k).totalDegree ≤ 7 := by
    calc (RP x * RP y * X k).totalDegree
        ≤ (RP x * RP y).totalDegree + (X k : P).totalDegree := totalDegree_mul _ _
      _ ≤ (RP x).totalDegree + (RP y).totalDegree + 1 :=
          add_le_add (totalDegree_mul _ _) (by simp)
      _ ≤ 3 + 3 + 1 := add_le_add (add_le_add (hRP_deg x) (hRP_deg y)) le_rfl
      _ = 7 := by norm_num
  have hd := hD (RP x * RP y * X k) hdeg
  have hev : ∀ z, ev (RP x * RP y * X k) z = R (dot x z) * R (dot y z) * coord k z := fun z => by
    simp [ev, RP, R, dotP, dot, coord]
  simp_rw [hev] at hd
  have havg : (D.card : ℝ)⁻¹ * ∑ z ∈ D, R (dot x z) * R (dot y z) * coord k z = 0 := by
    rw [hd]; exact avg_R_mul_R_coord x y k
  have h := (inv_mul_eq_iff_eq_mul₀ hne).mp havg
  simpa using h

private lemma K_idem {D : Finset S2} (hD : IsDesign 7 D) (x y : S2) :
    ∑ z ∈ D, (R (dot x z) : ℂ) * sdot x z * ((R (dot z y) : ℂ) * sdot z y) =
    (D.card : ℂ) * ((R (dot x y) : ℂ) * sdot x y) := by
  have hre : ∀ z : S2,
      (R (dot x z) : ℂ) * sdot x z * ((R (dot z y) : ℂ) * sdot z y) =
      ((1 / 2 : ℂ) * sdot x y) * ((R (dot x z) * R (dot y z) : ℝ) : ℂ) +
      ((1 / 2 : ℂ) * (star (spinor x).1 * (spinor y).2 + star (spinor x).2 * (spinor y).1)) *
        ((R (dot x z) * R (dot y z) * coord 0 z : ℝ) : ℂ) +
      ((1 / 2 : ℂ) * (-Complex.I * (star (spinor x).1 * (spinor y).2) +
        Complex.I * (star (spinor x).2 * (spinor y).1))) *
        ((R (dot x z) * R (dot y z) * coord 1 z : ℝ) : ℂ) +
      ((1 / 2 : ℂ) * (star (spinor x).1 * (spinor y).1 - star (spinor x).2 * (spinor y).2)) *
        ((R (dot x z) * R (dot y z) * coord 2 z : ℝ) : ℂ) := fun z => by
    rw [dot_comm z y]
    have hmul := sdot_mul_sdot x z y
    calc (R (dot x z) : ℂ) * sdot x z * ((R (dot y z) : ℂ) * sdot z y)
        = (R (dot x z) : ℂ) * (R (dot y z) : ℂ) * (sdot x z * sdot z y) := by ring
      _ = _ := by rw [hmul]; push_cast; ring
  simp_rw [hre, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum]
  rw [design_R_mul_R hD x y, design_R_mul_R_coord hD x y 0,
    design_R_mul_R_coord hD x y 1, design_R_mul_R_coord hD x y 2]
  push_cast
  ring

private lemma g_le_r_sq {D : Finset S2} (hD : IsDesign 7 D) {x y : S2}
    (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y) (hN : 20 < D.card) :
    g (dot x y) ≤ ((D.card : ℝ) - 20) ^ 2 := by
  classical
  let N : ℝ := (D.card : ℝ)
  have hNpos : 0 < N := by
    change (0 : ℝ) < (D.card : ℝ)
    exact_mod_cast (show 0 < D.card by omega)
  have hNne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
  let r : ℝ := N - 20
  have hrpos : 0 < r := by
    have h20 : (20 : ℝ) < (D.card : ℝ) := by exact_mod_cast hN
    dsimp [r, N]
    linarith
  let Q (u v : S2) : ℂ := (if u = v then 1 else 0) - ((R (dot u v) : ℂ) * sdot u v) / (N : ℂ)
  have hQ_herm (u v : S2) : star (Q u v) = Q v u := by
    change (starRingEnd ℂ) ((if u = v then 1 else 0) - ((R (dot u v) : ℂ) * sdot u v) / (N : ℂ)) =
      (if v = u then 1 else 0) - ((R (dot v u) : ℂ) * sdot v u) / (N : ℂ)
    rw [map_sub, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      ← Complex.star_def, star_sdot, dot_comm]
    by_cases h : u = v
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]; simp
  have hQ_idem (u v : S2) (hu : u ∈ D) (hv : v ∈ D) :
      ∑ z ∈ D, Q u z * Q z v = Q u v := by
    have hexp : ∀ z ∈ D, Q u z * Q z v =
        (if u = z then Q z v else 0) -
        ((R (dot u z) : ℂ) * sdot u z / (N : ℂ)) * (if z = v then 1 else 0) +
        ((R (dot u z) : ℂ) * sdot u z * ((R (dot z v) : ℂ) * sdot z v)) / ((N : ℂ) ^ 2) := by
      intro z _
      dsimp [Q]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_div, K_idem hD u v]
    have h1 : ∑ z ∈ D, (if u = z then Q z v else 0) = Q u v := by
      rw [Finset.sum_ite_eq D u (fun z => Q z v), if_pos hu]
    have h2 : ∑ z ∈ D, ((R (dot u z) : ℂ) * sdot u z / (N : ℂ)) * (if z = v then 1 else 0) =
        (R (dot u v) : ℂ) * sdot u v / (N : ℂ) := by
      have : ∀ z ∈ D, ((R (dot u z) : ℂ) * sdot u z / (N : ℂ)) * (if z = v then 1 else 0) =
          if v = z then (R (dot u z) : ℂ) * sdot u z / (N : ℂ) else 0 := by
        intro z _; by_cases h : z = v
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq D v, if_pos hv]
    rw [h1, h2]
    have hNcast : (D.card : ℂ) = (N : ℂ) := rfl
    rw [hNcast]
    field_simp [hNne]
    ring
  let cx : ℂ := (R (dot x y) : ℂ) * sdot x y
  let cy : ℂ := (r : ℂ)
  have hpsd : 0 ≤ (star cx * (N * Q x x) * cx + star cx * (N * Q x y) * cy +
      star cy * (N * Q y x) * cx + star cy * (N * Q y y) * cy).re := by
    have hsum_eq :
        star cx * (N * Q x x) * cx + star cx * (N * Q x y) * cy +
        star cy * (N * Q y x) * cx + star cy * (N * Q y y) * cy =
        (N : ℂ) * ∑ z ∈ D,
          star (Q z x * cx + Q z y * cy) * (Q z x * cx + Q z y * cy) := by
      have hterm : ∀ z ∈ D,
          star (Q z x * cx + Q z y * cy) * (Q z x * cx + Q z y * cy) =
          star cx * (Q x z * Q z x) * cx + star cx * (Q x z * Q z y) * cy +
          star cy * (Q y z * Q z x) * cx + star cy * (Q y z * Q z y) * cy := fun z _ => by
        rw [star_add, star_mul' (Q z x) cx, star_mul' (Q z y) cy, hQ_herm z x, hQ_herm z y]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib]
      have s1 : ∑ z ∈ D, star cx * (Q x z * Q z x) * cx = star cx * Q x x * cx := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hQ_idem x x hx hx]
      have s2 : ∑ z ∈ D, star cx * (Q x z * Q z y) * cy = star cx * Q x y * cy := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hQ_idem x y hx hy]
      have s3 : ∑ z ∈ D, star cy * (Q y z * Q z x) * cx = star cy * Q y x * cx := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hQ_idem y x hy hx]
      have s4 : ∑ z ∈ D, star cy * (Q y z * Q z y) * cy = star cy * Q y y * cy := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hQ_idem y y hy hy]
      rw [s1, s2, s3, s4]
      ring
    rw [hsum_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    apply mul_nonneg hNpos.le
    rw [Complex.re_sum]
    apply Finset.sum_nonneg
    intro z _
    have hnn (w : ℂ) : 0 ≤ (star w * w).re := by
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg w.re, sq_nonneg w.im]
    exact hnn _
  have hQxx : (N : ℂ) * Q x x = (r : ℂ) := by
    dsimp [Q, r]
    rw [if_pos rfl, dot_self, sdot_self]
    have hR1 : R 1 = 20 := by unfold R; norm_num
    rw [hR1]
    field_simp [hNne]
    push_cast; ring
  have hQyy : (N : ℂ) * Q y y = (r : ℂ) := by
    dsimp [Q, r]
    rw [if_pos rfl, dot_self, sdot_self]
    have hR1 : R 1 = 20 := by unfold R; norm_num
    rw [hR1]
    field_simp [hNne]
    push_cast; ring
  have hQxy : (N : ℂ) * Q x y = -((R (dot x y) : ℂ) * sdot x y) := by
    dsimp [Q]; rw [if_neg hxy]; field_simp [hNne]; ring
  have hQyx : (N : ℂ) * Q y x = -((R (dot x y) : ℂ) * sdot y x) := by
    dsimp [Q]; rw [if_neg hxy.symm, dot_comm]; field_simp [hNne]; ring
  rw [hQxx, hQyy, hQxy, hQyx] at hpsd
  have hscx : star cx = (R (dot x y) : ℂ) * sdot y x := by
    change (starRingEnd ℂ) ((R (dot x y) : ℂ) * sdot x y) = _
    rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_sdot]
  have hscy : star cy = (r : ℂ) := by
    change (starRingEnd ℂ) (r : ℂ) = _
    exact Complex.conj_ofReal r
  have hval :
      star cx * (r : ℂ) * cx + star cx * (-((R (dot x y) : ℂ) * sdot x y)) * cy +
      star cy * (-((R (dot x y) : ℂ) * sdot y x)) * cx + star cy * (r : ℂ) * cy =
      (((r * (r ^ 2 - g (dot x y)) : ℝ) : ℂ)) := by
    rw [hscx, hscy]
    dsimp [cx, cy]
    have hns : sdot y x * sdot x y = (((1 + dot x y) / 2 : ℝ) : ℂ) := by
      rw [mul_comm]; exact sdot_norm_sq x y
    calc
      (R (dot x y) : ℂ) * sdot y x * (r : ℂ) * ((R (dot x y) : ℂ) * sdot x y) +
      (R (dot x y) : ℂ) * sdot y x * -((R (dot x y) : ℂ) * sdot x y) * (r : ℂ) +
      (r : ℂ) * -((R (dot x y) : ℂ) * sdot y x) * ((R (dot x y) : ℂ) * sdot x y) +
      (r : ℂ) * (r : ℂ) * (r : ℂ)
        = (r : ℂ) * ((r : ℂ) ^ 2 - (R (dot x y) : ℂ) ^ 2 * (sdot y x * sdot x y)) := by ring
      _ = (((r * (r ^ 2 - g (dot x y)) : ℝ) : ℂ)) := by
          rw [hns]; unfold g; push_cast; ring
  rw [hval, Complex.ofReal_re] at hpsd
  have hdiff : 0 ≤ r ^ 2 - g (dot x y) := by nlinarith
  dsimp [r, N] at hdiff
  linarith

-- ============================================================
-- Section 6: Excluding N = 21 via degree-6 polynomial and Bernstein bounds
-- ============================================================

private def h21 (t : ℝ) : ℝ := (1 + t) * R t ^ 2 - 2

private def q21 (t : ℝ) : ℝ :=
  -(1 / 100 : ℝ) - (3 / 100 : ℝ) * t + (162 / 100 : ℝ) * t ^ 2 +
  (476 / 100 : ℝ) * t ^ 3 + (102 / 100 : ℝ) * t ^ 4 -
  (667 / 100 : ℝ) * t ^ 5 - (457 / 100 : ℝ) * t ^ 6

private lemma h21_pos_gap1 {t : ℝ} (ha : (-99/100 : ℝ) ≤ t) (hb : t ≤ (-43/50 : ℝ)) : 0 < h21 t := by
  have hba : (0 : ℝ) < ((-43/50 : ℝ) - (-99/100 : ℝ)) ^ 7 := by norm_num
  have h1 : 0 ≤ t - (-99/100 : ℝ) := by linarith
  have h2 : 0 ≤ (-43/50 : ℝ) - t := by linarith
  have hid : ((-43/50 : ℝ) - (-99/100 : ℝ)) ^ 7 * h21 t =
      (6608394900649 / 4000000000000 : ℝ) * (t - (-99/100 : ℝ)) ^ 0 * ((-43/50 : ℝ) - t) ^ 7 +
      (109347894232901 / 2000000000000 : ℝ) * (t - (-99/100 : ℝ)) ^ 1 * ((-43/50 : ℝ) - t) ^ 6 +
      (238542776806521 / 1000000000000 : ℝ) * (t - (-99/100 : ℝ)) ^ 2 * ((-43/50 : ℝ) - t) ^ 5 +
      (45570500967449 / 100000000000 : ℝ) * (t - (-99/100 : ℝ)) ^ 3 * ((-43/50 : ℝ) - t) ^ 4 +
      (23374707381943 / 50000000000 : ℝ) * (t - (-99/100 : ℝ)) ^ 4 * ((-43/50 : ℝ) - t) ^ 3 +
      (33611500754103 / 125000000000 : ℝ) * (t - (-99/100 : ℝ)) ^ 5 * ((-43/50 : ℝ) - t) ^ 2 +
      (5115728268107 / 62500000000 : ℝ) * (t - (-99/100 : ℝ)) ^ 6 * ((-43/50 : ℝ) - t) ^ 1 +
      (320952540807 / 31250000000 : ℝ) * (t - (-99/100 : ℝ)) ^ 7 * ((-43/50 : ℝ) - t) ^ 0 := by unfold h21 R; ring
  have hpos : 0 < ((-43/50 : ℝ) - (-99/100 : ℝ)) ^ 7 * h21 t := by
    rw [hid]
    have hsum : 0 < (t - (-99/100 : ℝ)) ^ 7 + ((-43/50 : ℝ) - t) ^ 7 := by
      by_cases hmid : ((-99/100 : ℝ) + (-43/50 : ℝ)) / 2 ≤ t
      · have : (0 : ℝ) < t - (-99/100 : ℝ) := by linarith
        positivity
      · have : (0 : ℝ) < (-43/50 : ℝ) - t := by linarith
        positivity
    have hc0 : (0 : ℝ) < (6608394900649 / 4000000000000 : ℝ) := by norm_num
    have hc7 : (0 : ℝ) < (320952540807 / 31250000000 : ℝ) := by norm_num
    have hrest : 0 ≤ (109347894232901 / 2000000000000 : ℝ) * (t - (-99/100 : ℝ)) ^ 1 * ((-43/50 : ℝ) - t) ^ 6 + (238542776806521 / 1000000000000 : ℝ) * (t - (-99/100 : ℝ)) ^ 2 * ((-43/50 : ℝ) - t) ^ 5 + (45570500967449 / 100000000000 : ℝ) * (t - (-99/100 : ℝ)) ^ 3 * ((-43/50 : ℝ) - t) ^ 4 + (23374707381943 / 50000000000 : ℝ) * (t - (-99/100 : ℝ)) ^ 4 * ((-43/50 : ℝ) - t) ^ 3 + (33611500754103 / 125000000000 : ℝ) * (t - (-99/100 : ℝ)) ^ 5 * ((-43/50 : ℝ) - t) ^ 2 + (5115728268107 / 62500000000 : ℝ) * (t - (-99/100 : ℝ)) ^ 6 * ((-43/50 : ℝ) - t) ^ 1 := by positivity
    by_cases hmid : ((-99/100 : ℝ) + (-43/50 : ℝ)) / 2 ≤ t
    · have : (0 : ℝ) < t - (-99/100 : ℝ) := by linarith
      have hlast : (0 : ℝ) < (320952540807 / 31250000000 : ℝ) * (t - (-99/100 : ℝ)) ^ 7 * ((-43/50 : ℝ) - t) ^ 0 := by positivity
      have hfirst : (0 : ℝ) ≤ (6608394900649 / 4000000000000 : ℝ) * (t - (-99/100 : ℝ)) ^ 0 * ((-43/50 : ℝ) - t) ^ 7 := by positivity
      linarith
    · have : (0 : ℝ) < (-43/50 : ℝ) - t := by linarith
      have hfirst : (0 : ℝ) < (6608394900649 / 4000000000000 : ℝ) * (t - (-99/100 : ℝ)) ^ 0 * ((-43/50 : ℝ) - t) ^ 7 := by positivity
      have hlast : (0 : ℝ) ≤ (320952540807 / 31250000000 : ℝ) * (t - (-99/100 : ℝ)) ^ 7 * ((-43/50 : ℝ) - t) ^ 0 := by positivity
      linarith
  nlinarith

private lemma h21_pos_gap2 {t : ℝ} (ha : (-43/50 : ℝ) ≤ t) (hb : t ≤ (-37/50 : ℝ)) : 0 < h21 t := by
  have hba : (0 : ℝ) < ((-37/50 : ℝ) - (-43/50 : ℝ)) ^ 7 := by norm_num
  have h1 : 0 ≤ t - (-43/50 : ℝ) := by linarith
  have h2 : 0 ≤ (-37/50 : ℝ) - t := by linarith
  have hid : ((-37/50 : ℝ) - (-43/50 : ℝ)) ^ 7 * h21 t =
      (320952540807 / 31250000000 : ℝ) * (t - (-43/50 : ℝ)) ^ 0 * ((-37/50 : ℝ) - t) ^ 7 +
      (1959409617891 / 31250000000 : ℝ) * (t - (-43/50 : ℝ)) ^ 1 * ((-37/50 : ℝ) - t) ^ 6 +
      (4842370910907 / 31250000000 : ℝ) * (t - (-43/50 : ℝ)) ^ 2 * ((-37/50 : ℝ) - t) ^ 5 +
      (1253370513771 / 6250000000 : ℝ) * (t - (-43/50 : ℝ)) ^ 3 * ((-37/50 : ℝ) - t) ^ 4 +
      (906471305889 / 6250000000 : ℝ) * (t - (-43/50 : ℝ)) ^ 4 * ((-37/50 : ℝ) - t) ^ 3 +
      (1777585464153 / 31250000000 : ℝ) * (t - (-43/50 : ℝ)) ^ 5 * ((-37/50 : ℝ) - t) ^ 2 +
      (322873160409 / 31250000000 : ℝ) * (t - (-43/50 : ℝ)) ^ 6 * ((-37/50 : ℝ) - t) ^ 1 +
      (14719207533 / 31250000000 : ℝ) * (t - (-43/50 : ℝ)) ^ 7 * ((-37/50 : ℝ) - t) ^ 0 := by unfold h21 R; ring
  have hpos : 0 < ((-37/50 : ℝ) - (-43/50 : ℝ)) ^ 7 * h21 t := by
    rw [hid]
    have hsum : 0 < (t - (-43/50 : ℝ)) ^ 7 + ((-37/50 : ℝ) - t) ^ 7 := by
      by_cases hmid : ((-43/50 : ℝ) + (-37/50 : ℝ)) / 2 ≤ t
      · have : (0 : ℝ) < t - (-43/50 : ℝ) := by linarith
        positivity
      · have : (0 : ℝ) < (-37/50 : ℝ) - t := by linarith
        positivity
    have hc0 : (0 : ℝ) < (320952540807 / 31250000000 : ℝ) := by norm_num
    have hc7 : (0 : ℝ) < (14719207533 / 31250000000 : ℝ) := by norm_num
    have hrest : 0 ≤ (1959409617891 / 31250000000 : ℝ) * (t - (-43/50 : ℝ)) ^ 1 * ((-37/50 : ℝ) - t) ^ 6 + (4842370910907 / 31250000000 : ℝ) * (t - (-43/50 : ℝ)) ^ 2 * ((-37/50 : ℝ) - t) ^ 5 + (1253370513771 / 6250000000 : ℝ) * (t - (-43/50 : ℝ)) ^ 3 * ((-37/50 : ℝ) - t) ^ 4 + (906471305889 / 6250000000 : ℝ) * (t - (-43/50 : ℝ)) ^ 4 * ((-37/50 : ℝ) - t) ^ 3 + (1777585464153 / 31250000000 : ℝ) * (t - (-43/50 : ℝ)) ^ 5 * ((-37/50 : ℝ) - t) ^ 2 + (322873160409 / 31250000000 : ℝ) * (t - (-43/50 : ℝ)) ^ 6 * ((-37/50 : ℝ) - t) ^ 1 := by positivity
    by_cases hmid : ((-43/50 : ℝ) + (-37/50 : ℝ)) / 2 ≤ t
    · have : (0 : ℝ) < t - (-43/50 : ℝ) := by linarith
      have hlast : (0 : ℝ) < (14719207533 / 31250000000 : ℝ) * (t - (-43/50 : ℝ)) ^ 7 * ((-37/50 : ℝ) - t) ^ 0 := by positivity
      have hfirst : (0 : ℝ) ≤ (320952540807 / 31250000000 : ℝ) * (t - (-43/50 : ℝ)) ^ 0 * ((-37/50 : ℝ) - t) ^ 7 := by positivity
      linarith
    · have : (0 : ℝ) < (-37/50 : ℝ) - t := by linarith
      have hfirst : (0 : ℝ) < (320952540807 / 31250000000 : ℝ) * (t - (-43/50 : ℝ)) ^ 0 * ((-37/50 : ℝ) - t) ^ 7 := by positivity
      have hlast : (0 : ℝ) ≤ (14719207533 / 31250000000 : ℝ) * (t - (-43/50 : ℝ)) ^ 7 * ((-37/50 : ℝ) - t) ^ 0 := by positivity
      linarith
  nlinarith

private lemma h21_pos_gap3 {t : ℝ} (ha : (-14/25 : ℝ) ≤ t) (hb : t ≤ (-33/100 : ℝ)) : 0 < h21 t := by
  have hba : (0 : ℝ) < ((-33/100 : ℝ) - (-14/25 : ℝ)) ^ 7 := by norm_num
  have h1 : 0 ≤ t - (-14/25 : ℝ) := by linarith
  have h2 : 0 ≤ (-33/100 : ℝ) - t := by linarith
  have hid : ((-33/100 : ℝ) - (-14/25 : ℝ)) ^ 7 * h21 t =
      (57206154 / 244140625 : ℝ) * (t - (-14/25 : ℝ)) ^ 0 * ((-33/100 : ℝ) - t) ^ 7 +
      (2681896154 / 244140625 : ℝ) * (t - (-14/25 : ℝ)) ^ 1 * ((-33/100 : ℝ) - t) ^ 6 +
      (260065969431 / 3906250000 : ℝ) * (t - (-14/25 : ℝ)) ^ 2 * ((-33/100 : ℝ) - t) ^ 5 +
      (520480262719 / 3125000000 : ℝ) * (t - (-14/25 : ℝ)) ^ 3 * ((-33/100 : ℝ) - t) ^ 4 +
      (1326809606759 / 6250000000 : ℝ) * (t - (-14/25 : ℝ)) ^ 4 * ((-33/100 : ℝ) - t) ^ 3 +
      (18165968527569 / 125000000000 : ℝ) * (t - (-14/25 : ℝ)) ^ 5 * ((-33/100 : ℝ) - t) ^ 2 +
      (50857721263687 / 1000000000000 : ℝ) * (t - (-14/25 : ℝ)) ^ 6 * ((-33/100 : ℝ) - t) ^ 1 +
      (28534772402227 / 4000000000000 : ℝ) * (t - (-14/25 : ℝ)) ^ 7 * ((-33/100 : ℝ) - t) ^ 0 := by unfold h21 R; ring
  have hpos : 0 < ((-33/100 : ℝ) - (-14/25 : ℝ)) ^ 7 * h21 t := by
    rw [hid]
    have hsum : 0 < (t - (-14/25 : ℝ)) ^ 7 + ((-33/100 : ℝ) - t) ^ 7 := by
      by_cases hmid : ((-14/25 : ℝ) + (-33/100 : ℝ)) / 2 ≤ t
      · have : (0 : ℝ) < t - (-14/25 : ℝ) := by linarith
        positivity
      · have : (0 : ℝ) < (-33/100 : ℝ) - t := by linarith
        positivity
    have hc0 : (0 : ℝ) < (57206154 / 244140625 : ℝ) := by norm_num
    have hc7 : (0 : ℝ) < (28534772402227 / 4000000000000 : ℝ) := by norm_num
    have hrest : 0 ≤ (2681896154 / 244140625 : ℝ) * (t - (-14/25 : ℝ)) ^ 1 * ((-33/100 : ℝ) - t) ^ 6 + (260065969431 / 3906250000 : ℝ) * (t - (-14/25 : ℝ)) ^ 2 * ((-33/100 : ℝ) - t) ^ 5 + (520480262719 / 3125000000 : ℝ) * (t - (-14/25 : ℝ)) ^ 3 * ((-33/100 : ℝ) - t) ^ 4 + (1326809606759 / 6250000000 : ℝ) * (t - (-14/25 : ℝ)) ^ 4 * ((-33/100 : ℝ) - t) ^ 3 + (18165968527569 / 125000000000 : ℝ) * (t - (-14/25 : ℝ)) ^ 5 * ((-33/100 : ℝ) - t) ^ 2 + (50857721263687 / 1000000000000 : ℝ) * (t - (-14/25 : ℝ)) ^ 6 * ((-33/100 : ℝ) - t) ^ 1 := by positivity
    by_cases hmid : ((-14/25 : ℝ) + (-33/100 : ℝ)) / 2 ≤ t
    · have : (0 : ℝ) < t - (-14/25 : ℝ) := by linarith
      have hlast : (0 : ℝ) < (28534772402227 / 4000000000000 : ℝ) * (t - (-14/25 : ℝ)) ^ 7 * ((-33/100 : ℝ) - t) ^ 0 := by positivity
      have hfirst : (0 : ℝ) ≤ (57206154 / 244140625 : ℝ) * (t - (-14/25 : ℝ)) ^ 0 * ((-33/100 : ℝ) - t) ^ 7 := by positivity
      linarith
    · have : (0 : ℝ) < (-33/100 : ℝ) - t := by linarith
      have hfirst : (0 : ℝ) < (57206154 / 244140625 : ℝ) * (t - (-14/25 : ℝ)) ^ 0 * ((-33/100 : ℝ) - t) ^ 7 := by positivity
      have hlast : (0 : ℝ) ≤ (28534772402227 / 4000000000000 : ℝ) * (t - (-14/25 : ℝ)) ^ 7 * ((-33/100 : ℝ) - t) ^ 0 := by positivity
      linarith
  nlinarith

private lemma h21_pos_gap4 {t : ℝ} (ha : (-33/100 : ℝ) ≤ t) (hb : t ≤ (-11/100 : ℝ)) : 0 < h21 t := by
  have hba : (0 : ℝ) < ((-11/100 : ℝ) - (-33/100 : ℝ)) ^ 7 := by norm_num
  have h1 : 0 ≤ t - (-33/100 : ℝ) := by linarith
  have h2 : 0 ≤ (-11/100 : ℝ) - t := by linarith
  have hid : ((-11/100 : ℝ) - (-33/100 : ℝ)) ^ 7 * h21 t =
      (28534772402227 / 4000000000000 : ℝ) * (t - (-33/100 : ℝ)) ^ 0 * ((-11/100 : ℝ) - t) ^ 7 +
      (196216253717263 / 4000000000000 : ℝ) * (t - (-33/100 : ℝ)) ^ 1 * ((-11/100 : ℝ) - t) ^ 6 +
      (541429602522663 / 4000000000000 : ℝ) * (t - (-33/100 : ℝ)) ^ 2 * ((-11/100 : ℝ) - t) ^ 5 +
      (153338242032007 / 800000000000 : ℝ) * (t - (-33/100 : ℝ)) ^ 3 * ((-11/100 : ℝ) - t) ^ 4 +
      (117756918170869 / 800000000000 : ℝ) * (t - (-33/100 : ℝ)) ^ 4 * ((-11/100 : ℝ) - t) ^ 3 +
      (235099434411069 / 4000000000000 : ℝ) * (t - (-33/100 : ℝ)) ^ 5 * ((-11/100 : ℝ) - t) ^ 2 +
      (40288254170141 / 4000000000000 : ℝ) * (t - (-33/100 : ℝ)) ^ 6 * ((-11/100 : ℝ) - t) ^ 1 +
      (1152545197521 / 4000000000000 : ℝ) * (t - (-33/100 : ℝ)) ^ 7 * ((-11/100 : ℝ) - t) ^ 0 := by unfold h21 R; ring
  have hpos : 0 < ((-11/100 : ℝ) - (-33/100 : ℝ)) ^ 7 * h21 t := by
    rw [hid]
    have hsum : 0 < (t - (-33/100 : ℝ)) ^ 7 + ((-11/100 : ℝ) - t) ^ 7 := by
      by_cases hmid : ((-33/100 : ℝ) + (-11/100 : ℝ)) / 2 ≤ t
      · have : (0 : ℝ) < t - (-33/100 : ℝ) := by linarith
        positivity
      · have : (0 : ℝ) < (-11/100 : ℝ) - t := by linarith
        positivity
    have hc0 : (0 : ℝ) < (28534772402227 / 4000000000000 : ℝ) := by norm_num
    have hc7 : (0 : ℝ) < (1152545197521 / 4000000000000 : ℝ) := by norm_num
    have hrest : 0 ≤ (196216253717263 / 4000000000000 : ℝ) * (t - (-33/100 : ℝ)) ^ 1 * ((-11/100 : ℝ) - t) ^ 6 + (541429602522663 / 4000000000000 : ℝ) * (t - (-33/100 : ℝ)) ^ 2 * ((-11/100 : ℝ) - t) ^ 5 + (153338242032007 / 800000000000 : ℝ) * (t - (-33/100 : ℝ)) ^ 3 * ((-11/100 : ℝ) - t) ^ 4 + (117756918170869 / 800000000000 : ℝ) * (t - (-33/100 : ℝ)) ^ 4 * ((-11/100 : ℝ) - t) ^ 3 + (235099434411069 / 4000000000000 : ℝ) * (t - (-33/100 : ℝ)) ^ 5 * ((-11/100 : ℝ) - t) ^ 2 + (40288254170141 / 4000000000000 : ℝ) * (t - (-33/100 : ℝ)) ^ 6 * ((-11/100 : ℝ) - t) ^ 1 := by positivity
    by_cases hmid : ((-33/100 : ℝ) + (-11/100 : ℝ)) / 2 ≤ t
    · have : (0 : ℝ) < t - (-33/100 : ℝ) := by linarith
      have hlast : (0 : ℝ) < (1152545197521 / 4000000000000 : ℝ) * (t - (-33/100 : ℝ)) ^ 7 * ((-11/100 : ℝ) - t) ^ 0 := by positivity
      have hfirst : (0 : ℝ) ≤ (28534772402227 / 4000000000000 : ℝ) * (t - (-33/100 : ℝ)) ^ 0 * ((-11/100 : ℝ) - t) ^ 7 := by positivity
      linarith
    · have : (0 : ℝ) < (-11/100 : ℝ) - t := by linarith
      have hfirst : (0 : ℝ) < (28534772402227 / 4000000000000 : ℝ) * (t - (-33/100 : ℝ)) ^ 0 * ((-11/100 : ℝ) - t) ^ 7 := by positivity
      have hlast : (0 : ℝ) ≤ (1152545197521 / 4000000000000 : ℝ) * (t - (-33/100 : ℝ)) ^ 7 * ((-11/100 : ℝ) - t) ^ 0 := by positivity
      linarith
  nlinarith

private lemma h21_pos_gap5 {t : ℝ} (ha : (1/10 : ℝ) ≤ t) (hb : t ≤ (7/20 : ℝ)) : 0 < h21 t := by
  have hba : (0 : ℝ) < ((7/20 : ℝ) - (1/10 : ℝ)) ^ 7 := by norm_num
  have h1 : 0 ≤ t - (1/10 : ℝ) := by linarith
  have h2 : 0 ≤ (7/20 : ℝ) - t := by linarith
  have hid : ((7/20 : ℝ) - (1/10 : ℝ)) ^ 7 * h21 t =
      (144339 / 400000 : ℝ) * (t - (1/10 : ℝ)) ^ 0 * ((7/20 : ℝ) - t) ^ 7 +
      (11442161 / 800000 : ℝ) * (t - (1/10 : ℝ)) ^ 1 * ((7/20 : ℝ) - t) ^ 6 +
      (147290931 / 1600000 : ℝ) * (t - (1/10 : ℝ)) ^ 2 * ((7/20 : ℝ) - t) ^ 5 +
      (162646789 / 640000 : ℝ) * (t - (1/10 : ℝ)) ^ 3 * ((7/20 : ℝ) - t) ^ 4 +
      (466088173 / 1280000 : ℝ) * (t - (1/10 : ℝ)) ^ 4 * ((7/20 : ℝ) - t) ^ 3 +
      (3598460283 / 12800000 : ℝ) * (t - (1/10 : ℝ)) ^ 5 * ((7/20 : ℝ) - t) ^ 2 +
      (2814009177 / 25600000 : ℝ) * (t - (1/10 : ℝ)) ^ 6 * ((7/20 : ℝ) - t) ^ 1 +
      (869276027 / 51200000 : ℝ) * (t - (1/10 : ℝ)) ^ 7 * ((7/20 : ℝ) - t) ^ 0 := by unfold h21 R; ring
  have hpos : 0 < ((7/20 : ℝ) - (1/10 : ℝ)) ^ 7 * h21 t := by
    rw [hid]
    have hsum : 0 < (t - (1/10 : ℝ)) ^ 7 + ((7/20 : ℝ) - t) ^ 7 := by
      by_cases hmid : ((1/10 : ℝ) + (7/20 : ℝ)) / 2 ≤ t
      · have : (0 : ℝ) < t - (1/10 : ℝ) := by linarith
        positivity
      · have : (0 : ℝ) < (7/20 : ℝ) - t := by linarith
        positivity
    have hc0 : (0 : ℝ) < (144339 / 400000 : ℝ) := by norm_num
    have hc7 : (0 : ℝ) < (869276027 / 51200000 : ℝ) := by norm_num
    have hrest : 0 ≤ (11442161 / 800000 : ℝ) * (t - (1/10 : ℝ)) ^ 1 * ((7/20 : ℝ) - t) ^ 6 + (147290931 / 1600000 : ℝ) * (t - (1/10 : ℝ)) ^ 2 * ((7/20 : ℝ) - t) ^ 5 + (162646789 / 640000 : ℝ) * (t - (1/10 : ℝ)) ^ 3 * ((7/20 : ℝ) - t) ^ 4 + (466088173 / 1280000 : ℝ) * (t - (1/10 : ℝ)) ^ 4 * ((7/20 : ℝ) - t) ^ 3 + (3598460283 / 12800000 : ℝ) * (t - (1/10 : ℝ)) ^ 5 * ((7/20 : ℝ) - t) ^ 2 + (2814009177 / 25600000 : ℝ) * (t - (1/10 : ℝ)) ^ 6 * ((7/20 : ℝ) - t) ^ 1 := by positivity
    by_cases hmid : ((1/10 : ℝ) + (7/20 : ℝ)) / 2 ≤ t
    · have : (0 : ℝ) < t - (1/10 : ℝ) := by linarith
      have hlast : (0 : ℝ) < (869276027 / 51200000 : ℝ) * (t - (1/10 : ℝ)) ^ 7 * ((7/20 : ℝ) - t) ^ 0 := by positivity
      have hfirst : (0 : ℝ) ≤ (144339 / 400000 : ℝ) * (t - (1/10 : ℝ)) ^ 0 * ((7/20 : ℝ) - t) ^ 7 := by positivity
      linarith
    · have : (0 : ℝ) < (7/20 : ℝ) - t := by linarith
      have hfirst : (0 : ℝ) < (144339 / 400000 : ℝ) * (t - (1/10 : ℝ)) ^ 0 * ((7/20 : ℝ) - t) ^ 7 := by positivity
      have hlast : (0 : ℝ) ≤ (869276027 / 51200000 : ℝ) * (t - (1/10 : ℝ)) ^ 7 * ((7/20 : ℝ) - t) ^ 0 := by positivity
      linarith
  nlinarith

private lemma h21_pos_gap6 {t : ℝ} (ha : (7/20 : ℝ) ≤ t) (hb : t ≤ (61/100 : ℝ)) : 0 < h21 t := by
  have hba : (0 : ℝ) < ((61/100 : ℝ) - (7/20 : ℝ)) ^ 7 := by norm_num
  have h1 : 0 ≤ t - (7/20 : ℝ) := by linarith
  have h2 : 0 ≤ (61/100 : ℝ) - t := by linarith
  have hid : ((61/100 : ℝ) - (7/20 : ℝ)) ^ 7 * h21 t =
      (869276027 / 51200000 : ℝ) * (t - (7/20 : ℝ)) ^ 0 * ((61/100 : ℝ) - t) ^ 7 +
      (32800612887 / 256000000 : ℝ) * (t - (7/20 : ℝ)) ^ 1 * ((61/100 : ℝ) - t) ^ 6 +
      (497377938063 / 1280000000 : ℝ) * (t - (7/20 : ℝ)) ^ 2 * ((61/100 : ℝ) - t) ^ 5 +
      (768620585743 / 1280000000 : ℝ) * (t - (7/20 : ℝ)) ^ 3 * ((61/100 : ℝ) - t) ^ 4 +
      (3135884204269 / 6400000000 : ℝ) * (t - (7/20 : ℝ)) ^ 4 * ((61/100 : ℝ) - t) ^ 3 +
      (30877293226581 / 160000000000 : ℝ) * (t - (7/20 : ℝ)) ^ 5 * ((61/100 : ℝ) - t) ^ 2 +
      (21040633992341 / 800000000000 : ℝ) * (t - (7/20 : ℝ)) ^ 6 * ((61/100 : ℝ) - t) ^ 1 +
      (1361364913929 / 4000000000000 : ℝ) * (t - (7/20 : ℝ)) ^ 7 * ((61/100 : ℝ) - t) ^ 0 := by unfold h21 R; ring
  have hpos : 0 < ((61/100 : ℝ) - (7/20 : ℝ)) ^ 7 * h21 t := by
    rw [hid]
    have hsum : 0 < (t - (7/20 : ℝ)) ^ 7 + ((61/100 : ℝ) - t) ^ 7 := by
      by_cases hmid : ((7/20 : ℝ) + (61/100 : ℝ)) / 2 ≤ t
      · have : (0 : ℝ) < t - (7/20 : ℝ) := by linarith
        positivity
      · have : (0 : ℝ) < (61/100 : ℝ) - t := by linarith
        positivity
    have hc0 : (0 : ℝ) < (869276027 / 51200000 : ℝ) := by norm_num
    have hc7 : (0 : ℝ) < (1361364913929 / 4000000000000 : ℝ) := by norm_num
    have hrest : 0 ≤ (32800612887 / 256000000 : ℝ) * (t - (7/20 : ℝ)) ^ 1 * ((61/100 : ℝ) - t) ^ 6 + (497377938063 / 1280000000 : ℝ) * (t - (7/20 : ℝ)) ^ 2 * ((61/100 : ℝ) - t) ^ 5 + (768620585743 / 1280000000 : ℝ) * (t - (7/20 : ℝ)) ^ 3 * ((61/100 : ℝ) - t) ^ 4 + (3135884204269 / 6400000000 : ℝ) * (t - (7/20 : ℝ)) ^ 4 * ((61/100 : ℝ) - t) ^ 3 + (30877293226581 / 160000000000 : ℝ) * (t - (7/20 : ℝ)) ^ 5 * ((61/100 : ℝ) - t) ^ 2 + (21040633992341 / 800000000000 : ℝ) * (t - (7/20 : ℝ)) ^ 6 * ((61/100 : ℝ) - t) ^ 1 := by positivity
    by_cases hmid : ((7/20 : ℝ) + (61/100 : ℝ)) / 2 ≤ t
    · have : (0 : ℝ) < t - (7/20 : ℝ) := by linarith
      have hlast : (0 : ℝ) < (1361364913929 / 4000000000000 : ℝ) * (t - (7/20 : ℝ)) ^ 7 * ((61/100 : ℝ) - t) ^ 0 := by positivity
      have hfirst : (0 : ℝ) ≤ (869276027 / 51200000 : ℝ) * (t - (7/20 : ℝ)) ^ 0 * ((61/100 : ℝ) - t) ^ 7 := by positivity
      linarith
    · have : (0 : ℝ) < (61/100 : ℝ) - t := by linarith
      have hfirst : (0 : ℝ) < (869276027 / 51200000 : ℝ) * (t - (7/20 : ℝ)) ^ 0 * ((61/100 : ℝ) - t) ^ 7 := by positivity
      have hlast : (0 : ℝ) ≤ (1361364913929 / 4000000000000 : ℝ) * (t - (7/20 : ℝ)) ^ 7 * ((61/100 : ℝ) - t) ^ 0 := by positivity
      linarith
  nlinarith

private lemma h21_pos_gap7 {t : ℝ} (ha : (69/100 : ℝ) ≤ t) (hb : t ≤ (1 : ℝ)) : 0 < h21 t := by
  have hba : (0 : ℝ) < ((1 : ℝ) - (69/100 : ℝ)) ^ 7 := by norm_num
  have h1 : 0 ≤ t - (69/100 : ℝ) := by linarith
  have h2 : 0 ≤ (1 : ℝ) - t := by linarith
  have hid : ((1 : ℝ) - (69/100 : ℝ)) ^ 7 * h21 t =
      (906159893761 / 4000000000000 : ℝ) * (t - (69/100 : ℝ)) ^ 0 * ((1 : ℝ) - t) ^ 7 +
      (110191481047 / 2500000000 : ℝ) * (t - (69/100 : ℝ)) ^ 1 * ((1 : ℝ) - t) ^ 6 +
      (197310444969 / 400000000 : ℝ) * (t - (69/100 : ℝ)) ^ 2 * ((1 : ℝ) - t) ^ 5 +
      (4227798379 / 2000000 : ℝ) * (t - (69/100 : ℝ)) ^ 3 * ((1 : ℝ) - t) ^ 4 +
      (45641561 / 10000 : ℝ) * (t - (69/100 : ℝ)) ^ 4 * ((1 : ℝ) - t) ^ 3 +
      (266601 / 50 : ℝ) * (t - (69/100 : ℝ)) ^ 5 * ((1 : ℝ) - t) ^ 2 +
      (3230 / 1 : ℝ) * (t - (69/100 : ℝ)) ^ 6 * ((1 : ℝ) - t) ^ 1 +
      (798 / 1 : ℝ) * (t - (69/100 : ℝ)) ^ 7 * ((1 : ℝ) - t) ^ 0 := by unfold h21 R; ring
  have hpos : 0 < ((1 : ℝ) - (69/100 : ℝ)) ^ 7 * h21 t := by
    rw [hid]
    have hsum : 0 < (t - (69/100 : ℝ)) ^ 7 + ((1 : ℝ) - t) ^ 7 := by
      by_cases hmid : ((69/100 : ℝ) + (1 : ℝ)) / 2 ≤ t
      · have : (0 : ℝ) < t - (69/100 : ℝ) := by linarith
        positivity
      · have : (0 : ℝ) < (1 : ℝ) - t := by linarith
        positivity
    have hc0 : (0 : ℝ) < (906159893761 / 4000000000000 : ℝ) := by norm_num
    have hc7 : (0 : ℝ) < (798 / 1 : ℝ) := by norm_num
    have hrest : 0 ≤ (110191481047 / 2500000000 : ℝ) * (t - (69/100 : ℝ)) ^ 1 * ((1 : ℝ) - t) ^ 6 + (197310444969 / 400000000 : ℝ) * (t - (69/100 : ℝ)) ^ 2 * ((1 : ℝ) - t) ^ 5 + (4227798379 / 2000000 : ℝ) * (t - (69/100 : ℝ)) ^ 3 * ((1 : ℝ) - t) ^ 4 + (45641561 / 10000 : ℝ) * (t - (69/100 : ℝ)) ^ 4 * ((1 : ℝ) - t) ^ 3 + (266601 / 50 : ℝ) * (t - (69/100 : ℝ)) ^ 5 * ((1 : ℝ) - t) ^ 2 + (3230 / 1 : ℝ) * (t - (69/100 : ℝ)) ^ 6 * ((1 : ℝ) - t) ^ 1 := by positivity
    by_cases hmid : ((69/100 : ℝ) + (1 : ℝ)) / 2 ≤ t
    · have : (0 : ℝ) < t - (69/100 : ℝ) := by linarith
      have hlast : (0 : ℝ) < (798 / 1 : ℝ) * (t - (69/100 : ℝ)) ^ 7 * ((1 : ℝ) - t) ^ 0 := by positivity
      have hfirst : (0 : ℝ) ≤ (906159893761 / 4000000000000 : ℝ) * (t - (69/100 : ℝ)) ^ 0 * ((1 : ℝ) - t) ^ 7 := by positivity
      linarith
    · have : (0 : ℝ) < (1 : ℝ) - t := by linarith
      have hfirst : (0 : ℝ) < (906159893761 / 4000000000000 : ℝ) * (t - (69/100 : ℝ)) ^ 0 * ((1 : ℝ) - t) ^ 7 := by positivity
      have hlast : (0 : ℝ) ≤ (798 / 1 : ℝ) * (t - (69/100 : ℝ)) ^ 7 * ((1 : ℝ) - t) ^ 0 := by positivity
      linarith
  nlinarith

private lemma lo1_min {t : ℝ} (ha : (-1 : ℝ) ≤ t) (hb : t ≤ (-99/100 : ℝ)) : 0 ≤ q21 t + 15 / 1000 := by
  have hba : (0 : ℝ) < ((-99/100 : ℝ) - (-1 : ℝ)) ^ 6 := by norm_num
  have h1 : 0 ≤ t - (-1 : ℝ) := by linarith
  have h2 : 0 ≤ (-99/100 : ℝ) - t := by linarith
  have hid : ((-99/100 : ℝ) - (-1 : ℝ)) ^ 6 * (q21 t + 15 / 1000) =
      (3 / 200 : ℝ) * (t - (-1 : ℝ)) ^ 0 * ((-99/100 : ℝ) - t) ^ 6 +
      (1 / 10 : ℝ) * (t - (-1 : ℝ)) ^ 1 * ((-99/100 : ℝ) - t) ^ 5 +
      (274161 / 1000000 : ℝ) * (t - (-1 : ℝ)) ^ 2 * ((-99/100 : ℝ) - t) ^ 4 +
      (19833469 / 50000000 : ℝ) * (t - (-1 : ℝ)) ^ 3 * ((-99/100 : ℝ) - t) ^ 3 +
      (1600208991 / 5000000000 : ℝ) * (t - (-1 : ℝ)) ^ 4 * ((-99/100 : ℝ) - t) ^ 2 +
      (5468778339 / 40000000000 : ℝ) * (t - (-1 : ℝ)) ^ 5 * ((-99/100 : ℝ) - t) ^ 1 +
      (2418604027043 / 100000000000000 : ℝ) * (t - (-1 : ℝ)) ^ 6 * ((-99/100 : ℝ) - t) ^ 0 := by unfold q21; ring
  have hnn : 0 ≤ ((-99/100 : ℝ) - (-1 : ℝ)) ^ 6 * (q21 t + 15 / 1000) := by rw [hid]; positivity
  nlinarith

private lemma lo1_max {t : ℝ} (ha : (-1 : ℝ) ≤ t) (hb : t ≤ (-99/100 : ℝ)) : 0 ≤ 2 / 100 - q21 t := by
  have hba : (0 : ℝ) < ((-99/100 : ℝ) - (-1 : ℝ)) ^ 6 := by norm_num
  have h1 : 0 ≤ t - (-1 : ℝ) := by linarith
  have h2 : 0 ≤ (-99/100 : ℝ) - t := by linarith
  have hid : ((-99/100 : ℝ) - (-1 : ℝ)) ^ 6 * (2 / 100 - q21 t) =
      (1 / 50 : ℝ) * (t - (-1 : ℝ)) ^ 0 * ((-99/100 : ℝ) - t) ^ 6 +
      (11 / 100 : ℝ) * (t - (-1 : ℝ)) ^ 1 * ((-99/100 : ℝ) - t) ^ 5 +
      (250839 / 1000000 : ℝ) * (t - (-1 : ℝ)) ^ 2 * ((-99/100 : ℝ) - t) ^ 4 +
      (15166531 / 50000000 : ℝ) * (t - (-1 : ℝ)) ^ 3 * ((-99/100 : ℝ) - t) ^ 3 +
      (1024791009 / 5000000000 : ℝ) * (t - (-1 : ℝ)) ^ 4 * ((-99/100 : ℝ) - t) ^ 2 +
      (2931221661 / 40000000000 : ℝ) * (t - (-1 : ℝ)) ^ 5 * ((-99/100 : ℝ) - t) ^ 1 +
      (1081395972957 / 100000000000000 : ℝ) * (t - (-1 : ℝ)) ^ 6 * ((-99/100 : ℝ) - t) ^ 0 := by unfold q21; ring
  have hnn : 0 ≤ ((-99/100 : ℝ) - (-1 : ℝ)) ^ 6 * (2 / 100 - q21 t) := by rw [hid]; positivity
  nlinarith

private lemma lo2_min {t : ℝ} (ha : (-37/50 : ℝ) ≤ t) (hb : t ≤ (-14/25 : ℝ)) : 0 ≤ q21 t + 15 / 1000 := by
  have hba : (0 : ℝ) < ((-14/25 : ℝ) - (-37/50 : ℝ)) ^ 6 := by norm_num
  have h1 : 0 ≤ t - (-37/50 : ℝ) := by linarith
  have h2 : 0 ≤ (-14/25 : ℝ) - t := by linarith
  have hid : ((-14/25 : ℝ) - (-37/50 : ℝ)) ^ 6 * (q21 t + 15 / 1000) =
      (32754052037 / 1562500000000 : ℝ) * (t - (-37/50 : ℝ)) ^ 0 * ((-14/25 : ℝ) - t) ^ 6 +
      (73344411159 / 781250000000 : ℝ) * (t - (-37/50 : ℝ)) ^ 1 * ((-14/25 : ℝ) - t) ^ 5 +
      (3581488131 / 19531250000 : ℝ) * (t - (-37/50 : ℝ)) ^ 2 * ((-14/25 : ℝ) - t) ^ 4 +
      (2217516901 / 9765625000 : ℝ) * (t - (-37/50 : ℝ)) ^ 3 * ((-14/25 : ℝ) - t) ^ 3 +
      (1884077283 / 9765625000 : ℝ) * (t - (-37/50 : ℝ)) ^ 4 * ((-14/25 : ℝ) - t) ^ 2 +
      (4739827929 / 48828125000 : ℝ) * (t - (-37/50 : ℝ)) ^ 5 * ((-14/25 : ℝ) - t) ^ 1 +
      (1006177621 / 48828125000 : ℝ) * (t - (-37/50 : ℝ)) ^ 6 * ((-14/25 : ℝ) - t) ^ 0 := by unfold q21; ring
  have hnn : 0 ≤ ((-14/25 : ℝ) - (-37/50 : ℝ)) ^ 6 * (q21 t + 15 / 1000) := by rw [hid]; positivity
  nlinarith

private lemma lo2_max {t : ℝ} (ha : (-37/50 : ℝ) ≤ t) (hb : t ≤ (-14/25 : ℝ)) : 0 ≤ 2 / 100 - q21 t := by
  have hba : (0 : ℝ) < ((-14/25 : ℝ) - (-37/50 : ℝ)) ^ 6 := by norm_num
  have h1 : 0 ≤ t - (-37/50 : ℝ) := by linarith
  have h2 : 0 ≤ (-14/25 : ℝ) - t := by linarith
  have hid : ((-14/25 : ℝ) - (-37/50 : ℝ)) ^ 6 * (2 / 100 - q21 t) =
      (21933447963 / 1562500000000 : ℝ) * (t - (-37/50 : ℝ)) ^ 0 * ((-14/25 : ℝ) - t) ^ 6 +
      (90718088841 / 781250000000 : ℝ) * (t - (-37/50 : ℝ)) ^ 1 * ((-14/25 : ℝ) - t) ^ 5 +
      (6672418119 / 19531250000 : ℝ) * (t - (-37/50 : ℝ)) ^ 2 * ((-14/25 : ℝ) - t) ^ 4 +
      (4618420599 / 9765625000 : ℝ) * (t - (-37/50 : ℝ)) ^ 3 * ((-14/25 : ℝ) - t) ^ 3 +
      (1621437921 / 4882812500 : ℝ) * (t - (-37/50 : ℝ)) ^ 4 * ((-14/25 : ℝ) - t) ^ 2 +
      (5514078321 / 48828125000 : ℝ) * (t - (-37/50 : ℝ)) ^ 5 * ((-14/25 : ℝ) - t) ^ 1 +
      (351403377 / 24414062500 : ℝ) * (t - (-37/50 : ℝ)) ^ 6 * ((-14/25 : ℝ) - t) ^ 0 := by unfold q21; ring
  have hnn : 0 ≤ ((-14/25 : ℝ) - (-37/50 : ℝ)) ^ 6 * (2 / 100 - q21 t) := by rw [hid]; positivity
  nlinarith

private lemma lo3_min {t : ℝ} (ha : (-11/100 : ℝ) ≤ t) (hb : t ≤ (1/10 : ℝ)) : 0 ≤ q21 t + 15 / 1000 := by
  have hba : (0 : ℝ) < ((1/10 : ℝ) - (-11/100 : ℝ)) ^ 6 := by norm_num
  have h1 : 0 ≤ t - (-11/100 : ℝ) := by linarith
  have h2 : 0 ≤ (1/10 : ℝ) - t := by linarith
  have hid : ((1/10 : ℝ) - (-11/100 : ℝ)) ^ 6 * (q21 t + 15 / 1000) =
      (2181510318323 / 100000000000000 : ℝ) * (t - (-11/100 : ℝ)) ^ 0 * ((1/10 : ℝ) - t) ^ 6 +
      (52474407657 / 625000000000 : ℝ) * (t - (-11/100 : ℝ)) ^ 1 * ((1/10 : ℝ) - t) ^ 5 +
      (20295323559 / 200000000000 : ℝ) * (t - (-11/100 : ℝ)) ^ 2 * ((1/10 : ℝ) - t) ^ 4 +
      (90490981 / 2500000000 : ℝ) * (t - (-11/100 : ℝ)) ^ 3 * ((1/10 : ℝ) - t) ^ 3 +
      (39197109 / 2000000000 : ℝ) * (t - (-11/100 : ℝ)) ^ 4 * ((1/10 : ℝ) - t) ^ 2 +
      (5764689 / 125000000 : ℝ) * (t - (-11/100 : ℝ)) ^ 5 * ((1/10 : ℝ) - t) ^ 1 +
      (2299073 / 100000000 : ℝ) * (t - (-11/100 : ℝ)) ^ 6 * ((1/10 : ℝ) - t) ^ 0 := by unfold q21; ring
  have hnn : 0 ≤ ((1/10 : ℝ) - (-11/100 : ℝ)) ^ 6 * (q21 t + 15 / 1000) := by rw [hid]; positivity
  nlinarith

private lemma lo3_max {t : ℝ} (ha : (-11/100 : ℝ) ≤ t) (hb : t ≤ (1/10 : ℝ)) : 0 ≤ 2 / 100 - q21 t := by
  have hba : (0 : ℝ) < ((1/10 : ℝ) - (-11/100 : ℝ)) ^ 6 := by norm_num
  have h1 : 0 ≤ t - (-11/100 : ℝ) := by linarith
  have h2 : 0 ≤ (1/10 : ℝ) - t := by linarith
  have hid : ((1/10 : ℝ) - (-11/100 : ℝ)) ^ 6 * (2 / 100 - q21 t) =
      (1318489681677 / 100000000000000 : ℝ) * (t - (-11/100 : ℝ)) ^ 0 * ((1/10 : ℝ) - t) ^ 6 +
      (78775592343 / 625000000000 : ℝ) * (t - (-11/100 : ℝ)) ^ 1 * ((1/10 : ℝ) - t) ^ 5 +
      (84704676441 / 200000000000 : ℝ) * (t - (-11/100 : ℝ)) ^ 2 * ((1/10 : ℝ) - t) ^ 4 +
      (1659509019 / 2500000000 : ℝ) * (t - (-11/100 : ℝ)) ^ 3 * ((1/10 : ℝ) - t) ^ 3 +
      (1010802891 / 2000000000 : ℝ) * (t - (-11/100 : ℝ)) ^ 4 * ((1/10 : ℝ) - t) ^ 2 +
      (20485311 / 125000000 : ℝ) * (t - (-11/100 : ℝ)) ^ 5 * ((1/10 : ℝ) - t) ^ 1 +
      (1200927 / 100000000 : ℝ) * (t - (-11/100 : ℝ)) ^ 6 * ((1/10 : ℝ) - t) ^ 0 := by unfold q21; ring
  have hnn : 0 ≤ ((1/10 : ℝ) - (-11/100 : ℝ)) ^ 6 * (2 / 100 - q21 t) := by rw [hid]; positivity
  nlinarith

private lemma hi_min {t : ℝ} (ha : (61/100 : ℝ) ≤ t) (hb : t ≤ (69/100 : ℝ)) : 0 ≤ q21 t - 97 / 100 := by
  have hba : (0 : ℝ) < ((69/100 : ℝ) - (61/100 : ℝ)) ^ 6 := by norm_num
  have h1 : 0 ≤ t - (61/100 : ℝ) := by linarith
  have h2 : 0 ≤ (69/100 : ℝ) - t := by linarith
  have hid : ((69/100 : ℝ) - (61/100 : ℝ)) ^ 6 * (q21 t - 97 / 100) =
      (2736529460323 / 100000000000000 : ℝ) * (t - (61/100 : ℝ)) ^ 0 * ((69/100 : ℝ) - t) ^ 6 +
      (13219986177601 / 50000000000000 : ℝ) * (t - (61/100 : ℝ)) ^ 1 * ((69/100 : ℝ) - t) ^ 5 +
      (16691452171929 / 20000000000000 : ℝ) * (t - (61/100 : ℝ)) ^ 2 * ((69/100 : ℝ) - t) ^ 4 +
      (6109905641147 / 5000000000000 : ℝ) * (t - (61/100 : ℝ)) ^ 3 * ((69/100 : ℝ) - t) ^ 3 +
      (17803785473289 / 20000000000000 : ℝ) * (t - (61/100 : ℝ)) ^ 4 * ((69/100 : ℝ) - t) ^ 2 +
      (14742104110881 / 50000000000000 : ℝ) * (t - (61/100 : ℝ)) ^ 5 * ((69/100 : ℝ) - t) ^ 1 +
      (2909455913683 / 100000000000000 : ℝ) * (t - (61/100 : ℝ)) ^ 6 * ((69/100 : ℝ) - t) ^ 0 := by unfold q21; ring
  have hnn : 0 ≤ ((69/100 : ℝ) - (61/100 : ℝ)) ^ 6 * (q21 t - 97 / 100) := by rw [hid]; positivity
  nlinarith

private lemma hi_max {t : ℝ} (ha : (61/100 : ℝ) ≤ t) (hb : t ≤ (69/100 : ℝ)) : 0 ≤ 104 / 100 - q21 t := by
  have hba : (0 : ℝ) < ((69/100 : ℝ) - (61/100 : ℝ)) ^ 6 := by norm_num
  have h1 : 0 ≤ t - (61/100 : ℝ) := by linarith
  have h2 : 0 ≤ (69/100 : ℝ) - t := by linarith
  have hid : ((69/100 : ℝ) - (61/100 : ℝ)) ^ 6 * (104 / 100 - q21 t) =
      (4263470539677 / 100000000000000 : ℝ) * (t - (61/100 : ℝ)) ^ 0 * ((69/100 : ℝ) - t) ^ 6 +
      (7780013822399 / 50000000000000 : ℝ) * (t - (61/100 : ℝ)) ^ 1 * ((69/100 : ℝ) - t) ^ 5 +
      (4308547828071 / 20000000000000 : ℝ) * (t - (61/100 : ℝ)) ^ 2 * ((69/100 : ℝ) - t) ^ 4 +
      (890094358853 / 5000000000000 : ℝ) * (t - (61/100 : ℝ)) ^ 3 * ((69/100 : ℝ) - t) ^ 3 +
      (3196214526711 / 20000000000000 : ℝ) * (t - (61/100 : ℝ)) ^ 4 * ((69/100 : ℝ) - t) ^ 2 +
      (6257895889119 / 50000000000000 : ℝ) * (t - (61/100 : ℝ)) ^ 5 * ((69/100 : ℝ) - t) ^ 1 +
      (4090544086317 / 100000000000000 : ℝ) * (t - (61/100 : ℝ)) ^ 6 * ((69/100 : ℝ) - t) ^ 0 := by unfold q21; ring
  have hnn : 0 ≤ ((69/100 : ℝ) - (61/100 : ℝ)) ^ 6 * (104 / 100 - q21 t) := by rw [hid]; positivity
  nlinarith


private lemma q21_bounds_of_h21_eq_zero {t : ℝ} (hlo : -1 ≤ t) (hhi : t ≤ 1) (hz : h21 t = 0) :
    (t ≤ 1 / 2 → -(15 / 1000 : ℝ) ≤ q21 t ∧ q21 t ≤ 2 / 100) ∧
    (1 / 2 < t → (97 / 100 : ℝ) ≤ q21 t ∧ q21 t ≤ 104 / 100) := by
  have hloc : ((-1 : ℝ) ≤ t ∧ t ≤ -99 / 100) ∨
      ((-74 / 100 : ℝ) ≤ t ∧ t ≤ -56 / 100) ∨
      ((-11 / 100 : ℝ) ≤ t ∧ t ≤ 10 / 100) ∨
      ((61 / 100 : ℝ) ≤ t ∧ t ≤ 69 / 100) := by
    by_cases c1 : t ≤ -99 / 100
    · exact Or.inl ⟨hlo, c1⟩
    · by_cases c2 : t ≤ -86 / 100
      · exfalso; linarith [h21_pos_gap1 (t := t) (by linarith) (by linarith)]
      · by_cases c3 : t ≤ -74 / 100
        · exfalso; linarith [h21_pos_gap2 (t := t) (by linarith) (by linarith)]
        · by_cases c4 : t ≤ -56 / 100
          · exact Or.inr (Or.inl ⟨by linarith, c4⟩)
          · by_cases c5 : t ≤ -33 / 100
            · exfalso; linarith [h21_pos_gap3 (t := t) (by linarith) (by linarith)]
            · by_cases c6 : t ≤ -11 / 100
              · exfalso; linarith [h21_pos_gap4 (t := t) (by linarith) (by linarith)]
              · by_cases c7 : t ≤ 10 / 100
                · exact Or.inr (Or.inr (Or.inl ⟨by linarith, c7⟩))
                · by_cases c8 : t ≤ 35 / 100
                  · exfalso; linarith [h21_pos_gap5 (t := t) (by linarith) (by linarith)]
                  · by_cases c9 : t ≤ 61 / 100
                    · exfalso; linarith [h21_pos_gap6 (t := t) (by linarith) (by linarith)]
                    · by_cases c10 : t ≤ 69 / 100
                      · exact Or.inr (Or.inr (Or.inr ⟨by linarith, c10⟩))
                      · exfalso; linarith [h21_pos_gap7 (t := t) (by linarith) (by linarith)]
  constructor
  · intro hle
    rcases hloc with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨by linarith [lo1_min (t := t) (by linarith) (by linarith)],
             by linarith [lo1_max (t := t) (by linarith) (by linarith)]⟩
    · exact ⟨by linarith [lo2_min (t := t) (by linarith) (by linarith)],
             by linarith [lo2_max (t := t) (by linarith) (by linarith)]⟩
    · exact ⟨by linarith [lo3_min (t := t) (by linarith) (by linarith)],
             by linarith [lo3_max (t := t) (by linarith) (by linarith)]⟩
    · linarith
  · intro hgt
    rcases hloc with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · linarith
    · linarith
    · linarith
    · exact ⟨by linarith [hi_min (t := t) (by linarith) (by linarith)],
             by linarith [hi_max (t := t) (by linarith) (by linarith)]⟩

private lemma card_ne_21 {X : Finset S2} (hX : IsDesign 7 X) : X.card ≠ 21 := by
  classical
  intro hcard
  obtain ⟨x, hx⟩ := design_nonempty hX
  have hs := g_sum_erase hX hx
  rw [hcard] at hs
  norm_num at hs
  have hle : ∀ y ∈ X.erase x, g (dot x y) ≤ 1 := by
    intro y hy
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    have h := g_le_r_sq hX hx (Finset.mem_of_mem_erase hy) hxy (by omega)
    rw [hcard] at h
    norm_num at h
    exact h
  have hcard_er : (X.erase x).card = 20 := by
    rw [Finset.card_erase_of_mem hx, hcard]
  have hdiff_zero : ∑ y ∈ X.erase x, (1 - g (dot x y)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_er, nsmul_eq_mul, mul_one]
    norm_num
    linarith
  have hgeq1 : ∀ y ∈ X.erase x, g (dot x y) = 1 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y hy => sub_nonneg.mpr (hle y hy))).mp hdiff_zero
    intro y hy
    linarith [h0 y hy]
  have hh0 : ∀ y ∈ X.erase x, h21 (dot x y) = 0 := by
    intro y hy
    have hg1 := hgeq1 y hy
    unfold g at hg1
    unfold h21
    linarith
  have hne : (X.card : ℝ) ≠ 0 := by rw [hcard]; norm_num
  have hm : ∀ (k : ℕ), k ≤ 7 → ∑ y ∈ X, dot x y ^ k =
      21 * (if k % 2 = 1 then 0 else 1 / ((k : ℝ) + 1)) := fun k hk => by
    have h := design_dot_pow hX x k hk
    have h1 := (inv_mul_eq_iff_eq_mul₀ hne).mp h
    rw [hcard] at h1
    exact_mod_cast h1
  have hqsum_all : ∑ y ∈ X, q21 (dot x y) = 21 * (-(1 / 100 : ℝ) + (162 / 100 : ℝ) / 3 +
      (102 / 100 : ℝ) / 5 - (457 / 100 : ℝ) / 7) := by
    have hexp : ∀ y : S2, q21 (dot x y) =
        (-(1 / 100 : ℝ)) * dot x y ^ 0 + (-(3 / 100 : ℝ)) * dot x y ^ 1 +
        (162 / 100 : ℝ) * dot x y ^ 2 + (476 / 100 : ℝ) * dot x y ^ 3 +
        (102 / 100 : ℝ) * dot x y ^ 4 + (-(667 / 100 : ℝ)) * dot x y ^ 5 +
        (-(457 / 100 : ℝ)) * dot x y ^ 6 := fun y => by
      unfold q21; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hm 0 (by decide), hm 1 (by decide), hm 2 (by decide), hm 3 (by decide),
      hm 4 (by decide), hm 5 (by decide), hm 6 (by decide)]
    norm_num
  have hqsplit := Finset.add_sum_erase X (fun y => q21 (dot x y)) hx
  have hq1 : q21 (dot x x) = -(388 / 100 : ℝ) := by
    rw [dot_self]; unfold q21; norm_num
  have hqsum : ∑ y ∈ X.erase x, q21 (dot x y) = 698 / 125 := by
    linarith [hqsum_all, hqsplit, hq1]
  let Hi := (X.erase x).filter (fun y => 1 / 2 < dot x y)
  let Lo := (X.erase x).filter (fun y => ¬ (1 / 2 < dot x y))
  have hcard_part : Hi.card + Lo.card = 20 := by
    have hsum1 := Finset.sum_filter_add_sum_filter_not (X.erase x)
      (fun y => 1 / 2 < dot x y) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum1
    change Hi.card + Lo.card = (X.erase x).card at hsum1
    omega
  have hsum_part : ∑ y ∈ X.erase x, q21 (dot x y) =
      (∑ y ∈ Hi, q21 (dot x y)) + (∑ y ∈ Lo, q21 (dot x y)) := by
    exact (Finset.sum_filter_add_sum_filter_not (X.erase x) (fun y => 1 / 2 < dot x y)
      (fun y => q21 (dot x y))).symm
  have hHi_lo : (97 / 100 : ℝ) * (Hi.card : ℝ) ≤ ∑ y ∈ Hi, q21 (dot x y) := by
    calc (97 / 100 : ℝ) * (Hi.card : ℝ)
        = ∑ _y ∈ Hi, (97 / 100 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ y ∈ Hi, q21 (dot x y) := by
          apply Finset.sum_le_sum
          intro y hy
          have hmem := (Finset.mem_filter.mp hy).1
          have hgt := (Finset.mem_filter.mp hy).2
          exact ((q21_bounds_of_h21_eq_zero (dot_ge_neg_one x y) (dot_le_one x y)
            (hh0 y hmem)).2 hgt).1
  have hHi_hi : ∑ y ∈ Hi, q21 (dot x y) ≤ (104 / 100 : ℝ) * (Hi.card : ℝ) := by
    calc ∑ y ∈ Hi, q21 (dot x y)
        ≤ ∑ _y ∈ Hi, (104 / 100 : ℝ) := by
          apply Finset.sum_le_sum
          intro y hy
          have hmem := (Finset.mem_filter.mp hy).1
          have hgt := (Finset.mem_filter.mp hy).2
          exact ((q21_bounds_of_h21_eq_zero (dot_ge_neg_one x y) (dot_le_one x y)
            (hh0 y hmem)).2 hgt).2
      _ = (104 / 100 : ℝ) * (Hi.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hLo_lo : (-(15 / 1000 : ℝ)) * (Lo.card : ℝ) ≤ ∑ y ∈ Lo, q21 (dot x y) := by
    calc (-(15 / 1000 : ℝ)) * (Lo.card : ℝ)
        = ∑ _y ∈ Lo, (-(15 / 1000 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ y ∈ Lo, q21 (dot x y) := by
          apply Finset.sum_le_sum
          intro y hy
          have hmem := (Finset.mem_filter.mp hy).1
          have hle : dot x y ≤ 1 / 2 := not_lt.mp (Finset.mem_filter.mp hy).2
          exact ((q21_bounds_of_h21_eq_zero (dot_ge_neg_one x y) (dot_le_one x y)
            (hh0 y hmem)).1 hle).1
  have hLo_hi : ∑ y ∈ Lo, q21 (dot x y) ≤ (2 / 100 : ℝ) * (Lo.card : ℝ) := by
    calc ∑ y ∈ Lo, q21 (dot x y)
        ≤ ∑ _y ∈ Lo, (2 / 100 : ℝ) := by
          apply Finset.sum_le_sum
          intro y hy
          have hmem := (Finset.mem_filter.mp hy).1
          have hle : dot x y ≤ 1 / 2 := not_lt.mp (Finset.mem_filter.mp hy).2
          exact ((q21_bounds_of_h21_eq_zero (dot_ge_neg_one x y) (dot_le_one x y)
            (hh0 y hmem)).1 hle).2
      _ = (2 / 100 : ℝ) * (Lo.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hLo_cast : (Lo.card : ℝ) = 20 - (Hi.card : ℝ) := by
    have : (Hi.card : ℝ) + (Lo.card : ℝ) = 20 := by exact_mod_cast hcard_part
    linarith
  have hHi_lt6 : (Hi.card : ℝ) < 6 := by linarith
  have hHi_gt5 : (5 : ℝ) < (Hi.card : ℝ) := by linarith
  have h1 : Hi.card < 6 := by exact_mod_cast hHi_lt6
  have h2 : 5 < Hi.card := by exact_mod_cast hHi_gt5
  omega

private lemma card_ge_22 {X : Finset S2} (hX : IsDesign 7 X) : 22 ≤ X.card := by
  have h20 := card_ge_20 hX
  have hne20 := card_ne_20 hX
  have hne21 := card_ne_21 hX
  omega

end OMA.Proof_oeis_a076868_R1_H3_R1_H2

theorem OMA.solution : OMA.R_oeis_a076868_R1_H3_R1.H2 :=
  ⟨OMA.Proof_oeis_a076868_R1_H3_R1_H2.exists_design_24,
   fun _ hX => OMA.Proof_oeis_a076868_R1_H3_R1_H2.card_ge_22 hX⟩
