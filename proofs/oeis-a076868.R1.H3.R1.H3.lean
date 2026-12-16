import OMAReductions.R_oeis_a076868_R1_H3_R1

/-!
Proof of `OMA.R_oeis_a076868_R1_H3_R1.H3`:
Given a spherical 7-design `X` on S^2 of size `N ∈ {22, 23}`, enumerate `X` by `Fin N`
and take `d x y = ⟨pts x, pts y⟩` and `P k = (legP k).eval` (the Legendre polynomials).
1. Symmetry, diagonal `1`, base values, and 3-term recurrence are immediate.
2. The reproducing-kernel identity `avg_u (P_i(x·u) P_j(y·u)) = δ_{ij}/(2i+1) P_i(x·y)`
   is proved for ALL `i, j : ℕ` via rotational invariance around `e₀`, Sturm-Liouville
   orthogonality of `legP`, and Fubini on `S² × S²`.
   - For `i + j ≤ 7`, the 7-design property turns `avg_u` into the exact design sum.
   - For every `i : ℕ` (in particular `i ≤ 18`), `∑ x, ∑ y, P_i(d x y) = (2i+1) avg_u ((∑ x, P_i(x·u))²) ≥ 0`.
3. For distinct `x, y, z`: `|a|, |b|, |c| ≤ 1`, `1 + 2abc - a² - b² - c² = det(x,y,z)² ≥ 0`,
   and the `2×2` and `3×3` principal minors of the complementary rank-`(N-20)` Hermitian
   spinor projection `N (I - K)` give `g a ≤ r²` and the cubic triple inequality.
-/

open OMA.S_oeis_a076868 MeasureTheory MvPolynomial Finset
open scoped BigOperators Pointwise

noncomputable section

namespace OMA.Proof_oeis_a076868_R1_H3_R1_H3

private abbrev V := EuclideanSpace ℝ (Fin 3)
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

private lemma abs_dot_le_one (x y : S2) : |dot x y| ≤ 1 :=
  abs_le.mpr ⟨dot_ge_neg_one x y, dot_le_one x y⟩

private lemma dot_eq_inner (x y : S2) : dot x y = @inner ℝ V _ (x : V) (y : V) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dot, coord, dotProduct, Fin.sum_univ_three, mul_comm, add_assoc]

private lemma cont_coord (i : Fin 3) : Continuous (coord i) := by
  unfold coord; fun_prop

private lemma cont_dot_right (x : S2) : Continuous (fun y => dot x y) := by
  unfold dot coord; fun_prop

private lemma cont_dot_pair : Continuous (fun p : S2 × S2 => dot p.1 p.2) := by
  unfold dot coord; fun_prop

private def pt (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : S2 :=
  ⟨WithLp.toLp 2 ![a, b, c], by
    rw [Metric.mem_sphere, dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, ← add_assoc] using h⟩

private def e0 : S2 := pt 1 0 0 (by norm_num)

private lemma dot_e0 (y : S2) : dot e0 y = coord 0 y := by
  simp [dot, e0, pt, coord]

-- ============================================================
-- Section 1: Sphere measure symmetries, Householder, rot12, rotPair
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

private def avgC (f : S2 → ℂ) : ℂ := ((σ Set.univ).toReal⁻¹ : ℂ) * ∫ x, f x ∂σ

private lemma sigma_univ_toReal_pos : 0 < (σ Set.univ).toReal :=
  ENNReal.toReal_pos (Measure.measure_univ_pos.mpr (Measure.toSphere_ne_zero _)).ne'
    (measure_ne_top _ _)

private lemma symmAvg (f : S2 → ℝ) (hf : Continuous f) (e : V ≃ₗᵢ[ℝ] V) :
    avg (fun x => f (act e x)) = avg f := by
  have hm : Measurable (act e) :=
    (show Continuous (act e) from (e.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  unfold avg
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, invM]

private lemma symmAvgC (f : S2 → ℂ) (hf : Continuous f) (e : V ≃ₗᵢ[ℝ] V) :
    avgC (fun x => f (act e x)) = avgC f := by
  have hm : Measurable (act e) :=
    (show Continuous (act e) from (e.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  unfold avgC
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, invM]

private lemma intC {f : S2 → ℝ} (hf : Continuous f) : Integrable f σ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma intCC {f : S2 → ℂ} (hf : Continuous f) : Integrable f σ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma avgConst (r : ℝ) : avg (fun _ => r) = r := by
  have hm : (σ Set.univ).toReal ≠ 0 := sigma_univ_toReal_pos.ne'
  unfold avg
  rw [integral_const, smul_eq_mul, Measure.real, inv_mul_cancel_left₀ hm]

private lemma avg_add {f g : S2 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x + g x) = avg f + avg g := by
  unfold avg
  rw [integral_add (intC hf) (intC hg), mul_add]

private lemma avg_sub {f g : S2 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x - g x) = avg f - avg g := by
  unfold avg
  rw [integral_sub (intC hf) (intC hg), mul_sub]

private lemma avg_const_mul (c : ℝ) {f : S2 → ℝ} :
    avg (fun x => c * f x) = c * avg f := by
  unfold avg
  rw [integral_const_mul]
  ring

private lemma avg_sum {ι : Type*} (s : Finset ι) (f : ι → S2 → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  rw [integral_finsetSum s (fun i hi => intC (hf i hi)), Finset.mul_sum]

private lemma avg_nonneg {f : S2 → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ avg f := by
  unfold avg
  exact mul_nonneg (inv_nonneg.mpr sigma_univ_toReal_pos.le) (integral_nonneg hf)

private lemma avgC_ofReal (f : S2 → ℝ) :
    avgC (fun x => (f x : ℂ)) = (avg f : ℂ) := by
  unfold avgC avg
  have h : ∫ x, (f x : ℂ) ∂σ = ((∫ x, f x ∂σ : ℝ) : ℂ) := integral_ofReal
  rw [h]
  push_cast
  rfl

private lemma avgC_const_mul (c : ℂ) {f : S2 → ℂ} :
    avgC (fun x => c * f x) = c * avgC f := by
  unfold avgC
  rw [integral_const_mul]
  ring

private lemma avgC_sum {ι : Type*} (s : Finset ι) (f : ι → S2 → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    avgC (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avgC (f i) := by
  unfold avgC
  rw [integral_finsetSum s (fun i hi => intCC (hf i hi)), Finset.mul_sum]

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

private def negEquiv : V ≃ₗᵢ[ℝ] V where
  toFun x := -x
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' := neg_add
  map_smul' r x := by simp
  norm_map' := norm_neg

private lemma avg_odd_fun_zero (f : S2 → ℝ) (hf : Continuous f)
    (hodd : ∀ x : S2, f (act negEquiv x) = -f x) : avg f = 0 := by
  have h := symmAvg f hf negEquiv
  have hneg : (fun x => f (act negEquiv x)) = fun x => -f x := funext hodd
  rw [hneg] at h
  have : avg (fun x => -f x) = -avg f := by
    unfold avg; rw [integral_neg]; ring
  linarith

private def householder (x : S2) : V ≃ₗᵢ[ℝ] V :=
  if hx : (x : V) = WithLp.toLp 2 ![1, 0, 0] then LinearIsometryEquiv.refl ℝ V
  else
    let e0v : V := WithLp.toLp 2 ![1, 0, 0]
    let v : V := (x : V) - e0v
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
  · set e0v : V := WithLp.toLp 2 ![1, 0, 0]
    set v : V := (x : V) - e0v
    have he0_norm : ‖e0v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [e0v, Fin.sum_univ_three]
    have hx_norm : ‖(x : V)‖ ^ 2 = 1 := by
      have : ‖(x : V)‖ = 1 := by simp
      rw [this]; norm_num
    have hv_ne : ‖v‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))).ne'
    have hdot : 2 * @inner ℝ V _ e0v v = -‖v‖ ^ 2 := by
      have h1 : ‖v‖ ^ 2 = ‖(x : V)‖ ^ 2 - 2 * @inner ℝ V _ (x : V) e0v + ‖e0v‖ ^ 2 :=
        norm_sub_sq_real (x : V) e0v
      have h2 : @inner ℝ V _ e0v v = @inner ℝ V _ e0v (x : V) - ‖e0v‖ ^ 2 := by
        rw [show v = (x : V) - e0v from rfl, inner_sub_right, real_inner_self_eq_norm_sq]
      rw [real_inner_comm (x : V) e0v] at h2
      linarith
    change e0v - ((2 * @inner ℝ V _ e0v v) / ‖v‖ ^ 2) • v = (x : V)
    rw [hdot, neg_div, div_self hv_ne, neg_one_smul, sub_neg_eq_add]
    exact add_sub_cancel e0v (x : V)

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
    · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have : c * (c * x 1 - s * x 2) + s * (s * x 1 + c * x 2) = (c ^ 2 + s ^ 2) * x 1 := by ring
      rw [this, hcs]; ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have : -s * (c * x 1 - s * x 2) + c * (s * x 1 + c * x 2) = (c ^ 2 + s ^ 2) * x 2 := by ring
      rw [this, hcs]; ring
  right_inv x := by
    ext j; fin_cases j
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have : c * (c * x 1 + s * x 2) - s * (-s * x 1 + c * x 2) = (c ^ 2 + s ^ 2) * x 1 := by ring
      rw [this, hcs]; ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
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
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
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
    let R0 := rot12 c s hcs
    let e := R0.trans H
    refine ⟨e, r, htr, fun z => ?_, fun z => ?_⟩
    · have h1 := coord_zero_householder x (act R0 z)
      simpa [e, act, R0, rot12, coord] using h1
    · rw [dot_eq_inner]
      change @inner ℝ V _ (y : V) (H (R0 (z : V))) = _
      have hy_eq : (y : V) = H (y' : V) := by simp [y', act, H]
      rw [hy_eq, H.inner_map_map]
      change @inner ℝ V _ (y' : V) ((act R0 z : S2) : V) = _
      rw [← dot_eq_inner]
      have hc1 : coord 1 y' = c * r := by dsimp [c]; field_simp [hr0]
      have hs1 : coord 2 y' = s * r := by dsimp [s]; field_simp [hr0]
      change coord 0 y' * coord 0 (act R0 z) + coord 1 y' * coord 1 (act R0 z) +
          coord 2 y' * coord 2 (act R0 z) = _
      rw [hy'0, hc1, hs1]
      simp only [act, R0, rot12, coord, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have : dot x y * (z : V).ofLp 0 + c * r * (c * (z : V).ofLp 1 - s * (z : V).ofLp 2) +
          s * r * (s * (z : V).ofLp 1 + c * (z : V).ofLp 2) =
          dot x y * (z : V).ofLp 0 + (c ^ 2 + s ^ 2) * r * (z : V).ofLp 1 := by ring
      rw [this, hcs]; ring

-- ============================================================
-- Section 2: Legendre polynomials and 1D orthogonality on [-1, 1]
-- ============================================================

private def legP : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | k + 2 =>
      Polynomial.C (1 / ((k : ℝ) + 2)) *
        (Polynomial.C (2 * (k : ℝ) + 3) * Polynomial.X * legP (k + 1) -
         Polynomial.C ((k : ℝ) + 1) * legP k)

private def leg (k : ℕ) (t : ℝ) : ℝ := (legP k).eval t

private lemma leg_zero (t : ℝ) : leg 0 t = 1 := by
  simp [leg, legP]

private lemma leg_one (t : ℝ) : leg 1 t = t := by
  simp [leg, legP]

private lemma legP_rec (k : ℕ) :
    Polynomial.C ((k : ℝ) + 2) * legP (k + 2) =
      Polynomial.C (2 * (k : ℝ) + 3) * Polynomial.X * legP (k + 1) -
      Polynomial.C ((k : ℝ) + 1) * legP k := by
  rw [legP, ← mul_assoc, ← map_mul]
  have hne : (k : ℝ) + 2 ≠ 0 := by positivity
  rw [mul_one_div_cancel hne, map_one, one_mul]

private lemma leg_rec (k : ℕ) (t : ℝ) :
    ((k : ℝ) + 2) * leg (k + 2) t =
      (2 * (k : ℝ) + 3) * t * leg (k + 1) t - ((k : ℝ) + 1) * leg k t := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval t) (legP_rec k)
  simpa [leg, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X] using h

private lemma legP_eval_one_aux (k : ℕ) :
    (legP k).eval 1 = 1 ∧ (legP (k + 1)).eval 1 = 1 := by
  induction k with
  | zero => simp [legP]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h := leg_rec k 1
    simp only [leg, ih.1, ih.2] at h
    have hne : (k : ℝ) + 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    linarith

private lemma legP_eval_one (k : ℕ) : (legP k).eval 1 = 1 :=
  (legP_eval_one_aux k).1

private lemma legP_deg_aux (k : ℕ) :
    ((legP k).natDegree = k ∧ 0 < (legP k).coeff k) ∧
    ((legP (k + 1)).natDegree = k + 1 ∧ 0 < (legP (k + 1)).coeff (k + 1)) := by
  induction k with
  | zero =>
    simp [legP]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hd0 : (legP k).natDegree = k := ih.1.1
    have hd1 : (legP (k + 1)).natDegree = k + 1 := ih.2.1
    have hc1 : 0 < (legP (k + 1)).coeff (k + 1) := ih.2.2
    have hle : (legP (k + 2)).natDegree ≤ k + 2 := by
      rw [legP]
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_mul_le).trans ?_
        have hCX : (Polynomial.C (2 * (k : ℝ) + 3) * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
        omega
      · refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C]; omega
    have hcoeff : (legP (k + 2)).coeff (k + 2) =
        (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) * (legP (k + 1)).coeff (k + 1) := by
      have h := congrArg (fun p : Polynomial ℝ => p.coeff (k + 2)) (legP_rec k)
      have h0 : (legP k).coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, mul_assoc,
        Polynomial.coeff_X_mul, h0, mul_zero, sub_zero] at h
      have hne : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hne]
      linarith
    have hc2 : 0 < (legP (k + 2)).coeff (k + 2) := by
      rw [hcoeff]
      positivity
    have hge : k + 2 ≤ (legP (k + 2)).natDegree :=
      Polynomial.le_natDegree_of_ne_zero hc2.ne'
    exact ⟨le_antisymm hle hge, hc2⟩

private lemma legP_natDegree (k : ℕ) : (legP k).natDegree = k :=
  (legP_deg_aux k).1.1

private lemma legP_leadingCoeff_pos (k : ℕ) : 0 < (legP k).coeff k :=
  (legP_deg_aux k).1.2

private lemma legP_deriv_pair (k : ℕ) :
    Polynomial.derivative (legP (k + 1)) =
      Polynomial.X * Polynomial.derivative (legP k) + Polynomial.C ((k : ℝ) + 1) * legP k ∧
    Polynomial.X * Polynomial.derivative (legP (k + 1)) - Polynomial.derivative (legP k) =
      Polynomial.C ((k : ℝ) + 1) * legP (k + 1) := by
  induction k with
  | zero =>
    constructor <;> simp [legP]
  | succ k ih =>
    have hA := ih.1
    have hB := ih.2
    have hrec := legP_rec k
    have hdrec := congrArg Polynomial.derivative hrec
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_C,
      Polynomial.derivative_X, zero_mul, zero_add, mul_one] at hdrec
    have hA1_mul : Polynomial.C ((k : ℝ) + 2) * Polynomial.derivative (legP (k + 2)) =
        Polynomial.C ((k : ℝ) + 2) *
          (Polynomial.X * Polynomial.derivative (legP (k + 1)) +
           Polynomial.C ((k : ℝ) + 2) * legP (k + 1)) := by
      have hPk' : Polynomial.derivative (legP k) =
          Polynomial.X * Polynomial.derivative (legP (k + 1)) -
          Polynomial.C ((k : ℝ) + 1) * legP (k + 1) := by
        calc Polynomial.derivative (legP k)
            = Polynomial.X * Polynomial.derivative (legP (k + 1)) -
              (Polynomial.X * Polynomial.derivative (legP (k + 1)) - Polynomial.derivative (legP k)) := by
                ring
          _ = Polynomial.X * Polynomial.derivative (legP (k + 1)) -
              Polynomial.C ((k : ℝ) + 1) * legP (k + 1) := by rw [hB]
      rw [hdrec, hPk']
      have hC1 : Polynomial.C (2 * (k : ℝ) + 3) =
          Polynomial.C ((k : ℝ) + 2) + Polynomial.C ((k : ℝ) + 1) := by
        rw [← map_add]; congr 1; ring
      have hC2 : Polynomial.C ((k : ℝ) + 2) * Polynomial.C ((k : ℝ) + 2) =
          Polynomial.C (2 * (k : ℝ) + 3) + Polynomial.C ((k : ℝ) + 1) * Polynomial.C ((k : ℝ) + 1) := by
        rw [← map_mul, ← map_mul, ← map_add]; congr 1; ring
      linear_combination (Polynomial.X * Polynomial.derivative (legP (k + 1))) * hC1 +
        legP (k + 1) * (-hC2)
    have hCne : Polynomial.C ((k : ℝ) + 2) ≠ (0 : Polynomial ℝ) :=
      Polynomial.C_ne_zero.mpr (by positivity)
    have hA1 : Polynomial.derivative (legP (k + 2)) =
        Polynomial.X * Polynomial.derivative (legP (k + 1)) +
        Polynomial.C ((k : ℝ) + 2) * legP (k + 1) :=
      mul_left_cancel₀ hCne hA1_mul
    have hX2 : (Polynomial.X ^ 2 - 1) * Polynomial.derivative (legP (k + 1)) =
        Polynomial.C ((k : ℝ) + 1) * (Polynomial.X * legP (k + 1) - legP k) := by
      calc (Polynomial.X ^ 2 - 1) * Polynomial.derivative (legP (k + 1))
          = Polynomial.X * (Polynomial.X * Polynomial.derivative (legP (k + 1)) -
              Polynomial.derivative (legP k)) -
            (Polynomial.derivative (legP (k + 1)) - Polynomial.X * Polynomial.derivative (legP k)) := by
              ring
        _ = Polynomial.X * (Polynomial.C ((k : ℝ) + 1) * legP (k + 1)) -
            Polynomial.C ((k : ℝ) + 1) * legP k := by rw [hB, hA]; ring
        _ = Polynomial.C ((k : ℝ) + 1) * (Polynomial.X * legP (k + 1) - legP k) := by ring
    have hB1 : Polynomial.X * Polynomial.derivative (legP (k + 2)) -
        Polynomial.derivative (legP (k + 1)) =
        Polynomial.C ((k : ℝ) + 2) * legP (k + 2) := by
      rw [hA1, hrec]
      have hC1 : Polynomial.C (2 * (k : ℝ) + 3) =
          Polynomial.C ((k : ℝ) + 2) + Polynomial.C ((k : ℝ) + 1) := by
        rw [← map_add]; congr 1; ring
      linear_combination hX2 - (Polynomial.X * legP (k + 1)) * hC1
    exact ⟨by convert hA1 using 2; push_cast; ring,
           by convert hB1 using 2; push_cast; ring⟩

private lemma legP_ode (k : ℕ) :
    Polynomial.derivative ((1 - Polynomial.X ^ 2) * Polynomial.derivative (legP k)) =
      -Polynomial.C ((k : ℝ) * ((k : ℝ) + 1)) * legP k := by
  cases k with
  | zero =>
    simp [legP]
  | succ k =>
    have ⟨hA, hB⟩ := legP_deriv_pair k
    have hX2 : (1 - Polynomial.X ^ 2) * Polynomial.derivative (legP (k + 1)) =
        -Polynomial.C ((k : ℝ) + 1) * (Polynomial.X * legP (k + 1) - legP k) := by
      calc (1 - Polynomial.X ^ 2) * Polynomial.derivative (legP (k + 1))
          = (Polynomial.derivative (legP (k + 1)) - Polynomial.X * Polynomial.derivative (legP k)) -
            Polynomial.X * (Polynomial.X * Polynomial.derivative (legP (k + 1)) -
              Polynomial.derivative (legP k)) := by ring
        _ = Polynomial.C ((k : ℝ) + 1) * legP k -
            Polynomial.X * (Polynomial.C ((k : ℝ) + 1) * legP (k + 1)) := by rw [hB, hA]; ring
        _ = -Polynomial.C ((k : ℝ) + 1) * (Polynomial.X * legP (k + 1) - legP k) := by ring
    rw [hX2]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_neg, Polynomial.derivative_C,
      Polynomial.derivative_sub, Polynomial.derivative_X, neg_zero, zero_mul, zero_add, one_mul]
    have hsub : legP (k + 1) + Polynomial.X * Polynomial.derivative (legP (k + 1)) -
        Polynomial.derivative (legP k) = Polynomial.C ((k : ℝ) + 2) * legP (k + 1) := by
      have h1 : legP (k + 1) + Polynomial.X * Polynomial.derivative (legP (k + 1)) -
          Polynomial.derivative (legP k) =
          legP (k + 1) + (Polynomial.X * Polynomial.derivative (legP (k + 1)) -
            Polynomial.derivative (legP k)) := by ring
      rw [h1, hB]
      have hC : Polynomial.C ((k : ℝ) + 2) = 1 + Polynomial.C ((k : ℝ) + 1) := by
        rw [← map_one Polynomial.C, ← map_add]; congr 1; ring
      rw [hC]; ring
    rw [hsub]
    have hCm : -Polynomial.C ((k : ℝ) + 1) * Polynomial.C ((k : ℝ) + 2) =
        -Polynomial.C (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) := by
      push_cast
      rw [neg_mul, ← map_mul]
      congr 2; ring
    rw [← mul_assoc, hCm]

private def ip1 (p q : Polynomial ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, p.eval t * q.eval t

private lemma integral_deriv_vanish (h : Polynomial ℝ) :
    ∫ t in (-1 : ℝ)..1, (Polynomial.derivative ((1 - Polynomial.X ^ 2) * h)).eval t = 0 := by
  let F : Polynomial ℝ := (1 - Polynomial.X ^ 2) * h
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun x => F.eval x)
      ((Polynomial.derivative F).eval t) t := fun t _ => F.hasDerivAt t
  have hint : IntervalIntegrable (fun t => (Polynomial.derivative F).eval t) volume (-1 : ℝ) 1 :=
    (Polynomial.continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

private lemma ip1_symm_L (p q : Polynomial ℝ) :
    ip1 (Polynomial.derivative ((1 - Polynomial.X ^ 2) * Polynomial.derivative p)) q =
      ip1 p (Polynomial.derivative ((1 - Polynomial.X ^ 2) * Polynomial.derivative q)) := by
  have hid :
      Polynomial.derivative ((1 - Polynomial.X ^ 2) * Polynomial.derivative p) * q -
      p * Polynomial.derivative ((1 - Polynomial.X ^ 2) * Polynomial.derivative q) =
      Polynomial.derivative ((1 - Polynomial.X ^ 2) *
        (Polynomial.derivative p * q - p * Polynomial.derivative q)) := by
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_pow, Polynomial.derivative_X, Nat.cast_ofNat, pow_one, mul_one,
      zero_sub]
    ring
  have h0 := integral_deriv_vanish (Polynomial.derivative p * q - p * Polynomial.derivative q)
  rw [← hid] at h0
  simp only [Polynomial.eval_sub, Polynomial.eval_mul] at h0
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun t =>
      (Polynomial.derivative ((1 - Polynomial.X ^ 2) * Polynomial.derivative p)).eval t * q.eval t)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t =>
      p.eval t * (Polynomial.derivative ((1 - Polynomial.X ^ 2) * Polynomial.derivative q)).eval t)).intervalIntegrable _ _)] at h0
  unfold ip1
  linarith

private lemma ip1_C_mul_left (c : ℝ) (p q : Polynomial ℝ) :
    ip1 (Polynomial.C c * p) q = c * ip1 p q := by
  unfold ip1
  have h : (fun t => (Polynomial.C c * p).eval t * q.eval t) =
      fun t => c * (p.eval t * q.eval t) := by
    ext t; simp [mul_assoc]
  rw [h, intervalIntegral.integral_const_mul]
  ring

private lemma ip1_C_mul_right (c : ℝ) (p q : Polynomial ℝ) :
    ip1 p (Polynomial.C c * q) = c * ip1 p q := by
  unfold ip1
  have h : (fun t => p.eval t * (Polynomial.C c * q).eval t) =
      fun t => c * (p.eval t * q.eval t) := by
    ext t; simp; ring
  rw [h, intervalIntegral.integral_const_mul]
  ring

private lemma ip1_comm (p q : Polynomial ℝ) : ip1 p q = ip1 q p := by
  unfold ip1
  congr 1
  apply intervalIntegral.integral_congr
  intro t _; ring

private lemma ip1_add_right (p q r : Polynomial ℝ) :
    ip1 p (q + r) = ip1 p q + ip1 p r := by
  unfold ip1
  have h : (fun t => p.eval t * (q + r).eval t) =
      fun t => p.eval t * q.eval t + p.eval t * r.eval t := by
    ext t; simp [mul_add]
  rw [h, intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun t => p.eval t * q.eval t)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t => p.eval t * r.eval t)).intervalIntegrable _ _)]
  ring

private lemma ip1_sub_right (p q r : Polynomial ℝ) :
    ip1 p (q - r) = ip1 p q - ip1 p r := by
  unfold ip1
  have h : (fun t => p.eval t * (q - r).eval t) =
      fun t => p.eval t * q.eval t - p.eval t * r.eval t := by
    ext t; simp [mul_sub]
  rw [h, intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun t => p.eval t * q.eval t)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t => p.eval t * r.eval t)).intervalIntegrable _ _)]
  ring

private lemma ip1_sum_right {ι : Type*} (s : Finset ι) (p : Polynomial ℝ) (f : ι → Polynomial ℝ) :
    ip1 p (∑ i ∈ s, f i) = ∑ i ∈ s, ip1 p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ip1_add_right, ih, Finset.sum_insert ha]

private lemma ip1_legP_ne {i j : ℕ} (hij : i ≠ j) : ip1 (legP i) (legP j) = 0 := by
  have h := ip1_symm_L (legP i) (legP j)
  rw [legP_ode i, legP_ode j, ← map_neg Polynomial.C, ← map_neg Polynomial.C,
    ip1_C_mul_left, ip1_C_mul_right] at h
  have hne : (i : ℝ) * ((i : ℝ) + 1) ≠ (j : ℝ) * ((j : ℝ) + 1) := by
    intro heq
    have hdiff : ((i : ℝ) - (j : ℝ)) * ((i : ℝ) + (j : ℝ) + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact hij (Nat.cast_injective (sub_eq_zero.mp h1))
    · have : (0 : ℝ) < (i : ℝ) + (j : ℝ) + 1 := by positivity
      linarith
  have hmul : ((i : ℝ) * ((i : ℝ) + 1) - (j : ℝ) * ((j : ℝ) + 1)) * ip1 (legP i) (legP j) = 0 := by
    linarith
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

private lemma ip1_legP_self (k : ℕ) : ip1 (legP k) (legP k) = 1 / (2 * (k : ℝ) + 1) := by
  induction k with
  | zero =>
    unfold ip1
    simp [legP]
    norm_num
  | succ k ih =>
    cases k with
    | zero =>
      unfold ip1
      have : (fun t : ℝ => (legP 1).eval t * (legP 1).eval t) = fun t => t ^ 2 := by
        ext t; simp [legP]; ring
      rw [this, integral_pow]
      norm_num
    | succ m =>
      have h1 : ip1 (Polynomial.C ((m : ℝ) + 2) * legP (m + 2)) (legP (m + 2)) =
          ip1 (Polynomial.C (2 * (m : ℝ) + 3) * Polynomial.X * legP (m + 1) -
               Polynomial.C ((m : ℝ) + 1) * legP m) (legP (m + 2)) := by
        rw [legP_rec m]
      have h1_rhs : ip1 (Polynomial.C (2 * (m : ℝ) + 3) * Polynomial.X * legP (m + 1) -
          Polynomial.C ((m : ℝ) + 1) * legP m) (legP (m + 2)) =
          (2 * (m : ℝ) + 3) * ip1 (Polynomial.X * legP (m + 1)) (legP (m + 2)) := by
        rw [ip1_comm, ip1_sub_right, ip1_comm _ (Polynomial.C ((m : ℝ) + 1) * legP m),
          ip1_C_mul_left, ip1_legP_ne (by omega : m ≠ m + 2), mul_zero, sub_zero,
          ip1_comm, mul_assoc, ip1_C_mul_left]
      rw [ip1_C_mul_left, h1_rhs] at h1
      have h2 : ip1 (Polynomial.C ((m : ℝ) + 3) * legP (m + 3)) (legP (m + 1)) =
          ip1 (Polynomial.C (2 * (m : ℝ) + 5) * Polynomial.X * legP (m + 2) -
               Polynomial.C ((m : ℝ) + 2) * legP (m + 1)) (legP (m + 1)) := by
        have hr := legP_rec (m + 1)
        push_cast at hr
        have h23 : 2 * ((m : ℝ) + 1) + 3 = 2 * (m : ℝ) + 5 := by ring
        have h12 : (m : ℝ) + 1 + 2 = (m : ℝ) + 3 := by ring
        have h11 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
        rw [h23, h12, h11] at hr
        rw [hr]
      rw [ip1_C_mul_left, ip1_legP_ne (by omega : m + 3 ≠ m + 1), mul_zero] at h2
      have h2_rhs : ip1 (Polynomial.C (2 * (m : ℝ) + 5) * Polynomial.X * legP (m + 2) -
          Polynomial.C ((m : ℝ) + 2) * legP (m + 1)) (legP (m + 1)) =
          (2 * (m : ℝ) + 5) * ip1 (Polynomial.X * legP (m + 2)) (legP (m + 1)) -
          ((m : ℝ) + 2) * ip1 (legP (m + 1)) (legP (m + 1)) := by
        rw [ip1_comm, ip1_sub_right,
          ip1_comm (legP (m + 1)) (Polynomial.C ((m : ℝ) + 2) * legP (m + 1)),
          ip1_C_mul_left,
          ip1_comm (legP (m + 1)) (Polynomial.C (2 * (m : ℝ) + 5) * Polynomial.X * legP (m + 2)),
          mul_assoc, ip1_C_mul_left]
      rw [h2_rhs] at h2
      have hX_symm : ip1 (Polynomial.X * legP (m + 1)) (legP (m + 2)) =
          ip1 (Polynomial.X * legP (m + 2)) (legP (m + 1)) := by
        unfold ip1
        congr 1
        apply intervalIntegral.integral_congr
        intro t _; simp; ring
      rw [hX_symm] at h1
      have hrel : (2 * (m : ℝ) + 5) * ip1 (legP (m + 2)) (legP (m + 2)) =
          (2 * (m : ℝ) + 3) * ip1 (legP (m + 1)) (legP (m + 1)) := by
        have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
        apply mul_left_cancel₀ hm2
        nlinarith
      rw [ih] at hrel
      have h2m3 : (2 * ((m + 1 : ℕ) : ℝ) + 1 : ℝ) = 2 * (m : ℝ) + 3 := by push_cast; ring
      have h2m5 : (2 * ((m + 2 : ℕ) : ℝ) + 1 : ℝ) = 2 * (m : ℝ) + 5 := by push_cast; ring
      rw [h2m3] at hrel
      rw [h2m5]
      have hpos1 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
      have hpos2 : (2 * (m : ℝ) + 5) ≠ 0 := by positivity
      rw [mul_one_div_cancel hpos1] at hrel
      exact (eq_div_iff hpos2).mpr (by linarith)

private lemma poly_eq_sum_legP :
    ∀ (n : ℕ) (p : Polynomial ℝ), p.natDegree ≤ n →
      ∃ c : ℕ → ℝ, p = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * legP j := by
  intro n
  induction n with
  | zero =>
    intro p hp
    refine ⟨fun _ => p.coeff 0, ?_⟩
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, legP, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
  | succ n ih =>
    intro p hp
    let a : ℝ := p.coeff (n + 1) / (legP (n + 1)).coeff (n + 1)
    let r : Polynomial ℝ := p - Polynomial.C a * legP (n + 1)
    have hr_deg : r.natDegree ≤ n := by
      have hle : r.natDegree ≤ n + 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le hp ?_)
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, legP_natDegree, zero_add]
      have hcoeff : r.coeff (n + 1) = 0 := by
        dsimp [r, a]
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have hpos := (legP_leadingCoeff_pos (n + 1)).ne'
        field_simp [hpos]
        ring
      by_contra hgt
      push Not at hgt
      have heq : r.natDegree = n + 1 := by omega
      have hne : r.coeff (n + 1) ≠ 0 := by
        rw [← heq]
        apply Polynomial.leadingCoeff_ne_zero.mpr
        intro hr0
        rw [hr0, Polynomial.natDegree_zero] at heq
        omega
      exact hne hcoeff
    obtain ⟨c, hc⟩ := ih r hr_deg
    refine ⟨fun j => if j = n + 1 then a else c j, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [if_pos rfl]
    have hsum : ∑ j ∈ Finset.range (n + 1),
        Polynomial.C (if j = n + 1 then a else c j) * legP j =
        ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * legP j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [if_neg (by have := Finset.mem_range.mp hj; omega)]
    rw [hsum, ← hc]
    dsimp [r]
    ring

private lemma ip1_legP_of_natDegree_lt {k : ℕ} {q : Polynomial ℝ} (hq : q.natDegree < k) :
    ip1 (legP k) q = 0 := by
  cases k with
  | zero => omega
  | succ m =>
    obtain ⟨c, hc⟩ := poly_eq_sum_legP m q (by omega)
    rw [hc, ip1_sum_right]
    apply Finset.sum_eq_zero
    intro j hj
    rw [ip1_C_mul_right, ip1_legP_ne (by have := Finset.mem_range.mp hj; omega), mul_zero]

private lemma eq_smul_legP_of_ortho {k : ℕ} {Q : Polynomial ℝ} (hdeg : Q.natDegree ≤ k)
    (hortho : ∀ j < k, ip1 (legP j) Q = 0) :
    Q = Polynomial.C (Q.eval 1) * legP k := by
  obtain ⟨c, hc⟩ := poly_eq_sum_legP k Q hdeg
  have hzero : ∀ j < k, c j = 0 := by
    intro j hj
    have h0 := hortho j hj
    rw [hc, ip1_sum_right] at h0
    have hterm : ∑ m ∈ Finset.range (k + 1), ip1 (legP j) (Polynomial.C (c m) * legP m) =
        c j * ip1 (legP j) (legP j) := by
      rw [Finset.sum_eq_single j]
      · rw [ip1_C_mul_right]
      · intro m _ hmj
        rw [ip1_C_mul_right, ip1_legP_ne hmj.symm, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hterm, ip1_legP_self] at h0
    have hne : (1 / (2 * (j : ℝ) + 1) : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h0).resolve_right hne
  have hQ : Q = Polynomial.C (c k) * legP k := by
    rw [hc, Finset.sum_eq_single k]
    · intro j hj hjk
      have hlt : j < k := by have := Finset.mem_range.mp hj; omega
      rw [hzero j hlt, map_zero, zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hev : Q.eval 1 = c k := by
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_C, legP_eval_one, mul_one]
  rw [hev]; exact hQ

-- ============================================================
-- Section 3: Sphere moments and reproducing kernel for ALL degrees
-- ============================================================

private lemma avgC_rot12_zero (f : ℝ → ℝ) (hf : Continuous f) {m n : ℕ} (hmn : m ≠ n) :
    avgC (fun u => (f (coord 0 u) : ℂ) *
      ((coord 1 u : ℂ) + Complex.I * (coord 2 u : ℂ)) ^ m *
      ((coord 1 u : ℂ) - Complex.I * (coord 2 u : ℂ)) ^ n) = 0 := by
  let g : S2 → ℂ := fun u => (f (coord 0 u) : ℂ) *
      ((coord 1 u : ℂ) + Complex.I * (coord 2 u : ℂ)) ^ m *
      ((coord 1 u : ℂ) - Complex.I * (coord 2 u : ℂ)) ^ n
  have hg : Continuous g := by
    have h0 : Continuous (fun u : S2 => (f (coord 0 u) : ℂ)) :=
      Complex.continuous_ofReal.comp (hf.comp (cont_coord 0))
    have h1 : Continuous (fun u : S2 => (coord 1 u : ℂ)) :=
      Complex.continuous_ofReal.comp (cont_coord 1)
    have h2 : Continuous (fun u : S2 => (coord 2 u : ℂ)) :=
      Complex.continuous_ofReal.comp (cont_coord 2)
    fun_prop
  let d : ℝ := (m : ℝ) - (n : ℝ)
  have hd : d ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hmn)
  let θ : ℝ := Real.pi / d
  let e : V ≃ₗᵢ[ℝ] V := rot12 (Real.cos θ) (Real.sin θ) (Real.cos_sq_add_sin_sq θ)
  have hsym := symmAvgC g hg e
  have hrot : (fun u => g (act e u)) = fun u => (-1 : ℂ) * g u := by
    ext u
    have hc0 : coord 0 (act e u) = coord 0 u := by
      simp [e, act, rot12, coord]
    have hc1 : coord 1 (act e u) = Real.cos θ * coord 1 u - Real.sin θ * coord 2 u := by
      simp [e, act, rot12, coord]
    have hc2 : coord 2 (act e u) = Real.sin θ * coord 1 u + Real.cos θ * coord 2 u := by
      simp [e, act, rot12, coord]
    have hp : (coord 1 (act e u) : ℂ) + Complex.I * (coord 2 (act e u) : ℂ) =
        Complex.exp ((θ : ℂ) * Complex.I) *
          ((coord 1 u : ℂ) + Complex.I * (coord 2 u : ℂ)) := by
      rw [hc1, hc2, Complex.exp_mul_I]
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(Complex.sin θ * (coord 2 u : ℂ)) * hI2
    have hm : (coord 1 (act e u) : ℂ) - Complex.I * (coord 2 (act e u) : ℂ) =
        Complex.exp (-((θ : ℂ) * Complex.I)) *
          ((coord 1 u : ℂ) - Complex.I * (coord 2 u : ℂ)) := by
      rw [hc1, hc2, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(Complex.sin θ * (coord 2 u : ℂ)) * hI2
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) ^ m *
        Complex.exp (-((θ : ℂ) * Complex.I)) ^ n = -1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      have harg : (m : ℂ) * ((θ : ℂ) * Complex.I) + (n : ℂ) * -((θ : ℂ) * Complex.I) =
          (Real.pi : ℂ) * Complex.I := by
        have hdm : ((m : ℝ) - (n : ℝ)) * θ = Real.pi := by
          dsimp [θ]; exact mul_div_cancel₀ Real.pi hd
        have hdmC : (((m : ℝ) - (n : ℝ)) * θ : ℂ) = (Real.pi : ℂ) := by exact_mod_cast hdm
        linear_combination Complex.I * hdmC
      rw [harg, Complex.exp_pi_mul_I]
    dsimp [g]
    rw [hc0, hp, hm, mul_pow, mul_pow]
    linear_combination (f (coord 0 u) : ℂ) *
      ((coord 1 u : ℂ) + Complex.I * (coord 2 u : ℂ)) ^ m *
      ((coord 1 u : ℂ) - Complex.I * (coord 2 u : ℂ)) ^ n * hexp
  rw [hrot, avgC_const_mul] at hsym
  have h2 : (2 : ℂ) * avgC g = 0 := by linear_combination -hsym
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma avg_mul_coord1_odd (f : ℝ → ℝ) (hf : Continuous f) (b : ℕ) (hb : Odd b) :
    avg (fun u => f (coord 0 u) * coord 1 u ^ b) = 0 := by
  let g : S2 → ℝ := fun u => f (coord 0 u) * coord 1 u ^ b
  have hg : Continuous g := (hf.comp (cont_coord 0)).mul ((cont_coord 1).pow b)
  have hsym := symmAvg g hg (flipAxis 1)
  have hneg : (fun u => g (act (flipAxis 1) u)) = fun u => -g u := by
    ext u
    simp [g, act, flipAxis, coord, hb.neg_pow]
  rw [hneg] at hsym
  have : avg (fun u => -g u) = -avg g := by unfold avg; rw [integral_neg]; ring
  linarith

private lemma avg_mul_coord1_even (f : ℝ → ℝ) (hf : Continuous f) (r : ℕ) :
    avg (fun u => f (coord 0 u) * coord 1 u ^ (2 * r)) =
      ((Nat.choose (2 * r) r : ℝ) / 4 ^ r) *
        avg (fun u => f (coord 0 u) * (1 - coord 0 u ^ 2) ^ r) := by
  apply Complex.ofReal_injective
  rw [← avgC_ofReal, Complex.ofReal_mul, ← avgC_ofReal]
  let z (u : S2) : ℂ := (coord 1 u : ℂ) + Complex.I * (coord 2 u : ℂ)
  let zb (u : S2) : ℂ := (coord 1 u : ℂ) - Complex.I * (coord 2 u : ℂ)
  have hpow (u : S2) : ((f (coord 0 u) * coord 1 u ^ (2 * r) : ℝ) : ℂ) =
      ∑ j ∈ Finset.range (2 * r + 1),
        (((Nat.choose (2 * r) j : ℝ) / 4 ^ r : ℝ) : ℂ) *
          ((f (coord 0 u) : ℂ) * z u ^ j * zb u ^ (2 * r - j)) := by
    have hc1 : (coord 1 u : ℂ) = (z u + zb u) / 2 := by dsimp [z, zb]; ring
    have h4 : (2 : ℂ) ^ (2 * r) = ((4 ^ r : ℝ) : ℂ) := by
      push_cast; rw [pow_mul]; norm_num
    push_cast
    rw [hc1, div_pow, add_pow, h4, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  simp_rw [hpow]
  rw [avgC_sum]
  · rw [Finset.sum_eq_single r]
    · rw [avgC_const_mul]
      congr 1
      have hterm : (fun u : S2 => (f (coord 0 u) : ℂ) * z u ^ r * zb u ^ (2 * r - r)) =
          fun u => ((f (coord 0 u) * (1 - coord 0 u ^ 2) ^ r : ℝ) : ℂ) := by
        ext u
        have hsub : 2 * r - r = r := by omega
        rw [hsub, mul_assoc, ← mul_pow]
        have hzzb : z u * zb u = ((1 - coord 0 u ^ 2 : ℝ) : ℂ) := by
          have hu := unitSq u
          have huC : ((coord 0 u ^ 2 + coord 1 u ^ 2 + coord 2 u ^ 2 : ℝ) : ℂ) = 1 := by
            exact_mod_cast hu
          dsimp [z, zb]
          push_cast at huC ⊢
          linear_combination huC - (coord 2 u : ℂ) ^ 2 * Complex.I_sq
        rw [hzzb]
        push_cast
        rfl
      rw [hterm]
    · intro j hj hjr
      rw [avgC_const_mul]
      have hne : j ≠ 2 * r - j := by
        have := Finset.mem_range.mp hj
        omega
      rw [avgC_rot12_zero f hf hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · intro j _
    have h0 : Continuous (fun u : S2 => (f (coord 0 u) : ℂ)) :=
      Complex.continuous_ofReal.comp (hf.comp (cont_coord 0))
    have h1 : Continuous (fun u : S2 => (coord 1 u : ℂ)) :=
      Complex.continuous_ofReal.comp (cont_coord 1)
    have h2 : Continuous (fun u : S2 => (coord 2 u : ℂ)) :=
      Complex.continuous_ofReal.comp (cont_coord 2)
    dsimp [z, zb]
    fun_prop

private lemma int_one_sub_sq_pow (n : ℕ) :
    (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n =
      (4 : ℝ) ^ n / ((Nat.choose (2 * n) n : ℝ) * (2 * (n : ℝ) + 1)) := by
  induction n with
  | zero =>
    simp; norm_num
  | succ n ih =>
    let F : ℝ → ℝ := fun t => t * (1 - t ^ 2) ^ (n + 1)
    let F' : ℝ → ℝ := fun t => (2 * (n : ℝ) + 3) * (1 - t ^ 2) ^ (n + 1) -
        (2 * (n : ℝ) + 2) * (1 - t ^ 2) ^ n
    have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (F' t) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv (by norm_num)
      have h2 : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * (1 - t ^ 2) ^ n * (-2 * t)) t :=
        h1.pow (n + 1)
      have h3 := (hasDerivAt_id t).mul h2
      exact h3.congr_deriv (by dsimp [F']; push_cast; ring)
    have hint : IntervalIntegrable F' volume (-1 : ℝ) 1 := by
      have : Continuous F' := by dsimp [F']; fun_prop
      exact this.intervalIntegrable _ _
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [F, one_pow, sub_self, zero_pow (Nat.succ_ne_zero n), mul_zero,
      even_two.neg_pow, sub_zero] at h0
    have hsplit : ∫ t in (-1 : ℝ)..1, F' t =
        (2 * (n : ℝ) + 3) * (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (n + 1)) -
        (2 * (n : ℝ) + 2) * (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n) := by
      dsimp [F']
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous (fun t : ℝ => (2 * (n : ℝ) + 3) * (1 - t ^ 2) ^ (n + 1))).intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun t : ℝ => (2 * (n : ℝ) + 2) * (1 - t ^ 2) ^ n)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hsplit] at h0
    have hch_nat : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) =
        2 * (2 * n + 1) * Nat.choose (2 * n) n := by
      have h1 := Nat.choose_succ_right_eq (2 * n) n
      rw [show 2 * n - n = n by omega] at h1
      have h2 := Nat.choose_succ_succ (2 * n) n
      have h3 : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
        have := Nat.choose_symm (by omega : n ≤ 2 * n + 1)
        simpa [show 2 * n + 1 - n = n + 1 by omega] using this
      have h4 := Nat.choose_succ_succ (2 * n + 1) n
      rw [show 2 * (n + 1) = 2 * n + 2 by omega]
      nlinarith
    have hch : ((n : ℝ) + 1) * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ) := by
      exact_mod_cast hch_nat
    have hcn_pos : (0 : ℝ) < (Nat.choose (2 * n) n : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : n ≤ 2 * n)
    have hcn1_pos : (0 : ℝ) < (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : n + 1 ≤ 2 * (n + 1))
    have hden1 : (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := by
      positivity
    have hden0 : (Nat.choose (2 * n) n : ℝ) * (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have hstep : (2 * (n : ℝ) + 3) * ((1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (n + 1)) =
        (2 * (n : ℝ) + 2) * ((1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n) := by
      linarith
    rw [ih] at hstep
    set J1 : ℝ := (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (n + 1)
    rw [eq_div_iff hden1]
    have hstep' : (2 * (n : ℝ) + 3) * J1 * ((Nat.choose (2 * n) n : ℝ) * (2 * (n : ℝ) + 1)) =
        (2 * (n : ℝ) + 2) * (4 : ℝ) ^ n := by
      have := congrArg (· * ((Nat.choose (2 * n) n : ℝ) * (2 * (n : ℝ) + 1))) hstep
      rw [mul_assoc (2 * (n : ℝ) + 2), div_mul_cancel₀ _ hden0] at this
      exact this
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    apply mul_left_cancel₀ hn1_ne
    have h2n3 : (2 * ((n + 1 : ℕ) : ℝ) + 1 : ℝ) = 2 * (n : ℝ) + 3 := by push_cast; ring
    have h4s : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by ring
    rw [h2n3, h4s]
    linear_combination 2 * hstep' + (J1 * (2 * (n : ℝ) + 3)) * hch

private lemma choose_two_mul_lt_four_pow {n : ℕ} (hn : 1 ≤ n) :
    Nat.choose (2 * n) n < 4 ^ n := by
  have hsum : ∑ j ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) j = 2 ^ (2 * n) :=
    Nat.sum_range_choose (2 * n)
  have h4 : 2 ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  have hmem0 : (0 : ℕ) ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
  have hmemn : n ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
  have hne : (0 : ℕ) ≠ n := by omega
  have hsub : ({0, n} : Finset ℕ) ⊆ Finset.range (2 * n + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset (f := fun j => Nat.choose (2 * n) j) hsub
  rw [Finset.sum_pair hne, Nat.choose_zero_right, hsum, h4] at hle
  omega

private lemma avg_coord0_pow_even (n : ℕ) :
    avg (fun u => coord 0 u ^ (2 * n)) = 1 / (2 * (n : ℝ) + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simpa using avgConst 1
    | succ m =>
      set n := m + 1
      have hswap : avg (fun u => coord 0 u ^ (2 * n)) = avg (fun u => coord 1 u ^ (2 * n)) := by
        have h := symmAvg (fun u => coord 1 u ^ (2 * n)) ((cont_coord 1).pow (2 * n))
          (perm (Equiv.swap 0 1))
        convert h using 2
        ext u
        simp [act, perm, coord]
      have hev := avg_mul_coord1_even (fun _ => 1) continuous_const n
      simp only [one_mul] at hev
      rw [hswap, hev]
      have hbin (t : ℝ) : (1 - t ^ 2) ^ n =
          ∑ j ∈ Finset.range (n + 1),
            ((Nat.choose n j : ℝ) * (-1 : ℝ) ^ j) * t ^ (2 * j) := by
        have h := add_pow (-(t ^ 2)) (1 : ℝ) n
        rw [show -(t ^ 2) + 1 = 1 - t ^ 2 by ring] at h
        rw [h]
        apply Finset.sum_congr rfl
        intro j _
        rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← pow_mul]
        ring
      have hLHS : avg (fun u => (1 - coord 0 u ^ 2) ^ n) =
          ∑ j ∈ Finset.range (n + 1),
            ((Nat.choose n j : ℝ) * (-1 : ℝ) ^ j) * avg (fun u => coord 0 u ^ (2 * j)) := by
        simp_rw [hbin]
        rw [avg_sum]
        · apply Finset.sum_congr rfl
          intro j _
          rw [avg_const_mul]
        · intro j _
          exact continuous_const.mul ((cont_coord 0).pow (2 * j))
      have hRHS_int : (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n =
          ∑ j ∈ Finset.range (n + 1),
            ((Nat.choose n j : ℝ) * (-1 : ℝ) ^ j) * (1 / (2 * (j : ℝ) + 1)) := by
        simp_rw [hbin]
        rw [intervalIntegral.integral_finset_sum]
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [intervalIntegral.integral_const_mul, integral_pow]
          have hev2 : (-1 : ℝ) ^ (2 * j + 1) = -1 := Odd.neg_one_pow ⟨j, rfl⟩
          rw [one_pow, hev2]
          push_cast
          ring
        · intro j _
          exact (continuous_const.mul (continuous_pow (2 * j))).intervalIntegrable _ _
      have hI := int_one_sub_sq_pow n
      have hI_eq : 1 / (2 * (n : ℝ) + 1) =
          ((Nat.choose (2 * n) n : ℝ) / 4 ^ n) *
            ((1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n) := by
        rw [hI]
        have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
        have hch : (Nat.choose (2 * n) n : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (by omega : n ≤ 2 * n)).ne'
        field_simp [h4, hch]
      rw [hRHS_int] at hI_eq
      rw [hLHS]
      set c : ℝ := (Nat.choose (2 * n) n : ℝ) / 4 ^ n
      set M : ℝ := avg (fun u => coord 0 u ^ (2 * n))
      set I : ℝ := 1 / (2 * (n : ℝ) + 1)
      have hsum_diff :
          (∑ j ∈ Finset.range (n + 1),
            ((Nat.choose n j : ℝ) * (-1 : ℝ) ^ j) * avg (fun u => coord 0 u ^ (2 * j))) -
          (∑ j ∈ Finset.range (n + 1),
            ((Nat.choose n j : ℝ) * (-1 : ℝ) ^ j) * (1 / (2 * (j : ℝ) + 1))) =
          (-1 : ℝ) ^ n * (M - I) := by
        rw [Finset.sum_range_succ (fun j => ((Nat.choose n j : ℝ) * (-1 : ℝ) ^ j) *
              avg (fun u => coord 0 u ^ (2 * j))) n,
            Finset.sum_range_succ (fun j => ((Nat.choose n j : ℝ) * (-1 : ℝ) ^ j) *
              (1 / (2 * (j : ℝ) + 1))) n,
            Nat.choose_self, Nat.cast_one, one_mul]
        have htail :
            (∑ j ∈ Finset.range n,
              ((Nat.choose n j : ℝ) * (-1 : ℝ) ^ j) * avg (fun u => coord 0 u ^ (2 * j))) =
            (∑ j ∈ Finset.range n,
              ((Nat.choose n j : ℝ) * (-1 : ℝ) ^ j) * (1 / (2 * (j : ℝ) + 1))) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [ih j (Finset.mem_range.mp hj)]
        rw [htail]
        dsimp [M, I]
        ring
      have hM_eq : M = c * ∑ j ∈ Finset.range (n + 1),
          ((Nat.choose n j : ℝ) * (-1 : ℝ) ^ j) * avg (fun u => coord 0 u ^ (2 * j)) := by
        rw [hswap, hev, hLHS]
      have hfactor : (1 - c * (-1 : ℝ) ^ n) * (M - I) = 0 := by
        have hsub : M - I = c * ((-1 : ℝ) ^ n * (M - I)) := by
          rw [← hsum_diff, mul_sub, ← hM_eq, ← hI_eq]
        linarith
      have hlt : c < 1 := by
        dsimp [c]
        rw [div_lt_one (by positivity)]
        exact_mod_cast choose_two_mul_lt_four_pow (by omega : 1 ≤ n)
      have hc_nn : 0 ≤ c := by dsimp [c]; positivity
      have h1ne : 1 - c * (-1 : ℝ) ^ n ≠ 0 := by
        rcases Nat.even_or_odd n with hev_n | hodd_n
        · rw [hev_n.neg_one_pow]; linarith
        · rw [hodd_n.neg_one_pow]; linarith
      have hMI : M - I = 0 := (mul_eq_zero.mp hfactor).resolve_left h1ne
      dsimp [M, I] at hMI
      linarith

private lemma avg_coord0_pow (k : ℕ) :
    avg (fun u => coord 0 u ^ k) = (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, t ^ k := by
  rcases Nat.even_or_odd k with ⟨n, rfl⟩ | hk
  · rw [← two_mul, avg_coord0_pow_even n, integral_pow]
    have hodd : (-1 : ℝ) ^ (2 * n + 1) = -1 := Odd.neg_one_pow ⟨n, rfl⟩
    rw [one_pow, hodd]
    push_cast
    ring
  · have havg : avg (fun u => coord 0 u ^ k) = 0 := by
      have h := symmAvg (fun u => coord 0 u ^ k) ((cont_coord 0).pow k) (flipAxis 0)
      have hneg : (fun u => coord 0 (act (flipAxis 0) u) ^ k) = fun u => -(coord 0 u ^ k) := by
        ext u; simp [act, flipAxis, coord, hk.neg_pow]
      rw [hneg] at h
      have : avg (fun u => -(coord 0 u ^ k)) = -avg (fun u => coord 0 u ^ k) := by
        unfold avg; rw [integral_neg]; ring
      linarith
    rw [havg, integral_pow]
    obtain ⟨m, rfl⟩ := hk
    have hev : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := Even.neg_one_pow ⟨m + 1, by omega⟩
    rw [one_pow, hev]
    ring

private lemma avg_poly_coord0 (p : Polynomial ℝ) :
    avg (fun u => p.eval (coord 0 u)) = (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, p.eval t := by
  have hev (t : ℝ) : p.eval t =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * t ^ k :=
    Polynomial.eval_eq_sum_range t
  simp_rw [hev]
  rw [avg_sum, intervalIntegral.integral_finset_sum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [avg_const_mul, intervalIntegral.integral_const_mul, avg_coord0_pow]
    ring
  · intro k _
    exact (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _
  · intro k _
    exact continuous_const.mul ((cont_coord 0).pow k)

private lemma avg_poly_mul_coord0 (p q : Polynomial ℝ) :
    avg (fun u => p.eval (coord 0 u) * q.eval (coord 0 u)) = ip1 p q := by
  have h := avg_poly_coord0 (p * q)
  simpa [ip1, Polynomial.eval_mul] using h

private lemma avg_leg_mul_poly_lt (k : ℕ) (q : Polynomial ℝ) (hq : q.natDegree < k) (x y : S2) :
    avg (fun u => leg k (dot x u) * q.eval (dot y u)) = 0 := by
  obtain ⟨e, s, _, hex, hey⟩ := exists_rotPair x y
  have hcont : Continuous (fun u => leg k (dot x u) * q.eval (dot y u)) :=
    ((Polynomial.continuous _).comp (cont_dot_right x)).mul
      ((Polynomial.continuous _).comp (cont_dot_right y))
  rw [← symmAvg _ hcont e]
  simp_rw [hex, hey]
  set t := dot x y
  have hexp (u : S2) : leg k (coord 0 u) * q.eval (t * coord 0 u + s * coord 1 u) =
      ∑ d ∈ Finset.range (q.natDegree + 1),
        ∑ j ∈ Finset.range (d + 1),
          (q.coeff d * (Nat.choose d j : ℝ) * t ^ (d - j) * s ^ j) *
            ((leg k (coord 0 u) * coord 0 u ^ (d - j)) * coord 1 u ^ j) := by
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [add_comm (t * coord 0 u), add_pow, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow, mul_pow]
    ring
  simp_rw [hexp]
  rw [avg_sum]
  · apply Finset.sum_eq_zero
    intro d hd
    have hd_lt : d < k := by have := Finset.mem_range.mp hd; omega
    rw [avg_sum]
    · apply Finset.sum_eq_zero
      intro j hj
      have hj_le : j ≤ d := by have := Finset.mem_range.mp hj; omega
      rw [avg_const_mul]
      rcases Nat.even_or_odd j with ⟨r, rfl⟩ | hodd
      · rw [← two_mul]
        have hf : Continuous (fun v : ℝ => leg k v * v ^ (d - 2 * r)) :=
          (Polynomial.continuous _).mul (continuous_pow _)
        rw [avg_mul_coord1_even _ hf r]
        have hpoly : avg (fun u => (leg k (coord 0 u) * coord 0 u ^ (d - 2 * r)) *
            (1 - coord 0 u ^ 2) ^ r) =
            ip1 (legP k) (Polynomial.X ^ (d - 2 * r) * (1 - Polynomial.X ^ 2) ^ r) := by
          have h := avg_poly_mul_coord0 (legP k)
            (Polynomial.X ^ (d - 2 * r) * (1 - Polynomial.X ^ 2) ^ r)
          simpa [leg, mul_assoc] using h
        rw [hpoly]
        have hdeg : (Polynomial.X ^ (d - 2 * r) * (1 - Polynomial.X ^ 2) ^ r : Polynomial ℝ).natDegree < k := by
          have h1 : (Polynomial.X ^ (d - 2 * r) * (1 - Polynomial.X ^ 2) ^ r : Polynomial ℝ).natDegree ≤
              (d - 2 * r) + 2 * r := by
            refine (Polynomial.natDegree_mul_le).trans (add_le_add ?_ ?_)
            · rw [Polynomial.natDegree_X_pow]
            · refine (Polynomial.natDegree_pow_le).trans ?_
              have hsq : (1 - Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2 := by
                refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
                · rw [Polynomial.natDegree_one]; omega
                · rw [Polynomial.natDegree_X_pow]
              nlinarith
          omega
        rw [ip1_legP_of_natDegree_lt hdeg, mul_zero, mul_zero]
      · have hf : Continuous (fun v : ℝ => leg k v * v ^ (d - j)) :=
          (Polynomial.continuous _).mul (continuous_pow _)
        rw [avg_mul_coord1_odd _ hf j hodd, mul_zero]
    · intro j _
      exact continuous_const.mul
        ((((Polynomial.continuous _).comp (cont_coord 0)).mul ((cont_coord 0).pow _)).mul
          ((cont_coord 1).pow _))
  · intro d _
    refine continuous_finset_sum _ fun j _ => ?_
    exact continuous_const.mul
      ((((Polynomial.continuous _).comp (cont_coord 0)).mul ((cont_coord 0).pow _)).mul
        ((cont_coord 1).pow _))

private lemma avg_leg_mul_leg (i j : ℕ) (x y : S2) :
    avg (fun u => leg i (dot x u) * leg j (dot y u)) =
      if i = j then 1 / (2 * (i : ℝ) + 1) * leg i (dot x y) else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    let Q : Polynomial ℝ :=
      ∑ d ∈ Finset.range (i + 1),
        ∑ r ∈ Finset.range (d / 2 + 1),
          Polynomial.C ((legP i).coeff d * (Nat.choose d (2 * r) : ℝ) *
            avg (fun u => (leg i (coord 0 u) * coord 0 u ^ (d - 2 * r)) * coord 1 u ^ (2 * r))) *
          Polynomial.X ^ (d - 2 * r) * (1 - Polynomial.X ^ 2) ^ r
    have hQ_eval (u v : S2) :
        avg (fun w => leg i (dot u w) * leg i (dot v w)) = Q.eval (dot u v) := by
      obtain ⟨e, s, hts, heu, hev⟩ := exists_rotPair u v
      have hcont : Continuous (fun w => leg i (dot u w) * leg i (dot v w)) :=
        ((Polynomial.continuous _).comp (cont_dot_right u)).mul
          ((Polynomial.continuous _).comp (cont_dot_right v))
      rw [← symmAvg _ hcont e]
      simp_rw [heu, hev]
      set t := dot u v
      have hs2 : s ^ 2 = 1 - t ^ 2 := by linarith
      have hexp (w : S2) : leg i (coord 0 w) * leg i (t * coord 0 w + s * coord 1 w) =
          ∑ d ∈ Finset.range (i + 1),
            ∑ m ∈ Finset.range (d + 1),
              ((legP i).coeff d * (Nat.choose d m : ℝ) * t ^ (d - m) * s ^ m) *
                ((leg i (coord 0 w) * coord 0 w ^ (d - m)) * coord 1 w ^ m) := by
        conv_lhs => rhs; rw [leg, Polynomial.eval_eq_sum_range, legP_natDegree]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        rw [add_comm (t * coord 0 w), add_pow, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        rw [mul_pow, mul_pow]
        ring
      simp_rw [hexp]
      rw [avg_sum]
      · simp only [Q, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
        apply Finset.sum_congr rfl
        intro d _
        rw [avg_sum]
        · have heven_split :
              (∑ m ∈ Finset.range (d + 1),
                avg (fun w =>
                  ((legP i).coeff d * (Nat.choose d m : ℝ) * t ^ (d - m) * s ^ m) *
                    ((leg i (coord 0 w) * coord 0 w ^ (d - m)) * coord 1 w ^ m))) =
              ∑ r ∈ Finset.range (d / 2 + 1),
                ((legP i).coeff d * (Nat.choose d (2 * r) : ℝ) *
                  avg (fun w => (leg i (coord 0 w) * coord 0 w ^ (d - 2 * r)) *
                    coord 1 w ^ (2 * r))) *
                  t ^ (d - 2 * r) * (1 - t ^ 2) ^ r := by
            let F (m : ℕ) : ℝ := avg (fun w =>
              ((legP i).coeff d * (Nat.choose d m : ℝ) * t ^ (d - m) * s ^ m) *
                ((leg i (coord 0 w) * coord 0 w ^ (d - m)) * coord 1 w ^ m))
            have hF_odd : ∀ m, Odd m → F m = 0 := by
              intro m hm
              dsimp [F]
              rw [avg_const_mul]
              have hf : Continuous (fun z : ℝ => leg i z * z ^ (d - m)) :=
                (Polynomial.continuous _).mul (continuous_pow _)
              rw [avg_mul_coord1_odd _ hf m hm, mul_zero]
            have hF_even (r : ℕ) : F (2 * r) =
                ((legP i).coeff d * (Nat.choose d (2 * r) : ℝ) *
                  avg (fun w => (leg i (coord 0 w) * coord 0 w ^ (d - 2 * r)) *
                    coord 1 w ^ (2 * r))) *
                  t ^ (d - 2 * r) * (1 - t ^ 2) ^ r := by
              dsimp [F]
              rw [avg_const_mul, pow_mul, hs2]
              ring
            have hbij : ∑ m ∈ Finset.range (d + 1), F m =
                ∑ r ∈ Finset.range (d / 2 + 1), F (2 * r) := by
              rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (d + 1)) (fun m => Even m)]
              have hodd_sum : ∑ m ∈ (Finset.range (d + 1)).filter (fun m => ¬ Even m), F m = 0 := by
                apply Finset.sum_eq_zero
                intro m hm
                exact hF_odd m (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hm).2)
              rw [hodd_sum, add_zero]
              symm
              refine Finset.sum_nbij (fun r => 2 * r) ?_ ?_ ?_ ?_
              · intro r hr
                rw [Finset.mem_filter, Finset.mem_range]
                have := Finset.mem_range.mp hr
                exact ⟨by omega, even_two_mul r⟩
              · intro r1 _ r2 _ h; dsimp only at h; omega
              · intro m hm
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
                obtain ⟨r, hr⟩ := hm.2
                refine ⟨r, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
              · intro r _; rfl
            rw [hbij]
            apply Finset.sum_congr rfl
            intro r _
            exact hF_even r
          exact heven_split
        · intro m _
          exact continuous_const.mul
            ((((Polynomial.continuous _).comp (cont_coord 0)).mul ((cont_coord 0).pow _)).mul
              ((cont_coord 1).pow _))
      · intro d _
        refine continuous_finset_sum _ fun m _ => ?_
        exact continuous_const.mul
          ((((Polynomial.continuous _).comp (cont_coord 0)).mul ((cont_coord 0).pow _)).mul
            ((cont_coord 1).pow _))
    have hQ_deg : Q.natDegree ≤ i := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le i, fun d hd => ?_⟩
      have hd_le : d ≤ i := by have := Finset.mem_range.mp hd; omega
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le i, fun r hr => ?_⟩
      have hr_le : 2 * r ≤ d := by have := Finset.mem_range.mp hr; omega
      refine (Polynomial.natDegree_mul_le).trans ?_
      have h1 : (Polynomial.C ((legP i).coeff d * (Nat.choose d (2 * r) : ℝ) *
          avg (fun u => (leg i (coord 0 u) * coord 0 u ^ (d - 2 * r)) * coord 1 u ^ (2 * r))) *
          Polynomial.X ^ (d - 2 * r)).natDegree ≤ d - 2 * r := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add]
      have h2 : ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ r).natDegree ≤ 2 * r := by
        refine (Polynomial.natDegree_pow_le).trans ?_
        have hsq : (1 - Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2 := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · rw [Polynomial.natDegree_one]; omega
          · rw [Polynomial.natDegree_X_pow]
        nlinarith
      omega
    have hQ_ortho : ∀ m < i, ip1 (legP m) Q = 0 := by
      intro m hm
      rw [← avg_poly_mul_coord0]
      have h1 : (fun w : S2 => (legP m).eval (coord 0 w) * Q.eval (coord 0 w)) =
          fun w => avg (fun u => leg i (dot e0 u) * (leg m (dot e0 w) * leg i (dot w u))) := by
        ext w
        rw [← dot_e0 w, ← hQ_eval e0 w]
        change leg m (dot e0 w) * avg (fun u => leg i (dot e0 u) * leg i (dot w u)) = _
        rw [← avg_const_mul]
        congr 1; ext u; ring
      rw [h1]
      have hswap : avg (fun w => avg (fun u => leg i (dot e0 u) * (leg m (dot e0 w) * leg i (dot w u)))) =
          avg (fun u => avg (fun w => leg i (dot e0 u) * (leg m (dot e0 w) * leg i (dot w u)))) := by
        unfold avg
        rw [integral_const_mul, integral_const_mul]
        congr 1; congr 1
        apply MeasureTheory.integral_integral_swap
        have hcont2 : Continuous (fun p : S2 × S2 =>
            leg i (dot e0 p.2) * (leg m (dot e0 p.1) * leg i (dot p.1 p.2))) := by
          have hc1 : Continuous (fun p : S2 × S2 => leg i (dot e0 p.2)) :=
            (Polynomial.continuous _).comp ((cont_dot_right e0).comp continuous_snd)
          have hc2 : Continuous (fun p : S2 × S2 => leg m (dot e0 p.1)) :=
            (Polynomial.continuous _).comp ((cont_dot_right e0).comp continuous_fst)
          have hc3 : Continuous (fun p : S2 × S2 => leg i (dot p.1 p.2)) :=
            (Polynomial.continuous _).comp cont_dot_pair
          exact hc1.mul (hc2.mul hc3)
        exact hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [hswap]
      have hzero : (fun u : S2 =>
          avg (fun w => leg i (dot e0 u) * (leg m (dot e0 w) * leg i (dot w u)))) = fun _ => 0 := by
        ext u
        rw [avg_const_mul]
        have hz : avg (fun w => leg m (dot e0 w) * leg i (dot w u)) = 0 := by
          have hcomm : (fun w => leg m (dot e0 w) * leg i (dot w u)) =
              fun w => leg i (dot u w) * (legP m).eval (dot e0 w) := by
            ext w; rw [dot_comm w u]; dsimp [leg]; ring
          rw [hcomm]
          exact avg_leg_mul_poly_lt i (legP m) (by rw [legP_natDegree]; exact hm) u e0
        rw [hz, mul_zero]
      rw [hzero, avgConst]
    have hQ_eq := eq_smul_legP_of_ortho hQ_deg hQ_ortho
    have hQ1 : Q.eval 1 = 1 / (2 * (i : ℝ) + 1) := by
      have h := hQ_eval e0 e0
      rw [dot_self] at h
      rw [← h]
      simp_rw [dot_e0]
      exact (avg_poly_mul_coord0 (legP i) (legP i)).trans (ip1_legP_self i)
    rw [hQ_eval x y, hQ_eq, hQ1, Polynomial.eval_mul, Polynomial.eval_C]
    rfl
  · rw [if_neg hij]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hcomm : (fun u => leg i (dot x u) * leg j (dot y u)) =
          fun u => leg j (dot y u) * (legP i).eval (dot x u) := by
        ext u; dsimp [leg]; ring
      rw [hcomm]
      exact avg_leg_mul_poly_lt j (legP i) (by rw [legP_natDegree]; exact hlt) y x
    · exact avg_leg_mul_poly_lt i (legP j) (by rw [legP_natDegree]; exact hgt) x y

-- ============================================================
-- Section 4: Lifting polynomials of dot products to MvPolynomial
-- ============================================================

private def dotMv (x : S2) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.C (coord 0 x) * MvPolynomial.X 0 +
  MvPolynomial.C (coord 1 x) * MvPolynomial.X 1 +
  MvPolynomial.C (coord 2 x) * MvPolynomial.X 2

private lemma eval_dotMv (x z : S2) : ev (dotMv x) z = dot x z := by
  simp [ev, dotMv, dot, coord]

private lemma totalDegree_dotMv (x : S2) : (dotMv x).totalDegree ≤ 1 := by
  unfold dotMv
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

private def polyDotMv (p : Polynomial ℝ) (x : S2) : MvPolynomial (Fin 3) ℝ :=
  ∑ n ∈ Finset.range (p.natDegree + 1), MvPolynomial.C (p.coeff n) * dotMv x ^ n

private lemma eval_polyDotMv (p : Polynomial ℝ) (x z : S2) :
    ev (polyDotMv p x) z = p.eval (dot x z) := by
  rw [polyDotMv, ev, map_sum, Polynomial.eval_eq_sum_range]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_mul, eval_C, map_pow]
  congr 2
  exact eval_dotMv x z

private lemma totalDegree_polyDotMv (p : Polynomial ℝ) (x : S2) :
    (polyDotMv p x).totalDegree ≤ p.natDegree := by
  unfold polyDotMv
  refine (totalDegree_finset_sum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro n hn
  have hn_le : n ≤ p.natDegree := by have := Finset.mem_range.mp hn; omega
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  have hpow (k : ℕ) : (dotMv x ^ k).totalDegree ≤ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact (totalDegree_mul _ _).trans (by have := totalDegree_dotMv x; omega)
  exact (hpow n).trans hn_le

private lemma design_eval_eq_avg {D : Finset S2} (hD : IsDesign 7 D)
    (f : MvPolynomial (Fin 3) ℝ) (hf : f.totalDegree ≤ 7) :
    (D.card : ℝ)⁻¹ * ∑ z ∈ D, ev f z = avg (ev f) :=
  hD f hf

private lemma design_leg_mul_leg {D : Finset S2} (hD : IsDesign 7 D) (hcard : 0 < D.card)
    {i j : ℕ} (hij : i + j ≤ 7) (x y : S2) :
    ∑ z ∈ D, leg i (dot x z) * leg j (dot y z) =
      if i = j then (D.card : ℝ) / (2 * (i : ℝ) + 1) * leg i (dot x y) else 0 := by
  let f : MvPolynomial (Fin 3) ℝ := polyDotMv (legP i) x * polyDotMv (legP j) y
  have hf_deg : f.totalDegree ≤ 7 := by
    refine (totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_polyDotMv (legP i) x
    have h2 := totalDegree_polyDotMv (legP j) y
    rw [legP_natDegree] at h1 h2
    omega
  have hev : ev f = fun z : S2 => leg i (dot x z) * leg j (dot y z) := by
    ext z
    dsimp [f]; rw [ev, map_mul]
    exact congrArg₂ (· * ·) (eval_polyDotMv (legP i) x z) (eval_polyDotMv (legP j) y z)
  have hdes := design_eval_eq_avg hD f hf_deg
  rw [hev] at hdes
  have hne : (D.card : ℝ) ≠ 0 := by exact_mod_cast hcard.ne'
  have hsum : ∑ z ∈ D, leg i (dot x z) * leg j (dot y z) =
      (D.card : ℝ) * avg (fun z => leg i (dot x z) * leg j (dot y z)) :=
    (inv_mul_eq_iff_eq_mul₀ hne).mp hdes
  rw [hsum, avg_leg_mul_leg]
  split_ifs <;> ring

-- ============================================================
-- Section 5: Spinor projection K and 2x2 / 3x3 PSD triple inequalities
-- ============================================================

private def R (t : ℝ) : ℝ := 35 * t ^ 3 - 15 * t
private def g (t : ℝ) : ℝ := R t ^ 2 * (1 + t) / 2

private lemma R_eq_leg (t : ℝ) : R t = 14 * leg 3 t + 6 * leg 1 t := by
  have h2 := leg_rec 0 t
  have h3 := leg_rec 1 t
  rw [leg_zero, leg_one] at h2
  rw [leg_one] at h3 ⊢
  norm_num at h2 h3
  unfold R
  linear_combination -(14 / 3 : ℝ) * h3 - (35 / 3 : ℝ) * t * h2

private lemma avg_R_mul_R (x y : S2) :
    avg (fun z => R (dot x z) * R (dot y z)) = 2 * R (dot x y) := by
  have hexp (z : S2) : R (dot x z) * R (dot y z) =
      196 * (leg 3 (dot x z) * leg 3 (dot y z)) +
      84 * (leg 3 (dot x z) * leg 1 (dot y z)) +
      84 * (leg 1 (dot x z) * leg 3 (dot y z)) +
      36 * (leg 1 (dot x z) * leg 1 (dot y z)) := by
    rw [R_eq_leg, R_eq_leg]; ring
  simp_rw [hexp]
  have hc (a b : ℕ) : Continuous (fun z : S2 => leg a (dot x z) * leg b (dot y z)) :=
    ((Polynomial.continuous _).comp (cont_dot_right x)).mul
      ((Polynomial.continuous _).comp (cont_dot_right y))
  rw [avg_add (by fun_prop) (by fun_prop),
    avg_add (by fun_prop) (by fun_prop),
    avg_add (by fun_prop) (by fun_prop),
    avg_const_mul, avg_const_mul, avg_const_mul, avg_const_mul,
    avg_leg_mul_leg 3 3, avg_leg_mul_leg 3 1, avg_leg_mul_leg 1 3, avg_leg_mul_leg 1 1]
  rw [R_eq_leg]
  norm_num
  ring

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
  · have hxy0 : coord 0 x = 0 ∧ coord 1 x = 0 := by
      have : coord 0 x ^ 2 + coord 1 x ^ 2 = 0 := by rw [hz] at hu; linarith
      constructor <;> nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hz]
    · simp [hz]
    · apply Complex.ext <;> simp [hxy0.1, hxy0.2]
    · apply Complex.ext <;> simp [hxy0.1, hxy0.2]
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
        · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]; ring
        · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]; ring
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
      apply Complex.ext <;> simp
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

private lemma sdot_triple_re (x y z : S2) :
    2 * (sdot x y * sdot y z * sdot z x).re = (1 + dot x y + dot y z + dot z x) / 2 := by
  have ⟨x00, x11, x01, x10⟩ := spinor_outer x
  have ⟨y00, y11, y01, y10⟩ := spinor_outer y
  have ⟨z00, z11, z01, z10⟩ := spinor_outer z
  have hexp : sdot x y * sdot y z * sdot z x =
      ((spinor x).1 * star (spinor x).1) * ((spinor y).1 * star (spinor y).1) * ((spinor z).1 * star (spinor z).1) +
      ((spinor x).1 * star (spinor x).1) * ((spinor y).1 * star (spinor y).2) * ((spinor z).2 * star (spinor z).1) +
      ((spinor x).1 * star (spinor x).2) * ((spinor y).2 * star (spinor y).1) * ((spinor z).1 * star (spinor z).1) +
      ((spinor x).1 * star (spinor x).2) * ((spinor y).2 * star (spinor y).2) * ((spinor z).2 * star (spinor z).1) +
      ((spinor x).2 * star (spinor x).1) * ((spinor y).1 * star (spinor y).1) * ((spinor z).1 * star (spinor z).2) +
      ((spinor x).2 * star (spinor x).1) * ((spinor y).1 * star (spinor y).2) * ((spinor z).2 * star (spinor z).2) +
      ((spinor x).2 * star (spinor x).2) * ((spinor y).2 * star (spinor y).1) * ((spinor z).1 * star (spinor z).2) +
      ((spinor x).2 * star (spinor x).2) * ((spinor y).2 * star (spinor y).2) * ((spinor z).2 * star (spinor z).2) := by
    unfold sdot; ring
  rw [hexp, x00, x11, x01, x10, y00, y11, y01, y10, z00, z11, z01, z10]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  unfold dot
  ring

private lemma K_idem {D : Finset S2} (hD : IsDesign 7 D) (x y : S2) :
    ∑ z ∈ D, ((R (dot x z) : ℂ) * sdot x z) * ((R (dot z y) : ℂ) * sdot z y) =
      (D.card : ℂ) * ((R (dot x y) : ℂ) * sdot x y) := by
  let Rpoly : Polynomial ℝ :=
    Polynomial.C 35 * Polynomial.X ^ 3 - Polynomial.C 15 * Polynomial.X
  have hRpoly (t : ℝ) : Rpoly.eval t = R t := by
    dsimp [Rpoly, R]; simp
  have hRpoly_deg : Rpoly.natDegree ≤ 3 := by
    dsimp [Rpoly]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add]
    · refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add]; omega
  let fR : MvPolynomial (Fin 3) ℝ := polyDotMv Rpoly x * polyDotMv Rpoly y
  have hfR_deg : fR.totalDegree ≤ 6 := by
    refine (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_polyDotMv Rpoly x).trans hRpoly_deg
    have h2 := (totalDegree_polyDotMv Rpoly y).trans hRpoly_deg
    omega
  have hfR_ev : ev fR = fun z : S2 => R (dot x z) * R (dot y z) := by
    ext z
    dsimp [fR]; rw [ev, map_mul]
    exact congrArg₂ (· * ·) ((eval_polyDotMv Rpoly x z).trans (hRpoly _))
      ((eval_polyDotMv Rpoly y z).trans (hRpoly _))
  have hD_pos : D.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 := hD 1 (by simp)
    rw [hne] at h0
    simp only [Finset.card_empty, Nat.cast_zero, inv_zero, Finset.sum_empty, mul_zero] at h0
    have h1 : (σ Set.univ).toReal⁻¹ * ∫ z : S2, ev 1 z ∂σ = 1 := by
      have : (fun z : S2 => ev 1 z) = fun _ => 1 := by ext z; simp [ev]
      rw [this]; exact avgConst 1
    linarith
  have hN_ne : (D.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hD_pos).ne'
  have hsum_RR : ∑ z ∈ D, R (dot x z) * R (dot y z) = (D.card : ℝ) * (2 * R (dot x y)) := by
    have h := design_eval_eq_avg hD fR (by omega)
    rw [hfR_ev, avg_R_mul_R] at h
    exact (inv_mul_eq_iff_eq_mul₀ hN_ne).mp h
  have hsum_RR_coord (k : Fin 3) :
      ∑ z ∈ D, R (dot x z) * R (dot y z) * coord k z = 0 := by
    let fk : MvPolynomial (Fin 3) ℝ := fR * MvPolynomial.X k
    have hfk_deg : fk.totalDegree ≤ 7 := by
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]; omega
    have hfk_ev : ev fk = fun z : S2 => R (dot x z) * R (dot y z) * coord k z := by
      ext z
      dsimp [fk]; rw [ev, map_mul, eval_X]
      exact congrArg (· * coord k z) (congrFun hfR_ev z)
    have havg0 : avg (fun z => R (dot x z) * R (dot y z) * coord k z) = 0 := by
      apply avg_odd_fun_zero
      · unfold R dot coord; fun_prop
      · intro z
        have hdot_neg (u : S2) : dot u (act negEquiv z) = -dot u z := by
          simp [dot, coord, act, negEquiv]; ring
        have hR_neg (t : ℝ) : R (-t) = -R t := by unfold R; ring
        have hc_neg : coord k (act negEquiv z) = -coord k z := by
          simp [coord, act, negEquiv]
        rw [hdot_neg, hdot_neg, hR_neg, hR_neg, hc_neg]; ring
    have h := design_eval_eq_avg hD fk hfk_deg
    rw [hfk_ev, havg0] at h
    have := (inv_mul_eq_iff_eq_mul₀ hN_ne).mp h
    simpa using this
  let A0 : ℂ := (1 / 2 : ℂ) * (star (spinor x).1 * (spinor y).2 + star (spinor x).2 * (spinor y).1)
  let A1 : ℂ := (1 / 2 : ℂ) * (-Complex.I * (star (spinor x).1 * (spinor y).2) +
    Complex.I * (star (spinor x).2 * (spinor y).1))
  let A2 : ℂ := (1 / 2 : ℂ) * (star (spinor x).1 * (spinor y).1 - star (spinor x).2 * (spinor y).2)
  have hterm (z : S2) :
      ((R (dot x z) : ℂ) * sdot x z) * ((R (dot z y) : ℂ) * sdot z y) =
      ((1 / 2 : ℂ) * sdot x y) * ((R (dot x z) * R (dot y z) : ℝ) : ℂ) +
      A0 * ((R (dot x z) * R (dot y z) * coord 0 z : ℝ) : ℂ) +
      A1 * ((R (dot x z) * R (dot y z) * coord 1 z : ℝ) : ℂ) +
      A2 * ((R (dot x z) * R (dot y z) * coord 2 z : ℝ) : ℂ) := by
    rw [dot_comm z y]
    have hmul : ((R (dot x z) : ℂ) * sdot x z) * ((R (dot y z) : ℂ) * sdot z y) =
        ((R (dot x z) * R (dot y z) : ℝ) : ℂ) * (sdot x z * sdot z y) := by
      push_cast; ring
    rw [hmul, sdot_mul_sdot]
    dsimp [A0, A1, A2]
    push_cast
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    hsum_RR, hsum_RR_coord 0, hsum_RR_coord 1, hsum_RR_coord 2]
  simp only [Complex.ofReal_zero, mul_zero, add_zero]
  push_cast
  ring

private lemma det_gram_nonneg (x y z : S2) :
    0 ≤ 1 + 2 * dot x y * dot y z * dot z x - dot x y ^ 2 - dot y z ^ 2 - dot z x ^ 2 := by
  have hx := unitSq x
  have hy := unitSq y
  have hz := unitSq z
  set D : ℝ :=
    coord 0 x * (coord 1 y * coord 2 z - coord 2 y * coord 1 z) -
    coord 1 x * (coord 0 y * coord 2 z - coord 2 y * coord 0 z) +
    coord 2 x * (coord 0 y * coord 1 z - coord 1 y * coord 0 z)
  have hid :
      (coord 0 x ^ 2 + coord 1 x ^ 2 + coord 2 x ^ 2) *
        (coord 0 y ^ 2 + coord 1 y ^ 2 + coord 2 y ^ 2) *
        (coord 0 z ^ 2 + coord 1 z ^ 2 + coord 2 z ^ 2) +
      2 * dot x y * dot y z * dot z x -
      (coord 0 z ^ 2 + coord 1 z ^ 2 + coord 2 z ^ 2) * dot x y ^ 2 -
      (coord 0 x ^ 2 + coord 1 x ^ 2 + coord 2 x ^ 2) * dot y z ^ 2 -
      (coord 0 y ^ 2 + coord 1 y ^ 2 + coord 2 y ^ 2) * dot z x ^ 2 = D ^ 2 := by
    dsimp [D, dot]; ring
  rw [hx, hy, hz] at hid
  nlinarith [sq_nonneg D]

private lemma spinor_psd_triple {D : Finset S2} (hD : IsDesign 7 D) (hN : 20 < D.card)
    {x y z : S2} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    let a := dot x y
    let b := dot y z
    let c := dot z x
    let r : ℝ := (D.card : ℝ) - 20
    g a ≤ r ^ 2 ∧ g b ≤ r ^ 2 ∧ g c ≤ r ^ 2 ∧
      0 ≤ r ^ 3 - r * (g a + g b + g c) - R a * R b * R c * (1 + a + b + c) / 2 := by
  classical
  set N : ℝ := (D.card : ℝ)
  have hNpos : 0 < N := by dsimp [N]; exact_mod_cast (by omega : 0 < D.card)
  have hNne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
  set r : ℝ := N - 20
  have hrpos : 0 < r := by
    have h20 : (20 : ℝ) < (D.card : ℝ) := by exact_mod_cast hN
    dsimp [r, N]; linarith
  let Q (p q : S2) : ℂ :=
    (if p = q then 1 else 0) - ((R (dot p q) : ℂ) * sdot p q) / (N : ℂ)
  have hQ_herm (p q : S2) : star (Q p q) = Q q p := by
    change (starRingEnd ℂ) ((if p = q then 1 else 0) - ((R (dot p q) : ℂ) * sdot p q) / (N : ℂ)) =
      (if q = p then 1 else 0) - ((R (dot q p) : ℂ) * sdot q p) / (N : ℂ)
    rw [map_sub, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      ← Complex.star_def, star_sdot, dot_comm]
    by_cases h : p = q
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]; simp
  have hQ_idem (p q : S2) (hp : p ∈ D) (hq : q ∈ D) :
      ∑ m ∈ D, Q p m * Q m q = Q p q := by
    have hexp : ∀ m ∈ D, Q p m * Q m q =
        (if p = m then Q m q else 0) -
        ((R (dot p m) : ℂ) * sdot p m / (N : ℂ)) * (if m = q then 1 else 0) +
        ((R (dot p m) : ℂ) * sdot p m * ((R (dot m q) : ℂ) * sdot m q)) / ((N : ℂ) ^ 2) := by
      intro m _; dsimp [Q]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_div, K_idem hD p q]
    have h1 : ∑ m ∈ D, (if p = m then Q m q else 0) = Q p q := by
      rw [Finset.sum_ite_eq D p (fun m => Q m q), if_pos hp]
    have h2 : ∑ m ∈ D, ((R (dot p m) : ℂ) * sdot p m / (N : ℂ)) * (if m = q then 1 else 0) =
        (R (dot p q) : ℂ) * sdot p q / (N : ℂ) := by
      have : ∀ m ∈ D, ((R (dot p m) : ℂ) * sdot p m / (N : ℂ)) * (if m = q then 1 else 0) =
          if q = m then (R (dot p m) : ℂ) * sdot p m / (N : ℂ) else 0 := by
        intro m _; by_cases h : m = q
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq D q, if_pos hq]
    rw [h1, h2]
    have hNcast : (D.card : ℂ) = (N : ℂ) := rfl
    rw [hNcast]
    field_simp [hNne]
    ring
  have hQdiag (p : S2) : (N : ℂ) * Q p p = (r : ℂ) := by
    dsimp [Q, r]
    rw [if_pos rfl, dot_self, sdot_self]
    have hR1 : R 1 = 20 := by unfold R; norm_num
    rw [hR1]
    field_simp [hNne]
    push_cast; ring
  have hQoff {p q : S2} (hpq : p ≠ q) :
      (N : ℂ) * Q p q = -((R (dot p q) : ℂ) * sdot p q) := by
    dsimp [Q]; rw [if_neg hpq]; field_simp [hNne]; ring
  have hpsd2 : ∀ {p q : S2}, p ∈ D → q ∈ D → p ≠ q → g (dot p q) ≤ r ^ 2 := by
    intro p q hp hq hpq
    let cp : ℂ := (R (dot p q) : ℂ) * sdot p q
    let cq : ℂ := (r : ℂ)
    have hquad : 0 ≤ (star cp * (N * Q p p) * cp + star cp * (N * Q p q) * cq +
        star cq * (N * Q q p) * cp + star cq * (N * Q q q) * cq).re := by
      have hsum_eq :
          star cp * (N * Q p p) * cp + star cp * (N * Q p q) * cq +
          star cq * (N * Q q p) * cp + star cq * (N * Q q q) * cq =
          (N : ℂ) * ∑ m ∈ D, star (Q m p * cp + Q m q * cq) * (Q m p * cp + Q m q * cq) := by
        have hterm : ∀ m ∈ D,
            star (Q m p * cp + Q m q * cq) * (Q m p * cp + Q m q * cq) =
            star cp * (Q p m * Q m p) * cp + star cp * (Q p m * Q m q) * cq +
            star cq * (Q q m * Q m p) * cp + star cq * (Q q m * Q m q) * cq := fun m _ => by
          rw [star_add, star_mul' (Q m p) cp, star_mul' (Q m q) cq, hQ_herm m p, hQ_herm m q]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib]
        have s1 : ∑ m ∈ D, star cp * (Q p m * Q m p) * cp = star cp * Q p p * cp := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hQ_idem p p hp hp]
        have s2 : ∑ m ∈ D, star cp * (Q p m * Q m q) * cq = star cp * Q p q * cq := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hQ_idem p q hp hq]
        have s3 : ∑ m ∈ D, star cq * (Q q m * Q m p) * cp = star cq * Q q p * cp := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hQ_idem q p hq hp]
        have s4 : ∑ m ∈ D, star cq * (Q q m * Q m q) * cq = star cq * Q q q * cq := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hQ_idem q q hq hq]
        rw [s1, s2, s3, s4]; ring
      rw [hsum_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      apply mul_nonneg hNpos.le
      rw [Complex.re_sum]
      apply Finset.sum_nonneg
      intro m _
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (Q m p * cp + Q m q * cq).re, sq_nonneg (Q m p * cp + Q m q * cq).im]
    rw [hQdiag p, hQdiag q, hQoff hpq, hQoff hpq.symm, dot_comm q p] at hquad
    have hscp : star cp = (R (dot p q) : ℂ) * sdot q p := by
      change (starRingEnd ℂ) ((R (dot p q) : ℂ) * sdot p q) = _
      rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_sdot]
    have hscq : star cq = (r : ℂ) := by
      change (starRingEnd ℂ) (r : ℂ) = _; exact Complex.conj_ofReal r
    have hval :
        star cp * (r : ℂ) * cp + star cp * -((R (dot p q) : ℂ) * sdot p q) * cq +
        star cq * -((R (dot p q) : ℂ) * sdot q p) * cp + star cq * (r : ℂ) * cq =
        (((r * (r ^ 2 - g (dot p q)) : ℝ) : ℂ)) := by
      rw [hscp, hscq]
      dsimp [cp, cq]
      have hns : sdot q p * sdot p q = (((1 + dot p q) / 2 : ℝ) : ℂ) := by
        rw [mul_comm]; exact sdot_norm_sq p q
      calc
        (R (dot p q) : ℂ) * sdot q p * (r : ℂ) * ((R (dot p q) : ℂ) * sdot p q) +
        (R (dot p q) : ℂ) * sdot q p * -((R (dot p q) : ℂ) * sdot p q) * (r : ℂ) +
        (r : ℂ) * -((R (dot p q) : ℂ) * sdot q p) * ((R (dot p q) : ℂ) * sdot p q) +
        (r : ℂ) * (r : ℂ) * (r : ℂ)
            = (r : ℂ) * ((r : ℂ) ^ 2 - (R (dot p q) : ℂ) ^ 2 * (sdot q p * sdot p q)) := by ring
        _ = (r : ℂ) * ((r : ℂ) ^ 2 - (R (dot p q) : ℂ) ^ 2 * (((1 + dot p q) / 2 : ℝ) : ℂ)) := by
            rw [hns]
        _ = (((r * (r ^ 2 - g (dot p q)) : ℝ) : ℂ)) := by
            unfold g; push_cast; ring
    rw [hval, Complex.ofReal_re] at hquad
    nlinarith
  have hga : g (dot x y) ≤ r ^ 2 := hpsd2 hx hy hxy
  have hgb : g (dot y z) ≤ r ^ 2 := hpsd2 hy hz hyz
  have hgc : g (dot z x) ≤ r ^ 2 := hpsd2 hz hx hzx
  refine ⟨hga, hgb, hgc, ?_⟩
  let u : ℂ := -((R (dot x y) : ℂ) * sdot x y)
  let v : ℂ := -((R (dot y z) : ℂ) * sdot y z)
  let w : ℂ := -((R (dot z x) : ℂ) * sdot z x)
  have hsu : star u = -((R (dot x y) : ℂ) * sdot y x) := by
    change (starRingEnd ℂ) (-((R (dot x y) : ℂ) * sdot x y)) = _
    rw [map_neg, map_mul, Complex.conj_ofReal, ← Complex.star_def, star_sdot]
  have hsv : star v = -((R (dot y z) : ℂ) * sdot z y) := by
    change (starRingEnd ℂ) (-((R (dot y z) : ℂ) * sdot y z)) = _
    rw [map_neg, map_mul, Complex.conj_ofReal, ← Complex.star_def, star_sdot]
  have hsw : star w = -((R (dot z x) : ℂ) * sdot x z) := by
    change (starRingEnd ℂ) (-((R (dot z x) : ℂ) * sdot z x)) = _
    rw [map_neg, map_mul, Complex.conj_ofReal, ← Complex.star_def, star_sdot]
  have hu2 : u * star u = ((g (dot x y) : ℝ) : ℂ) := by
    rw [hsu]; dsimp [u]
    have hns := sdot_norm_sq x y
    calc -((R (dot x y) : ℂ) * sdot x y) * -((R (dot x y) : ℂ) * sdot y x)
        = (R (dot x y) : ℂ) ^ 2 * (sdot x y * sdot y x) := by ring
      _ = (R (dot x y) : ℂ) ^ 2 * (((1 + dot x y) / 2 : ℝ) : ℂ) := by rw [hns]
      _ = ((g (dot x y) : ℝ) : ℂ) := by unfold g; push_cast; ring
  have hv2 : v * star v = ((g (dot y z) : ℝ) : ℂ) := by
    rw [hsv]; dsimp [v]
    have hns := sdot_norm_sq y z
    calc -((R (dot y z) : ℂ) * sdot y z) * -((R (dot y z) : ℂ) * sdot z y)
        = (R (dot y z) : ℂ) ^ 2 * (sdot y z * sdot z y) := by ring
      _ = (R (dot y z) : ℂ) ^ 2 * (((1 + dot y z) / 2 : ℝ) : ℂ) := by rw [hns]
      _ = ((g (dot y z) : ℝ) : ℂ) := by unfold g; push_cast; ring
  have hw2 : w * star w = ((g (dot z x) : ℝ) : ℂ) := by
    rw [hsw]; dsimp [w]
    have hns := sdot_norm_sq z x
    calc -((R (dot z x) : ℂ) * sdot z x) * -((R (dot z x) : ℂ) * sdot x z)
        = (R (dot z x) : ℂ) ^ 2 * (sdot z x * sdot x z) := by ring
      _ = (R (dot z x) : ℂ) ^ 2 * (((1 + dot z x) / 2 : ℝ) : ℂ) := by rw [hns]
      _ = ((g (dot z x) : ℝ) : ℂ) := by unfold g; push_cast; ring
  have huvw : u * v * w + star u * star v * star w =
      ((-(R (dot x y) * R (dot y z) * R (dot z x) * (1 + dot x y + dot y z + dot z x) / 2) : ℝ) : ℂ) := by
    have hconj : star u * star v * star w = star (u * v * w) := by
      rw [star_mul', star_mul']
    rw [hconj]
    have hadd (q : ℂ) : q + star q = (((2 * q.re : ℝ) : ℂ)) := by
      apply Complex.ext
      · simp; ring
      · simp
    rw [hadd]
    congr 1
    have hre : (u * v * w).re =
        -(R (dot x y) * R (dot y z) * R (dot z x)) * (sdot x y * sdot y z * sdot z x).re := by
      have heq : u * v * w =
          ((-(R (dot x y) * R (dot y z) * R (dot z x)) : ℝ) : ℂ) *
            (sdot x y * sdot y z * sdot z x) := by
        dsimp [u, v, w]; push_cast; ring
      rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have ht := sdot_triple_re x y z
    have h2 : 2 * (u * v * w).re =
        -(R (dot x y) * R (dot y z) * R (dot z x)) *
          (2 * (sdot x y * sdot y z * sdot z x).re) := by
      rw [hre]; ring
    rw [h2, ht]; ring
  have hQxy : (N : ℂ) * Q x y = u := hQoff hxy
  have hQyz : (N : ℂ) * Q y z = v := hQoff hyz
  have hQzx : (N : ℂ) * Q z x = w := hQoff hzx
  have hQyx : (N : ℂ) * Q y x = star u := by
    rw [hQoff hxy.symm, dot_comm y x, hsu]
  have hQzy : (N : ℂ) * Q z y = star v := by
    rw [hQoff hyz.symm, dot_comm z y, hsv]
  have hQxz : (N : ℂ) * Q x z = star w := by
    rw [hQoff hzx.symm, dot_comm x z, hsw]
  have hquad3 : ∀ (c0 c1 c2 : ℂ),
      star c0 * ((r : ℂ) * c0 + u * c1 + star w * c2) +
      star c1 * (star u * c0 + (r : ℂ) * c1 + v * c2) +
      star c2 * (w * c0 + star v * c1 + (r : ℂ) * c2) =
      (N : ℂ) * ∑ m ∈ D,
        star (Q m x * c0 + Q m y * c1 + Q m z * c2) *
          (Q m x * c0 + Q m y * c1 + Q m z * c2) := by
    intro c0 c1 c2
    have hterm : ∀ m ∈ D,
        star (Q m x * c0 + Q m y * c1 + Q m z * c2) *
          (Q m x * c0 + Q m y * c1 + Q m z * c2) =
        star c0 * (Q x m * Q m x) * c0 + star c0 * (Q x m * Q m y) * c1 + star c0 * (Q x m * Q m z) * c2 +
        star c1 * (Q y m * Q m x) * c0 + star c1 * (Q y m * Q m y) * c1 + star c1 * (Q y m * Q m z) * c2 +
        star c2 * (Q z m * Q m x) * c0 + star c2 * (Q z m * Q m y) * c1 + star c2 * (Q z m * Q m z) * c2 := by
      intro m _
      rw [star_add, star_add, star_mul' (Q m x) c0, star_mul' (Q m y) c1, star_mul' (Q m z) c2,
        hQ_herm m x, hQ_herm m y, hQ_herm m z]
      ring
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      hQ_idem x x hx hx, hQ_idem x y hx hy, hQ_idem x z hx hz,
      hQ_idem y x hy hx, hQ_idem y y hy hy, hQ_idem y z hy hz,
      hQ_idem z x hz hx, hQ_idem z y hz hy, hQ_idem z z hz hz]
    linear_combination
      (star c0 * c0) * (hQdiag x).symm + (star c0 * c1) * hQxy.symm + (star c0 * c2) * hQxz.symm +
      (star c1 * c0) * hQyx.symm + (star c1 * c1) * (hQdiag y).symm + (star c1 * c2) * hQyz.symm +
      (star c2 * c0) * hQzx.symm + (star c2 * c1) * hQzy.symm + (star c2 * c2) * (hQdiag z).symm
  set detH : ℝ := r ^ 3 - r * (g (dot x y) + g (dot y z) + g (dot z x)) -
    R (dot x y) * R (dot y z) * R (dot z x) * (1 + dot x y + dot y z + dot z x) / 2
  have hdet_eq : (detH : ℂ) =
      (r : ℂ) ^ 3 - (r : ℂ) * (u * star u + v * star v + w * star w) +
      (u * v * w + star u * star v * star w) := by
    rw [hu2, hv2, hw2, huvw]
    dsimp [detH]
    push_cast
    ring
  by_cases hminor : 0 < r ^ 2 - g (dot y z)
  · let c0 : ℂ := ((r ^ 2 - g (dot y z) : ℝ) : ℂ)
    let c1 : ℂ := -(r : ℂ) * star u + v * w
    let c2 : ℂ := -(r : ℂ) * w + star u * star v
    have hc0_eq : c0 = (r : ℂ) ^ 2 - v * star v := by
      rw [hv2]; dsimp [c0]; push_cast; ring
    have hc0_star : star c0 = c0 := by
      change (starRingEnd ℂ) (((r ^ 2 - g (dot y z) : ℝ) : ℂ)) = _
      exact Complex.conj_ofReal _
    have hrow1 : star u * c0 + (r : ℂ) * c1 + v * c2 = 0 := by
      rw [hc0_eq]; dsimp [c1, c2]; ring
    have hrow2 : w * c0 + star v * c1 + (r : ℂ) * c2 = 0 := by
      rw [hc0_eq]; dsimp [c1, c2]; ring
    have hrow0 : (r : ℂ) * c0 + u * c1 + star w * c2 = (detH : ℂ) := by
      rw [hc0_eq, hdet_eq]; dsimp [c1, c2]; ring
    have hq := hquad3 c0 c1 c2
    rw [hrow0, hrow1, hrow2, mul_zero, mul_zero, add_zero, add_zero, hc0_star] at hq
    have hnn : 0 ≤ (c0 * (detH : ℂ)).re := by
      rw [hq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      apply mul_nonneg hNpos.le
      rw [Complex.re_sum]
      apply Finset.sum_nonneg
      intro m _
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (Q m x * c0 + Q m y * c1 + Q m z * c2).re,
        sq_nonneg (Q m x * c0 + Q m y * c1 + Q m z * c2).im]
    dsimp [c0] at hnn
    rw [← Complex.ofReal_mul, Complex.ofReal_re] at hnn
    nlinarith
  · have hgb_eq : g (dot y z) = r ^ 2 := by linarith
    have hq0 := hquad3 0 (r : ℂ) (-star v)
    have hzero_lhs :
        star (0 : ℂ) * ((r : ℂ) * 0 + u * (r : ℂ) + star w * -star v) +
        star (r : ℂ) * (star u * 0 + (r : ℂ) * (r : ℂ) + v * -star v) +
        star (-star v) * (w * 0 + star v * (r : ℂ) + (r : ℂ) * -star v) = 0 := by
      have hsr : star (r : ℂ) = (r : ℂ) := by
        change (starRingEnd ℂ) (r : ℂ) = _; exact Complex.conj_ofReal r
      rw [star_zero, zero_mul, zero_add, hsr]
      have hv_eq : v * star v = (r : ℂ) ^ 2 := by rw [hv2, hgb_eq]; push_cast; rfl
      linear_combination -(r : ℂ) * hv_eq
    rw [hzero_lhs] at hq0
    have hsum_re : ∑ m ∈ D, (star (Q m x * 0 + Q m y * (r : ℂ) + Q m z * -star v) *
        (Q m x * 0 + Q m y * (r : ℂ) + Q m z * -star v)).re = 0 := by
      have hre0 := congrArg Complex.re hq0.symm
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.zero_re, Complex.re_sum] at hre0
      exact (mul_eq_zero.mp hre0).resolve_left hNpos.ne'
    have hterm_zero : ∀ m ∈ D, Q m y * (r : ℂ) + Q m z * (-star v) = 0 := by
      have hsq_re (α : ℂ) : (star α * α).re = α.re ^ 2 + α.im ^ 2 := by
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      have hnn : ∀ m ∈ D, 0 ≤ (star (Q m x * 0 + Q m y * (r : ℂ) + Q m z * -star v) *
          (Q m x * 0 + Q m y * (r : ℂ) + Q m z * -star v)).re := fun m _ => by
        rw [hsq_re]; positivity
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_re
      intro m hm
      have hre := hall m hm
      rw [mul_zero, zero_add, hsq_re] at hre
      set α : ℂ := Q m y * (r : ℂ) + Q m z * (-star v)
      have h1 : α.re = 0 := by nlinarith
      have h2 : α.im = 0 := by nlinarith
      exact Complex.ext h1 h2
    have hrel : u * (r : ℂ) - star w * star v = 0 := by
      have h0 : ∑ m ∈ D, (N : ℂ) * Q x m * (Q m y * (r : ℂ) + Q m z * (-star v)) = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        rw [hterm_zero m hm, mul_zero]
      have hexp : ∑ m ∈ D, (N : ℂ) * Q x m * (Q m y * (r : ℂ) + Q m z * (-star v)) =
          ((N : ℂ) * ∑ m ∈ D, Q x m * Q m y) * (r : ℂ) +
          ((N : ℂ) * ∑ m ∈ D, Q x m * Q m z) * (-star v) := by
        have ht : ∀ m ∈ D, (N : ℂ) * Q x m * (Q m y * (r : ℂ) + Q m z * (-star v)) =
            ((N : ℂ) * (Q x m * Q m y)) * (r : ℂ) +
            ((N : ℂ) * (Q x m * Q m z)) * (-star v) := fun m _ => by ring
        rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hexp, hQ_idem x y hx hy, hQ_idem x z hx hz, hQxy, hQxz] at h0
      linear_combination h0
    have hru : (r : ℂ) * u = star v * star w := by linear_combination hrel
    have hru_star : (r : ℂ) * star u = v * w := by
      have h := congrArg star hru
      have hsr : star (r : ℂ) = (r : ℂ) := by
        change (starRingEnd ℂ) (r : ℂ) = _; exact Complex.conj_ofReal r
      rw [star_mul', star_mul', hsr, star_star, star_star] at h
      linear_combination h
    have hv_eq : v * star v = (r : ℂ) ^ 2 := by rw [hv2, hgb_eq]; push_cast; rfl
    have hdetC : (r : ℂ) * (detH : ℂ) = 0 := by
      have h1 : (r : ℂ) * (detH : ℂ) =
          (r : ℂ) ^ 4 - (r : ℂ) ^ 2 * (u * star u + v * star v + w * star w) +
          (r : ℂ) * (u * v * w + star u * star v * star w) := by
        rw [hdet_eq]; ring
      rw [h1]
      have h2 : (r : ℂ) ^ 2 * (u * star u) = (r : ℂ) ^ 2 * (w * star w) := by
        calc (r : ℂ) ^ 2 * (u * star u)
            = ((r : ℂ) * u) * ((r : ℂ) * star u) := by ring
          _ = (star v * star w) * (v * w) := by rw [hru, hru_star]
          _ = (v * star v) * (w * star w) := by ring
          _ = (r : ℂ) ^ 2 * (w * star w) := by rw [hv_eq]
      have h3 : (r : ℂ) * (u * v * w) = (r : ℂ) ^ 2 * (w * star w) := by
        calc (r : ℂ) * (u * v * w)
            = ((r : ℂ) * u) * v * w := by ring
          _ = (star v * star w) * v * w := by rw [hru]
          _ = (v * star v) * (w * star w) := by ring
          _ = (r : ℂ) ^ 2 * (w * star w) := by rw [hv_eq]
      have h4 : (r : ℂ) * (star u * star v * star w) = (r : ℂ) ^ 2 * (w * star w) := by
        calc (r : ℂ) * (star u * star v * star w)
            = ((r : ℂ) * star u) * star v * star w := by ring
          _ = (v * w) * star v * star w := by rw [hru_star]
          _ = (v * star v) * (w * star w) := by ring
          _ = (r : ℂ) ^ 2 * (w * star w) := by rw [hv_eq]
      linear_combination -h2 - (r : ℂ) ^ 2 * hv_eq + h3 + h4
    have hdetR : r * detH = 0 := by
      have := congrArg Complex.re hdetC
      rw [← Complex.ofReal_mul, Complex.ofReal_re, Complex.zero_re] at this
      exact this
    have : detH = 0 := (mul_eq_zero.mp hdetR).resolve_left hrpos.ne'
    linarith

-- ============================================================
-- Section 6: Final assembly of H3
-- ============================================================

private theorem main_H3 : OMA.R_oeis_a076868_R1_H3_R1.H3 := by
  intro X N hX hcard hN
  have hN20 : 20 < X.card := by omega
  have hNpos : 0 < X.card := by omega
  let e : Fin N ≃ X := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let pts : Fin N → S2 := fun i => (e i : S2)
  have hmem : ∀ i : Fin N, pts i ∈ X := fun i => (e i).2
  have hinj : Function.Injective pts := fun i j hij => e.injective (Subtype.ext hij)
  refine ⟨fun x y => dot (pts x) (pts y), leg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y; exact dot_comm (pts x) (pts y)
  · intro x; exact dot_self (pts x)
  · intro t; exact leg_zero t
  · intro t; exact leg_one t
  · intro k t _; exact leg_rec k t
  · intro i j x y hij
    have hsum : (∑ z : Fin N, leg i (dot (pts x) (pts z)) * leg j (dot (pts y) (pts z))) =
        ∑ w ∈ X, leg i (dot (pts x) w) * leg j (dot (pts y) w) := by
      rw [← Finset.sum_attach X]
      exact Equiv.sum_comp e (fun w : X => leg i (dot (pts x) (w : S2)) * leg j (dot (pts y) (w : S2)))
    rw [hsum, design_leg_mul_leg hX hNpos hij (pts x) (pts y), hcard]
  · intro i _
    have hpos : (0 : ℝ) < 2 * (i : ℝ) + 1 := by positivity
    have hrew : (∑ x : Fin N, ∑ y : Fin N, leg i (dot (pts x) (pts y))) =
        (2 * (i : ℝ) + 1) * avg (fun u => (∑ x : Fin N, leg i (dot (pts x) u)) ^ 2) := by
      have hexp (u : S2) : (∑ x : Fin N, leg i (dot (pts x) u)) ^ 2 =
          ∑ x : Fin N, ∑ y : Fin N, leg i (dot (pts x) u) * leg i (dot (pts y) u) := by
        rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
      simp_rw [hexp]
      rw [avg_sum]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [avg_sum]
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          rw [avg_leg_mul_leg i i (pts x) (pts y), if_pos rfl]
          field_simp [hpos.ne']
        · intro y _
          exact ((Polynomial.continuous _).comp (cont_dot_right (pts x))).mul
            ((Polynomial.continuous _).comp (cont_dot_right (pts y)))
      · intro x _
        refine continuous_finset_sum _ fun y _ => ?_
        exact ((Polynomial.continuous _).comp (cont_dot_right (pts x))).mul
          ((Polynomial.continuous _).comp (cont_dot_right (pts y)))
    rw [hrew]
    exact mul_nonneg hpos.le (avg_nonneg fun u => sq_nonneg _)
  · intro x y z hxy hyz hzx
    have h1 := abs_dot_le_one (pts x) (pts y)
    have h2 := abs_dot_le_one (pts y) (pts z)
    have h3 := abs_dot_le_one (pts z) (pts x)
    have hgram := det_gram_nonneg (pts x) (pts y) (pts z)
    have hpsd := spinor_psd_triple hX hN20 (hmem x) (hmem y) (hmem z)
      (hinj.ne hxy) (hinj.ne hyz) (hinj.ne hzx)
    rw [hcard] at hpsd
    exact ⟨h1, h2, h3, hgram, hpsd.1, hpsd.2.1, hpsd.2.2.1, hpsd.2.2.2⟩

end OMA.Proof_oeis_a076868_R1_H3_R1_H3

theorem OMA.solution : OMA.R_oeis_a076868_R1_H3_R1.H3 :=
  OMA.Proof_oeis_a076868_R1_H3_R1_H3.main_H3
