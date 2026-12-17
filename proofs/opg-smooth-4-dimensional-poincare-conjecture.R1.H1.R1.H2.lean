import OMAReductions.R_opg_smooth_4_dimensional_poincare_conjecture_R1_H1_R1

-- Step opg-smooth-4-dimensional-poincare-conjecture.R1.H1.R1.H2: H_4(S^4; Z) != 0
-- Credit: @asher-lanzone

namespace Sphere4Homology

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Metric Set Topology Matrix
open scoped Simplicial BigOperators Classical

abbrev E5 := EuclideanSpace ℝ (Fin 5)
abbrev S4 := ↥(sphere (0 : E5) 1)
abbrev Δ (m : ℕ) := stdSimplex ℝ (Fin (m + 1))
abbrev Simp (m : ℕ) := C(Δ m, S4)

/-! ### Part 1: Reduction from `IsZero (H_4(S^4; ℤ))` to `Finsupp` chains -/

noncomputable def faceMap (m : ℕ) (j : Fin (m + 2)) : C(Δ m, Δ (m + 1)) :=
  ⟨stdSimplex.map (SimplexCategory.δ j), stdSimplex.continuous_map (SimplexCategory.δ j)⟩

noncomputable def bdry (m : ℕ) : (Simp (m + 1) →₀ ℤ) →ₗ[ℤ] (Simp m →₀ ℤ) :=
  Finsupp.lsum ℤ fun τ =>
    LinearMap.toSpanSingleton ℤ (Simp m →₀ ℤ)
      (∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) • Finsupp.single (τ.comp (faceMap m j)) 1)

@[simp]
lemma bdry_single (m : ℕ) (τ : Simp (m + 1)) :
    bdry m (Finsupp.single τ 1) =
      ∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) • Finsupp.single (τ.comp (faceMap m j)) 1 := by
  simp [bdry]

private lemma toSSetObjEquiv_delta (m : ℕ) (j : Fin (m + 2))
    (x : (TopCat.toSSet.obj (TopCat.of S4)) _⦋m + 1⦌) :
    (TopCat.toSSetObjEquiv (TopCat.of S4) (.op ⦋m⦌))
      ((TopCat.toSSet.obj (TopCat.of S4)).δ j x) =
    ((TopCat.toSSetObjEquiv (TopCat.of S4) (.op ⦋m + 1⦌)) x).comp (faceMap m j) := by
  ext t
  rfl

lemma exists_finsupp_boundary_of_isZero
    (h0 : IsZero (((singularHomologyFunctor (ModuleCat ℤ) 4).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of S4))) :
    ∀ z : Simp 4 →₀ ℤ, bdry 3 z = 0 → ∃ w : Simp 5 →₀ ℤ, bdry 4 w = z := by
  let X : SSet.{0} := TopCat.toSSet.obj (TopCat.of S4)
  let K : ChainComplex (ModuleCat ℤ) ℕ := X.chainComplex (ModuleCat.of ℤ ℤ)
  have hEx : (K.sc' 5 4 3).Exact := by
    change IsZero (K.homology 4) at h0
    exact (K.exactAt_iff' 5 4 3
      ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 5 4 by simp))
      ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 4 3 by simp))).mp
      ((K.exactAt_iff_isZero_homology 4).mpr h0)
  let eqv (n : ℕ) : X _⦋n⦌ ≃ Simp n := TopCat.toSSetObjEquiv (TopCat.of S4) (.op ⦋n⦌)
  let toF (n : ℕ) : K.X n ⟶ ModuleCat.of ℤ (Simp n →₀ ℤ) :=
    Sigma.desc fun x => ModuleCat.ofHom (Finsupp.lsingle (eqv n x))
  let fromF (n : ℕ) : ModuleCat.of ℤ (Simp n →₀ ℤ) ⟶ K.X n :=
    ModuleCat.ofHom (Finsupp.linearCombination ℤ fun σ =>
      (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) ((eqv n).symm σ)) (1 : ℤ))
  have hι (m : ℕ) (y : X _⦋m⦌) :
      X.ιChainComplex (R := ModuleCat.of ℤ ℤ) y ≫ toF m =
        ModuleCat.ofHom (Finsupp.lsingle (eqv m y)) :=
    colimit.ι_desc (Cofan.mk (ModuleCat.of ℤ (Simp m →₀ ℤ))
      (fun u : X _⦋m⦌ => ModuleCat.ofHom (Finsupp.lsingle (eqv m u)))) ⟨y⟩
  have h_tf (n : ℕ) : toF n ≫ fromF n = 𝟙 (K.X n) := by
    apply SSet.chainComplex_hom_ext
    intro x
    rw [← Category.assoc, hι n x, Category.comp_id]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change Finsupp.linearCombination ℤ (fun σ =>
        (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) ((eqv n).symm σ)) (1 : ℤ))
      (Finsupp.single (eqv n x) 1) = (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) x) 1
    simp [Finsupp.linearCombination_single]
    exact @MulAction.one_smul _ _ _ (K.X n).isModule.toMulAction _
  have h_ft (n : ℕ) : fromF n ≫ toF n = 𝟙 (ModuleCat.of ℤ (Simp n →₀ ℤ)) := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro σ
    apply LinearMap.ext_ring
    change (toF n) ((fromF n) (Finsupp.single σ 1)) = Finsupp.single σ 1
    have h1 : (fromF n) (Finsupp.single σ 1) = (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) ((eqv n).symm σ)) 1 := by
      change Finsupp.linearCombination ℤ (fun τ =>
          (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) ((eqv n).symm τ)) (1 : ℤ))
        (Finsupp.single σ 1) = _
      simp [Finsupp.linearCombination_single]
      exact @MulAction.one_smul _ _ _ (K.X n).isModule.toMulAction _
    rw [h1]
    have h2 := congrArg (fun f => f (1 : ℤ)) (hι n ((eqv n).symm σ))
    simpa [Equiv.apply_symm_apply] using h2
  have h_comm (n : ℕ) : K.d (n + 1) n ≫ toF n = toF (n + 1) ≫ ModuleCat.ofHom (bdry n) := by
    apply SSet.chainComplex_hom_ext
    intro x
    rw [SSet.ιChainComplex_d_assoc]
    have hlhs : (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • X.ιChainComplex (R := ModuleCat.of ℤ ℤ) (X.δ i x)) ≫ toF n =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) (X.δ i x) ≫ toF n) := by
      simp [Preadditive.sum_comp]
    rw [hlhs]
    simp_rw [hι]
    rw [← Category.assoc, hι (n + 1) x]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      Finsupp.lsingle_apply, ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul,
      LinearMap.smul_apply, bdry_single]
    apply Finset.sum_congr rfl
    intro j _
    rw [toSSetObjEquiv_delta n j x]
  intro z hz
  let zK : K.X 4 := (fromF 4) z
  have hzK : K.d 4 3 zK = 0 := by
    have h1 : (toF 3) (K.d 4 3 zK) = 0 := by
      have hc := congrArg (fun f => f zK) (h_comm 3)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hc
      rw [hc]
      have h2 : (toF 4) zK = z := by
        have := congrArg (fun f => f z) (h_ft 4)
        simpa [zK] using this
      rw [h2, hz]
    have h3 := congrArg (fun f => f (K.d 4 3 zK)) (h_tf 3)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at h3
    rw [← h3, h1, map_zero]
  have hEx' : ∀ x₂ : K.X 4, K.d 4 3 x₂ = 0 → ∃ x₁ : K.X 5, K.d 5 4 x₁ = x₂ :=
    (ShortComplex.moduleCat_exact_iff (K.sc' 5 4 3)).mp hEx
  obtain ⟨wK, hwK⟩ := hEx' zK hzK
  refine ⟨(toF 5) wK, ?_⟩
  have hc := congrArg (fun f => f wK) (h_comm 4)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hc
  rw [← hc, hwK]
  have := congrArg (fun f => f z) (h_ft 4)
  simpa [zK] using this

/-! ### Part 2: Moment-Curve Ray-Crossing 4-Cocycle -/

def momentVec (ε : ℝ) : Fin 5 → ℝ := fun i => ε ^ i.val

noncomputable def cramerNum (a : Fin 5 → Fin 5 → ℝ) (i : Fin 5) : Polynomial ℝ :=
  Matrix.det (Matrix.of fun r c =>
    if r = i then Polynomial.X ^ c.val else Polynomial.C (a r c))

lemma eval_cramerNum (a : Fin 5 → Fin 5 → ℝ) (i : Fin 5) (ε : ℝ) :
    (cramerNum a i).eval ε = Matrix.det (Matrix.of (Function.update a i (momentVec ε))) := by
  unfold cramerNum
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext r c
  by_cases h : r = i
  · subst h; simp [momentVec]
  · simp [h]

def eventuallyPos (P : Polynomial ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → 0 < P.eval ε

lemma eventuallyPos_or_neg {P : Polynomial ℝ} (hP : P ≠ 0) :
    eventuallyPos P ∨ eventuallyPos (-P) := by
  classical
  let k := P.natTrailingDegree
  have hcoeff : P.coeff k ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hP
  have hdvd : Polynomial.X ^ k ∣ P := Polynomial.X_pow_dvd_iff.mpr fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ0 : Q.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    have hc : P.coeff k = Q.coeff 0 := by
      rw [hQ, Polynomial.coeff_X_pow_mul']
      simp
    rwa [← hc]
  have hcont : ContinuousAt (fun x : ℝ => Q.eval x) 0 := Q.continuous.continuousAt
  rcases lt_or_gt_of_ne hQ0 with hneg | hpos
  · right
    have hmem : (fun x : ℝ => Q.eval x) ⁻¹' Set.Iio 0 ∈ nhds (0 : ℝ) :=
      hcont.preimage_mem_nhds (Iio_mem_nhds hneg)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
    refine ⟨δ, hδ, fun ε hε0 hεδ => ?_⟩
    have hεQ : Q.eval ε < 0 := hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]; exact hεδ)
    rw [Polynomial.eval_neg, hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have hpow : 0 < ε ^ k := pow_pos hε0 k
    nlinarith
  · left
    have hmem : (fun x : ℝ => Q.eval x) ⁻¹' Set.Ioi 0 ∈ nhds (0 : ℝ) :=
      hcont.preimage_mem_nhds (Ioi_mem_nhds hpos)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
    refine ⟨δ, hδ, fun ε hε0 hεδ => ?_⟩
    have hεQ : 0 < Q.eval ε := hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]; exact hεδ)
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_pos (pow_pos hε0 k) hεQ

lemma not_eventuallyPos_and_neg (P : Polynomial ℝ) :
    ¬ (eventuallyPos P ∧ eventuallyPos (-P)) := by
  rintro ⟨⟨δ₁, hδ₁, h₁⟩, ⟨δ₂, hδ₂, h₂⟩⟩
  let ε := min δ₁ δ₂ / 2
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < δ₁ := by dsimp [ε]; linarith [min_le_left δ₁ δ₂]
  have hε2 : ε < δ₂ := by dsimp [ε]; linarith [min_le_right δ₁ δ₂]
  have hp1 := h₁ ε hε0 hε1
  have hp2 := h₂ ε hε0 hε2
  rw [Polynomial.eval_neg] at hp2
  linarith

noncomputable def hit (a : Fin 5 → Fin 5 → ℝ) : ℤ :=
  if Matrix.det (Matrix.of a) = 0 then 0
  else if ∀ i : Fin 5, eventuallyPos (Polynomial.C (Matrix.det (Matrix.of a))⁻¹ * cramerNum a i) then
    if 0 < Matrix.det (Matrix.of a) then 1 else -1
  else 0

lemma moment_poly_ne_zero {u : Fin 5 → ℝ} (hu : u ≠ 0) :
    (∑ c : Fin 5, Polynomial.C (u c) * Polynomial.X ^ c.val) ≠ 0 := by
  intro h0
  apply hu
  ext c
  have hc := congrArg (fun P => Polynomial.coeff P c.val) h0
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single c] at hc
  · simpa using hc
  · intro d _ hdc
    have hval : c.val ≠ d.val := fun h => hdc (Fin.ext h.symm)
    simp [hval]
  · intro hc'; exact absurd (Finset.mem_univ c) hc'

lemma moment_not_in_four_span (b : Fin 6 → Fin 5 → ℝ) {j₁ j₂ : Fin 6} (h12 : j₁ ≠ j₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ c : Fin 6 → ℝ, c j₁ = 0 → c j₂ = 0 → (∑ k : Fin 6, c k • b k) ≠ momentVec ε := by
  let S : Finset (Fin 6) := (Finset.univ.erase j₁).erase j₂
  have hScard : S.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  -- Linear map φ : (Fin 5 → ℝ) →ₗ[ℝ] (S → ℝ) sending u ↦ (k ↦ ∑ r, u r * b k r) has nontrivial kernel!
  let φ : (Fin 5 → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun u k => ∑ r : Fin 5, u r * b k.1 r
      map_add' := fun u v => by ext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun t u => by ext k; simp [mul_assoc, Finset.mul_sum] }
  have hrank : Module.finrank ℝ (S → ℝ) < Module.finrank ℝ (Fin 5 → ℝ) := by
    simp [hScard]
  have hker : LinearMap.ker φ ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hu_orth : ∀ k ∈ S, ∑ r : Fin 5, u r * b k r = 0 := fun k hk =>
    congrFun (LinearMap.mem_ker.mp hu_ker) ⟨k, hk⟩
  let P : Polynomial ℝ := ∑ r : Fin 5, Polynomial.C (u r) * Polynomial.X ^ r.val
  have hP_ne : P ≠ 0 := moment_poly_ne_zero hu_ne
  have hP_eval : ∀ ε : ℝ, P.eval ε = ∑ r : Fin 5, u r * momentVec ε r := by
    intro ε; simp [P, momentVec, Polynomial.eval_finsetSum]
  rcases eventuallyPos_or_neg hP_ne with ⟨δ, hδ, hpos⟩ | ⟨δ, hδ, hneg⟩
  · refine ⟨δ, hδ, fun ε hε0 hεδ c hc1 hc2 hsum => ?_⟩
    have h0 : ∑ r : Fin 5, u r * momentVec ε r = 0 := by
      rw [← hsum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk1 : k = j₁
      · subst hk1; simp [hc1]
      · by_cases hk2 : k = j₂
        · subst hk2; simp [hc2]
        · have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hk2, Finset.mem_erase.mpr ⟨hk1, Finset.mem_univ _⟩⟩
          have : ∑ r : Fin 5, u r * (c k * b k r) = c k * ∑ r : Fin 5, u r * b k r := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
          rw [this, hu_orth k hkS, mul_zero]
    have hgt := hpos ε hε0 hεδ
    rw [hP_eval] at hgt
    linarith
  · refine ⟨δ, hδ, fun ε hε0 hεδ c hc1 hc2 hsum => ?_⟩
    have h0 : ∑ r : Fin 5, u r * momentVec ε r = 0 := by
      rw [← hsum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk1 : k = j₁
      · subst hk1; simp [hc1]
      · by_cases hk2 : k = j₂
        · subst hk2; simp [hc2]
        · have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hk2, Finset.mem_erase.mpr ⟨hk1, Finset.mem_univ _⟩⟩
          have : ∑ r : Fin 5, u r * (c k * b k r) = c k * ∑ r : Fin 5, u r * b k r := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
          rw [this, hu_orth k hkS, mul_zero]
    have hgt := hneg ε hε0 hεδ
    rw [Polynomial.eval_neg, hP_eval] at hgt
    linarith

lemma cramer_unique {a : Fin 5 → Fin 5 → ℝ} (hD : Matrix.det (Matrix.of a) ≠ 0)
    (p : Fin 5 → ℝ) (c : Fin 5 → ℝ) :
    (∑ i : Fin 5, c i • a i) = p ↔
    ∀ i : Fin 5, c i = (Matrix.det (Matrix.of a))⁻¹ * Matrix.det (Matrix.of (Function.update a i p)) := by
  let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of a
  have hAt : Aᵀ.det = A.det := Matrix.det_transpose A
  have hcram : ∀ i : Fin 5, Aᵀ.cramer p i = Matrix.det (Matrix.of (Function.update a i p)) := by
    intro i
    rw [Matrix.cramer_apply]
    rw [← Matrix.det_transpose]
    congr 1
    ext r s
    by_cases h : r = i
    · subst h; simp [A]
    · simp [A, h]
  have hmul : ∀ v : Fin 5 → ℝ, Aᵀ.mulVec v = ∑ i : Fin 5, v i • a i := by
    intro v; ext r
    simp [Matrix.mulVec, dotProduct, A, Finset.sum_apply, mul_comm]
  have hsol : ∑ i : Fin 5, ((A.det)⁻¹ * Aᵀ.cramer p i) • a i = p := by
    rw [← hmul]
    have h1 := Matrix.mulVec_cramer Aᵀ p
    rw [hAt] at h1
    have h2 : Aᵀ.mulVec (fun i => A.det⁻¹ * Aᵀ.cramer p i) = A.det⁻¹ • (Aᵀ.mulVec (Aᵀ.cramer p)) := by
      change Aᵀ.mulVec (A.det⁻¹ • Aᵀ.cramer p) = _
      exact Matrix.mulVec_smul Aᵀ A.det⁻¹ (Aᵀ.cramer p)
    rw [h2, h1, inv_smul_smul₀ hD]
  have hinj : Function.Injective Aᵀ.mulVec := by
    have hu : IsUnit Aᵀ.det := isUnit_iff_ne_zero.mpr (by rwa [hAt])
    have hi : IsUnit Aᵀ := (Matrix.isUnit_iff_isUnit_det Aᵀ).mpr hu
    obtain ⟨U, hU⟩ := hi
    intro x y hxy
    have h1 := congrArg (Matrix.mulVec (U⁻¹ : Matrix (Fin 5) (Fin 5) ℝ)) hxy
    simp only [Matrix.mulVec_mulVec] at h1
    rw [← hU] at h1
    simpa using h1
  constructor
  · intro hsum i
    have heq : Aᵀ.mulVec c = Aᵀ.mulVec (fun k => A.det⁻¹ * Aᵀ.cramer p k) := by
      rw [hmul, hmul, hsum, hsol]
    have hceq := hinj heq
    rw [congrFun hceq i, hcram i]
  · intro hc
    have hceq : c = fun i => A.det⁻¹ * Aᵀ.cramer p i := by
      ext i; rw [hc i, hcram i]
    rw [hceq, hsol]

lemma six_vector_dep (b : Fin 6 → Fin 5 → ℝ) :
    ∑ j : Fin 6, (((-1 : ℝ) ^ j.val * Matrix.det (Matrix.of (b ∘ j.succAbove))) • b j) = 0 := by
  ext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  let M : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.of fun row col =>
      Fin.cases (b col r) (fun s : Fin 5 => b col s) row
  have hM0 : M.det = 0 := by
    apply Matrix.det_zero_of_row_eq (i := (0 : Fin 6)) (j := r.succ) (Fin.succ_ne_zero r).symm
    ext col; simp [M]
  rw [Matrix.det_succ_row_zero] at hM0
  rw [← hM0]
  apply Finset.sum_congr rfl
  intro j _
  have hsub : (M.submatrix Fin.succ j.succAbove).det = Matrix.det (Matrix.of (b ∘ j.succAbove)) := by
    rw [← Matrix.det_transpose]
    congr 1
  rw [hsub]
  simp [M]
  ring

lemma hit_boundary_eq_zero (b : Fin 6 → Fin 5 → ℝ)
    (hsep : ∃ v : Fin 5 → ℝ, ∀ j : Fin 6, 0 < ∑ r : Fin 5, v r * b j r) :
    ∑ j : Fin 6, ((-1 : ℤ) ^ j.val) * hit (b ∘ j.succAbove) = 0 := by
  classical
  -- Step 1: Pick one small ε > 0 simultaneously avoiding all 4-spans and stabilizing every cramerNum sign!
  have h4 : ∀ p : {p : Fin 6 × Fin 6 // p.1 ≠ p.2},
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
        ∀ c : Fin 6 → ℝ, c p.1.1 = 0 → c p.1.2 = 0 → (∑ k : Fin 6, c k • b k) ≠ momentVec ε :=
    fun p => moment_not_in_four_span b p.2
  choose δ4 hδ4_pos hδ4 using h4
  have hstab : ∀ j : Fin 6, ∀ i : Fin 5,
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
        (eventuallyPos (Polynomial.C (Matrix.det (Matrix.of (b ∘ j.succAbove)))⁻¹ *
          cramerNum (b ∘ j.succAbove) i) ↔
          0 < (Matrix.det (Matrix.of (b ∘ j.succAbove)))⁻¹ *
            Matrix.det (Matrix.of (Function.update (b ∘ j.succAbove) i (momentVec ε)))) := by
    intro j i
    set a := b ∘ j.succAbove
    set P : Polynomial ℝ := Polynomial.C (Matrix.det (Matrix.of a))⁻¹ * cramerNum a i
    have hPeval : ∀ ε : ℝ, P.eval ε =
        (Matrix.det (Matrix.of a))⁻¹ * Matrix.det (Matrix.of (Function.update a i (momentVec ε))) := by
      intro ε; simp [P, eval_cramerNum]
    by_cases hP0 : P = 0
    · refine ⟨1, one_pos, fun ε _ _ => ?_⟩
      rw [← hPeval, hP0, Polynomial.eval_zero]
      constructor
      · rintro ⟨δ, hδ, h⟩
        have := h (δ / 2) (by positivity) (by linarith)
        simp at this
      · intro h; linarith
    · rcases eventuallyPos_or_neg hP0 with hpos | hneg
      · obtain ⟨δ, hδ, h⟩ := hpos
        refine ⟨δ, hδ, fun ε hε0 hεδ => ⟨fun _ => by rw [← hPeval]; exact h ε hε0 hεδ,
          fun _ => ⟨δ, hδ, h⟩⟩⟩
      · obtain ⟨δ, hδ, h⟩ := hneg
        refine ⟨δ, hδ, fun ε hε0 hεδ => ?_⟩
        have hlt : P.eval ε < 0 := by
          have := h ε hε0 hεδ; rw [Polynomial.eval_neg] at this; linarith
        rw [← hPeval]
        exact ⟨fun hp => absurd ⟨hp, ⟨δ, hδ, h⟩⟩ (not_eventuallyPos_and_neg P),
          fun hp => absurd hp (not_lt_of_gt hlt)⟩
  choose δs hδs_pos hδs using hstab
  let S4_δ : Finset ℝ := Finset.univ.image δ4
  let Ss_δ : Finset ℝ := (Finset.univ : Finset (Fin 6 × Fin 5)).image (fun p => δs p.1 p.2)
  let Sall : Finset ℝ := insert 1 (S4_δ ∪ Ss_δ)
  have hSall_ne : Sall.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let δmin := Sall.min' hSall_ne
  have hδmin_pos : 0 < δmin := by
    have hmem := Finset.min'_mem Sall hSall_ne
    simp only [Sall, S4_δ, Ss_δ, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hmem
    change 0 < Sall.min' hSall_ne
    rcases hmem with h1 | ⟨p, hp⟩ | ⟨p, hp⟩
    · rw [h1]; exact one_pos
    · rw [← hp]; exact hδ4_pos p
    · rw [← hp]; exact hδs_pos p.1 p.2
  let ε : ℝ := δmin / 2
  have hε0 : 0 < ε := by positivity
  have hε_4 : ∀ (j₁ j₂ : Fin 6), j₁ ≠ j₂ →
      ∀ c : Fin 6 → ℝ, c j₁ = 0 → c j₂ = 0 → (∑ k : Fin 6, c k • b k) ≠ momentVec ε := by
    intro j₁ j₂ h12
    let p12 : {p : Fin 6 × Fin 6 // p.1 ≠ p.2} := ⟨(j₁, j₂), h12⟩
    have hle : δmin ≤ δ4 p12 :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨p12, Finset.mem_univ _, rfl⟩)))
    exact hδ4 p12 ε hε0 (by dsimp [ε]; linarith)
  have hε_hit : ∀ j : Fin 6,
      hit (b ∘ j.succAbove) =
        if Matrix.det (Matrix.of (b ∘ j.succAbove)) = 0 then 0
        else if ∀ i : Fin 5, 0 < (Matrix.det (Matrix.of (b ∘ j.succAbove)))⁻¹ *
          Matrix.det (Matrix.of (Function.update (b ∘ j.succAbove) i (momentVec ε))) then
          if 0 < Matrix.det (Matrix.of (b ∘ j.succAbove)) then 1 else -1
        else 0 := by
    intro j
    unfold hit
    congr 1
    apply if_congr
    · constructor
      · intro h i
        have hle : δmin ≤ δs j i :=
          Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩)))
        exact (hδs j i ε hε0 (by dsimp [ε]; linarith)).mp (h i)
      · intro h i
        have hle : δmin ≤ δs j i :=
          Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩)))
        exact (hδs j i ε hε0 (by dsimp [ε]; linarith)).mpr (h i)
    · rfl
    · rfl
  set p := momentVec ε
  let D : Fin 6 → ℝ := fun j => Matrix.det (Matrix.of (b ∘ j.succAbove))
  let lam : Fin 6 → ℝ := fun j => (-1 : ℝ) ^ j.val * D j
  have hdep : ∑ j : Fin 6, lam j • b j = 0 := six_vector_dep b
  -- Forward: if hit (b ∘ j.succAbove) ≠ 0, then D j ≠ 0 and ∃ positive c with c j = 0, ∑ c k • b k = p!
  have hhit_fwd : ∀ j : Fin 6, hit (b ∘ j.succAbove) ≠ 0 →
      D j ≠ 0 ∧ ∃ c : Fin 6 → ℝ, c j = 0 ∧ (∀ k, k ≠ j → 0 < c k) ∧ ∑ k : Fin 6, c k • b k = p := by
    intro j hne
    rw [hε_hit j] at hne
    by_cases hD0 : D j = 0
    · simp [D] at hD0; simp [hD0] at hne
    · have hpos : ∀ i : Fin 5, 0 < (D j)⁻¹ * Matrix.det (Matrix.of (Function.update (b ∘ j.succAbove) i p)) := by
        by_contra hnp
        simp [D, hD0, hnp] at hne
      let c5 : Fin 5 → ℝ := fun i => (D j)⁻¹ * Matrix.det (Matrix.of (Function.update (b ∘ j.succAbove) i p))
      have hsum5 : ∑ i : Fin 5, c5 i • (b ∘ j.succAbove) i = p :=
        (cramer_unique hD0 p c5).mpr (fun _ => rfl)
      refine ⟨hD0, Fin.insertNth (α := fun _ => ℝ) j 0 c5,
        Fin.insertNth_apply_same (α := fun _ => ℝ) j 0 c5, ?_, ?_⟩
      · intro k hkj
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkj
        rw [Fin.insertNth_apply_succAbove (α := fun _ => ℝ)]
        exact hpos i
      · rw [Fin.sum_univ_succAbove _ j]
        simp only [Fin.insertNth_apply_same (α := fun _ => ℝ), zero_smul, zero_add,
          Fin.insertNth_apply_succAbove (α := fun _ => ℝ)]
        exact hsum5
  -- Backward: if D j ≠ 0 and ∃ positive c with c j = 0, ∑ c k • b k = p, then hit (b ∘ j.succAbove) = sgn(D j)!
  have hhit_bwd : ∀ j : Fin 6, D j ≠ 0 →
      (∃ c : Fin 6 → ℝ, c j = 0 ∧ (∀ k, k ≠ j → 0 < c k) ∧ ∑ k : Fin 6, c k • b k = p) →
      hit (b ∘ j.succAbove) = if 0 < D j then 1 else -1 := by
    intro j hD0 ⟨c, hcj, hcpos, hcsum⟩
    rw [hε_hit j]
    have hsum5 : ∑ i : Fin 5, (c ∘ j.succAbove) i • (b ∘ j.succAbove) i = p := by
      rw [← hcsum, Fin.sum_univ_succAbove _ j]
      simp [hcj]
    have hc_eq := (cramer_unique hD0 p (c ∘ j.succAbove)).mp hsum5
    have hpos : ∀ i : Fin 5, 0 < (D j)⁻¹ * Matrix.det (Matrix.of (Function.update (b ∘ j.succAbove) i p)) := by
      intro i
      rw [← hc_eq i]
      exact hcpos (j.succAbove i) (Fin.succAbove_ne j i)
    simp [D, hD0, hpos]
  have hsgn_term : ∀ j : Fin 6, hit (b ∘ j.succAbove) ≠ 0 →
      ((-1 : ℤ) ^ j.val) * hit (b ∘ j.succAbove) = if 0 < lam j then 1 else -1 := by
    intro j hne
    obtain ⟨hD0, hex⟩ := hhit_fwd j hne
    rw [hhit_bwd j hD0 hex]
    have hpow : (-1 : ℝ) ^ j.val = 1 ∨ (-1 : ℝ) ^ j.val = -1 := by
      rcases Nat.even_or_odd j.val with ⟨m, hm⟩ | ⟨m, hm⟩
      · left; rw [hm, ← two_mul, pow_mul]; norm_num
      · right; rw [hm, pow_add, pow_mul]; norm_num
    rcases Nat.even_or_odd j.val with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hz : ((-1 : ℤ) ^ j.val) = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
      have hr : ((-1 : ℝ) ^ j.val) = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
      simp only [hz, one_mul, lam, hr]
    · have hz : ((-1 : ℤ) ^ j.val) = -1 := by rw [hm, pow_add, pow_mul]; norm_num
      have hr : ((-1 : ℝ) ^ j.val) = -1 := by rw [hm, pow_add, pow_mul]; norm_num
      simp only [hz, lam, hr, neg_one_mul]
      by_cases hpos : 0 < D j
      · have hneg : ¬ (0 < -D j) := by linarith
        simp [hpos, hneg]
      · have hneg : 0 < -D j := by
          have : D j < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hD0
          linarith
        simp [hpos, hneg]
  -- Now the 1-parameter interval pairing!
  by_cases hnone : ∀ j : Fin 6, hit (b ∘ j.succAbove) = 0
  · apply Finset.sum_eq_zero; intro j _; simp [hnone j]
  push Not at hnone
  obtain ⟨j₀, hj₀⟩ := hnone
  obtain ⟨hD0, c, hcj0, hcpos, hcsum⟩ := hhit_fwd j₀ hj₀
  have hlam0_ne : lam j₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hD0
  let s0 : ℝ := if 0 < lam j₀ then 1 else -1
  let mu : Fin 6 → ℝ := fun j => s0 * lam j
  have hmu_dep : ∑ j : Fin 6, mu j • b j = 0 := by
    have : (∑ j : Fin 6, mu j • b j) = s0 • (∑ j : Fin 6, lam j • b j) := by
      rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro j _; simp [mu, mul_smul]
    rw [this, hdep, smul_zero]
  have hmu0_pos : 0 < mu j₀ := by
    dsimp [mu, s0]
    split_ifs with h
    · linarith
    · have : lam j₀ < 0 := lt_of_le_of_ne (le_of_not_gt h) hlam0_ne; linarith
  -- By hsep, mu cannot be ≥ 0 everywhere!
  obtain ⟨v, hv⟩ := hsep
  let NegSet : Finset (Fin 6) := Finset.univ.filter fun j => mu j < 0
  have hNeg_ne : NegSet.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hge : ∀ j : Fin 6, 0 ≤ mu j := by
      intro j; by_contra hlt; push Not at hlt
      have : j ∈ NegSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
      rw [hemp] at this; exact Finset.notMem_empty j this
    have hsum0 : ∑ j : Fin 6, mu j * (∑ r : Fin 5, v r * b j r) = 0 := by
      have : ∑ j : Fin 6, mu j * (∑ r : Fin 5, v r * b j r) =
          ∑ r : Fin 5, v r * (∑ j : Fin 6, (mu j • b j) r) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro r _
        simp [Pi.smul_apply, smul_eq_mul]; ring
      rw [this]
      apply Finset.sum_eq_zero; intro r _
      have h0 := congrFun hmu_dep r
      simp only [Finset.sum_apply, Pi.zero_apply] at h0
      rw [h0, mul_zero]
    have hpos_sum : 0 < ∑ j : Fin 6, mu j * (∑ r : Fin 5, v r * b j r) := by
      apply Finset.sum_pos' (fun j _ => mul_nonneg (hge j) (le_of_lt (hv j)))
      exact ⟨j₀, Finset.mem_univ j₀, mul_pos hmu0_pos (hv j₀)⟩
    linarith
  obtain ⟨j₁, hj₁_mem, hj₁_min⟩ := NegSet.exists_min_image (fun j => c j / (-mu j)) hNeg_ne
  have hmu1_neg : mu j₁ < 0 := (Finset.mem_filter.mp hj₁_mem).2
  have hj1_ne_0 : j₁ ≠ j₀ := fun h => by subst h; linarith
  let tstar : ℝ := c j₁ / (-mu j₁)
  have htstar_pos : 0 < tstar := div_pos (hcpos j₁ hj1_ne_0) (by linarith)
  let c' : Fin 6 → ℝ := fun k => c k + tstar * mu k
  have hc'_sum : ∑ k : Fin 6, c' k • b k = p := by
    have : ∑ k : Fin 6, c' k • b k = (∑ k : Fin 6, c k • b k) + tstar • (∑ k : Fin 6, mu k • b k) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; simp [c', add_smul, mul_smul]
    rw [this, hcsum, hmu_dep, smul_zero, add_zero]
  have hc'1 : c' j₁ = 0 := by
    dsimp [c', tstar]
    have hne : mu j₁ ≠ 0 := by linarith
    field_simp
    ring
  have hc'_nonneg : ∀ k : Fin 6, 0 ≤ c' k := by
    intro k
    dsimp [c']
    by_cases hmk : mu k < 0
    · have hk_mem : k ∈ NegSet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmk⟩
      have hle : tstar ≤ c k / (-mu k) := hj₁_min k hk_mem
      have hpos_den : 0 < -mu k := by linarith
      have hmul : tstar * (-mu k) ≤ c k := (le_div_iff₀ hpos_den).mp hle
      linarith
    · have hge : 0 ≤ mu k := le_of_not_gt hmk
      have hck : 0 ≤ c k := by
        by_cases hk0 : k = j₀
        · subst hk0; linarith
        · exact le_of_lt (hcpos k hk0)
      nlinarith
  have hc'_pos : ∀ k : Fin 6, k ≠ j₁ → 0 < c' k := by
    intro k hkj1
    apply lt_of_le_of_ne (hc'_nonneg k)
    intro hzero
    exact hε_4 k j₁ hkj1 c' hzero.symm hc'1 hc'_sum
  have hD1_ne : D j₁ ≠ 0 := by
    intro h0; have : mu j₁ = 0 := by simp [mu, lam, h0]
    linarith
  have hj₁_hit_val : hit (b ∘ j₁.succAbove) = if 0 < D j₁ then 1 else -1 :=
    hhit_bwd j₁ hD1_ne ⟨c', hc'1, hc'_pos, hc'_sum⟩
  have hj₁_ne : hit (b ∘ j₁.succAbove) ≠ 0 := by
    rw [hj₁_hit_val]; split_ifs <;> norm_num
  -- Every j ∉ {j₀, j₁} has hit = 0!
  have hother_zero : ∀ j₂ : Fin 6, j₂ ≠ j₀ → j₂ ≠ j₁ → hit (b ∘ j₂.succAbove) = 0 := by
    intro j₂ h20 h21
    by_contra hne2
    obtain ⟨_, c2, hc2j2, hc2pos, hc2sum⟩ := hhit_fwd j₂ hne2
    -- Since ∑ (c2 k - c k) • b k = 0 and {b k | k ≠ j₀} is lin indep (D j₀ ≠ 0), c2 - c = s • mu!
    let s : ℝ := c2 j₀ / mu j₀
    have hs_pos : 0 < s := div_pos (hc2pos j₀ h20.symm) hmu0_pos
    have hdiff_eq : ∀ k : Fin 6, c2 k - c k = s * mu k := by
      have hsum_diff : ∑ i : Fin 5, ((c2 (j₀.succAbove i) - c (j₀.succAbove i) - s * mu (j₀.succAbove i)) •
          (b ∘ j₀.succAbove) i) = 0 := by
        have htot : ∑ k : Fin 6, (c2 k - c k - s * mu k) • b k = 0 := by
          have : ∑ k : Fin 6, (c2 k - c k - s * mu k) • b k =
              (∑ k : Fin 6, c2 k • b k) - (∑ k : Fin 6, c k • b k) - s • (∑ k : Fin 6, mu k • b k) := by
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro k _
            simp [sub_smul, mul_smul]
          rw [this, hc2sum, hcsum, hmu_dep, sub_self, smul_zero, sub_zero]
        rw [Fin.sum_univ_succAbove _ j₀] at htot
        have h0_term : c2 j₀ - c j₀ - s * mu j₀ = 0 := by
          rw [hcj0]; dsimp [s]; field_simp [hmu0_pos.ne']; ring
        rw [h0_term, zero_smul, zero_add] at htot
        exact htot
      have hzero5 : ∀ i : Fin 5, c2 (j₀.succAbove i) - c (j₀.succAbove i) - s * mu (j₀.succAbove i) = 0 := by
        have h1 := (cramer_unique hD0 0 (fun i => c2 (j₀.succAbove i) - c (j₀.succAbove i) - s * mu (j₀.succAbove i))).mp hsum_diff
        have h2 := (cramer_unique hD0 0 0).mp (by simp)
        intro i; rw [h1 i, ← h2 i]; rfl
      intro k
      by_cases hk0 : k = j₀
      · subst hk0; rw [hcj0]; dsimp [s]; field_simp [hmu0_pos.ne']; ring
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk0
        linarith [hzero5 i]
    -- At k = j₁: c2 j₁ > 0 gives c j₁ + s * mu j₁ > 0 ⇒ s < tstar!
    have hs_lt : s < tstar := by
      have h1 := hdiff_eq j₁
      have h2 := hc2pos j₁ h21.symm
      have h3 : 0 < c j₁ + s * mu j₁ := by linarith
      dsimp [tstar]
      rw [lt_div_iff₀ (by linarith : 0 < -mu j₁)]
      linarith
    -- At k = j₂: c2 j₂ = 0 gives c j₂ + s * mu j₂ = 0 ⇒ mu j₂ < 0 and s = c j₂ / (-mu j₂) ≥ tstar!
    have h2eq : c j₂ + s * mu j₂ = 0 := by linarith [hdiff_eq j₂, hc2j2]
    have hmu2_neg : mu j₂ < 0 := by
      have hcj2_pos := hcpos j₂ h20
      nlinarith
    have hge_t : tstar ≤ c j₂ / (-mu j₂) := hj₁_min j₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hmu2_neg⟩)
    have hs_eq : s = c j₂ / (-mu j₂) := by
      rw [eq_div_iff (by linarith : -mu j₂ ≠ 0)]; linarith
    linarith
  -- Sum reduces to j₀ and j₁, which have opposite signs!
  have hsum_pair : ∑ j : Fin 6, ((-1 : ℤ) ^ j.val) * hit (b ∘ j.succAbove) =
      ((-1 : ℤ) ^ j₀.val) * hit (b ∘ j₀.succAbove) + ((-1 : ℤ) ^ j₁.val) * hit (b ∘ j₁.succAbove) := by
    rw [← Finset.sum_subset (s₁ := {j₀, j₁}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hj1_ne_0.symm]
    · intro j _ hjnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
      simp [hother_zero j hjnot.1 hjnot.2]
  rw [hsum_pair, hsgn_term j₀ hj₀, hsgn_term j₁ hj₁_ne]
  -- lam j₀ and lam j₁ have opposite signs because mu j₀ > 0 and mu j₁ < 0!
  by_cases h0pos : 0 < lam j₀
  · have h1neg : ¬ (0 < lam j₁) := by
      have : mu j₁ = lam j₁ := by simp [mu, s0, h0pos]
      linarith
    simp [h0pos, h1neg]
  · have h1pos : 0 < lam j₁ := by
      have : mu j₁ = -lam j₁ := by simp [mu, s0, h0pos]
      linarith
    simp [h0pos, h1pos]

/-! ### Part 3: Affine Simplices, Barycentric Subdivision, and Chain Homotopy -/

lemma alternating_double_sum_zero {M : Type*} [AddCommGroup M] {m : ℕ}
    (f : Fin (m + 3) → Fin (m + 2) → M)
    (hf : ∀ (a b : Fin (m + 2)), a ≤ b → f b.succ a = f a.castSucc b) :
    ∑ j : Fin (m + 3), ∑ i : Fin (m + 2), ((-1 : ℤ) ^ (j.val + i.val)) • f j i = 0 := by
  let g : Fin (m + 3) × Fin (m + 2) → M := fun p => ((-1 : ℤ) ^ (p.1.val + p.2.val)) • f p.1 p.2
  have hprod : (∑ j : Fin (m + 3), ∑ i : Fin (m + 2), ((-1 : ℤ) ^ (j.val + i.val)) • f j i) =
      ∑ p : Fin (m + 3) × Fin (m + 2), g p := (Fintype.sum_prod_type g).symm
  rw [hprod]
  let S₁ : Finset (Fin (m + 3) × Fin (m + 2)) := Finset.univ.filter fun p => p.2.val < p.1.val
  let S₂ : Finset (Fin (m + 3) × Fin (m + 2)) := Finset.univ.filter fun p => ¬ (p.2.val < p.1.val)
  have hsplit : ∑ p : Fin (m + 3) × Fin (m + 2), g p = (∑ p ∈ S₁, g p) + ∑ p ∈ S₂, g p :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (m + 3) × Fin (m + 2) => p.2.val < p.1.val) g).symm
  rw [hsplit]
  let T : Finset (Fin (m + 2) × Fin (m + 2)) := Finset.univ.filter fun q => q.1 ≤ q.2
  have hS₁ : ∑ p ∈ S₁, g p = ∑ q ∈ T, g (q.2.succ, q.1) := by
    symm
    refine Finset.sum_nbij (fun q => (q.2.succ, q.1)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro q hq
      have hle : q.1.val ≤ q.2.val := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩
    · intro q₁ _ q₂ _ h
      rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
      exact Prod.ext h2 (Fin.succ_injective _ h1)
    · intro p hp
      have hlt : p.2.val < p.1.val := (Finset.mem_filter.mp hp).2
      have hp1 : p.1 ≠ 0 := fun h0 => by rw [h0] at hlt; simp at hlt
      refine ⟨(p.2, p.1.pred hp1), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change p.2.val ≤ (p.1.pred hp1).val
          rw [Fin.val_pred]; omega⟩
      · ext <;> simp [Fin.succ_pred]
  have hS₂ : ∑ p ∈ S₂, g p = ∑ q ∈ T, g (q.1.castSucc, q.2) := by
    symm
    refine Finset.sum_nbij (fun q => (q.1.castSucc, q.2)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro q hq
      have hle : q.1.val ≤ q.2.val := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩
    · intro q₁ _ q₂ _ h
      rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
      exact Prod.ext (Fin.castSucc_injective _ h1) h2
    · intro p hp
      have hle : p.1.val ≤ p.2.val := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
      have hlt : p.1.val < m + 2 := lt_of_le_of_lt hle p.2.isLt
      refine ⟨(⟨p.1.val, hlt⟩, p.2), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      · ext <;> simp
  rw [hS₁, hS₂, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro q hq
  have hle : q.1 ≤ q.2 := (Finset.mem_filter.mp hq).2
  dsimp [g]
  rw [hf q.1 q.2 hle]
  have hexp : q.2.val + 1 + q.1.val = (q.1.val + q.2.val) + 1 := by omega
  rw [hexp, pow_succ, mul_neg_one, neg_zsmul, neg_add_cancel]

abbrev Aff (m d : ℕ) := Fin (m + 1) → Δ d

noncomputable def Aff.toMap {m d : ℕ} (α : Aff m d) : C(Δ m, Δ d) where
  toFun t := ⟨fun k => ∑ i : Fin (m + 1), t i * α i k,
    ⟨fun k => Finset.sum_nonneg fun i _ => mul_nonneg (t.2.1 i) ((α i).2.1 k), by
      rw [Finset.sum_comm]
      have h1 : ∀ i : Fin (m + 1), ∑ k : Fin (d + 1), t i * α i k = t i := by
        intro i; rw [← Finset.mul_sum, stdSimplex.sum_eq_one (α i), mul_one]
      simp_rw [h1]
      exact stdSimplex.sum_eq_one t⟩⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_pi fun k => continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_subtype_val).mul continuous_const) _

@[simp]
lemma Aff.toMap_apply {m d : ℕ} (α : Aff m d) (t : Δ m) (k : Fin (d + 1)) :
    α.toMap t k = ∑ i : Fin (m + 1), t i * α i k := rfl

@[simp]
lemma Aff.toMap_vertex {m d : ℕ} (α : Aff m d) (j : Fin (m + 1)) :
    α.toMap (stdSimplex.vertex j) = α j := by
  ext k
  rw [Aff.toMap_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · intro h; exact absurd (Finset.mem_univ j) h

noncomputable def Aff.idAff (m : ℕ) : Aff m m := stdSimplex.vertex

@[simp]
lemma Aff.toMap_idAff (m : ℕ) : (Aff.idAff m).toMap = ContinuousMap.id (Δ m) := by
  ext t k
  rw [Aff.toMap_apply]
  change ∑ i : Fin (m + 1), t i * (Pi.single (M := fun _ => ℝ) i (1 : ℝ) k) = t k
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik; simp [Pi.single_eq_of_ne hik.symm]
  · intro h; exact absurd (Finset.mem_univ k) h

noncomputable def Aff.comp {k m d : ℕ} (α : Aff m d) (β : Aff k m) : Aff k d :=
  fun i => α.toMap (β i)

lemma Aff.toMap_comp {k m d : ℕ} (α : Aff m d) (β : Aff k m) :
    (α.comp β).toMap = α.toMap.comp β.toMap := by
  ext t r
  simp only [ContinuousMap.comp_apply, Aff.toMap_apply, Aff.comp]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

@[simp]
lemma Aff.comp_idAff {m d : ℕ} (α : Aff m d) : α.comp (Aff.idAff m) = α := by
  funext i; exact α.toMap_vertex i

@[simp]
lemma Aff.idAff_comp {m d : ℕ} (α : Aff m d) : (Aff.idAff d).comp α = α := by
  funext i
  change (Aff.idAff d).toMap (α i) = α i
  rw [Aff.toMap_idAff]; rfl

def Aff.face {m d : ℕ} (α : Aff (m + 1) d) (j : Fin (m + 2)) : Aff m d :=
  α ∘ j.succAbove

lemma delta_apply_eq_succAbove {m : ℕ} (j : Fin (m + 2)) (i : Fin (m + 1)) :
    (SimplexCategory.δ j : Fin (m + 1) → Fin (m + 2)) i = j.succAbove i := rfl

lemma Aff.toMap_face {m d : ℕ} (α : Aff (m + 1) d) (j : Fin (m + 2)) :
    (α.face j).toMap = α.toMap.comp (faceMap m j) := by
  ext t k
  simp only [ContinuousMap.comp_apply, Aff.toMap_apply, Aff.face, Function.comp_apply, faceMap,
    ContinuousMap.coe_mk, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  have h1 : ∑ l : Fin (m + 2), ∑ i ∈ Finset.univ.filter (fun x : Fin (m + 1) => j.succAbove x = l),
      t i * α l k =
      ∑ l : Fin (m + 2), ∑ i ∈ Finset.univ.filter (fun x : Fin (m + 1) => j.succAbove x = l),
      t i * α (j.succAbove i) k := by
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  change ∑ i : Fin (m + 1), t i * α (j.succAbove i) k =
    ∑ l : Fin (m + 2), ∑ i ∈ Finset.univ.filter (fun x : Fin (m + 1) => j.succAbove x = l), t i * α l k
  rw [h1, Finset.sum_fiberwise Finset.univ j.succAbove (fun i => t i * α (j.succAbove i) k)]

lemma succAbove_succAbove_eq {m : ℕ} (a b : Fin (m + 2)) (hab : a ≤ b) (r : Fin (m + 1)) :
    b.succ.succAbove (a.succAbove r) = a.castSucc.succAbove (b.succAbove r) := by
  apply Fin.ext
  have hab' : a.val ≤ b.val := hab
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp_all [Fin.val_castSucc, Fin.val_succ] <;> omega

lemma Aff.face_face {m d : ℕ} (α : Aff (m + 2) d) (a b : Fin (m + 2)) (hab : a ≤ b) :
    (α.face b.succ).face a = (α.face a.castSucc).face b := by
  funext r
  simp only [Aff.face, Function.comp_apply]
  rw [succAbove_succAbove_eq a b hab r]

lemma Aff.comp_face {k m d : ℕ} (φ : Aff m d) (α : Aff (k + 1) m) (j : Fin (k + 2)) :
    φ.comp (α.face j) = (φ.comp α).face j := rfl

noncomputable def Aff.barycenter {m d : ℕ} (α : Aff m d) : Δ d :=
  ⟨fun k => (∑ i : Fin (m + 1), α i k) / (m + 1 : ℝ),
    ⟨fun k => div_nonneg (Finset.sum_nonneg fun i _ => (α i).2.1 k) (by positivity), by
      rw [← Finset.sum_div, Finset.sum_comm]
      have h1 : ∀ i : Fin (m + 1), ∑ k : Fin (d + 1), α i k = 1 := fun i => stdSimplex.sum_eq_one (α i)
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hne : (m + 1 : ℝ) ≠ 0 := by positivity
      push_cast
      exact div_self hne⟩⟩

lemma Aff.toMap_barycenter {m d e : ℕ} (φ : Aff d e) (α : Aff m d) :
    φ.toMap α.barycenter = (φ.comp α).barycenter := by
  ext r
  simp only [Aff.toMap_apply, Aff.barycenter, Aff.comp]
  change ∑ k : Fin (d + 1), ((∑ i : Fin (m + 1), α i k) / (m + 1 : ℝ)) * φ k r =
    (∑ i : Fin (m + 1), ∑ k : Fin (d + 1), α i k * φ k r) / (m + 1 : ℝ)
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]

noncomputable def affBdry (m d : ℕ) : (Aff (m + 1) d →₀ ℤ) →ₗ[ℤ] (Aff m d →₀ ℤ) :=
  Finsupp.lsum ℤ fun α =>
    LinearMap.toSpanSingleton ℤ (Aff m d →₀ ℤ)
      (∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) • Finsupp.single (α.face j) 1)

@[simp]
lemma affBdry_single (m d : ℕ) (α : Aff (m + 1) d) :
    affBdry m d (Finsupp.single α 1) =
      ∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) • Finsupp.single (α.face j) 1 := by
  simp [affBdry]

lemma affBdry_affBdry (m d : ℕ) (c : Aff (m + 2) d →₀ ℤ) :
    affBdry m d (affBdry (m + 1) d c) = 0 := by
  suffices h : (affBdry m d).comp (affBdry (m + 1) d) = 0 by
    have := LinearMap.congr_fun h c; simpa using this
  apply Finsupp.lhom_ext'
  intro α
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, affBdry_single, map_sum, map_zsmul,
    LinearMap.zero_apply]
  have hsmul : ∀ j : Fin (m + 3),
      ((-1 : ℤ) ^ j.val) • ∑ i : Fin (m + 2), ((-1 : ℤ) ^ i.val) • Finsupp.single ((α.face j).face i) (1 : ℤ) =
      ∑ i : Fin (m + 2), ((-1 : ℤ) ^ (j.val + i.val)) • Finsupp.single ((α.face j).face i) (1 : ℤ) := by
    intro j
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [smul_smul, ← pow_add]
  simp_rw [hsmul]
  exact alternating_double_sum_zero (fun j i => Finsupp.single ((α.face j).face i) (1 : ℤ))
    (fun a b hab => by rw [Aff.face_face α a b hab])

noncomputable def aug (d : ℕ) : (Aff 0 d →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ fun _ => LinearMap.id

@[simp]
lemma aug_single (d : ℕ) (α : Aff 0 d) : aug d (Finsupp.single α 1) = 1 := by
  simp [aug]

lemma aug_affBdry (d : ℕ) (c : Aff 1 d →₀ ℤ) : aug d (affBdry 0 d c) = 0 := by
  suffices h : (aug d).comp (affBdry 0 d) = 0 by
    have := LinearMap.congr_fun h c; simpa using this
  apply Finsupp.lhom_ext'; intro α; apply LinearMap.ext_ring
  simp [Fin.sum_univ_two]

noncomputable def affCone (m d : ℕ) (v : Δ d) : (Aff m d →₀ ℤ) →ₗ[ℤ] (Aff (m + 1) d →₀ ℤ) :=
  Finsupp.lsum ℤ fun α =>
    LinearMap.toSpanSingleton ℤ (Aff (m + 1) d →₀ ℤ) (Finsupp.single (Fin.cons v α) 1)

@[simp]
lemma affCone_single (m d : ℕ) (v : Δ d) (α : Aff m d) :
    affCone m d v (Finsupp.single α 1) = Finsupp.single (Fin.cons v α) 1 := by
  simp [affCone]

lemma face_cons_zero {m d : ℕ} (v : Δ d) (α : Aff m d) :
    Aff.face (Fin.cons v α) 0 = α := by
  funext r; simp [Aff.face]

lemma face_cons_one_zero {d : ℕ} (v : Δ d) (α : Aff 0 d) :
    Aff.face (Fin.cons v α) 1 = fun _ => v := by
  funext r
  fin_cases r
  simp [Aff.face]

lemma face_cons_succ {m d : ℕ} (v : Δ d) (α : Aff (m + 1) d) (i : Fin (m + 2)) :
    Aff.face (Fin.cons v α) i.succ = Fin.cons v (α.face i) := by
  funext r
  refine Fin.cases ?_ ?_ r
  · simp [Aff.face, Fin.succAbove]
  · intro s
    have hss : i.succ.succAbove s.succ = (i.succAbove s).succ := by
      apply Fin.ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> simp_all [Fin.val_castSucc, Fin.val_succ]
    simp only [Aff.face, Function.comp_apply, hss, Fin.cons_succ]

lemma affBdry_affCone_zero (d : ℕ) (v : Δ d) (c : Aff 0 d →₀ ℤ) :
    affBdry 0 d (affCone 0 d v c) = c - (aug d c) • Finsupp.single (fun _ => v) 1 := by
  suffices h : (affBdry 0 d).comp (affCone 0 d v) =
      LinearMap.id - (LinearMap.toSpanSingleton ℤ (Aff 0 d →₀ ℤ) (Finsupp.single (fun _ => v) 1)).comp (aug d) by
    have := LinearMap.congr_fun h c
    simpa [LinearMap.sub_apply] using this
  apply Finsupp.lhom_ext'; intro α; apply LinearMap.ext_ring
  simp [Fin.sum_univ_two, face_cons_zero, face_cons_one_zero, sub_eq_add_neg]

lemma affBdry_affCone_succ (m d : ℕ) (v : Δ d) (c : Aff (m + 1) d →₀ ℤ) :
    affBdry (m + 1) d (affCone (m + 1) d v c) = c - affCone m d v (affBdry m d c) := by
  suffices h : (affBdry (m + 1) d).comp (affCone (m + 1) d v) =
      LinearMap.id - (affCone m d v).comp (affBdry m d) by
    have := LinearMap.congr_fun h c
    simpa [LinearMap.sub_apply] using this
  apply Finsupp.lhom_ext'; intro α; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, affCone_single, affBdry_single,
    LinearMap.sub_apply, LinearMap.id_apply, map_sum, map_zsmul]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul, face_cons_zero, Fin.val_succ, face_cons_succ]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [pow_succ, mul_neg_one, neg_zsmul]

noncomputable def affPush {m d e : ℕ} (φ : Aff d e) : (Aff m d →₀ ℤ) →ₗ[ℤ] (Aff m e →₀ ℤ) :=
  Finsupp.lsum ℤ fun α =>
    LinearMap.toSpanSingleton ℤ (Aff m e →₀ ℤ) (Finsupp.single (φ.comp α) 1)

@[simp]
lemma affPush_single {m d e : ℕ} (φ : Aff d e) (α : Aff m d) :
    affPush φ (Finsupp.single α 1) = Finsupp.single (φ.comp α) 1 := by
  simp [affPush]

lemma affPush_affBdry {m d e : ℕ} (φ : Aff d e) (c : Aff (m + 1) d →₀ ℤ) :
    affPush φ (affBdry m d c) = affBdry m e (affPush φ c) := by
  suffices h : (affPush (m := m) φ).comp (affBdry m d) = (affBdry m e).comp (affPush φ) by
    exact LinearMap.congr_fun h c
  apply Finsupp.lhom_ext'; intro α; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, affBdry_single, affPush_single,
    map_sum, map_zsmul, Aff.comp_face]

lemma affPush_affCone {m d e : ℕ} (φ : Aff d e) (v : Δ d) (c : Aff m d →₀ ℤ) :
    affPush φ (affCone m d v c) = affCone m e (φ.toMap v) (affPush φ c) := by
  suffices h : (affPush (m := m + 1) φ).comp (affCone m d v) = (affCone m e (φ.toMap v)).comp (affPush φ) by
    exact LinearMap.congr_fun h c
  apply Finsupp.lhom_ext'; intro α; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, affCone_single, affPush_single]
  congr 1
  funext r
  refine Fin.cases ?_ ?_ r <;> simp [Aff.comp]

noncomputable def sdAff (m d : ℕ) : (Aff m d →₀ ℤ) →ₗ[ℤ] (Aff m d →₀ ℤ) :=
  match m with
  | 0 => LinearMap.id
  | m + 1 =>
      Finsupp.lsum ℤ fun α =>
        LinearMap.toSpanSingleton ℤ (Aff (m + 1) d →₀ ℤ)
          (affCone m d α.barycenter (sdAff m d (affBdry m d (Finsupp.single α 1))))

@[simp]
lemma sdAff_zero (d : ℕ) (c : Aff 0 d →₀ ℤ) : sdAff 0 d c = c := rfl

@[simp]
lemma sdAff_succ_single (m d : ℕ) (α : Aff (m + 1) d) :
    sdAff (m + 1) d (Finsupp.single α 1) =
      affCone m d α.barycenter (sdAff m d (affBdry m d (Finsupp.single α 1))) := by
  simp [sdAff]

lemma affBdry_sdAff (m d : ℕ) (c : Aff (m + 1) d →₀ ℤ) :
    affBdry m d (sdAff (m + 1) d c) = sdAff m d (affBdry m d c) := by
  induction m with
  | zero =>
      suffices h : (affBdry 0 d).comp (sdAff 1 d) = (sdAff 0 d).comp (affBdry 0 d) by
        exact LinearMap.congr_fun h c
      apply Finsupp.lhom_ext'; intro α; apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdAff_succ_single, sdAff_zero,
        affBdry_affCone_zero, aug_affBdry, zero_zsmul, sub_zero]
  | succ m ih =>
      suffices h : (affBdry (m + 1) d).comp (sdAff (m + 2) d) = (sdAff (m + 1) d).comp (affBdry (m + 1) d) by
        exact LinearMap.congr_fun h c
      apply Finsupp.lhom_ext'; intro α; apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdAff_succ_single,
        affBdry_affCone_succ, ih, affBdry_affBdry, map_zero, sub_zero]

lemma affPush_sdAff (m d e : ℕ) (φ : Aff d e) (c : Aff m d →₀ ℤ) :
    affPush φ (sdAff m d c) = sdAff m e (affPush φ c) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      suffices h : (affPush (m := m + 1) φ).comp (sdAff (m + 1) d) = (sdAff (m + 1) e).comp (affPush φ) by
        exact LinearMap.congr_fun h c
      apply Finsupp.lhom_ext'; intro α; apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdAff_succ_single, affPush_single,
        affPush_affCone, Aff.toMap_barycenter, ih, affPush_affBdry]

noncomputable def homotopyT (m d : ℕ) : (Aff m d →₀ ℤ) →ₗ[ℤ] (Aff (m + 1) d →₀ ℤ) :=
  match m with
  | 0 => 0
  | m + 1 =>
      Finsupp.lsum ℤ fun α =>
        LinearMap.toSpanSingleton ℤ (Aff (m + 2) d →₀ ℤ)
          (affCone (m + 1) d α.barycenter
            (sdAff (m + 1) d (Finsupp.single α 1) - Finsupp.single α 1 -
              homotopyT m d (affBdry m d (Finsupp.single α 1))))

@[simp]
lemma homotopyT_zero (d : ℕ) (c : Aff 0 d →₀ ℤ) : homotopyT 0 d c = 0 := rfl

@[simp]
lemma homotopyT_succ_single (m d : ℕ) (α : Aff (m + 1) d) :
    homotopyT (m + 1) d (Finsupp.single α 1) =
      affCone (m + 1) d α.barycenter
        (sdAff (m + 1) d (Finsupp.single α 1) - Finsupp.single α 1 -
          homotopyT m d (affBdry m d (Finsupp.single α 1))) := by
  simp [homotopyT]

lemma affBdry_homotopyT_succ (m d : ℕ) (c : Aff (m + 1) d →₀ ℤ) :
    affBdry (m + 1) d (homotopyT (m + 1) d c) + homotopyT m d (affBdry m d c) =
      sdAff (m + 1) d c - c := by
  induction m with
  | zero =>
      suffices h : (affBdry 1 d).comp (homotopyT 1 d) + (homotopyT 0 d).comp (affBdry 0 d) =
          sdAff 1 d - LinearMap.id by
        have := LinearMap.congr_fun h c; simpa using this
      apply Finsupp.lhom_ext'; intro α; apply LinearMap.ext_ring
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
        homotopyT_succ_single, homotopyT_zero, sub_zero, add_zero, affBdry_affCone_succ,
        LinearMap.sub_apply, LinearMap.id_apply, map_sub, affBdry_sdAff, sdAff_zero]
      exact sub_sub_sub_cancel_right _ _ _
  | succ m ih =>
      suffices h : (affBdry (m + 2) d).comp (homotopyT (m + 2) d) +
          (homotopyT (m + 1) d).comp (affBdry (m + 1) d) = sdAff (m + 2) d - LinearMap.id by
        have := LinearMap.congr_fun h c; simpa using this
      apply Finsupp.lhom_ext'; intro α; apply LinearMap.ext_ring
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
        homotopyT_succ_single, affBdry_affCone_succ, LinearMap.sub_apply, LinearMap.id_apply]
      have hinner : affBdry (m + 1) d (sdAff (m + 2) d (Finsupp.single α 1) - Finsupp.single α 1 -
          homotopyT (m + 1) d (affBdry (m + 1) d (Finsupp.single α 1))) = 0 := by
        rw [map_sub, map_sub, affBdry_sdAff (m + 1) d]
        have hIH := ih (affBdry (m + 1) d (Finsupp.single α 1))
        rw [affBdry_affBdry, map_zero, add_zero] at hIH
        rw [hIH, sub_self]
      rw [hinner, map_zero, sub_zero, sub_add_cancel]

lemma affPush_homotopyT (m d e : ℕ) (φ : Aff d e) (c : Aff m d →₀ ℤ) :
    affPush φ (homotopyT m d c) = homotopyT m e (affPush φ c) := by
  induction m with
  | zero => simp
  | succ m ih =>
      suffices h : (affPush (m := m + 2) φ).comp (homotopyT (m + 1) d) =
          (homotopyT (m + 1) e).comp (affPush φ) by
        exact LinearMap.congr_fun h c
      apply Finsupp.lhom_ext'; intro α; apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, homotopyT_succ_single,
        affPush_single, affPush_affCone, Aff.toMap_barycenter, map_sub,
        affPush_sdAff, ih, affPush_affBdry]

/-! #### Diameter Shrinkage under Barycentric Subdivision -/

def affDiam {m d : ℕ} (α : Aff m d) (M : ℝ) : Prop :=
  ∀ i j : Fin (m + 1), ∀ r : Fin (d + 1), |α i r - α j r| ≤ M

lemma mem_support_linearMap {A B : Type*} (f : (A →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ)) (c : A →₀ ℤ) (b : B)
    (hb : b ∈ (f c).support) :
    ∃ a ∈ c.support, b ∈ (f (Finsupp.single a 1)).support := by
  by_contra h
  push Not at h
  have h0 : (f c) b = 0 := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero; intro a ha
    have h1 : Finsupp.single a (c a) = c a • Finsupp.single a 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_zsmul, Finsupp.smul_apply, Finsupp.notMem_support_iff.mp (h a ha), smul_zero]
  exact Finsupp.mem_support_iff.mp hb h0

lemma mem_support_affCone {m d : ℕ} (v : Δ d) (c : Aff m d →₀ ℤ) (β : Aff (m + 1) d)
    (hβ : β ∈ (affCone m d v c).support) :
    ∃ γ ∈ c.support, β = Fin.cons v γ := by
  obtain ⟨γ, hγ, hmem⟩ := mem_support_linearMap (affCone m d v) c β hβ
  rw [affCone_single] at hmem
  have heq : β = Fin.cons v γ := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp hmem (Finsupp.single_eq_of_ne hne)
  exact ⟨γ, hγ, heq⟩

lemma mem_support_affBdry {m d : ℕ} (α : Aff (m + 1) d) (γ : Aff m d)
    (hγ : γ ∈ (affBdry m d (Finsupp.single α 1)).support) :
    ∃ k : Fin (m + 2), γ = α.face k := by
  rw [affBdry_single] at hγ
  by_contra h
  push Not at h
  have h0 : (∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) • Finsupp.single (α.face j) (1 : ℤ)) γ = 0 := by
    rw [Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero; intro j _
    simp [Finsupp.single_eq_of_ne (h j)]
  exact Finsupp.mem_support_iff.mp hγ h0

lemma sdAff_dist_bound (m d : ℕ) (α : Aff m d) (y : Δ d) (B : ℝ)
    (hB : ∀ i : Fin (m + 1), ∀ r : Fin (d + 1), |y r - α i r| ≤ B) :
    ∀ γ ∈ (sdAff m d (Finsupp.single α 1)).support,
      ∀ i : Fin (m + 1), ∀ r : Fin (d + 1), |y r - γ i r| ≤ B := by
  induction m with
  | zero =>
      intro γ hγ i r
      have hge : γ = α := by
        rw [sdAff_zero] at hγ
        by_contra hne
        exact Finsupp.mem_support_iff.mp hγ (Finsupp.single_eq_of_ne hne)
      rw [hge]; exact hB i r
  | succ m ih =>
      intro γ hγ i r
      rw [sdAff_succ_single] at hγ
      obtain ⟨δ, hδ, rfl⟩ := mem_support_affCone α.barycenter _ γ hγ
      obtain ⟨η, hη, hδη⟩ := mem_support_linearMap (sdAff m d) (affBdry m d (Finsupp.single α 1)) δ hδ
      obtain ⟨k, rfl⟩ := mem_support_affBdry α η hη
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.cons_zero]
        have hmpos : (0 : ℝ) < (m + 2 : ℝ) := by positivity
        have hb : α.barycenter r = (∑ j : Fin (m + 2), α j r) / (m + 2 : ℝ) := by
          change (∑ j : Fin (m + 2), α j r) / ((m + 1 : ℕ) + 1 : ℝ) = _
          push_cast; ring
        have heq : y r - α.barycenter r = (∑ j : Fin (m + 2), (y r - α j r)) / (m + 2 : ℝ) := by
          rw [hb, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, sub_div]
          have hne : (m + 2 : ℝ) ≠ 0 := hmpos.ne'
          push_cast; field_simp
        rw [heq, abs_div, abs_of_pos hmpos, div_le_iff₀ hmpos]
        calc |∑ j : Fin (m + 2), (y r - α j r)|
            ≤ ∑ j : Fin (m + 2), |y r - α j r| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin (m + 2), B := Finset.sum_le_sum fun j _ => hB j r
          _ = B * (m + 2 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
      · intro s
        simp only [Fin.cons_succ]
        exact ih (α.face k) (fun j r' => hB (k.succAbove j) r') δ hδη s r

lemma sdAff_diam (m d : ℕ) (α : Aff m d) (M : ℝ) (hM : 0 ≤ M) (hα : affDiam α M) :
    ∀ β ∈ (sdAff m d (Finsupp.single α 1)).support, affDiam β ((m : ℝ) / (m + 1 : ℝ) * M) := by
  induction m with
  | zero =>
      intro β _ i j r
      have hij : i = j := by fin_cases i; fin_cases j; rfl
      rw [hij, sub_self, abs_zero]
      simp
  | succ m ih =>
      intro β hβ
      rw [sdAff_succ_single] at hβ
      obtain ⟨δ, hδ, rfl⟩ := mem_support_affCone α.barycenter _ β hβ
      obtain ⟨η, hη, hδη⟩ := mem_support_linearMap (sdAff m d) (affBdry m d (Finsupp.single α 1)) δ hδ
      obtain ⟨k, rfl⟩ := mem_support_affBdry α η hη
      have hB : ∀ j : Fin (m + 2), ∀ r : Fin (d + 1),
          |α.barycenter r - α j r| ≤ ((m + 1 : ℝ) / (m + 2 : ℝ)) * M := by
        intro j r
        have hmpos : (0 : ℝ) < (m + 2 : ℝ) := by positivity
        have hb : α.barycenter r = (∑ l : Fin (m + 2), α l r) / (m + 2 : ℝ) := by
          change (∑ l : Fin (m + 2), α l r) / ((m + 1 : ℕ) + 1 : ℝ) = _
          push_cast; ring
        have heq : α.barycenter r - α j r =
            (∑ l ∈ Finset.univ.erase j, (α l r - α j r)) / (m + 2 : ℝ) := by
          have hsub : ∑ l : Fin (m + 2), (α l r - α j r) =
              ∑ l ∈ Finset.univ.erase j, (α l r - α j r) := by
            rw [← Finset.add_sum_erase Finset.univ (fun l => α l r - α j r) (Finset.mem_univ j),
              sub_self, zero_add]
          rw [hb, ← hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, sub_div]
          have hne : (m + 2 : ℝ) ≠ 0 := hmpos.ne'
          push_cast; field_simp
        rw [heq, abs_div, abs_of_pos hmpos, div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ (le_of_lt hmpos)
        calc |∑ l ∈ Finset.univ.erase j, (α l r - α j r)|
            ≤ ∑ l ∈ Finset.univ.erase j, |α l r - α j r| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _l ∈ Finset.univ.erase j, M := Finset.sum_le_sum fun l _ => hα l j r
          _ = (m + 1 : ℝ) * M := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
      have hδ_bary : ∀ s : Fin (m + 1), ∀ r : Fin (d + 1),
          |α.barycenter r - δ s r| ≤ ((m + 1 : ℝ) / (m + 2 : ℝ)) * M :=
        sdAff_dist_bound m d (α.face k) α.barycenter (((m + 1 : ℝ) / (m + 2 : ℝ)) * M)
          (fun j r => hB (k.succAbove j) r) δ hδη
      have hδ_diam : affDiam δ ((m : ℝ) / (m + 1 : ℝ) * M) :=
        ih (α.face k) (fun i j r => hα (k.succAbove i) (k.succAbove j) r) δ hδη
      have hfrac : (m : ℝ) / (m + 1 : ℝ) ≤ ((m + 1 : ℝ) / (m + 2 : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      intro i j r
      have hgoal : ((Nat.cast (m + 1) : ℝ) / ((Nat.cast (m + 1) : ℝ) + 1)) * M =
          ((m + 1 : ℝ) / (m + 2 : ℝ)) * M := by push_cast; ring
      rw [hgoal]
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · simp only [Fin.cons_zero, sub_self, abs_zero]
          positivity
        · intro s; simp only [Fin.cons_zero, Fin.cons_succ]; exact hδ_bary s r
      · intro s
        refine Fin.cases ?_ ?_ j
        · simp only [Fin.cons_succ, Fin.cons_zero]
          rw [abs_sub_comm]; exact hδ_bary s r
        · intro t
          simp only [Fin.cons_succ]
          exact le_trans (hδ_diam s t r) (mul_le_mul_of_nonneg_right hfrac hM)

lemma sdAff_iter_diam (k : ℕ) :
    ∀ β ∈ ((sdAff 5 5)^[k] (Finsupp.single (Aff.idAff 5) 1)).support,
      affDiam β ((5 / 6 : ℝ) ^ k) := by
  induction k with
  | zero =>
      intro β hβ
      simp only [Function.iterate_zero_apply] at hβ
      have heq : β = Aff.idAff 5 := by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hβ (Finsupp.single_eq_of_ne hne)
      rw [heq, pow_zero]
      intro i j r
      have hi0 : 0 ≤ (Aff.idAff 5 i) r := (Aff.idAff 5 i).2.1 r
      have hi1 : (Aff.idAff 5 i) r ≤ 1 := stdSimplex.le_one _ r
      have hj0 : 0 ≤ (Aff.idAff 5 j) r := (Aff.idAff 5 j).2.1 r
      have hj1 : (Aff.idAff 5 j) r ≤ 1 := stdSimplex.le_one _ r
      rw [abs_le]; constructor <;> linarith
  | succ k ih =>
      intro β hβ
      rw [Function.iterate_succ_apply'] at hβ
      obtain ⟨α, hα, hβα⟩ := mem_support_linearMap (sdAff 5 5)
        ((sdAff 5 5)^[k] (Finsupp.single (Aff.idAff 5) 1)) β hβ
      have hdiam := sdAff_diam 5 5 α ((5 / 6 : ℝ) ^ k) (by positivity) (ih α hα) β hβα
      have hpow : (5 : ℝ) / ((5 : ℝ) + 1) * (5 / 6 : ℝ) ^ k = (5 / 6 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; ring
      simpa [hpow] using hdiam

/-! #### Pushforward to Singular Chains `sdSimp` and `TSimp` -/

noncomputable def pushSimp {k m : ℕ} (σ : Simp m) : (Aff k m →₀ ℤ) →ₗ[ℤ] (Simp k →₀ ℤ) :=
  Finsupp.lsum ℤ fun α =>
    LinearMap.toSpanSingleton ℤ (Simp k →₀ ℤ) (Finsupp.single (σ.comp α.toMap) 1)

@[simp]
lemma pushSimp_single {k m : ℕ} (σ : Simp m) (α : Aff k m) :
    pushSimp σ (Finsupp.single α 1) = Finsupp.single (σ.comp α.toMap) 1 := by
  simp [pushSimp]

lemma bdry_pushSimp {k m : ℕ} (σ : Simp m) (c : Aff (k + 1) m →₀ ℤ) :
    bdry k (pushSimp σ c) = pushSimp σ (affBdry k m c) := by
  suffices h : (bdry k).comp (pushSimp (k := k + 1) σ) = (pushSimp σ).comp (affBdry k m) by
    exact LinearMap.congr_fun h c
  apply Finsupp.lhom_ext'; intro α; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, pushSimp_single, bdry_single,
    affBdry_single, map_sum, map_zsmul]
  apply Finset.sum_congr rfl; intro j _
  rw [Aff.toMap_face, ContinuousMap.comp_assoc]

lemma pushSimp_affPush {k d m : ℕ} (σ : Simp m) (φ : Aff d m) (c : Aff k d →₀ ℤ) :
    pushSimp σ (affPush φ c) = pushSimp (σ.comp φ.toMap) c := by
  suffices h : (pushSimp (k := k) σ).comp (affPush φ) = pushSimp (σ.comp φ.toMap) by
    exact LinearMap.congr_fun h c
  apply Finsupp.lhom_ext'; intro α; apply LinearMap.ext_ring
  simp [Aff.toMap_comp, ContinuousMap.comp_assoc]

lemma mem_support_pushSimp {k m : ℕ} (σ : Simp m) (c : Aff k m →₀ ℤ) (τ : Simp k)
    (hτ : τ ∈ (pushSimp σ c).support) :
    ∃ α ∈ c.support, τ = σ.comp α.toMap := by
  obtain ⟨α, hα, hmem⟩ := mem_support_linearMap (pushSimp σ) c τ hτ
  rw [pushSimp_single] at hmem
  have heq : τ = σ.comp α.toMap := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp hmem (Finsupp.single_eq_of_ne hne)
  exact ⟨α, hα, heq⟩

noncomputable def sdSimp (m : ℕ) : (Simp m →₀ ℤ) →ₗ[ℤ] (Simp m →₀ ℤ) :=
  Finsupp.lsum ℤ fun σ =>
    LinearMap.toSpanSingleton ℤ (Simp m →₀ ℤ) (pushSimp σ (sdAff m m (Finsupp.single (Aff.idAff m) 1)))

@[simp]
lemma sdSimp_single (m : ℕ) (σ : Simp m) :
    sdSimp m (Finsupp.single σ 1) = pushSimp σ (sdAff m m (Finsupp.single (Aff.idAff m) 1)) := by
  simp [sdSimp]

noncomputable def TSimp (m : ℕ) : (Simp m →₀ ℤ) →ₗ[ℤ] (Simp (m + 1) →₀ ℤ) :=
  Finsupp.lsum ℤ fun σ =>
    LinearMap.toSpanSingleton ℤ (Simp (m + 1) →₀ ℤ) (pushSimp σ (homotopyT m m (Finsupp.single (Aff.idAff m) 1)))

@[simp]
lemma TSimp_single (m : ℕ) (σ : Simp m) :
    TSimp m (Finsupp.single σ 1) = pushSimp σ (homotopyT m m (Finsupp.single (Aff.idAff m) 1)) := by
  simp [TSimp]

lemma face_idAff_toMap (m : ℕ) (j : Fin (m + 2)) :
    ((Aff.idAff (m + 1)).face j).toMap = faceMap m j := by
  rw [Aff.toMap_face, Aff.toMap_idAff, ContinuousMap.id_comp]

lemma bdry_sdSimp (m : ℕ) (c : Simp (m + 1) →₀ ℤ) :
    bdry m (sdSimp (m + 1) c) = sdSimp m (bdry m c) := by
  suffices h : (bdry m).comp (sdSimp (m + 1)) = (sdSimp m).comp (bdry m) by
    exact LinearMap.congr_fun h c
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdSimp_single, bdry_pushSimp,
    affBdry_sdAff, affBdry_single, bdry_single, map_sum, map_zsmul]
  apply Finset.sum_congr rfl; intro j _
  congr 1
  have h1 : Finsupp.single ((Aff.idAff (m + 1)).face j) (1 : ℤ) =
      affPush ((Aff.idAff (m + 1)).face j) (Finsupp.single (Aff.idAff m) 1) := by
    simp [Aff.comp_idAff]
  rw [h1, ← affPush_sdAff, pushSimp_affPush, face_idAff_toMap]

lemma bdry_sdSimp_iter (m : ℕ) (k : ℕ) (c : Simp (m + 1) →₀ ℤ) :
    bdry m ((sdSimp (m + 1))^[k] c) = (sdSimp m)^[k] (bdry m c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', bdry_sdSimp, ih]

lemma bdry_TSimp_succ (m : ℕ) (c : Simp (m + 1) →₀ ℤ) :
    bdry (m + 1) (TSimp (m + 1) c) + TSimp m (bdry m c) = sdSimp (m + 1) c - c := by
  suffices h : (bdry (m + 1)).comp (TSimp (m + 1)) + (TSimp m).comp (bdry m) =
      sdSimp (m + 1) - LinearMap.id by
    have := LinearMap.congr_fun h c; simpa using this
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, TSimp_single,
    bdry_pushSimp, bdry_single, sdSimp_single, LinearMap.sub_apply, LinearMap.id_apply,
    map_sum, map_zsmul]
  have hT : ∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) •
      pushSimp (σ.comp (faceMap m j)) (homotopyT m m (Finsupp.single (Aff.idAff m) 1)) =
      pushSimp σ (homotopyT m (m + 1) (affBdry m (m + 1) (Finsupp.single (Aff.idAff (m + 1)) 1))) := by
    simp only [affBdry_single, map_sum, map_zsmul]
    apply Finset.sum_congr rfl; intro j _
    congr 1
    have h1 : Finsupp.single ((Aff.idAff (m + 1)).face j) (1 : ℤ) =
        affPush ((Aff.idAff (m + 1)).face j) (Finsupp.single (Aff.idAff m) 1) := by
      simp [Aff.comp_idAff]
    rw [h1, ← affPush_homotopyT, pushSimp_affPush, face_idAff_toMap]
  rw [hT, ← map_add, affBdry_homotopyT_succ, map_sub, pushSimp_single, Aff.toMap_idAff,
    ContinuousMap.comp_id]

lemma sdSimp_pushSimp (m : ℕ) (σ : Simp m) (c : Aff m m →₀ ℤ) :
    sdSimp m (pushSimp σ c) = pushSimp σ (sdAff m m c) := by
  suffices h : (sdSimp m).comp (pushSimp σ) = (pushSimp σ).comp (sdAff m m) by
    exact LinearMap.congr_fun h c
  apply Finsupp.lhom_ext'; intro α; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, pushSimp_single, sdSimp_single]
  rw [← pushSimp_affPush, affPush_sdAff, affPush_single, Aff.comp_idAff]

lemma sdSimp_iter_single (m : ℕ) (σ : Simp m) (k : ℕ) :
    (sdSimp m)^[k] (Finsupp.single σ 1) = pushSimp σ ((sdAff m m)^[k] (Finsupp.single (Aff.idAff m) 1)) := by
  induction k with
  | zero => simp [ContinuousMap.comp_id]
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, sdSimp_pushSimp]

/-! ### Part 4: Explicit 4-Cycle on `S^4` and Final Contradiction -/

def verts4 (σ : Simp 4) : Fin 5 → Fin 5 → ℝ :=
  fun i r => (σ (stdSimplex.vertex i)).1 r

noncomputable def evalHit : (Simp 4 →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ fun σ => LinearMap.toSpanSingleton ℤ ℤ (hit (verts4 σ))

@[simp]
lemma evalHit_single (σ : Simp 4) : evalHit (Finsupp.single σ 1) = hit (verts4 σ) := by
  simp [evalHit]

lemma faceMap_vertex (m : ℕ) (j : Fin (m + 2)) (i : Fin (m + 1)) :
    faceMap m j (stdSimplex.vertex i) = stdSimplex.vertex (j.succAbove i) := by
  exact stdSimplex.map_vertex (SimplexCategory.δ j) i

lemma evalHit_bdry_single_of_sep (τ : Simp 5)
    (hsep : ∃ v : Fin 5 → ℝ, ∀ j : Fin 6, 0 < ∑ r : Fin 5, v r * (τ (stdSimplex.vertex j)).1 r) :
    evalHit (bdry 4 (Finsupp.single τ 1)) = 0 := by
  rw [bdry_single, map_sum]
  simp only [map_zsmul, evalHit_single, zsmul_eq_mul]
  let b : Fin 6 → Fin 5 → ℝ := fun j r => (τ (stdSimplex.vertex j)).1 r
  have hverts : ∀ j : Fin 6, verts4 (τ.comp (faceMap 4 j)) = b ∘ j.succAbove := by
    intro j
    funext i r
    simp only [verts4, ContinuousMap.comp_apply, faceMap_vertex, Function.comp_apply, b]
  simp_rw [hverts]
  exact hit_boundary_eq_zero b hsep

lemma evalHit_bdry_of_sep (c : Simp 5 →₀ ℤ)
    (hsep : ∀ τ ∈ c.support,
      ∃ v : Fin 5 → ℝ, ∀ j : Fin 6, 0 < ∑ r : Fin 5, v r * (τ (stdSimplex.vertex j)).1 r) :
    evalHit (bdry 4 c) = 0 := by
  conv_lhs => rw [← Finsupp.sum_single c]
  rw [Finsupp.sum, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro τ hτ
  have h1 : Finsupp.single τ (c τ) = c τ • Finsupp.single τ 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1, map_zsmul, map_zsmul, evalHit_bdry_single_of_sep τ (hsep τ hτ), smul_zero]

noncomputable def eVec (i : Fin 5) : E5 :=
  WithLp.toLp 2 (Pi.single (M := fun _ => ℝ) i (1 : ℝ))

noncomputable def negDiag : E5 :=
  WithLp.toLp 2 (fun _ : Fin 5 => -(1 / Real.sqrt 5))

noncomputable def verts6 : Fin 6 → E5 := Fin.snoc eVec negDiag

def sep6 : Fin 6 → Fin 5 → ℝ :=
  Fin.snoc (fun k : Fin 5 => fun r : Fin 5 => if r = k then -5 else 1) (fun _ : Fin 5 => 1)

lemma eVec_apply (i r : Fin 5) : (eVec i) r = if r = i then 1 else 0 := by
  change Pi.single (M := fun _ => ℝ) i (1 : ℝ) r = _
  rw [Pi.single_apply]

lemma negDiag_apply (r : Fin 5) : negDiag r = -(1 / Real.sqrt 5) := rfl

lemma norm_eVec (i : Fin 5) : ‖eVec i‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ r : Fin 5, ‖(eVec i) r‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [eVec_apply]
    · intro r _ hri; simp [eVec_apply, hri]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsum, Real.sqrt_one]

lemma norm_negDiag : ‖negDiag‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ r : Fin 5, ‖negDiag r‖ ^ 2 = 1 := by
    simp only [negDiag_apply, Real.norm_eq_abs, sq_abs, neg_sq, one_div, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num [Finset.sum_const]
  rw [hsum, Real.sqrt_one]

lemma norm_verts6 (j : Fin 6) : ‖verts6 j‖ = 1 := by
  refine Fin.lastCases ?_ ?_ j
  · rw [verts6, Fin.snoc_last]; exact norm_negDiag
  · intro i; simp [verts6, norm_eVec]

lemma sep6_pos (j : Fin 6) (i : Fin 5) :
    0 < ∑ r : Fin 5, sep6 j r * (verts6 (j.succAbove i)) r := by
  refine Fin.lastCases ?_ ?_ j
  · have hsucc : (Fin.last 5).succAbove i = i.castSucc := congrFun Fin.succAbove_last i
    rw [hsucc]
    simp only [sep6, verts6, Fin.snoc_last, Fin.snoc_castSucc, one_mul]
    rw [Finset.sum_eq_single i]
    · simp [eVec_apply]
    · intro r _ hri; simp [eVec_apply, hri]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro k
    have hne : k.castSucc.succAbove i ≠ k.castSucc := Fin.succAbove_ne k.castSucc i
    generalize hl : k.castSucc.succAbove i = l at hne ⊢
    revert hne
    refine Fin.lastCases ?_ ?_ l
    · intro _
      simp only [sep6, verts6, Fin.snoc_castSucc, Fin.snoc_last, negDiag_apply]
      rw [← Finset.sum_mul]
      have hsum : (∑ r : Fin 5, (if r = k then (-5 : ℝ) else 1)) = -1 := by
        rw [Finset.sum_ite, Finset.filter_eq', if_pos (Finset.mem_univ k), Finset.sum_singleton,
          Finset.sum_const, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ, Fintype.card_fin]
        norm_num
      rw [hsum]
      have hsq : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      have : (-1 : ℝ) * -(1 / Real.sqrt 5) = 1 / Real.sqrt 5 := by ring
      rw [this]
      exact div_pos one_pos hsq
    · intro m hne
      have hmk : m ≠ k := fun h => hne (by rw [h])
      simp only [sep6, verts6, Fin.snoc_castSucc]
      rw [Finset.sum_eq_single m]
      · simp [eVec_apply, hmk]
      · intro r _ hrm; simp [eVec_apply, hrm]
      · intro h; exact absurd (Finset.mem_univ m) h

noncomputable def affPt (j : Fin 6) (t : Δ 4) : E5 :=
  ∑ i : Fin 5, t i • verts6 (j.succAbove i)

lemma affPt_apply (j : Fin 6) (t : Δ 4) (r : Fin 5) :
    affPt j t r = ∑ i : Fin 5, t i * verts6 (j.succAbove i) r := by
  simp [affPt]

lemma sep6_affPt_pos (j : Fin 6) (t : Δ 4) :
    0 < ∑ r : Fin 5, sep6 j r * affPt j t r := by
  have heq : ∑ r : Fin 5, sep6 j r * affPt j t r =
      ∑ i : Fin 5, t i * ∑ r : Fin 5, sep6 j r * verts6 (j.succAbove i) r := by
    simp_rw [affPt_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro r _
    ring
  rw [heq]
  have hex : ∃ i₀ : Fin 5, 0 < t i₀ := by
    by_contra h
    push Not at h
    have h0 : ∑ i : Fin 5, t i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (h i) (t.2.1 i)
    have h1 := stdSimplex.sum_eq_one t
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_pos'
    (fun i _ => mul_nonneg (t.2.1 i) (le_of_lt (sep6_pos j i)))
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (sep6_pos j i₀)⟩

lemma affPt_ne_zero (j : Fin 6) (t : Δ 4) : affPt j t ≠ 0 := by
  intro h0
  have hpos := sep6_affPt_pos j t
  rw [h0] at hpos
  simp at hpos

lemma continuous_affPt (j : Fin 6) : Continuous (affPt j) :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

noncomputable def faceSimp (j : Fin 6) : Simp 4 where
  toFun t := ⟨(‖affPt j t‖)⁻¹ • affPt j t, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (affPt_ne_zero j t))⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (((continuous_norm.comp (continuous_affPt j)).inv₀
        (fun t => norm_ne_zero_iff.mpr (affPt_ne_zero j t))).smul (continuous_affPt j)) _

lemma faceSimp_vertex (j : Fin 6) (i : Fin 5) :
    (faceSimp j (stdSimplex.vertex i)).1 = verts6 (j.succAbove i) := by
  have hpt : affPt j (stdSimplex.vertex i) = verts6 (j.succAbove i) := by
    unfold affPt
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hli; simp [Pi.single_eq_of_ne hli]
    · intro h; exact absurd (Finset.mem_univ i) h
  change (‖affPt j (stdSimplex.vertex i)‖)⁻¹ • affPt j (stdSimplex.vertex i) = _
  rw [hpt, norm_verts6, inv_one, one_smul]

lemma sep6_faceSimp_pos (j : Fin 6) (t : Δ 4) :
    0 < ∑ r : Fin 5, sep6 j r * (faceSimp j t).1 r := by
  have hnorm : 0 < ‖affPt j t‖ := norm_pos_iff.mpr (affPt_ne_zero j t)
  have heq : ∑ r : Fin 5, sep6 j r * (faceSimp j t).1 r =
      (‖affPt j t‖)⁻¹ * ∑ r : Fin 5, sep6 j r * affPt j t r := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    change sep6 j r * ((‖affPt j t‖)⁻¹ * affPt j t r) = _
    ring
  rw [heq]
  exact mul_pos (inv_pos.mpr hnorm) (sep6_affPt_pos j t)

lemma faceSimp_comp_faceMap (a b : Fin 5) (hab : a ≤ b) :
    (faceSimp b.succ).comp (faceMap 3 a) = (faceSimp a.castSucc).comp (faceMap 3 b) := by
  have hpt : ∀ (j : Fin 6) (i : Fin 5) (t : Δ 3),
      affPt j (faceMap 3 i t) = ∑ r : Fin 4, t r • verts6 (j.succAbove (i.succAbove r)) := by
    intro j i t
    ext k
    rw [affPt_apply]
    change ∑ l : Fin 5, (stdSimplex.map (SimplexCategory.δ i) t) l * verts6 (j.succAbove l) k =
      (∑ r : Fin 4, t r • verts6 (j.succAbove (i.succAbove r))) k
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
    have h1 : ∑ l : Fin 5, ∑ r ∈ Finset.univ.filter (fun x : Fin 4 => i.succAbove x = l),
        t r * verts6 (j.succAbove l) k =
        ∑ l : Fin 5, ∑ r ∈ Finset.univ.filter (fun x : Fin 4 => i.succAbove x = l),
        t r * verts6 (j.succAbove (i.succAbove r)) k := by
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro r hr
      rw [(Finset.mem_filter.mp hr).2]
    change ∑ l : Fin 5, ∑ r ∈ Finset.univ.filter (fun x : Fin 4 => i.succAbove x = l),
        t r * verts6 (j.succAbove l) k = _
    rw [h1, Finset.sum_fiberwise Finset.univ i.succAbove (fun r => t r * verts6 (j.succAbove (i.succAbove r)) k)]
    simp
  ext t k
  have hsame : affPt b.succ (faceMap 3 a t) = affPt a.castSucc (faceMap 3 b t) := by
    rw [hpt, hpt]
    apply Finset.sum_congr rfl; intro r _
    rw [succAbove_succAbove_eq a b hab r]
  change ((‖affPt b.succ (faceMap 3 a t)‖)⁻¹ • affPt b.succ (faceMap 3 a t)) k =
    ((‖affPt a.castSucc (faceMap 3 b t)‖)⁻¹ • affPt a.castSucc (faceMap 3 b t)) k
  rw [hsame]

noncomputable def cycleZ : Simp 4 →₀ ℤ :=
  ∑ j : Fin 6, ((-1 : ℤ) ^ j.val) • Finsupp.single (faceSimp j) 1

lemma bdry_cycleZ : bdry 3 cycleZ = 0 := by
  simp only [cycleZ, map_sum, map_zsmul, bdry_single]
  have hsmul : ∀ j : Fin 6,
      ((-1 : ℤ) ^ j.val) • ∑ i : Fin 5, ((-1 : ℤ) ^ i.val) • Finsupp.single ((faceSimp j).comp (faceMap 3 i)) (1 : ℤ) =
      ∑ i : Fin 5, ((-1 : ℤ) ^ (j.val + i.val)) • Finsupp.single ((faceSimp j).comp (faceMap 3 i)) (1 : ℤ) := by
    intro j
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [smul_smul, ← pow_add]
  simp_rw [hsmul]
  exact alternating_double_sum_zero (fun j i => Finsupp.single ((faceSimp j).comp (faceMap 3 i)) (1 : ℤ))
    (fun a b hab => by rw [faceSimp_comp_faceMap a b hab])

lemma hit_faceSimp_last : hit (verts4 (faceSimp (Fin.last 5))) = 1 := by
  set a := verts4 (faceSimp (Fin.last 5))
  have ha_eq : Matrix.of a = (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
    ext i r
    simp only [a, verts4, Matrix.of_apply, faceSimp_vertex, Fin.succAbove_last, verts6,
      Fin.snoc_castSucc, eVec_apply, Matrix.one_apply]
    by_cases h : i = r
    · subst h; simp
    · have h' : r ≠ i := Ne.symm h; simp [h, h']
  have hdet : Matrix.det (Matrix.of a) = 1 := by rw [ha_eq, Matrix.det_one]
  have hpos : ∀ i : Fin 5, eventuallyPos (Polynomial.C (Matrix.det (Matrix.of a))⁻¹ * cramerNum a i) := by
    intro i
    refine ⟨1, one_pos, fun ε hε0 _ => ?_⟩
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_cramerNum]
    have hsum : ∑ k : Fin 5, momentVec ε k • a k = momentVec ε := by
      ext r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have har : ∀ k : Fin 5, a k r = if r = k then 1 else 0 := by
        intro k
        simp only [a, verts4, faceSimp_vertex, Fin.succAbove_last, verts6, Fin.snoc_castSucc, eVec_apply]
      simp_rw [har]
      rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hkr; simp [Ne.symm hkr]
      · intro h; exact absurd (Finset.mem_univ r) h
    have hc := (cramer_unique (by rw [hdet]; exact one_ne_zero) (momentVec ε) (momentVec ε)).mp hsum i
    rw [← hc]
    exact pow_pos hε0 i.val
  unfold hit
  rw [hdet] at hpos ⊢
  simp only [inv_one, map_one, one_mul] at hpos
  simp [hpos]

lemma hit_faceSimp_castSucc (k : Fin 5) : hit (verts4 (faceSimp k.castSucc)) = 0 := by
  set a := verts4 (faceSimp k.castSucc)
  by_contra hne
  unfold hit at hne
  by_cases hD0 : Matrix.det (Matrix.of a) = 0
  · simp [hD0] at hne
  · have hev : ∀ i : Fin 5, eventuallyPos (Polynomial.C (Matrix.det (Matrix.of a))⁻¹ * cramerNum a i) := by
      by_contra hno
      simp [hD0, hno] at hne
    choose δ hδ_pos hδ using hev
    let S : Finset ℝ := Finset.univ.image δ
    have hSne : S.Nonempty := ⟨δ 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
    let δmin := S.min' hSne
    have hδmin_pos : 0 < δmin := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
      change 0 < S.min' hSne
      rw [← hi]; exact hδ_pos i
    let ε := δmin / 2
    have hε0 : 0 < ε := by positivity
    let c : Fin 5 → ℝ := fun i =>
      (Matrix.det (Matrix.of a))⁻¹ * Matrix.det (Matrix.of (Function.update a i (momentVec ε)))
    have hc_pos : ∀ i : Fin 5, 0 < c i := by
      intro i
      have hle : δmin ≤ δ i := Finset.min'_le S _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      have hgt := hδ i ε hε0 (by dsimp [ε]; linarith)
      rw [Polynomial.eval_mul, Polynomial.eval_C, eval_cramerNum] at hgt
      exact hgt
    have hsum : ∑ i : Fin 5, c i • a i = momentVec ε :=
      (cramer_unique hD0 (momentVec ε) c).mpr (fun _ => rfl)
    have hk_eq : ∑ i : Fin 5, c i * a i k = ε ^ k.val := by
      have := congrFun hsum k
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, momentVec] using this
    have hk_le : ∑ i : Fin 5, c i * a i k ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      have hne_l : k.castSucc.succAbove i ≠ k.castSucc := Fin.succAbove_ne k.castSucc i
      have ha_le : a i k ≤ 0 := by
        simp only [a, verts4, faceSimp_vertex]
        generalize hl : k.castSucc.succAbove i = l at hne_l ⊢
        revert hne_l
        refine Fin.lastCases ?_ ?_ l
        · intro _
          simp only [verts6, Fin.snoc_last, negDiag_apply]
          have : 0 < 1 / Real.sqrt 5 := div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
          linarith
        · intro m hne_l
          have hmk : m ≠ k := fun h => hne_l (by rw [h])
          simp [verts6, Fin.snoc_castSucc, eVec_apply, Ne.symm hmk]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hc_pos i)) ha_le
    have hk_pos : 0 < ε ^ k.val := pow_pos hε0 k.val
    linarith

lemma evalHit_cycleZ : evalHit cycleZ = -1 := by
  simp only [cycleZ, map_sum, map_zsmul, evalHit_single, zsmul_eq_mul, Int.cast_id]
  rw [Fin.sum_univ_castSucc]
  simp only [hit_faceSimp_castSucc, mul_zero, Finset.sum_const_zero, zero_add, hit_faceSimp_last]
  norm_num

lemma iterate_linearMap_sum {M : Type*} [AddCommGroup M] (f : M →ₗ[ℤ] M) {ι : Type*}
    (s : Finset ι) (g : ι → M) (k : ℕ) :
    f^[k] (∑ i ∈ s, g i) = ∑ i ∈ s, f^[k] (g i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Function.iterate_succ_apply']

lemma iterate_linearMap_zsmul {M : Type*} [AddCommGroup M] (f : M →ₗ[ℤ] M) (c : ℤ) (x : M) (k : ℕ) :
    f^[k] (c • x) = c • f^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zsmul, Function.iterate_succ_apply']

lemma cycleZ_support_sub (k : ℕ) (σ : Simp 4)
    (hσ : σ ∈ ((sdSimp 4)^[k] cycleZ).support) :
    ∃ (j : Fin 6) (α : Aff 4 4), σ = (faceSimp j).comp α.toMap := by
  have hmem : ∃ j : Fin 6, σ ∈ ((sdSimp 4)^[k] (Finsupp.single (faceSimp j) 1)).support := by
    by_contra hno; push Not at hno
    have h0 : ((sdSimp 4)^[k] cycleZ) σ = 0 := by
      have hlin : (sdSimp 4)^[k] cycleZ =
          ∑ j : Fin 6, ((-1 : ℤ) ^ j.val) • (sdSimp 4)^[k] (Finsupp.single (faceSimp j) 1) := by
        unfold cycleZ
        rw [iterate_linearMap_sum]
        apply Finset.sum_congr rfl; intro j _
        exact iterate_linearMap_zsmul (sdSimp 4) _ _ k
      rw [hlin, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero; intro j _
      rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp (hno j), smul_zero]
    exact Finsupp.mem_support_iff.mp hσ h0
  obtain ⟨j, hj⟩ := hmem
  rw [sdSimp_iter_single] at hj
  obtain ⟨α, _, rfl⟩ := mem_support_pushSimp (faceSimp j) _ σ hj
  exact ⟨j, α, rfl⟩

lemma evalHit_sdSimp_iter_cycleZ (k : ℕ) : evalHit ((sdSimp 4)^[k] cycleZ) = -1 := by
  induction k with
  | zero => exact evalHit_cycleZ
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      set c := (sdSimp 4)^[k] cycleZ
      have hbdry : bdry 3 c = 0 := by
        dsimp [c]
        rw [bdry_sdSimp_iter, bdry_cycleZ]
        clear c ih
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply', ihk, map_zero]
      have hhom := bdry_TSimp_succ 3 c
      rw [hbdry, map_zero, add_zero] at hhom
      have hsep : ∀ τ ∈ (TSimp 4 c).support,
          ∃ v : Fin 5 → ℝ, ∀ l : Fin 6, 0 < ∑ r : Fin 5, v r * (τ (stdSimplex.vertex l)).1 r := by
        intro τ hτ
        obtain ⟨σ, hσ, hτσ⟩ := mem_support_linearMap (TSimp 4) c τ hτ
        rw [TSimp_single] at hτσ
        obtain ⟨β, _, rfl⟩ := mem_support_pushSimp σ _ τ hτσ
        obtain ⟨j, α, rfl⟩ := cycleZ_support_sub k σ hσ
        refine ⟨sep6 j, fun l => ?_⟩
        exact sep6_faceSimp_pos j (α.toMap (β.toMap (stdSimplex.vertex l)))
      have hev0 : evalHit (bdry 4 (TSimp 4 c)) = 0 := evalHit_bdry_of_sep (TSimp 4 c) hsep
      rw [hhom, map_sub] at hev0
      linarith

lemma sphere_inner_pos_of_dist_lt_one {u v : S4} (h : dist u v < 1) :
    0 < ∑ r : Fin 5, u.1 r * v.1 r := by
  have hu : ∑ r : Fin 5, (u.1 r) ^ 2 = 1 := by
    have hn : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hsq := congrArg (fun x : ℝ => x ^ 2) hn
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun r _ => sq_nonneg _)] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hv : ∑ r : Fin 5, (v.1 r) ^ 2 = 1 := by
    have hn : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hsq := congrArg (fun x : ℝ => x ^ 2) hn
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun r _ => sq_nonneg _)] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hdist : ∑ r : Fin 5, (u.1 r - v.1 r) ^ 2 < 1 := by
    have hn : ‖u.1 - v.1‖ < 1 := by simpa [Subtype.dist_eq, dist_eq_norm] using h
    have hn0 : 0 ≤ ‖u.1 - v.1‖ := norm_nonneg _
    have hsq : ‖u.1 - v.1‖ ^ 2 < 1 ^ 2 := by nlinarith
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun r _ => sq_nonneg _)] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hexp : ∑ r : Fin 5, (u.1 r - v.1 r) ^ 2 =
      (∑ r : Fin 5, (u.1 r) ^ 2) + (∑ r : Fin 5, (v.1 r) ^ 2) - 2 * ∑ r : Fin 5, u.1 r * v.1 r := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  linarith

lemma not_isZero_H4_S4 :
    ¬ IsZero (((singularHomologyFunctor (ModuleCat ℤ) 4).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of S4)) := by
  intro h0
  obtain ⟨w, hw⟩ := exists_finsupp_boundary_of_isZero h0 cycleZ bdry_cycleZ
  have huc : ∀ τ : Simp 5, ∃ δ : ℝ, 0 < δ ∧ ∀ x y : Δ 5, dist x y < δ → dist (τ x) (τ y) < 1 := by
    intro τ
    have hu : UniformContinuous τ := CompactSpace.uniformContinuous_of_continuous τ.continuous
    exact Metric.uniformContinuous_iff.mp hu 1 one_pos
  choose δ hδ_pos hδ using huc
  let S : Finset ℝ := insert 1 (w.support.image δ)
  have hSne : S.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let δmin := S.min' hSne
  have hδmin_pos : 0 < δmin := by
    have hmem := Finset.min'_mem S hSne
    simp only [S, Finset.mem_insert, Finset.mem_image] at hmem
    change 0 < S.min' hSne
    rcases hmem with h1 | ⟨τ, _, hτ⟩
    · rw [h1]; exact one_pos
    · rw [← hτ]; exact hδ_pos τ
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδmin_pos (by norm_num : (5 / 6 : ℝ) < 1)
  have hsep : ∀ τ' ∈ ((sdSimp 5)^[k] w).support,
      ∃ v : Fin 5 → ℝ, ∀ j : Fin 6, 0 < ∑ r : Fin 5, v r * (τ' (stdSimplex.vertex j)).1 r := by
    intro τ' hτ'
    have hlin : ∃ τ ∈ w.support, τ' ∈ ((sdSimp 5)^[k] (Finsupp.single τ 1)).support := by
      by_contra hno; push Not at hno
      have h0' : ((sdSimp 5)^[k] w) τ' = 0 := by
        have hsum : (sdSimp 5)^[k] w = ∑ τ ∈ w.support, w τ • (sdSimp 5)^[k] (Finsupp.single τ 1) := by
          conv_lhs => rw [← Finsupp.sum_single w]
          rw [Finsupp.sum, iterate_linearMap_sum]
          apply Finset.sum_congr rfl; intro τ _
          have h1 : Finsupp.single τ (w τ) = w τ • Finsupp.single τ 1 := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [h1, iterate_linearMap_zsmul]
        rw [hsum, Finsupp.finsetSum_apply]
        apply Finset.sum_eq_zero; intro τ hτ
        rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp (hno τ hτ), smul_zero]
      exact Finsupp.mem_support_iff.mp hτ' h0'
    obtain ⟨τ, hτ, hτ'τ⟩ := hlin
    rw [sdSimp_iter_single] at hτ'τ
    obtain ⟨β, hβ, rfl⟩ := mem_support_pushSimp τ _ τ' hτ'τ
    have hdiam := sdAff_iter_diam k β hβ
    refine ⟨fun r => (τ (β 0)).1 r, fun j => ?_⟩
    have hdist_β : dist (β 0) (β j) < δ τ := by
      have hle : dist (β 0) (β j) ≤ (5 / 6 : ℝ) ^ k := by
        rw [Subtype.dist_eq, dist_pi_le_iff (by positivity)]
        intro r
        rw [Real.dist_eq]
        exact hdiam 0 j r
      have hδle : δmin ≤ δ τ :=
        Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨τ, hτ, rfl⟩))
      linarith
    have hdist_τ : dist (τ (β 0)) (τ (β j)) < 1 := hδ τ (β 0) (β j) hdist_β
    have hv_eq : (τ.comp β.toMap) (stdSimplex.vertex j) = τ (β j) := by
      simp [ContinuousMap.comp_apply, Aff.toMap_vertex]
    rw [hv_eq]
    exact sphere_inner_pos_of_dist_lt_one hdist_τ
  have hev0 : evalHit (bdry 4 ((sdSimp 5)^[k] w)) = 0 := evalHit_bdry_of_sep _ hsep
  rw [bdry_sdSimp_iter, hw, evalHit_sdSimp_iter_cycleZ] at hev0
  omega

end Sphere4Homology

theorem OMA.solution :
    OMA.R_opg_smooth_4_dimensional_poincare_conjecture_R1_H1_R1.H2 :=
  Sphere4Homology.not_isZero_H4_S4

