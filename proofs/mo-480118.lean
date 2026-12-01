import OMAStatements.S_mo_480118
import Mathlib

open OMA.S_mo_480118

namespace OMA.P_mo_480118

private noncomputable def vec (x y z : ℝ) : E 3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

private lemma inner_vec (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (vec x₁ y₁ z₁) (vec x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  simp [vec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

private lemma vec_ne_zero {x y z : ℝ} (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : vec x y z ≠ 0 := by
  intro hz
  have h0 := congrArg (fun v : E 3 => v 0) hz
  have h1 := congrArg (fun v : E 3 => v 1) hz
  have h2 := congrArg (fun v : E 3 => v 2) hz
  simp [vec] at h0 h1 h2
  rcases h with hx | hy | hz'
  · exact hx h0
  · exact hy h1
  · exact hz' h2

private noncomputable def mkLine (v : E 3) (hv : v ≠ 0) : Line 3 :=
  ⟨Submodule.span ℝ {v}, finrank_span_singleton hv⟩

private lemma mkLine_ortho_of_inner {v w : E 3} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : inner ℝ v w = 0) : (mkLine v hv).1 ⟂ (mkLine w hw).1 := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx y hy
  rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
  rw [inner_smul_left, inner_smul_right, h]
  simp

private lemma inner_eq_zero_of_mkLine_ortho {v w : E 3} {hv : v ≠ 0} {hw : w ≠ 0}
    (h : (mkLine v hv).1 ⟂ (mkLine w hw).1) : inner ℝ v w = 0 := by
  rw [Submodule.isOrtho_iff_inner_eq] at h
  exact h v (Submodule.subset_span (Set.mem_singleton v)) w
    (Submodule.subset_span (Set.mem_singleton w))

private lemma mkLine_ne_of_not_collinear {v w : E 3} {hv : v ≠ 0} {hw : w ≠ 0}
    (h : ∀ t : ℝ, t • w ≠ v) : mkLine v hv ≠ mkLine w hw := by
  intro heq
  have hmem : v ∈ (mkLine w hw).1 := by
    rw [← heq]
    exact Submodule.subset_span (Set.mem_singleton v)
  rcases Submodule.mem_span_singleton.mp hmem with ⟨t, ht⟩
  exact h t ht

private lemma span_sup_eq_span_sup {v₁ v₂ w₁ w₂ : E 3}
    (a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ)
    (hw₁ : w₁ = a₁ • v₁ + b₁ • v₂) (hw₂ : w₂ = a₂ • v₁ + b₂ • v₂)
    (hv₁ : v₁ = c₁ • w₁ + d₁ • w₂) (hv₂ : v₂ = c₂ • w₁ + d₂ • w₂) :
    Submodule.span ℝ {v₁} ⊔ Submodule.span ℝ {v₂} =
      Submodule.span ℝ {w₁} ⊔ Submodule.span ℝ {w₂} := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hv₁]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    · rw [Submodule.span_singleton_le_iff_mem, hv₂]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  · refine sup_le ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hw₁]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    · rw [Submodule.span_singleton_le_iff_mem, hw₂]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))

private lemma vec_eq_comb {x y z x₁ y₁ z₁ x₂ y₂ z₂ a b : ℝ}
    (h0 : x = a * x₁ + b * x₂) (h1 : y = a * y₁ + b * y₂) (h2 : z = a * z₁ + b * z₂) :
    vec x y z = a • vec x₁ y₁ z₁ + b • vec x₂ y₂ z₂ := by
  ext i
  fin_cases i <;> simp [vec, h0, h1, h2]

private def HasOrtho (x : Line 3 →₀ ℕ) : Prop :=
  ∃ l₁ ∈ x.support, ∃ l₂ ∈ x.support, l₁.1 ⟂ l₂.1

private lemma hasOrtho_add_left {x y : Line 3 →₀ ℕ} (hx : HasOrtho x) : HasOrtho (x + y) := by
  rcases hx with ⟨l₁, hl₁, l₂, hl₂, hortho⟩
  refine ⟨l₁, ?_, l₂, ?_, hortho⟩
  · rw [Finsupp.mem_support_iff] at hl₁ ⊢
    simp [Finsupp.add_apply]
    omega
  · rw [Finsupp.mem_support_iff] at hl₂ ⊢
    simp [Finsupp.add_apply]
    omega

private lemma hasOrtho_add_right {x y : Line 3 →₀ ℕ} (hy : HasOrtho y) : HasOrtho (x + y) := by
  rw [add_comm]
  exact hasOrtho_add_left hy

private noncomputable def orthoCon : AddCon (Line 3 →₀ ℕ) where
  r x y := x = y ∨ (HasOrtho x ∧ HasOrtho y)
  iseqv := ⟨fun _ => Or.inl rfl,
    fun h => h.elim (fun he => Or.inl he.symm) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩),
    fun h₁ h₂ => by
      rcases h₁ with rfl | ⟨hx, _⟩
      · exact h₂
      · rcases h₂ with rfl | ⟨_, hz⟩
        · exact Or.inr ⟨hx, by assumption⟩
        · exact Or.inr ⟨hx, hz⟩⟩
  add' {x₁ y₁ x₂ y₂} h₁ h₂ := by
    rcases h₁ with rfl | ⟨hx₁, hy₁⟩
    · rcases h₂ with rfl | ⟨hx₂, hy₂⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hasOrtho_add_right hx₂, hasOrtho_add_right hy₂⟩
    · exact Or.inr ⟨hasOrtho_add_left hx₁, hasOrtho_add_left hy₁⟩

private lemma M3_le_orthoCon : M 3 ≤ orthoCon := by
  refine AddCon.addConGen_le.mpr ?_
  intro a b hab
  rcases hab with ⟨l₁, l₂, l₃, l₄, h12, h34, _, rfl, rfl⟩
  right
  constructor
  · refine ⟨l₁, ?_, l₂, ?_, h12⟩
    · rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
      omega
  · refine ⟨l₃, ?_, l₄, ?_, h34⟩
    · rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
      omega

private lemma step_rel {l₁ l₂ l₃ l₄ : Line 3} (h12 : l₁.1 ⟂ l₂.1) (h34 : l₃.1 ⟂ l₄.1)
    (hspan : l₁.1 ⊔ l₂.1 = l₃.1 ⊔ l₄.1) :
    M 3 (Finsupp.single l₁ 1 + Finsupp.single l₂ 1)
      (Finsupp.single l₃ 1 + Finsupp.single l₄ 1) :=
  AddConGen.Rel.of _ _ ⟨l₁, l₂, l₃, l₄, h12, h34, hspan, rfl, rfl⟩

theorem disproof : ¬ (type_of% @OMA.S_mo_480118.main) := by
  intro hmain
  have hcancel := (hmain 3).1
  let lu1 : Line 3 := mkLine (vec 1 0 0) (vec_ne_zero (Or.inl one_ne_zero))
  let lu2 : Line 3 := mkLine (vec 1 1 (-1)) (vec_ne_zero (Or.inl one_ne_zero))
  let lu3 : Line 3 := mkLine (vec 3 1 (-10)) (vec_ne_zero (Or.inl (by norm_num)))
  let lu1p : Line 3 := mkLine (vec 1 0 (-1)) (vec_ne_zero (Or.inl one_ne_zero))
  let lu2p : Line 3 := mkLine (vec 1 4 (-7)) (vec_ne_zero (Or.inl one_ne_zero))
  let lu3p : Line 3 := mkLine (vec 3 1 0) (vec_ne_zero (Or.inl (by norm_num)))
  let lw : Line 3 := mkLine (vec 0 0 1) (vec_ne_zero (Or.inr (Or.inr one_ne_zero)))
  let lw1 : Line 3 := mkLine (vec 1 0 1) (vec_ne_zero (Or.inl one_ne_zero))
  let lw2 : Line 3 := mkLine (vec 3 1 1) (vec_ne_zero (Or.inl (by norm_num)))
  have hs1 : M 3 (Finsupp.single lu1 1 + Finsupp.single lw 1)
      (Finsupp.single lu1p 1 + Finsupp.single lw1 1) :=
    step_rel
      (mkLine_ortho_of_inner _ _ (by rw [inner_vec]; norm_num))
      (mkLine_ortho_of_inner _ _ (by rw [inner_vec]; norm_num))
      (span_sup_eq_span_sup 1 (-1) 1 1 (1 / 2) (1 / 2) (-1 / 2) (1 / 2)
        (vec_eq_comb (by norm_num) (by norm_num) (by norm_num))
        (vec_eq_comb (by norm_num) (by norm_num) (by norm_num))
        (vec_eq_comb (by norm_num) (by norm_num) (by norm_num))
        (vec_eq_comb (by norm_num) (by norm_num) (by norm_num)))
  have hs2 : M 3 (Finsupp.single lu2 1 + Finsupp.single lw1 1)
      (Finsupp.single lu2p 1 + Finsupp.single lw2 1) :=
    step_rel
      (mkLine_ortho_of_inner _ _ (by rw [inner_vec]; norm_num))
      (mkLine_ortho_of_inner _ _ (by rw [inner_vec]; norm_num))
      (span_sup_eq_span_sup 4 (-3) 1 2 (2 / 11) (3 / 11) (-1 / 11) (4 / 11)
        (vec_eq_comb (by norm_num) (by norm_num) (by norm_num))
        (vec_eq_comb (by norm_num) (by norm_num) (by norm_num))
        (vec_eq_comb (by norm_num) (by norm_num) (by norm_num))
        (vec_eq_comb (by norm_num) (by norm_num) (by norm_num)))
  have hs3 : M 3 (Finsupp.single lu3 1 + Finsupp.single lw2 1)
      (Finsupp.single lu3p 1 + Finsupp.single lw 1) :=
    step_rel
      (mkLine_ortho_of_inner _ _ (by rw [inner_vec]; norm_num))
      (mkLine_ortho_of_inner _ _ (by rw [inner_vec]; norm_num))
      (span_sup_eq_span_sup (1 / 11) (10 / 11) (-1 / 11) (1 / 11) 1 (-10) 1 1
        (vec_eq_comb (by norm_num) (by norm_num) (by norm_num))
        (vec_eq_comb (by norm_num) (by norm_num) (by norm_num))
        (vec_eq_comb (by norm_num) (by norm_num) (by norm_num))
        (vec_eq_comb (by norm_num) (by norm_num) (by norm_num)))
  let a : Line 3 →₀ ℕ := Finsupp.single lu1 1 + Finsupp.single lu2 1 + Finsupp.single lu3 1
  let b : Line 3 →₀ ℕ := Finsupp.single lu1p 1 + Finsupp.single lu2p 1 + Finsupp.single lu3p 1
  let c : Line 3 →₀ ℕ := Finsupp.single lw 1
  have hac_eq : a + c =
      (Finsupp.single lu1 1 + Finsupp.single lw 1) +
        (Finsupp.single lu2 1 + Finsupp.single lu3 1) := by
    dsimp [a, c]; abel
  have hm1 : M 3 (a + c)
      ((Finsupp.single lu1p 1 + Finsupp.single lw1 1) +
        (Finsupp.single lu2 1 + Finsupp.single lu3 1)) := by
    rw [hac_eq]
    exact (M 3).add hs1 ((M 3).refl _)
  have hmid1 :
      (Finsupp.single lu1p 1 + Finsupp.single lw1 1) +
        (Finsupp.single lu2 1 + Finsupp.single lu3 1) =
      (Finsupp.single lu2 1 + Finsupp.single lw1 1) +
        (Finsupp.single lu1p 1 + Finsupp.single lu3 1) := by abel
  have hm2 : M 3
      ((Finsupp.single lu1p 1 + Finsupp.single lw1 1) +
        (Finsupp.single lu2 1 + Finsupp.single lu3 1))
      ((Finsupp.single lu2p 1 + Finsupp.single lw2 1) +
        (Finsupp.single lu1p 1 + Finsupp.single lu3 1)) := by
    rw [hmid1]
    exact (M 3).add hs2 ((M 3).refl _)
  have hmid2 :
      (Finsupp.single lu2p 1 + Finsupp.single lw2 1) +
        (Finsupp.single lu1p 1 + Finsupp.single lu3 1) =
      (Finsupp.single lu3 1 + Finsupp.single lw2 1) +
        (Finsupp.single lu1p 1 + Finsupp.single lu2p 1) := by abel
  have hbc_eq :
      (Finsupp.single lu3p 1 + Finsupp.single lw 1) +
        (Finsupp.single lu1p 1 + Finsupp.single lu2p 1) = b + c := by
    dsimp [b, c]; abel
  have hm3 : M 3
      ((Finsupp.single lu2p 1 + Finsupp.single lw2 1) +
        (Finsupp.single lu1p 1 + Finsupp.single lu3 1))
      (b + c) := by
    rw [hmid2, ← hbc_eq]
    exact (M 3).add hs3 ((M 3).refl _)
  have hab : M 3 a b := hcancel a b c ((M 3).trans hm1 ((M 3).trans hm2 hm3))
  have hR : orthoCon a b := M3_le_orthoCon hab
  rcases hR with heq | ⟨ha_ortho, _⟩
  · have hb_pos : 0 < b lu1p := by
      dsimp [b]
      simp
    have ha_zero : a lu1p = 0 := by
      have hne1 : lu1p ≠ lu1 := mkLine_ne_of_not_collinear fun t ht => by
        have h2 := congrArg (fun v : E 3 => v 2) ht
        simp [vec] at h2
      have hne2 : lu1p ≠ lu2 := mkLine_ne_of_not_collinear fun t ht => by
        have h1 := congrArg (fun v : E 3 => v 1) ht
        have h0 := congrArg (fun v : E 3 => v 0) ht
        simp [vec] at h0 h1
        linarith
      have hne3 : lu1p ≠ lu3 := mkLine_ne_of_not_collinear fun t ht => by
        have h1 := congrArg (fun v : E 3 => v 1) ht
        have h0 := congrArg (fun v : E 3 => v 0) ht
        simp [vec] at h0 h1
        linarith
      dsimp [a]
      simp [hne1.symm, hne2.symm, hne3.symm]
    rw [heq] at ha_zero
    omega
  · rcases ha_ortho with ⟨l₁, hl₁, l₂, hl₂, hortho⟩
    have mem_a : ∀ l ∈ a.support, l = lu1 ∨ l = lu2 ∨ l = lu3 := by
      intro l hl
      rw [Finsupp.mem_support_iff] at hl
      by_contra h
      push Not at h
      rcases h with ⟨h1, h2, h3⟩
      apply hl
      dsimp [a]
      simp [Ne.symm h1, Ne.symm h2, Ne.symm h3]
    rcases mem_a l₁ hl₁ with rfl | rfl | rfl <;> rcases mem_a l₂ hl₂ with rfl | rfl | rfl
    · have := inner_eq_zero_of_mkLine_ortho hortho; rw [inner_vec] at this; norm_num at this
    · have := inner_eq_zero_of_mkLine_ortho hortho; rw [inner_vec] at this; norm_num at this
    · have := inner_eq_zero_of_mkLine_ortho hortho; rw [inner_vec] at this; norm_num at this
    · have := inner_eq_zero_of_mkLine_ortho hortho; rw [inner_vec] at this; norm_num at this
    · have := inner_eq_zero_of_mkLine_ortho hortho; rw [inner_vec] at this; norm_num at this
    · have := inner_eq_zero_of_mkLine_ortho hortho; rw [inner_vec] at this; norm_num at this
    · have := inner_eq_zero_of_mkLine_ortho hortho; rw [inner_vec] at this; norm_num at this
    · have := inner_eq_zero_of_mkLine_ortho hortho; rw [inner_vec] at this; norm_num at this
    · have := inner_eq_zero_of_mkLine_ortho hortho; rw [inner_vec] at this; norm_num at this

end OMA.P_mo_480118

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480118.main) :=
  OMA.P_mo_480118.disproof
