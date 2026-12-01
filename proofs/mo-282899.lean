import OMAStatements.S_mo_282899
import Mathlib

open OMA.S_mo_282899 Metric Set

namespace OMA.P_mo_282899

private lemma dist_le_radius {n : ℕ} {S : Set (Space n)} (hK : IsCompact S)
    {c x : Space n} (hx : x ∈ S) : dist x c ≤ radius S c := by
  have hbdd : BddAbove ((fun y ↦ dist y c) '' S) :=
    (hK.image (continuous_id.dist continuous_const)).bddAbove
  exact le_csSup hbdd ⟨x, hx, rfl⟩

private lemma exists_attains_radius {n : ℕ} {S : Set (Space n)} (hK : IsCompact S)
    (hS : S.Nonempty) (c : Space n) :
    ∃ x ∈ S, radius S c = dist x c ∧ ∀ R, S ⊆ closedBall c R ↔ radius S c ≤ R := by
  obtain ⟨x, hxS, hxmax⟩ := hK.exists_isMaxOn hS (continuous_id.dist continuous_const).continuousOn
  have hgreatest : IsGreatest ((fun y ↦ dist y c) '' S) (dist x c) := by
    refine ⟨⟨x, hxS, rfl⟩, ?_⟩
    rintro _ ⟨y, hyS, rfl⟩
    exact hxmax hyS
  have hrad : radius S c = dist x c := hgreatest.csSup_eq
  refine ⟨x, hxS, hrad, fun R => ?_⟩
  constructor
  · intro hsub
    rw [hrad]
    exact mem_closedBall.mp (hsub hxS)
  · intro hR y hyS
    exact mem_closedBall.mpr ((hxmax hyS).trans (by dsimp; rw [← hrad]; exact hR))

private lemma radius_nonneg {n : ℕ} {S : Set (Space n)} (hK : IsCompact S)
    (hS : S.Nonempty) (c : Space n) : 0 ≤ radius S c := by
  obtain ⟨x, _, hrad, _⟩ := exists_attains_radius hK hS c
  rw [hrad]
  exact dist_nonneg

private lemma radius_lipschitz {n : ℕ} {S : Set (Space n)} (hK : IsCompact S)
    (hS : S.Nonempty) : LipschitzWith 1 (radius S) := by
  have hstep : ∀ a b : Space n, radius S a ≤ radius S b + dist a b := by
    intro a b
    obtain ⟨x, hxS, hrad, _⟩ := exists_attains_radius hK hS a
    rw [hrad]
    have h1 : dist x a ≤ dist x b + dist b a := dist_triangle x b a
    have h2 : dist x b ≤ radius S b := dist_le_radius hK hxS
    rw [dist_comm b a] at h1
    linarith
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have hba := hstep b a
  rw [dist_comm b a] at hba
  exact abs_sub_le_iff.mpr ⟨by linarith [hstep a b], by linarith⟩

private lemma exists_unique_center {n : ℕ} {S : Set (Space n)} (hK : IsCompact S)
    (hS : S.Nonempty) : ∃! c, radius S c = sInf (range (radius S)) := by
  have hbdd : BddBelow (range (radius S)) :=
    ⟨0, by rintro _ ⟨c, rfl⟩; exact radius_nonneg hK hS c⟩
  obtain ⟨x₀, hx₀S⟩ := hS
  set R₀ := radius S x₀
  have hR₀_nonneg : 0 ≤ R₀ := radius_nonneg hK ⟨x₀, hx₀S⟩ x₀
  have hball_ne : (closedBall x₀ R₀).Nonempty := ⟨x₀, mem_closedBall_self hR₀_nonneg⟩
  have hcont : Continuous (radius S) := (radius_lipschitz hK ⟨x₀, hx₀S⟩).continuous
  obtain ⟨c₀, hc₀K, hc₀min⟩ :=
    (isCompact_closedBall x₀ R₀).exists_isMinOn hball_ne hcont.continuousOn
  have hc₀_global : ∀ c : Space n, radius S c₀ ≤ radius S c := by
    intro c
    by_cases hcK : c ∈ closedBall x₀ R₀
    · exact hc₀min hcK
    · have hlt : R₀ < dist c x₀ := not_le.mp (by simpa [mem_closedBall] using hcK)
      have hle1 : radius S c₀ ≤ R₀ := hc₀min (mem_closedBall_self hR₀_nonneg)
      have hle2 : dist x₀ c ≤ radius S c := dist_le_radius hK hx₀S
      rw [dist_comm c x₀] at hlt
      linarith
  have hleast : IsLeast (range (radius S)) (radius S c₀) :=
    ⟨⟨c₀, rfl⟩, by rintro _ ⟨c, rfl⟩; exact hc₀_global c⟩
  have hc₀_eq : radius S c₀ = sInf (range (radius S)) := hleast.csInf_eq.symm
  refine ⟨c₀, hc₀_eq, fun c₁ hc₁ => ?_⟩
  by_contra hne
  set R := sInf (range (radius S))
  have hR_nonneg : 0 ≤ R := hc₀_eq ▸ radius_nonneg hK ⟨x₀, hx₀S⟩ c₀
  let m : Space n := (1 / 2 : ℝ) • (c₁ + c₀)
  obtain ⟨x, hxS, hrad_m, _⟩ := exists_attains_radius hK ⟨x₀, hx₀S⟩ m
  have hdx1 : ‖x - c₁‖ ≤ R := by
    rw [← dist_eq_norm, ← hc₁]
    exact dist_le_radius hK hxS
  have hdx0 : ‖x - c₀‖ ≤ R := by
    rw [← dist_eq_norm, ← hc₀_eq]
    exact dist_le_radius hK hxS
  have hsum : (x - c₁) + (x - c₀) = (2 : ℝ) • (x - m) := by
    dsimp [m]
    module
  have hdiff : (x - c₁) - (x - c₀) = c₀ - c₁ := by abel
  have hpara : ‖(x - c₁) + (x - c₀)‖ ^ 2 + ‖(x - c₁) - (x - c₀)‖ ^ 2 =
      2 * ‖x - c₁‖ ^ 2 + 2 * ‖x - c₀‖ ^ 2 := by
    have h1 := norm_add_sq_real (x - c₁) (x - c₀)
    have h2 := norm_sub_sq_real (x - c₁) (x - c₀)
    linarith
  rw [hsum, hdiff, norm_smul, Real.norm_ofNat] at hpara
  have hpos : 0 < ‖c₀ - c₁‖ ^ 2 := by
    have hnz : c₀ - c₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    exact sq_pos_of_pos (norm_pos_iff.mpr hnz)
  have hsq1 : ‖x - c₁‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg (x - c₁)]) hdx1
  have hsq0 : ‖x - c₀‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg (x - c₀)]) hdx0
  have hxm_sq : ‖x - m‖ ^ 2 < R ^ 2 := by nlinarith
  have hxm_lt : ‖x - m‖ < R := by nlinarith [norm_nonneg (x - m)]
  have hrad_lt : radius S m < R := by
    rw [hrad_m, dist_eq_norm]
    exact hxm_lt
  have hR_le : R ≤ radius S m := csInf_le hbdd ⟨m, rfl⟩
  linarith

theorem solution : type_of% @OMA.S_mo_282899.main := by
  intro n ι _ u r
  dsimp only
  intro hS
  set S := ⋂ i, closedBall (u i) (r i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hK : IsCompact S :=
    (isCompact_closedBall (u i₀) (r i₀)).of_isClosed_subset
      (isClosed_iInter fun i => isClosed_closedBall)
      (iInter_subset (fun i => closedBall (u i) (r i)) i₀)
  exact ⟨exists_attains_radius hK hS, radius_lipschitz hK hS, exists_unique_center hK hS⟩

end OMA.P_mo_282899

theorem OMA.solution : type_of% @OMA.S_mo_282899.main :=
  OMA.P_mo_282899.solution
