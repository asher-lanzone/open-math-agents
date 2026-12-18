import OMAReductions.R_mo_415442_R1
import Mathlib

namespace OMA.P_mo_415442_H1

open OMA.S_mo_415442

private def gen {n : ℕ} (i : Generator n) : BraidGroup n :=
  PresentedGroup.of i

private lemma gen_comm {n : ℕ} {i j : Generator n} (h : i.val + 2 ≤ j.val) :
    gen i * gen j = gen j * gen i := by
  have hmem : FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹ ∈
      artinRelators n := ⟨i, j, Or.inl ⟨h, rfl⟩⟩
  have h1 : PresentedGroup.mk (rels := artinRelators n)
      (FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  simp only [map_mul, map_inv] at h1
  exact mul_inv_eq_one.mp h1

private lemma gen_braid {n : ℕ} {i j : Generator n} (h : i.val + 1 = j.val) :
    gen i * gen j * gen i = gen j * gen i * gen j := by
  have hmem : FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ ∈ artinRelators n :=
    ⟨i, j, Or.inr ⟨h, rfl⟩⟩
  have h1 : PresentedGroup.mk (rels := artinRelators n)
      (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  simp only [map_mul, map_inv] at h1
  exact mul_inv_eq_one.mp h1

private def liftBraid {n : ℕ} {G : Type*} [Group G] (f : Generator n → G)
    (hcomm : ∀ i j : Generator n, i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hbraid : ∀ i j : Generator n, i.val + 1 = j.val → f i * f j * f i = f j * f i * f j) :
    BraidGroup n →* G :=
  PresentedGroup.toGroup (rels := artinRelators n) (f := f) (by
    rintro w ⟨i, j, ⟨hij, rfl⟩ | ⟨hij, rfl⟩⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [hcomm i j hij, mul_inv_cancel]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [hbraid i j hij, mul_inv_cancel])

private lemma liftBraid_gen {n : ℕ} {G : Type*} [Group G] (f : Generator n → G)
    (hcomm : ∀ i j : Generator n, i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hbraid : ∀ i j : Generator n, i.val + 1 = j.val → f i * f j * f i = f j * f i * f j)
    (i : Generator n) : liftBraid f hcomm hbraid (gen i) = f i := by
  change PresentedGroup.toGroup _ (PresentedGroup.of i) = f i
  simp [PresentedGroup.toGroup.of]

private def stepIncl (m : ℕ) : BraidGroup m →* BraidGroup (m + 1) :=
  liftBraid (fun i => gen ⟨i.val, by omega⟩)
    (fun i j hij => gen_comm (by dsimp; omega))
    (fun i j hij => gen_braid (by dsimp; omega))

private lemma stepIncl_gen (m : ℕ) (i : Generator m) :
    stepIncl m (gen i) = gen ⟨i.val, by omega⟩ :=
  liftBraid_gen _ _ _ i

private def forgetFwd {m : ℕ} (i : Generator (m + 1)) :
    Fin (m + 1) × BraidGroup m → Fin (m + 1) × BraidGroup m :=
  fun ⟨p, b⟩ =>
    if h1 : p.val < i.val then
      (p, gen ⟨i.val - 1, by omega⟩ * b)
    else if h2 : p.val = i.val then
      (⟨i.val + 1, by omega⟩, b)
    else if h3 : p.val = i.val + 1 then
      (⟨i.val, by omega⟩, b)
    else
      (p, gen ⟨i.val, by omega⟩ * b)

private def forgetInv {m : ℕ} (i : Generator (m + 1)) :
    Fin (m + 1) × BraidGroup m → Fin (m + 1) × BraidGroup m :=
  fun ⟨p, b⟩ =>
    if h1 : p.val < i.val then
      (p, (gen ⟨i.val - 1, by omega⟩)⁻¹ * b)
    else if h2 : p.val = i.val then
      (⟨i.val + 1, by omega⟩, b)
    else if h3 : p.val = i.val + 1 then
      (⟨i.val, by omega⟩, b)
    else
      (p, (gen ⟨i.val, by omega⟩)⁻¹ * b)

private def forgetPerm {m : ℕ} (i : Generator (m + 1)) :
    Equiv.Perm (Fin (m + 1) × BraidGroup m) where
  toFun := forgetFwd i
  invFun := forgetInv i
  left_inv := by
    rintro ⟨p, b⟩
    dsimp only [forgetFwd, forgetInv]
    by_cases h1 : p.val < i.val
    · rw [dif_pos h1, dif_pos h1, inv_mul_cancel_left]
    · rw [dif_neg h1]
      by_cases h2 : p.val = i.val
      · rw [dif_pos h2]
        have ha : ¬ i.val + 1 < i.val := by omega
        have hb : ¬ i.val + 1 = i.val := by omega
        have hc : i.val + 1 = i.val + 1 := rfl
        dsimp only
        rw [dif_neg ha, dif_neg hb, dif_pos hc]
        exact Prod.ext (Fin.ext h2.symm) rfl
      · rw [dif_neg h2]
        by_cases h3 : p.val = i.val + 1
        · rw [dif_pos h3]
          have ha : ¬ i.val < i.val := by omega
          have hb : i.val = i.val := rfl
          dsimp only
          rw [dif_neg ha, dif_pos hb]
          exact Prod.ext (Fin.ext h3.symm) rfl
        · rw [dif_neg h3, dif_neg h1, dif_neg h2, dif_neg h3, inv_mul_cancel_left]
  right_inv := by
    rintro ⟨p, b⟩
    dsimp only [forgetFwd, forgetInv]
    by_cases h1 : p.val < i.val
    · rw [dif_pos h1, dif_pos h1, mul_inv_cancel_left]
    · rw [dif_neg h1]
      by_cases h2 : p.val = i.val
      · rw [dif_pos h2]
        have ha : ¬ i.val + 1 < i.val := by omega
        have hb : ¬ i.val + 1 = i.val := by omega
        have hc : i.val + 1 = i.val + 1 := rfl
        dsimp only
        rw [dif_neg ha, dif_neg hb, dif_pos hc]
        exact Prod.ext (Fin.ext h2.symm) rfl
      · rw [dif_neg h2]
        by_cases h3 : p.val = i.val + 1
        · rw [dif_pos h3]
          have ha : ¬ i.val < i.val := by omega
          have hb : i.val = i.val := rfl
          dsimp only
          rw [dif_neg ha, dif_pos hb]
          exact Prod.ext (Fin.ext h3.symm) rfl
        · rw [dif_neg h3, dif_neg h1, dif_neg h2, dif_neg h3, mul_inv_cancel_left]

private lemma forgetPerm_comm {m : ℕ} (i j : Generator (m + 1)) (hij : i.val + 2 ≤ j.val) :
    forgetPerm i * forgetPerm j = forgetPerm j * forgetPerm i := by
  apply Equiv.ext
  rintro ⟨p, b⟩
  change forgetFwd i (forgetFwd j (p, b)) = forgetFwd j (forgetFwd i (p, b))
  dsimp only [forgetFwd]
  by_cases h1 : p.val < i.val
  · have hj1 : p.val < j.val := by omega
    rw [dif_pos hj1, dif_pos h1, dif_pos h1, dif_pos hj1]
    dsimp only
    refine Prod.ext rfl ?_
    rw [← mul_assoc, ← mul_assoc, gen_comm (by show i.val - 1 + 2 ≤ j.val - 1; omega)]
  · by_cases h2 : p.val = i.val
    · have hj1 : p.val < j.val := by omega
      have hj1' : i.val + 1 < j.val := by omega
      rw [dif_pos hj1, dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
      dsimp only
      rw [dif_pos hj1']
    · by_cases h3 : p.val = i.val + 1
      · have hj1 : p.val < j.val := by omega
        have hj1' : i.val < j.val := by omega
        rw [dif_pos hj1, dif_neg h1, dif_neg h2, dif_pos h3, dif_neg h1, dif_neg h2, dif_pos h3]
        dsimp only
        rw [dif_pos hj1']
      · by_cases h4 : p.val < j.val
        · rw [dif_pos h4, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h1, dif_neg h2, dif_neg h3,
            dif_pos h4]
          dsimp only
          refine Prod.ext rfl ?_
          rw [← mul_assoc, ← mul_assoc, gen_comm (by show i.val + 2 ≤ j.val - 1; omega)]
        · by_cases h5 : p.val = j.val
          · have hi1 : ¬ j.val + 1 < i.val := by omega
            have hi2 : ¬ j.val + 1 = i.val := by omega
            have hi3 : ¬ j.val + 1 = i.val + 1 := by omega
            rw [dif_neg h4, dif_pos h5, dif_neg h1, dif_neg h2, dif_neg h3]
            dsimp only
            rw [dif_neg hi1, dif_neg hi2, dif_neg hi3, dif_neg h4, dif_pos h5]
          · by_cases h6 : p.val = j.val + 1
            · have hi1 : ¬ j.val < i.val := by omega
              have hi2 : ¬ j.val = i.val := by omega
              have hi3 : ¬ j.val = i.val + 1 := by omega
              rw [dif_neg h4, dif_neg h5, dif_pos h6, dif_neg h1, dif_neg h2, dif_neg h3]
              dsimp only
              rw [dif_neg hi1, dif_neg hi2, dif_neg hi3, dif_neg h4, dif_neg h5, dif_pos h6]
            · rw [dif_neg h4, dif_neg h5, dif_neg h6, dif_neg h1, dif_neg h2, dif_neg h3,
                dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h6]
              dsimp only
              refine Prod.ext rfl ?_
              rw [← mul_assoc, ← mul_assoc, gen_comm (by show i.val + 2 ≤ j.val; omega)]

private lemma forgetPerm_braid {m : ℕ} (i j : Generator (m + 1)) (hij : i.val + 1 = j.val) :
    forgetPerm i * forgetPerm j * forgetPerm i = forgetPerm j * forgetPerm i * forgetPerm j := by
  apply Equiv.ext
  rintro ⟨p, b⟩
  change forgetFwd i (forgetFwd j (forgetFwd i (p, b))) =
    forgetFwd j (forgetFwd i (forgetFwd j (p, b)))
  dsimp only [forgetFwd]
  by_cases h1 : p.val < i.val
  · have hj1 : p.val < j.val := by omega
    rw [dif_pos h1, dif_pos hj1, dif_pos h1, dif_pos hj1, dif_pos h1, dif_pos hj1]
    dsimp only
    refine Prod.ext rfl ?_
    have hbr := gen_braid (n := m) (i := ⟨i.val - 1, by omega⟩) (j := ⟨j.val - 1, by omega⟩) (by dsimp; omega)
    simp only [← mul_assoc, hbr]
  · by_cases h2 : p.val = i.val
    · have hj1 : p.val < j.val := by omega
      have h_i1_lt_j : ¬ i.val + 1 < j.val := by omega
      have h_i1_eq_j : i.val + 1 = j.val := hij
      have h_j1_lt_i : ¬ j.val + 1 < i.val := by omega
      have h_j1_eq_i : ¬ j.val + 1 = i.val := by omega
      have h_j1_eq_i1 : ¬ j.val + 1 = i.val + 1 := by omega
      rw [dif_neg h1, dif_pos h2, dif_pos hj1]
      dsimp only
      rw [dif_neg h_i1_lt_j, dif_pos h_i1_eq_j, dif_neg h1, dif_pos h2]
      dsimp only
      rw [dif_neg h_j1_lt_i, dif_neg h_j1_eq_i, dif_neg h_j1_eq_i1,
        dif_neg h_i1_lt_j, dif_pos h_i1_eq_j]
      refine Prod.ext rfl ?_
      have heq : (⟨j.val - 1, by omega⟩ : Generator m) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]
    · by_cases h3 : p.val = i.val + 1
      · have hj1 : ¬ p.val < j.val := by omega
        have hj2 : p.val = j.val := by omega
        have h_i_lt_j : i.val < j.val := by omega
        have h_i_lt_i : ¬ i.val < i.val := by omega
        have h_j1_lt_i : ¬ j.val + 1 < i.val := by omega
        have h_j1_eq_i : ¬ j.val + 1 = i.val := by omega
        have h_j1_eq_i1 : ¬ j.val + 1 = i.val + 1 := by omega
        have h_j1_lt_j : ¬ j.val + 1 < j.val := by omega
        have h_j1_eq_j : ¬ j.val + 1 = j.val := by omega
        rw [dif_neg h1, dif_neg h2, dif_pos h3, dif_neg hj1, dif_pos hj2]
        dsimp only
        rw [dif_pos h_i_lt_j, dif_neg h_j1_lt_i, dif_neg h_j1_eq_i, dif_neg h_j1_eq_i1]
        dsimp only
        rw [dif_neg h_i_lt_i, dif_pos rfl, dif_neg h_j1_lt_j, dif_neg h_j1_eq_j, dif_pos rfl]
        refine Prod.ext (Fin.ext (by dsimp; omega)) ?_
        have heq : (⟨j.val - 1, by omega⟩ : Generator m) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]
      · by_cases h4 : p.val = j.val + 1
        · have hj1 : ¬ p.val < j.val := by omega
          have hj2 : ¬ p.val = j.val := by omega
          have h_j_lt_i : ¬ j.val < i.val := by omega
          have h_j_eq_i : ¬ j.val = i.val := by omega
          have h_j_eq_i1 : j.val = i.val + 1 := hij.symm
          have h_i_lt_j : i.val < j.val := by omega
          rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg hj1, dif_neg hj2, dif_pos h4]
          dsimp only
          rw [dif_neg hj1, dif_neg hj2, dif_pos h4, dif_neg h_j_lt_i, dif_neg h_j_eq_i, dif_pos h_j_eq_i1]
          dsimp only
          rw [dif_neg h_j_lt_i, dif_neg h_j_eq_i, dif_pos h_j_eq_i1, dif_pos h_i_lt_j]
          dsimp only
          refine Prod.ext rfl ?_
          have heq : (⟨j.val - 1, by omega⟩ : Generator m) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]
        · have hj1 : ¬ p.val < j.val := by omega
          have hj2 : ¬ p.val = j.val := by omega
          rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg hj1, dif_neg hj2, dif_neg h4,
            dif_neg hj1, dif_neg hj2, dif_neg h4, dif_neg h1, dif_neg h2, dif_neg h3,
            dif_neg h1, dif_neg h2, dif_neg h3, dif_neg hj1, dif_neg hj2, dif_neg h4]
          dsimp only
          refine Prod.ext rfl ?_
          have hbr := gen_braid (n := m) (i := ⟨i.val, by omega⟩) (j := ⟨j.val, by omega⟩) (by dsimp; omega)
          simp only [← mul_assoc, hbr]

private def forgetAction (m : ℕ) :
    BraidGroup (m + 1) →* Equiv.Perm (Fin (m + 1) × BraidGroup m) :=
  liftBraid forgetPerm forgetPerm_comm forgetPerm_braid

private lemma forgetAction_gen (m : ℕ) (i : Generator (m + 1)) :
    forgetAction m (gen i) = forgetPerm i :=
  liftBraid_gen _ _ _ i

private def mkBraid {n : ℕ} (u : FreeGroup (Generator n)) : BraidGroup n :=
  QuotientGroup.mk u

private lemma mkBraid_mul {n : ℕ} (u v : FreeGroup (Generator n)) :
    mkBraid (u * v) = mkBraid u * mkBraid v := rfl

private lemma braid_induction {n : ℕ} {P : BraidGroup n → Prop}
    (h1 : P 1)
    (hof : ∀ i : Generator n, P (gen i))
    (hinv : ∀ i : Generator n, P (gen i)⁻¹)
    (hmul : ∀ x y : BraidGroup n, P x → P y → P (x * y))
    (w : BraidGroup n) : P w := by
  obtain ⟨u, rfl⟩ : ∃ u : FreeGroup (Generator n), mkBraid u = w :=
    QuotientGroup.induction_on w (fun u => ⟨u, rfl⟩)
  induction u using FreeGroup.induction_on with
  | C1 => exact h1
  | of i => exact hof i
  | inv_of i => exact hinv i
  | mul u v ihu ihv =>
    rw [mkBraid_mul]
    exact hmul (mkBraid u) (mkBraid v) ihu ihv

private lemma forgetAction_stepIncl (m : ℕ) (w : BraidGroup m) :
    forgetAction m (stepIncl m w) (Fin.last m, 1) = (Fin.last m, w) := by
  have hgen : ∀ x : BraidGroup m, ∀ b : BraidGroup m,
      forgetAction m (stepIncl m x) (Fin.last m, b) = (Fin.last m, x * b) := by
    intro x
    refine braid_induction (P := fun x => ∀ b : BraidGroup m,
        forgetAction m (stepIncl m x) (Fin.last m, b) = (Fin.last m, x * b)) ?_ ?_ ?_ ?_ x
    · intro b
      rw [map_one, map_one, Equiv.Perm.one_apply, one_mul]
    · intro i b
      rw [stepIncl_gen, forgetAction_gen]
      change forgetFwd ⟨i.val, _⟩ (Fin.last m, b) = (Fin.last m, gen i * b)
      dsimp only [forgetFwd]
      have h1 : ¬ (Fin.last m).val < i.val := by simp; omega
      have h2 : ¬ (Fin.last m).val = i.val := by simp; omega
      have h3 : ¬ (Fin.last m).val = i.val + 1 := by simp; omega
      rw [dif_neg h1, dif_neg h2, dif_neg h3]
    · intro i b
      rw [map_inv, map_inv, stepIncl_gen, forgetAction_gen]
      change forgetInv ⟨i.val, _⟩ (Fin.last m, b) = (Fin.last m, (gen i)⁻¹ * b)
      dsimp only [forgetInv]
      have h1 : ¬ (Fin.last m).val < i.val := by simp; omega
      have h2 : ¬ (Fin.last m).val = i.val := by simp; omega
      have h3 : ¬ (Fin.last m).val = i.val + 1 := by simp; omega
      rw [dif_neg h1, dif_neg h2, dif_neg h3]
    · intro u v ihu ihv b
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, ihv, ihu, mul_assoc]
  simpa using hgen w 1

private lemma stepIncl_injective (m : ℕ) : Function.Injective (stepIncl m) := by
  intro w₁ w₂ h
  have h1 := congrArg (fun g => (forgetAction m g (Fin.last m, 1)).2) h
  rw [forgetAction_stepIncl, forgetAction_stepIncl] at h1
  exact h1

private def incl {k m : ℕ} (hkm : k ≤ m) : BraidGroup k →* BraidGroup m :=
  liftBraid (fun i => gen ⟨i.val, by omega⟩)
    (fun i j hij => gen_comm (by dsimp; omega))
    (fun i j hij => gen_braid (by dsimp; omega))

private lemma incl_gen {k m : ℕ} (hkm : k ≤ m) (i : Generator k) :
    incl hkm (gen i) = gen ⟨i.val, by omega⟩ :=
  liftBraid_gen _ _ _ i

private lemma braid_hom_ext {k : ℕ} {G : Type*} [Group G]
    {f g : BraidGroup k →* G} (h : ∀ i : Generator k, f (gen i) = g (gen i)) : f = g := by
  ext i
  exact h i

private lemma incl_injective {k m : ℕ} (hkm : k ≤ m) : Function.Injective (incl hkm) := by
  induction m, hkm using Nat.le_induction with
  | base =>
    have hid : incl (le_refl k) = MonoidHom.id (BraidGroup k) :=
      braid_hom_ext fun i => incl_gen (le_refl k) i
    rw [hid]
    exact Function.injective_id
  | succ m hkm ih =>
    have hcomp : incl (Nat.le_succ_of_le hkm) = (stepIncl m).comp (incl hkm) :=
      braid_hom_ext fun i => by
        change incl (Nat.le_succ_of_le hkm) (gen i) = stepIncl m (incl hkm (gen i))
        rw [incl_gen, incl_gen, stepIncl_gen]
    rw [hcomp]
    exact (stepIncl_injective m).comp ih

private lemma gen_mul_inv_mem_commutator {n : ℕ} (i j : Generator n) :
    gen i * (gen j)⁻¹ ∈ commutator (BraidGroup n) := by
  have hadj : ∀ (a : ℕ) (ha : a + 1 < n - 1),
      gen (⟨a, by omega⟩ : Generator n) * (gen ⟨a + 1, ha⟩)⁻¹ ∈ commutator (BraidGroup n) := by
    intro a ha
    let s : BraidGroup n := gen ⟨a, by omega⟩
    let t : BraidGroup n := gen ⟨a + 1, ha⟩
    have hbr : s * t * s = t * s * t := gen_braid rfl
    have hcomm_eq : s * t⁻¹ = (s * t)⁻¹ * t * (s * t) * t⁻¹ := by
      have h1 : (s * t)⁻¹ * t * (s * t) = s := by
        calc (s * t)⁻¹ * t * (s * t)
            = (s * t)⁻¹ * (t * s * t) := by group
          _ = (s * t)⁻¹ * (s * t * s) := by rw [← hbr]
          _ = s := by group
      rw [h1]
    have hmem := Subgroup.commutator_mem_commutator
      (Subgroup.mem_top (G := BraidGroup n) (s * t)⁻¹)
      (Subgroup.mem_top (G := BraidGroup n) t)
    rw [commutatorElement_def, inv_inv, ← hcomm_eq] at hmem
    exact hmem
  have hle : ∀ (a b : ℕ) (ha : a < n - 1) (hb : b < n - 1), a ≤ b →
      gen (⟨a, ha⟩ : Generator n) * (gen ⟨b, hb⟩)⁻¹ ∈ commutator (BraidGroup n) := by
    intro a b ha hb hab
    induction b, hab using Nat.le_induction with
    | base =>
      rw [mul_inv_cancel]
      exact (commutator (BraidGroup n)).one_mem
    | succ b hab ih =>
      have h1 := ih (by omega)
      have h2 := hadj b hb
      have hprod := (commutator (BraidGroup n)).mul_mem h1 h2
      have heq : gen (⟨a, ha⟩ : Generator n) * (gen ⟨b, by omega⟩)⁻¹ *
          (gen ⟨b, by omega⟩ * (gen ⟨b + 1, hb⟩)⁻¹) =
          gen (⟨a, ha⟩ : Generator n) * (gen ⟨b + 1, hb⟩)⁻¹ := by group
      rwa [heq] at hprod
  rcases le_total i.val j.val with hij | hji
  · exact hle i.val j.val i.isLt j.isLt hij
  · have h := hle j.val i.val j.isLt i.isLt hji
    have hinv := (commutator (BraidGroup n)).inv_mem h
    simpa [mul_inv_rev] using hinv

private def gorinLinRaw {k n : ℕ} (hkn : k + 2 ≤ n) : BraidGroup k →* BraidGroup n :=
  let lastGen : Generator n := ⟨n - 2, by omega⟩
  liftBraid (fun i => gen ⟨i.val, by omega⟩ * (gen lastGen)⁻¹)
    (fun i j hij => by
      have hi : (⟨i.val, by omega⟩ : Generator n).val + 2 ≤ lastGen.val := by dsimp [lastGen]; omega
      have hj : (⟨j.val, by omega⟩ : Generator n).val + 2 ≤ lastGen.val := by dsimp [lastGen]; omega
      have hci : gen (⟨i.val, by omega⟩ : Generator n) * (gen lastGen)⁻¹ =
          (gen lastGen)⁻¹ * gen ⟨i.val, by omega⟩ := by
        have := gen_comm hi
        calc gen ⟨i.val, by omega⟩ * (gen lastGen)⁻¹
            = (gen lastGen)⁻¹ * (gen lastGen * gen ⟨i.val, by omega⟩) * (gen lastGen)⁻¹ := by group
          _ = (gen lastGen)⁻¹ * (gen ⟨i.val, by omega⟩ * gen lastGen) * (gen lastGen)⁻¹ := by rw [this]
          _ = (gen lastGen)⁻¹ * gen ⟨i.val, by omega⟩ := by group
      have hcj : gen (⟨j.val, by omega⟩ : Generator n) * (gen lastGen)⁻¹ =
          (gen lastGen)⁻¹ * gen ⟨j.val, by omega⟩ := by
        have := gen_comm hj
        calc gen ⟨j.val, by omega⟩ * (gen lastGen)⁻¹
            = (gen lastGen)⁻¹ * (gen lastGen * gen ⟨j.val, by omega⟩) * (gen lastGen)⁻¹ := by group
          _ = (gen lastGen)⁻¹ * (gen ⟨j.val, by omega⟩ * gen lastGen) * (gen lastGen)⁻¹ := by rw [this]
          _ = (gen lastGen)⁻¹ * gen ⟨j.val, by omega⟩ := by group
      have hcij : gen (⟨i.val, by omega⟩ : Generator n) * gen ⟨j.val, by omega⟩ =
          gen ⟨j.val, by omega⟩ * gen ⟨i.val, by omega⟩ := gen_comm (by dsimp; omega)
      calc gen ⟨i.val, by omega⟩ * (gen lastGen)⁻¹ * (gen ⟨j.val, by omega⟩ * (gen lastGen)⁻¹)
          = gen ⟨i.val, by omega⟩ * ((gen lastGen)⁻¹ * gen ⟨j.val, by omega⟩) * (gen lastGen)⁻¹ := by group
        _ = gen ⟨i.val, by omega⟩ * (gen ⟨j.val, by omega⟩ * (gen lastGen)⁻¹) * (gen lastGen)⁻¹ := by rw [← hcj]
        _ = (gen ⟨i.val, by omega⟩ * gen ⟨j.val, by omega⟩) * ((gen lastGen)⁻¹ * (gen lastGen)⁻¹) := by group
        _ = (gen ⟨j.val, by omega⟩ * gen ⟨i.val, by omega⟩) * ((gen lastGen)⁻¹ * (gen lastGen)⁻¹) := by rw [hcij]
        _ = gen ⟨j.val, by omega⟩ * (gen ⟨i.val, by omega⟩ * (gen lastGen)⁻¹) * (gen lastGen)⁻¹ := by group
        _ = gen ⟨j.val, by omega⟩ * ((gen lastGen)⁻¹ * gen ⟨i.val, by omega⟩) * (gen lastGen)⁻¹ := by rw [hci]
        _ = gen ⟨j.val, by omega⟩ * (gen lastGen)⁻¹ * (gen ⟨i.val, by omega⟩ * (gen lastGen)⁻¹) := by group)
    (fun i j hij => by
      have hi : (⟨i.val, by omega⟩ : Generator n).val + 2 ≤ lastGen.val := by dsimp [lastGen]; omega
      have hj : (⟨j.val, by omega⟩ : Generator n).val + 2 ≤ lastGen.val := by dsimp [lastGen]; omega
      have hci : gen (⟨i.val, by omega⟩ : Generator n) * (gen lastGen)⁻¹ =
          (gen lastGen)⁻¹ * gen ⟨i.val, by omega⟩ := by
        have := gen_comm hi
        calc gen ⟨i.val, by omega⟩ * (gen lastGen)⁻¹
            = (gen lastGen)⁻¹ * (gen lastGen * gen ⟨i.val, by omega⟩) * (gen lastGen)⁻¹ := by group
          _ = (gen lastGen)⁻¹ * (gen ⟨i.val, by omega⟩ * gen lastGen) * (gen lastGen)⁻¹ := by rw [this]
          _ = (gen lastGen)⁻¹ * gen ⟨i.val, by omega⟩ := by group
      have hcj : gen (⟨j.val, by omega⟩ : Generator n) * (gen lastGen)⁻¹ =
          (gen lastGen)⁻¹ * gen ⟨j.val, by omega⟩ := by
        have := gen_comm hj
        calc gen ⟨j.val, by omega⟩ * (gen lastGen)⁻¹
            = (gen lastGen)⁻¹ * (gen lastGen * gen ⟨j.val, by omega⟩) * (gen lastGen)⁻¹ := by group
          _ = (gen lastGen)⁻¹ * (gen ⟨j.val, by omega⟩ * gen lastGen) * (gen lastGen)⁻¹ := by rw [this]
          _ = (gen lastGen)⁻¹ * gen ⟨j.val, by omega⟩ := by group
      have hbr : gen (⟨i.val, by omega⟩ : Generator n) * gen ⟨j.val, by omega⟩ * gen ⟨i.val, by omega⟩ =
          gen ⟨j.val, by omega⟩ * gen ⟨i.val, by omega⟩ * gen ⟨j.val, by omega⟩ := gen_braid (by dsimp; omega)
      set si : BraidGroup n := gen ⟨i.val, by omega⟩
      set sj : BraidGroup n := gen ⟨j.val, by omega⟩
      set z : BraidGroup n := (gen lastGen)⁻¹
      calc si * z * (sj * z) * (si * z)
          = si * (z * sj) * (z * si) * z := by group
        _ = si * (sj * z) * (si * z) * z := by rw [← hcj, ← hci]
        _ = si * sj * (z * si) * z * z := by group
        _ = si * sj * (si * z) * z * z := by rw [← hci]
        _ = (si * sj * si) * (z * z * z) := by group
        _ = (sj * si * sj) * (z * z * z) := by rw [hbr]
        _ = sj * si * (sj * z) * z * z := by group
        _ = sj * si * (z * sj) * z * z := by rw [hcj]
        _ = sj * (si * z) * (sj * z) * z := by group
        _ = sj * (z * si) * (z * sj) * z := by rw [hci, hcj]
        _ = sj * z * (si * z) * (sj * z) := by group)

private lemma gorinLinRaw_gen {k n : ℕ} (hkn : k + 2 ≤ n) (i : Generator k) :
    gorinLinRaw hkn (gen i) = gen ⟨i.val, by omega⟩ * (gen ⟨n - 2, by omega⟩)⁻¹ := by
  unfold gorinLinRaw
  exact liftBraid_gen _ _ _ i

private lemma gorinLinRaw_mem_commutator {k n : ℕ} (hkn : k + 2 ≤ n) (w : BraidGroup k) :
    gorinLinRaw hkn w ∈ commutator (BraidGroup n) := by
  refine braid_induction (P := fun w => gorinLinRaw hkn w ∈ commutator (BraidGroup n)) ?_ ?_ ?_ ?_ w
  · rw [map_one]
    exact (commutator (BraidGroup n)).one_mem
  · intro i
    rw [gorinLinRaw_gen]
    exact gen_mul_inv_mem_commutator _ _
  · intro i
    rw [map_inv, gorinLinRaw_gen]
    exact (commutator (BraidGroup n)).inv_mem (gen_mul_inv_mem_commutator _ _)
  · intro u v ihu ihv
    rw [map_mul]
    exact (commutator (BraidGroup n)).mul_mem ihu ihv

private lemma gorinLinRaw_injective {k n : ℕ} (hkn : k + 2 ≤ n) :
    Function.Injective (gorinLinRaw hkn) := by
  by_cases hk2 : k ≤ 1
  · have hsub : Subsingleton (BraidGroup k) := by
      have hempty : IsEmpty (Generator k) := ⟨fun i => by have := i.isLt; omega⟩
      refine ⟨fun x y => ?_⟩
      refine QuotientGroup.induction_on x ?_
      refine QuotientGroup.induction_on y ?_
      intro u v
      have hu : u = 1 := by
        induction u using FreeGroup.induction_on with
        | C1 => rfl
        | of i => exact (hempty.false i).elim
        | inv_of i => exact (hempty.false i).elim
        | mul a b iha ihb => rw [iha, ihb, mul_one]
      have hv : v = 1 := by
        induction v using FreeGroup.induction_on with
        | C1 => rfl
        | of i => exact (hempty.false i).elim
        | inv_of i => exact (hempty.false i).elim
        | mul a b iha ihb => rw [iha, ihb, mul_one]
      rw [hu, hv]
    exact fun x y _ => Subsingleton.elim x y
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hkm : k ≤ m := by omega
    have hm2 : 2 ≤ m := by omega
    have hact : ∀ w : BraidGroup k, ∀ (p : Fin (m + 1)) (b : BraidGroup m),
        (p.val = m - 1 ∨ p.val = m) →
        ((forgetAction m (gorinLinRaw hkn w) (p, b)).1.val = m - 1 ∨
          (forgetAction m (gorinLinRaw hkn w) (p, b)).1.val = m) ∧
        (forgetAction m (gorinLinRaw hkn w) (p, b)).2 = incl hkm w * b := by
      intro w
      refine braid_induction (P := fun w => ∀ (p : Fin (m + 1)) (b : BraidGroup m),
          (p.val = m - 1 ∨ p.val = m) →
          ((forgetAction m (gorinLinRaw hkn w) (p, b)).1.val = m - 1 ∨
            (forgetAction m (gorinLinRaw hkn w) (p, b)).1.val = m) ∧
          (forgetAction m (gorinLinRaw hkn w) (p, b)).2 = incl hkm w * b) ?_ ?_ ?_ ?_ w
      · intro p b hp
        rw [map_one, map_one, map_one, Equiv.Perm.one_apply, one_mul]
        exact ⟨hp, rfl⟩
      · intro i p b hp
        rw [gorinLinRaw_gen, incl_gen, map_mul, map_inv, forgetAction_gen, forgetAction_gen,
          Equiv.Perm.mul_apply]
        have hlast : (⟨m + 1 - 2, by omega⟩ : Generator (m + 1)) = ⟨m - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hlast]
        change ((forgetFwd ⟨i.val, _⟩ (forgetInv ⟨m - 1, _⟩ (p, b))).1.val = m - 1 ∨
            (forgetFwd ⟨i.val, _⟩ (forgetInv ⟨m - 1, _⟩ (p, b))).1.val = m) ∧
          (forgetFwd ⟨i.val, _⟩ (forgetInv ⟨m - 1, _⟩ (p, b))).2 = gen ⟨i.val, _⟩ * b
        dsimp only [forgetInv]
        rcases hp with hp1 | hp2
        · have h1 : ¬ p.val < m - 1 := by omega
          rw [dif_neg h1, dif_pos hp1]
          dsimp only [forgetFwd]
          have ha : ¬ m - 1 + 1 < i.val := by omega
          have hb : ¬ m - 1 + 1 = i.val := by omega
          have hc : ¬ m - 1 + 1 = i.val + 1 := by omega
          rw [dif_neg ha, dif_neg hb, dif_neg hc]
          exact ⟨Or.inr (by dsimp; omega), rfl⟩
        · have h1 : ¬ p.val < m - 1 := by omega
          have h2 : ¬ p.val = m - 1 := by omega
          have h3 : p.val = m - 1 + 1 := by omega
          rw [dif_neg h1, dif_neg h2, dif_pos h3]
          dsimp only [forgetFwd]
          have ha : ¬ m - 1 < i.val := by omega
          have hb : ¬ m - 1 = i.val := by omega
          have hc : ¬ m - 1 = i.val + 1 := by omega
          rw [dif_neg ha, dif_neg hb, dif_neg hc]
          exact ⟨Or.inl rfl, rfl⟩
      · intro i p b hp
        rw [map_inv (gorinLinRaw hkn), gorinLinRaw_gen, mul_inv_rev, inv_inv, map_mul,
          map_inv (forgetAction m), forgetAction_gen, forgetAction_gen, Equiv.Perm.mul_apply,
          map_inv (incl hkm), incl_gen]
        have hlast : (⟨m + 1 - 2, by omega⟩ : Generator (m + 1)) = ⟨m - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hlast]
        change ((forgetFwd ⟨m - 1, _⟩ (forgetInv ⟨i.val, _⟩ (p, b))).1.val = m - 1 ∨
            (forgetFwd ⟨m - 1, _⟩ (forgetInv ⟨i.val, _⟩ (p, b))).1.val = m) ∧
          (forgetFwd ⟨m - 1, _⟩ (forgetInv ⟨i.val, _⟩ (p, b))).2 = (gen ⟨i.val, _⟩)⁻¹ * b
        dsimp only [forgetInv]
        have ha : ¬ p.val < i.val := by omega
        have hb : ¬ p.val = i.val := by omega
        have hc : ¬ p.val = i.val + 1 := by omega
        rw [dif_neg ha, dif_neg hb, dif_neg hc]
        dsimp only [forgetFwd]
        rcases hp with hp1 | hp2
        · have h1 : ¬ p.val < m - 1 := by omega
          rw [dif_neg h1, dif_pos hp1]
          exact ⟨Or.inr (by dsimp; omega), rfl⟩
        · have h1 : ¬ p.val < m - 1 := by omega
          have h2 : ¬ p.val = m - 1 := by omega
          have h3 : p.val = m - 1 + 1 := by omega
          rw [dif_neg h1, dif_neg h2, dif_pos h3]
          exact ⟨Or.inl rfl, rfl⟩
      · intro u v ihu ihv p b hp
        rw [map_mul, map_mul, map_mul, Equiv.Perm.mul_apply]
        obtain ⟨hpv, hbv⟩ := ihv p b hp
        set q := forgetAction m (gorinLinRaw hkn v) (p, b)
        have hq : q = (q.1, q.2) := rfl
        rw [hq]
        obtain ⟨hpu, hbu⟩ := ihu q.1 q.2 hpv
        refine ⟨hpu, ?_⟩
        rw [hbu, hbv, mul_assoc]
    intro w₁ w₂ h
    have h1 := (hact w₁ (Fin.last m) 1 (Or.inr (by simp))).2
    have h2 := (hact w₂ (Fin.last m) 1 (Or.inr (by simp))).2
    rw [mul_one] at h1 h2
    have heq : incl hkm w₁ = incl hkm w₂ := by
      rw [← h1, ← h2, h]
    exact incl_injective hkm heq

private def gorinLin {k n : ℕ} (hkn : k + 2 ≤ n) :
    BraidGroup k →* commutator (BraidGroup n) :=
  (gorinLinRaw hkn).codRestrict (commutator (BraidGroup n)) (gorinLinRaw_mem_commutator hkn)

private lemma gorinLin_injective {k n : ℕ} (hkn : k + 2 ≤ n) :
    Function.Injective (gorinLin hkn) := by
  intro w₁ w₂ h
  exact gorinLinRaw_injective hkn (congrArg Subtype.val h)

end OMA.P_mo_415442_H1

theorem OMA.solution : OMA.R_mo_415442_R1.H1 :=
  fun _ _ hkn => ⟨OMA.P_mo_415442_H1.gorinLin hkn, OMA.P_mo_415442_H1.gorinLin_injective hkn⟩
